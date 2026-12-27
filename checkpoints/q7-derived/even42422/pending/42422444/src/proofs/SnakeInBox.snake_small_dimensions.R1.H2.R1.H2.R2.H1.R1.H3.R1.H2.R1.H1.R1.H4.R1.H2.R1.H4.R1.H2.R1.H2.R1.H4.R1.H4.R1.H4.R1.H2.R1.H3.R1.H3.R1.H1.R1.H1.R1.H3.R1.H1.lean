import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s20474 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 7822176175558769311768) (lf 1155209) (lf 1155209)) (node (lf 1089973376620331187) (lf 8855247897879028072492) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 6040502355) (lf 7453376399873705295892) (lf 6040502355) (lf 6040502355)) (lf 1121531563521802424)) (node (node (lf 936845489248256136) (lf 819740897712521244) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3825639465) (lf 7379517383576880857140) (lf 3825639465) (lf 3825639465)) (node (lf 16711885015) (lf 108862657576996) (lf 16711885015) (lf 16711885015)) (lf 3391773)) (node (node (lf 121506572230805) (lf 7896134290838605381660) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564735) (lf 7896161328929044070458) (lf 1564735) (lf 1564735)) (node (lf 14967070927) (lf 115460666966066) (lf 14967070927) (lf 14967070927)) (lf 3482023)) (node (node (lf 90673421238059478307651596) (lf 9371729708147047514152) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132458688525) (lf 135249057988616) (lf 51132458688525) (lf 51132458688525)) (lf 17114652879) (lf 7600833256674315042832))) (node (node (node (lf 13490069641) (lf 6862972505321892069400) (lf 13490069641) (lf 13490069641)) (node (lf 93091568025198314593337380) (lf 8043618180232095678508) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307530389) (lf 7453250300183650320406) (lf 119311307530389) (lf 119311307530389)) (lf 9372081034554964132026)) (node (node (lf 117110136348821) (lf 6862963500321660567580) (lf 117110136348821) (lf 117110136348821)) (node (lf 33539064487979) (lf 9371846808334429126708) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439179) (lf 93469628776486) (lf 121510733439179) (lf 121510733439179)) (lf 3506477)) (node (node (lf 99517413531813) (lf 783720896249823262) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325167) (lf 9298122893429356281928) (lf 17114325167) (lf 17114325167)) (node (lf 1777873) (lf 137452510462026) (lf 1777873) (lf 1777873)) (lf 3359103)) (node (node (lf 1433647) (lf 7527109343968265453608) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464460) (lf 1146892) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16577896691) (lf 9371756716550672252944))) (node (node (node (lf 11611021453) (lf 7527091320773662916632) (lf 11611021453) (lf 11611021453)) (node (lf 1499191) (lf 7896134299634698403884) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 9076707893861119770646) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1139548161054703804)) (node (node (lf 13745439023113) (lf 6862999529118679597084) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001528610987) (lf 7379535399074901999670) (lf 138001528610987) (lf 138001528610987)) (node (lf 9224371956933029609626) (lf 7453286339975785627690) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3408201)) (node (node (lf 126456052433063) (lf 1135007169977434142) (lf 126456052433063) (lf 126456052433063)) (node (lf 5235081287) (lf 76974940848136) (lf 5235081287) (lf 5235081287)) (node (lf 1941739) (lf 111063962566726) (lf 1941739) (lf 1941739)) (lf 7895891089861657165840)) (node (node (lf 105015105872015) (lf 9371864816135868874792) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439694991) (lf 129751902421006) (lf 122609439694991) (lf 122609439694991)) (lf 139104933028053) (lf 9298113855443775946768))) (node (node (node (lf 11678122127) (lf 7822338305145354944536) (lf 11678122127) (lf 11678122127)) (node (lf 105015642841255) (lf 9297978763947629002798) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076770979996205891734) (lf 137449289236506) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3449251)) (node (node (lf 50031738740763) (lf 7527109337371195686940) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107771) (lf 9371873831031705026614) (lf 8389107771) (lf 8389107771)) (node (lf 14832803997) (lf 115460130095146) (lf 14832803997) (lf 14832803997)) (lf 3424599)) (node (node (lf 3892674603) (lf 6862963506918730334248) (lf 3892674603) (lf 3892674603)) (node (lf 118761216090310) (lf 9076563770976462258184) (lf 118761216090310) (lf 118761216090310)) (lf 139104396091597) (lf 6346436645261274316816)) (node (node (lf 11879702673) (lf 9298239969427482083368) (lf 11879702673) (lf 11879702673)) (node (lf 5436416017) (lf 91269397528596) (lf 5436416017) (lf 5436416017)) (lf 136905775538359) (lf 9297861658262689251352)))) (node (node (node (node (lf 1351821) (lf 6420241640352802766872) (lf 1351821) (lf 1351821)) (node (lf 1482805) (lf 7379517379178834346028) (lf 1482805) (lf 1482805)) (node (lf 133055538430163) (lf 111060607123476) (lf 133055538430163) (lf 133055538430163)) (lf 69827243499579)) (node (node (lf 46731190542357) (lf 1144000075715035164) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639513) (lf 7379535397975390371892) (lf 8120639513) (lf 8120639513)) (node (lf 14564368537) (lf 135250937036836) (lf 14564368537) (lf 14564368537)) (lf 3522845)) (node (node (lf 990895282651873420) (lf 7896161312436369653788) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341883) (lf 9371909862027747311674) (lf 8523341883) (lf 8523341883)) (node (lf 17114587343) (lf 135251876560946) (lf 17114587343) (lf 17114587343)) (lf 3408249)) (node (node (lf 130304007577771) (lf 7600869298665473605672) (lf 130304007577771) (lf 130304007577771)) (node (lf 12249124504285802504204) (lf 6125057699778824273932) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 1080992568866095278) (lf 8855211853688846254096))) (node (node (node (lf 110512261243017) (lf 7822203197156533583896) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716973740181) (lf 7822320301741961707564) (lf 101716973740181) (lf 101716973740181)) (node (lf 990910679573217428) (lf 97866601611286) (lf 990910679573217428) (lf 990910679573217428)) (lf 14020088513050675347548)) (node (node (lf 47830836387863) (lf 7822194192156302082076) (lf 47830836387863) (lf 47830836387863)) (node (lf 67623924949019) (lf 8043699249423435006004) (lf 67623924949019) (lf 67623924949019)) (node (lf 122610245066955) (lf 1359910) (lf 122610245066955) (lf 122610245066955)) (lf 3506485)) (node (node (lf 98967590600869) (lf 927836086473162782) (lf 98967590600869) (lf 98967590600869)) (node (lf 499761) (lf 8043744298613848326220) (lf 499761) (lf 499761)) (node (lf 1990891) (lf 135254024044626) (lf 1990891) (lf 1990891)) (lf 3473791)) (node (node (lf 11142112670088899674126) (lf 7527172394363048755240) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 52232104534087) (lf 108861046964236) (lf 52232104534087) (lf 52232104534087)) (lf 16846348531) (lf 7822257235954015617040))) (node (node (node (lf 13758603405) (lf 9297978751853001097240) (lf 13758603405) (lf 13758603405)) (node (lf 30239992635415) (lf 8043735273822407524396) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 137449020801046) (lf 119311441748119) (lf 119311441748119)) (lf 2089087)) (node (node (lf 10330573028832560971784) (lf 7822230220953321111580) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 138001260109979) (lf 8043618185729653817398) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241869853) (lf 115460130095146) (lf 6241869853) (lf 6241869853)) (lf 3391821)) (node (node (lf 31338833174537) (lf 1080973869248479262) (lf 31338833174537) (lf 31338833174537)) (node (lf 117661570236615) (lf 81372987424776) (lf 117661570236615) (lf 117661570236615)) (node (lf 2056427) (lf 115462277578826) (lf 2056427) (lf 2056427)) (lf 6641530507245635469328)) (node (node (lf 1450033) (lf 8855364989270316662824) (lf 1450033) (lf 1450033)) (node (lf 13893165199) (lf 7453376396575170412558) (lf 13893165199) (lf 13893165199)) (lf 1135043461982863572) (lf 702645106767003672))) (node (node (node (lf 13825851535) (lf 7896134288639582126104) (lf 13825851535) (lf 13825851535)) (node (lf 135801968418967) (lf 7527172397661583638574) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973401685) (lf 129752707727386) (lf 5973401685) (lf 5973401685)) (lf 3408145)) (node (node (lf 120409073885339) (lf 9371783744745506291740) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107757) (lf 8043744286519220420662) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 9224480015829785559082) (lf 1826911) (lf 1826911)) (lf 3539291)) (node (node (lf 128654538801323) (lf 7822194198753371848744) (lf 128654538801323) (lf 128654538801323)) (node (lf 1663051) (lf 111059801817096) (lf 1663051) (lf 1663051)) (lf 1080994218401956012) (lf 7527028265980833103888)) (node (node (lf 16174686381) (lf 7527055302971760164908) (lf 16174686381) (lf 16174686381)) (node (lf 16174948559) (lf 93468420816916) (lf 16174948559) (lf 16174948559)) (lf 136905775440055) (lf 837753097467183128)))) (node (node (node (node (lf 22541666230281) (lf 7527046284777389129752) (lf 22541666230281) (lf 22541666230281)) (node (lf 64324987412517) (lf 7896026213243641315372) (lf 64324987412517) (lf 64324987412517)) (node (lf 51132995624981) (lf 129752305074196) (lf 51132995624981) (lf 51132995624981)) (lf 140204713140411)) (node (node (lf 46181367611413) (lf 7527028272577902870556) (lf 46181367611413) (lf 46181367611413)) (node (lf 16711622839) (lf 7896044232040197341236) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 9224281854147646013476) (lf 1794139) (lf 1794139)) (lf 3473695)) (node (node (lf 10551960982613777399822) (lf 9298122869240100470812) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228243487) (lf 7822347338732888768584) (lf 4228243487) (lf 4228243487)) (node (lf 761937) (lf 134153707094086) (lf 761937) (lf 761937)) (lf 3506553)) (node (node (lf 130303739125901) (lf 9371756729744811786280) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793849485) (lf 91268860657676) (lf 121509793849485) (lf 121509793849485)) (lf 1974385) (lf 7379481334988652527632))) (node (node (node (lf 42333143965709) (lf 7527082313574408159256) (lf 42333143965709) (lf 42333143965709)) (node (lf 99517816152213) (lf 9150485875051465343020) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269854716052) (lf 1228822) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 14020088509751603462204)) (node (node (lf 47282624118807) (lf 6641611578635998052380) (lf 47282624118807) (lf 47282624118807)) (node (lf 103916399648939) (lf 8043708256622689763380) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003676356763) (lf 108862791794726) (lf 138003676356763) (lf 138003676356763)) (lf 3391803)) (node (node (lf 3087335463) (lf 1135002771930857502) (lf 3087335463) (lf 3087335463)) (node (lf 1564857) (lf 8043735292514105196622) (lf 1564857) (lf 1564857)) (node (lf 958501) (lf 2015350) (lf 958501) (lf 958501)) (lf 684626310210977808)) (node (node (lf 11879702699) (lf 8043681228427855724584) (lf 11879702699) (lf 11879702699)) (node (lf 114912858300615) (lf 91268994875406) (lf 114912858300615) (lf 114912858300615)) (lf 16846315699) (lf 7896107262643771342864))) (node (node (node (lf 25840603766799) (lf 7527172385566955733016) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633159703) (lf 9371909854331165917228) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976631495) (lf 97866870046746) (lf 122609976631495) (lf 122609976631495)) (lf 1720444884563509310)) (node (node (lf 972861642219094152) (lf 6863008536317934354460) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9224227824150620029082) (lf 8043681236124437119030) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241755165) (lf 135251339690026) (lf 6241755165) (lf 6241755165)) (lf 3457359)) (node (node (lf 101716168335525) (lf 963886874261880862) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 6272631650169745866760) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 129756465823826) (lf 16846250155) (lf 16846250155)) (lf 7600761199080276983824)) (node (node (lf 7583703087) (lf 8043735271623384268840) (lf 7583703087) (lf 7583703087)) (node (lf 5436465229) (lf 134149948997646) (lf 5436465229) (lf 5436465229)) (lf 2023543) (lf 6641530511643681980440))) (node (node (node (lf 44531361898509) (lf 8855392002071987912728) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925158) (lf 9371846805035894243374) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385289) (lf 91270471270436) (lf 5973385289) (lf 5973385289)) (lf 3522833)) (node (node (lf 119859250954395) (lf 8855337961075482624028) (lf 119859250954395) (lf 119859250954395)) (node (lf 12685107357) (lf 9372080996614564446262) (lf 12685107357) (lf 12685107357)) (node (lf 6376087583) (lf 1458226) (lf 6376087583) (lf 6376087583)) (lf 3473761)) (node (node (lf 26941055131661) (lf 6641611585233067819048) (lf 26941055131661) (lf 26941055131661)) (node (lf 6040436811) (lf 134149546344456) (lf 6040436811) (lf 6040436811)) (lf 17114734823) (lf 8043537100045640073232)) (node (node (lf 1466419) (lf 6715425585324827770924) (lf 1466419) (lf 1466419)) (node (lf 14027432081) (lf 97866467393556) (lf 14027432081) (lf 14027432081)) (lf 9372063017957968363734) (lf 1134990677302820888)))) (node (node (node (node (lf 39585103085577) (lf 8043555118842196099096) (lf 39585103085577) (lf 39585103085577)) (node (lf 33538661720085) (lf 7527109346167288709164) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544200349672429731860) (lf 84672461881366) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 139105067032763)) (node (node (lf 14295441557) (lf 8043537106642709839900) (lf 14295441557) (lf 14295441557)) (node (lf 12416524441) (lf 7600959377255090946100) (lf 12416524441) (lf 12416524441)) (node (lf 67626072694811) (lf 135250937036836) (lf 67626072694811) (lf 67626072694811)) (lf 3457321)) (node (node (lf 3020234789) (lf 819747494782369822) (lf 3020234789) (lf 3020234789)) (node (lf 12819325103) (lf 8855392028460266979400) (lf 12819325103) (lf 12819325103)) (node (lf 1827033) (lf 1654858) (lf 1827033) (lf 1827033)) (lf 3441021)) (node (node (lf 130303739076749) (lf 7822239234749645635624) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472298815690) (lf 7453250294686092181516) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1657386792527724592) (lf 7600869285471334072336))) (node (node (node (lf 41783321034765) (lf 8043591147639215128600) (lf 41783321034765) (lf 41783321034765)) (node (lf 134702859460757) (lf 7896125292435443646508) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426781003847) (lf 137449020801046) (lf 65426781003847) (lf 65426781003847)) (lf 139105067180221)) (node (node (lf 117659959230615) (lf 7895990175650529263644) (lf 117659959230615) (lf 117659959230615)) (node (lf 138001394393243) (lf 9371900851529957670964) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003407790235) (lf 135251071254566) (lf 138003407790235) (lf 138003407790235)) (lf 3473729)) (node (node (lf 127005875314855) (lf 981883680853491742) (lf 127005875314855) (lf 127005875314855)) (node (lf 1515697) (lf 9371909876321398472788) (lf 1515697) (lf 1515697)) (node (lf 1892519) (lf 137454792163436) (lf 1892519) (lf 1892519)) (lf 6641512492847125954576)) (node (node (lf 11745452199) (lf 7600977385056530694184) (lf 11745452199) (lf 11745452199)) (node (lf 114912858267791) (lf 108861181181966) (lf 114912858267791) (lf 114912858267791)) (lf 68727329169461) (lf 9371864802941729341456))) (node (node (node (lf 25290780835855) (lf 8855337958876459368472) (lf 25290780835855) (lf 25290780835855)) (node (lf 101717107957927) (lf 7600869301964008489006) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164759) (lf 115459056353306) (lf 135804116164759) (lf 135804116164759)) (lf 17114816735)) (node (node (lf 1269787) (lf 7896026204447548293148) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 7896125297933001785398) (lf 1548349) (lf 1548349)) (node (lf 16980353243) (lf 9224263843047671382058) (lf 16980353243) (lf 16980353243)) (lf 3391829)) (node (node (lf 828759099802157192) (lf 1144052852273938462) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 12101460473106039095304) (lf 91268592222216) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7315497005) (lf 137455463252086) (lf 7315497005) (lf 7315497005)) (lf 9371648630159615164432)) (node (node (lf 7583703081) (lf 8855401018067335692328) (lf 7583703081) (lf 7583703081)) (node (lf 5436448841) (lf 84672327663636) (lf 5436448841) (lf 5436448841)) (lf 65978684325942) (lf 7600761203478323494936))) (node (node (node (lf 79724190736521) (lf 9371909843336049639448) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655861) (lf 7896161322331974303790) (lf 3825655861) (lf 3825655861)) (node (lf 5973286937) (lf 7453250307880231714852) (lf 5973286937) (lf 5973286937)) (lf 3473689)) (node (node (lf 10478020865789331144716) (lf 7822338307344378200092) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16980091061) (lf 7822338323837052616762) (lf 16980091061) (lf 16980091061)) (node (lf 8523604047) (lf 108863597101106) (lf 8523604047) (lf 8523604047)) (lf 3506533)) (node (node (lf 59926403964941) (lf 7600842277067709333544) (lf 59926403964941) (lf 59926403964941)) (node (lf 128657491853515) (lf 108860778528776) (lf 128657491853515) (lf 128657491853515)) (lf 17114734767) (lf 6641602564839673528336)) (node (node (lf 3892740147) (lf 7600869300864496861228) (lf 3892740147) (lf 3892740147)) (node (lf 1728595) (lf 129752305074196) (lf 1728595) (lf 1728595)) (lf 1693419988264353848) (lf 6715371531134182948888))))) (node (node (node (node (node (lf 1220745) (lf 7895963151853741735960) (lf 1220745) (lf 1220745)) (node (lf 133053122248883) (lf 9150395803058917769260) (lf 133053122248883) (lf 133053122248883)) (node (lf 120410953392339) (lf 108861583835156) (lf 120410953392339) (lf 120410953392339)) (lf 136905708208312)) (node (node (lf 936845489248239752) (lf 954848888546902044) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3825639449) (lf 7527091336166825705524) (lf 3825639449) (lf 3825639449)) (node (lf 14564384921) (lf 115459727441956) (lf 14564384921) (lf 14564384921)) (lf 3440925)) (node (node (lf 121506572230797) (lf 8043708243428550230044) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341815) (lf 8043735281518988918842) (lf 4228341815) (lf 4228341815)) (node (lf 17114587355) (lf 9076743938051301589042) (lf 17114587355) (lf 17114587355)) (lf 3506545)) (node (node (lf 90673421238059478307602444) (lf 6715425583125804515368) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551710733) (lf 81373255860236) (lf 59928551710733) (lf 59928551710733)) (lf 17114456239) (lf 7822194185559232315408))) (node (node (node (lf 92919001391241) (lf 7379481339386699038744) (lf 92919001391241) (lf 92919001391241)) (node (lf 93091568025198314593337364) (lf 9371783753541599313964) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206611) (lf 93468555034646) (lf 134705007206611) (lf 134705007206611)) (lf 9298289549712696230074)) (node (node (lf 954862087519273109) (lf 7379472334386467536924) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 34638576115755) (lf 7600977391653600460852) (lf 34638576115755) (lf 34638576115755)) (node (lf 138003542139091) (lf 97867675353126) (lf 138003542139091) (lf 138003542139091)) (lf 3522863)) (node (node (lf 11611218085) (lf 810742494416699422) (lf 11611218085) (lf 11611218085)) (node (lf 516157) (lf 7896161338824648720460) (lf 516157) (lf 516157)) (node (lf 122060556402896) (lf 1720402) (lf 122060556402896) (lf 122060556402896)) (lf 3383707)) (node (node (lf 26941189349415) (lf 7600896320263237877800) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062970472298815628) (lf 129751768203276) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 16846332147) (lf 9297978747454954586128))) (node (node (node (lf 13758505101) (lf 7600878297068635340824) (lf 13758505101) (lf 13758505101)) (node (lf 31339772796967) (lf 8043708252224643252268) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 115458787917846) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1139548161054572732)) (node (node (lf 31337759285257) (lf 7379508363183486566428) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001528610971) (lf 7527109351664846848054) (lf 138001528610971) (lf 138001528610971)) (node (lf 1810525) (lf 97867943788586) (lf 1810525) (lf 1810525)) (lf 3424585)) (node (node (lf 1384489) (lf 927851479636181022) (lf 1384489) (lf 1384489)) (node (lf 5771952199) (lf 78074452492296) (lf 5771952199) (lf 5771952199)) (node (lf 16846266603) (lf 9224281872839343685702) (lf 16846266603) (lf 16846266603)) (lf 9297843639466133225488)) (node (node (lf 12819226791) (lf 7822347321140702724136) (lf 12819226791) (lf 12819226791)) (node (lf 13893197967) (lf 134149948997646) (lf 13893197967) (lf 13893197967)) (lf 139104933028021) (lf 9371900831738748370960))) (node (node (node (lf 13825605775) (lf 7896125281440327368728) (lf 13825605775) (lf 13825605775)) (node (lf 105015642841239) (lf 9371765740242601426990) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061472918) (lf 108861986488346) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3482023)) (node (node (lf 49480036745243) (lf 7600896313666168111132) (lf 49480036745243) (lf 49480036745243)) (node (lf 4094074925) (lf 7896161326730020814902) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 129753781469226) (lf 16980353229) (lf 16980353229)) (lf 3359067)) (node (node (lf 3892690987) (lf 7379472340983537303592) (lf 3892690987) (lf 3892690987)) (node (lf 972891882211819656) (lf 7305712368694143107080) (lf 972891882211819656) (lf 972891882211819656)) (lf 139104396091565) (lf 6420223621556246741008)) (node (node (lf 16174686383) (lf 6641611587432091074604) (lf 16174686383) (lf 16174686383)) (node (lf 7583965201) (lf 91269397528596) (lf 7583965201) (lf 7583965201)) (lf 140204444672231) (lf 9371648634557661675544)))) (node (node (node (node (lf 1351829) (lf 6641602569237720039448) (lf 1351829) (lf 1351829)) (node (lf 31339638579221) (lf 7527091331768779194412) (lf 31339638579221) (lf 31339638579221)) (node (lf 133055538446547) (lf 115458653700116) (lf 133055538446547) (lf 133055538446547)) (lf 68177976049722)) (node (node (lf 46732801155093) (lf 6346436651858344083484) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639157) (lf 7527109350565335220276) (lf 12416639157) (lf 12416639157)) (node (lf 16711885001) (lf 9224263839749136498724) (lf 16711885001) (lf 16711885001)) (lf 3359007)) (node (node (lf 990895282651824268) (lf 8043735265026314502172) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4228309039) (lf 9371927876426256826426) (lf 4228309039) (lf 4228309039)) (node (lf 778333) (lf 111063962566726) (lf 778333) (lf 778333)) (lf 3424633)) (node (node (lf 103915460059301) (lf 7822230227550390878248) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323595) (lf 7453223273088327909388) (lf 130306155323595) (lf 130306155323595)) (lf 1144046262452601006) (lf 9150359758868735950864))) (node (node (node (lf 900812294652559497) (lf 9371729699350954491928) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 134702591025331) (lf 7896107278036934131756) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002018649834406036) (lf 108861718052886) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 14020088513050675347516)) (node (node (lf 47832447000599) (lf 7895981168451274506268) (lf 47832447000599) (lf 47832447000599)) (node (lf 67623924883483) (lf 9371864822732938641460) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003676356819) (lf 129753513033766) (lf 138003676356819) (lf 138003676356819)) (lf 3359031)) (node (node (lf 1368103) (lf 954857684640038942) (lf 1368103) (lf 1368103)) (node (lf 466993) (lf 9371909871923351961676) (lf 466993) (lf 466993)) (node (lf 16242262246) (lf 137453047332946) (lf 16242262246) (lf 16242262246)) (lf 3506559)) (node (node (lf 11142112670088899641358) (lf 7600959370658021179432) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 43435743043599) (lf 7748542315054057996300) (lf 43435743043599) (lf 43435743043599)) (lf 16577880275) (lf 8043618164838932889616))) (node (node (node (lf 112711552966797) (lf 9371765728147973521432) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633258023) (lf 9371900847131911159852) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415303) (lf 91269800181786) (lf 135804250415303) (lf 135804250415303)) (lf 69827243728991)) (node (node (lf 101715094462601) (lf 7896017197248293535772) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001260044443) (lf 9371783759039157452854) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241820749) (lf 1392682) (lf 6241820749) (lf 6241820749)) (lf 3457357)) (node (node (lf 89462576903014139050622984) (lf 1135017065582231582) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 126457663258823) (lf 82472499068936) (lf 126457663258823) (lf 126457663258823)) (node (lf 1925323) (lf 129755928952906) (lf 1925323) (lf 1925323)) (lf 6862891436130552741904)) (node (node (lf 3288719405) (lf 9298086847040151207976) (lf 3288719405) (lf 3288719405)) (node (lf 14966972559) (lf 111060204470286) (lf 14966972559) (lf 14966972559)) (lf 1135043461982863540) (lf 6198808653873847435288))) (node (node (node (lf 1187857) (lf 8855364980474223640600) (lf 1187857) (lf 1187857)) (node (lf 105015642742935) (lf 7600959373956556062766) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401673) (lf 9224470999834437779482) (lf 5973401673) (lf 5973401673)) (lf 3440913)) (node (node (lf 12483526811) (lf 7600959364060951412764) (lf 12483526811) (lf 12483526811)) (node (lf 8389107741) (lf 9371909859828724056118) (lf 8389107741) (lf 8389107741)) (node (lf 6376087639) (lf 108863597101106) (lf 6376087639) (lf 6376087639)) (lf 3375457)) (node (node (lf 128655344107691) (lf 7895981175048344272936) (lf 128655344107691) (lf 128655344107691)) (node (lf 50033081294923) (lf 115457848393736) (lf 50033081294923) (lf 50033081294923)) (lf 1135037413930401964) (lf 7600815242275805528080)) (node (node (lf 11879653521) (lf 7600842279266732589100) (lf 11879653521) (lf 11879653521)) (node (lf 14027448465) (lf 97866467393556) (lf 14027448465) (lf 14027448465)) (lf 136905775308983) (lf 900803493189894168)))) (node (node (node (node (lf 40133852274697) (lf 7600833261072361553944) (lf 40133852274697) (lf 40133852274697)) (node (lf 64324987412501) (lf 8043600165833586163756) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158293) (lf 134150351650836) (lf 64327135158293) (lf 64327135158293)) (lf 139105067229403)) (node (node (lf 46182978224149) (lf 7600815248872875294748) (lf 46182978224149) (lf 46182978224149)) (node (lf 12416622761) (lf 8043618184630142189620) (lf 12416622761) (lf 12416622761)) (node (lf 52232909905947) (lf 9076743930354720194596) (lf 52232909905947) (lf 52232909905947)) (lf 3490079)) (node (node (lf 10551960982613777367054) (lf 9371909845535072895004) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8523341871) (lf 8855365006862502707272) (lf 8523341871) (lf 8523341871)) (node (lf 729169) (lf 135253218738246) (lf 729169) (lf 729169)) (lf 3375485)) (node (node (lf 130304007577765) (lf 6863008542915004121128) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871693) (lf 7453232280287582666764) (lf 130305886871693) (lf 130305886871693)) (lf 202317723697232) (lf 7822203192758487072784))) (node (node (node (lf 42334217707533) (lf 7600869289869380583448) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322573477) (lf 9371846803936382615596) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761367) (lf 129752439291926) (lf 1761367) (lf 1761367)) (lf 139105067245805)) (node (node (lf 118209782161559) (lf 7379481341585722294300) (lf 118209782161559) (lf 118209782161559)) (node (lf 103916399648923) (lf 9371873829932193398836) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407855819) (lf 111061815083046) (lf 138003407855819) (lf 138003407855819)) (lf 3375425)) (node (node (lf 3624206375) (lf 837768490630152222) (lf 3624206375) (lf 3624206375)) (node (lf 1564849) (lf 9371900865823608832078) (lf 1564849) (lf 1564849)) (node (lf 195720855257124) (lf 2048122) (lf 195720855257124) (lf 195720855257124)) (lf 6198790635077291409424)) (node (node (lf 97318524477583) (lf 8855337967672552390696) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448523) (lf 93468018163726) (lf 14027448523) (lf 14027448523)) (lf 16309182643) (lf 8855337954478412857360))) (node (node (node (lf 43432789811215) (lf 7600959361861928157208) (lf 43432789811215) (lf 43432789811215)) (node (lf 93696104730989123407855654) (lf 9371927868729675431980) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976631447) (lf 7305712378589747757082) (lf 122609976631447) (lf 122609976631447)) (lf 17114816759)) (node (node (lf 972878684850667668) (lf 7379517370382741323804) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9224227824150619963546) (lf 9298059833138968330294) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389369885) (lf 137450362978346) (lf 8389369885) (lf 8389369885)) (lf 3490127)) (node (node (lf 92919941079177) (lf 1135023662652096542) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453641) (lf 90169080578056) (lf 44535120453641) (lf 44535120453641)) (node (lf 15772246187) (lf 134154512400466) (lf 15772246187) (lf 15772246187)) (lf 7822122127965194256400)) (node (node (lf 3288703017) (lf 9298113868637915480104) (lf 3288703017) (lf 3288703017)) (node (lf 5436465225) (lf 82473304375316) (lf 5436465225) (lf 5436465225)) (lf 69827109511255) (lf 6715317487938654404632))) (node (node (node (lf 10035389090457605750796) (lf 9371900836136794882072) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 9076653869361651925142) (lf 7822338317239982850094) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901717) (lf 6567806592340562624548) (lf 8120901717) (lf 8120901717)) (lf 3375385)) (node (node (lf 14631256219) (lf 9298059818845317169180) (lf 14631256219) (lf 14631256219)) (node (lf 16980091067) (lf 7896107285733515526202) (lf 16980091067) (lf 16980091067)) (node (lf 6376054863) (lf 129754318340146) (lf 6376054863) (lf 6376054863)) (lf 3490145)) (node (node (lf 24741897609229) (lf 6715398561528040243240) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410416455883) (lf 135249057988616) (lf 120410416455883) (lf 120410416455883)) (lf 16175128783) (lf 9297915697060171284496)) (node (node (lf 32439284441139) (lf 6862999537914772619308) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948553) (lf 111060607123476) (lf 16174948553) (lf 16174948553)) (lf 9150697582724241866934) (lf 6346436649659320827928)))) (node (node (node (node (lf 39585103151113) (lf 9371720692151699734552) (lf 39585103151113) (lf 39585103151113)) (node (lf 64325524299813) (lf 7600896322462261133356) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762974726248130400632852) (lf 91269531746326) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9372081034555501134042)) (node (node (lf 117110136316053) (lf 9297915703657241051164) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622825) (lf 7822320306140008218676) (lf 16711622825) (lf 16711622825)) (node (lf 67626072629275) (lf 137449960325156) (lf 67626072629275) (lf 67626072629275)) (lf 3522857)) (node (node (lf 3557105701) (lf 918826688060915742) (lf 3557105701) (lf 3557105701)) (node (lf 17114325179) (lf 9298113886230101524552) (lf 17114325179) (lf 17114325179)) (node (lf 1827025) (lf 129755928952906) (lf 1827025) (lf 1827025)) (lf 3473789)) (node (node (lf 130304812884109) (lf 7896026211044618059816) (lf 130304812884109) (lf 130304812884109)) (node (lf 990906280989769868) (lf 97865930522636) (lf 990906280989769868) (lf 990906280989769868)) (lf 16175177937) (lf 7822230214356251344912))) (node (node (node (lf 41784394776589) (lf 9371756720948718764056) (lf 41784394776589) (lf 41784394776589)) (node (lf 134702322458773) (lf 8043699245025388494892) (lf 134702322458773) (lf 134702322458773)) (node (lf 47834326425623) (lf 7453376400973216923670) (lf 47834326425623) (lf 47834326425623)) (lf 139104664527069)) (node (node (lf 117659959230615) (lf 9297942725255005323292) (lf 117659959230615) (lf 117659959230615)) (node (lf 105015911276715) (lf 8043744285419708792884) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956933029675210) (lf 137450094542886) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3506497)) (node (node (lf 1035927981531660455) (lf 900819985864507422) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 104466222612656) (lf 9371927890719907987540) (lf 104466222612656) (lf 104466222612656)) (node (lf 16577781959) (lf 135256305746036) (lf 16577781959) (lf 16577781959)) (lf 7379382255796850196496)) (node (node (lf 105015105904783) (lf 7822338313941447966760) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027448463) (lf 111060204470286) (lf 14027448463) (lf 14027448463)) (lf 7852433461) (lf 7822347307946563190800))) (node (node (node (lf 42884040622095) (lf 9298059816646293913624) (lf 42884040622095) (lf 42884040622095)) (node (lf 101717107957911) (lf 7822230230848925761582) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 1261594) (lf 135804116066455) (lf 135804116066455)) (lf 17114816703)) (node (node (lf 32437673631771) (lf 9297978754052024352796) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124085) (lf 8043699250522946633782) (lf 4094124085) (lf 4094124085)) (node (lf 14832853149) (lf 111062083518506) (lf 14832853149) (lf 14832853149)) (lf 3424597)) (node (node (lf 1400875) (lf 6420241649148895789096) (lf 1400875) (lf 1400875)) (node (lf 1477229061658451976) (lf 93467615510536) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 558507933760585772) (lf 900799095143383056)) (node (node (lf 7583703057) (lf 9298122875837170237480) (lf 7583703057) (lf 7583703057)) (node (lf 7583965261) (lf 90169885884436) (lf 7583965261) (lf 7583965261)) (lf 69277219209270) (lf 7822122132363240767512))) (node (node (node (lf 114908697059469) (lf 9298239960631389061144) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825655849) (lf 8043735274921919152174) (lf 3825655849) (lf 3825655849)) (node (lf 8120901657) (lf 93469494558756) (lf 8120901657) (lf 8120901657)) (lf 3490073)) (node (node (lf 10478164998020038606868) (lf 7896125283639350624284) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12684992669) (lf 7896125300132025040954) (lf 12684992669) (lf 12684992669)) (node (lf 6375989279) (lf 9224263847445717893170) (lf 6375989279) (lf 6375989279)) (lf 3539301)) (node (node (lf 33538124849165) (lf 7822203205952626606120) (lf 33538124849165) (lf 33538124849165)) (node (lf 128657491869899) (lf 8707754990291166740488) (lf 128657491869899) (lf 128657491869899)) (lf 16174932143) (lf 6862963493724590800912)) (node (node (lf 3892756531) (lf 7822230229749414133804) (lf 3892756531) (lf 3892756531)) (node (lf 50033618231379) (lf 134150351650836) (lf 50033618231379) (lf 50033618231379)) (lf 136905775554777) (lf 7379454317788934766616))))) (node (node (node (node (node (lf 1351817) (lf 8855193843688383250456) (lf 1351817) (lf 1351817)) (node (lf 133053390684339) (lf 9371756731943835041836) (lf 133053390684339) (lf 133053390684339)) (node (lf 119861130461395) (lf 9224263830953043476500) (lf 119861130461395) (lf 119861130461395)) (lf 136905573990584)) (node (node (lf 1220629) (lf 963856087935860764) (lf 1220629) (lf 1220629)) (node (lf 3825541145) (lf 7822239241346715402292) (lf 3825541145) (lf 3825541145)) (node (lf 14564368585) (lf 1343524) (lf 14564368585) (lf 14564368585)) (lf 3473693)) (node (node (lf 121508719730843) (lf 9298086840443081441308) (lf 121508719730843) (lf 121508719730843)) (node (lf 4228341807) (lf 9371900854828492554298) (lf 4228341807) (lf 4228341807)) (node (lf 14967038159) (lf 129754318340146) (lf 14967038159) (lf 14967038159)) (lf 3539313)) (node (node (lf 97318390292645) (lf 7379508369780556333096) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124504285802504266) (lf 82472767504396) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 1144046262452797646) (lf 7895981161854204739600))) (node (node (node (lf 110511187435657) (lf 7527055291976643887128) (lf 110511187435657) (lf 110511187435657)) (node (lf 93091568025198314593222676) (lf 7527172396562072010796) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470319253) (lf 97866601611286) (lf 134704470319253) (lf 134704470319253)) (lf 9372076526007534436538)) (node (node (lf 1237015) (lf 7527046286976412385308) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 7822338320538517733428) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733439131) (lf 97867675353126) (lf 121510733439131) (lf 121510733439131)) (lf 3391797)) (node (node (lf 12148088997) (lf 837764092583575582) (lf 12148088997) (lf 12148088997)) (node (lf 516153) (lf 8043735291414593568844) (lf 516153) (lf 516153)) (node (lf 1925351) (lf 129756465823826) (lf 1925351) (lf 1925351)) (lf 3408255)) (node (node (lf 34637770743847) (lf 7822257249148155150376) (lf 34637770743847) (lf 34637770743847)) (node (lf 1695823) (lf 134149814779916) (lf 1695823) (lf 1695823)) (lf 16443662547) (lf 7527109330774125920272))) (node (node (node (lf 112710479126669) (lf 7822239225953552613400) (lf 112710479126669) (lf 112710479126669)) (node (lf 65424767508519) (lf 9371873825534146887724) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215052822) (lf 129752439291926) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1139548160517701820)) (node (node (lf 10330573028832560988180) (lf 7527082315773431414812) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 102816351084699) (lf 7822257256844736544822) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869909) (lf 108863060230186) (lf 6241869909) (lf 6241869909)) (lf 3457353)) (node (node (lf 26940786663461) (lf 954873077803057182) (lf 26940786663461) (lf 26940786663461)) (node (lf 5772001351) (lf 6051198663690790535176) (lf 5772001351) (lf 5772001351)) (node (lf 15906726091) (lf 115462009143366) (lf 15906726091) (lf 15906726091)) (lf 9371630615761105649680)) (node (node (lf 11745419407) (lf 7896134297435675148328) (lf 11745419407) (lf 11745419407)) (node (lf 14966972615) (lf 135249460641806) (lf 14966972615) (lf 14966972615)) (lf 136905641074869) (lf 9298122862643030704144))) (node (node (node (lf 113261375783055) (lf 9371864807339775852568) (lf 113261375783055) (lf 113261375783055)) (node (lf 100617327796375) (lf 7822257252446690033710) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 9224263834251578359834) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3514795)) (node (node (lf 49481915793435) (lf 7822257242551085383708) (lf 49481915793435) (lf 49481915793435)) (node (lf 4094074909) (lf 9298113876334496874550) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 134151828045866) (lf 14832738461) (lf 14832738461)) (lf 3391835)) (node (node (lf 129205167055019) (lf 7527046293573482151976) (lf 129205167055019) (lf 129205167055019)) (node (lf 972891882211819656) (lf 7453286321284087955464) (lf 972891882211819656) (lf 972891882211819656)) (lf 1135039063399416012) (lf 6641584550441164013584)) (node (node (lf 11879686313) (lf 6862972516317008347180) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 93468420816916) (lf 14027448525) (lf 14027448525)) (lf 140204444672215) (lf 756688302966554648)))) (node (node (node (node (lf 90169886736520) (lf 6862963498122637312024) (lf 90169886736520) (lf 90169886736520)) (node (lf 33538661834773) (lf 7600878308063751618604) (lf 33538661834773) (lf 33538661834773)) (node (lf 1744981) (lf 9002956945263654748180) (lf 1744981) (lf 1744981)) (lf 140204713140467)) (node (node (lf 46732801187861) (lf 6641584557038233780252) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639145) (lf 7600896326860307644468) (lf 12416639145) (lf 12416639145)) (node (lf 14564270233) (lf 7748542328248197529636) (lf 14564270233) (lf 14564270233)) (lf 3408159)) (node (node (lf 17044242358287) (lf 9371900838335818137628) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228309023) (lf 7822338331533634011208) (lf 4228309023) (lf 4228309023)) (node (lf 778329) (lf 1622086) (lf 778329) (lf 778329)) (lf 3449251)) (node (node (lf 130303739125925) (lf 7896017203845363302440) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082829) (lf 90169349013516) (lf 114912724082829) (lf 114912724082829)) (lf 1144046262184165550) (lf 9371720687753653223440))) (node (node (node (lf 1155085) (lf 6862999526919656341528) (lf 1155085) (lf 1155085)) (node (lf 103915996995749) (lf 8043681230626878980140) (lf 103915996995749) (lf 103915996995749)) (node (lf 1098997070630109332) (lf 111060741341206) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 14020088513050675216444)) (node (node (lf 47832447049751) (lf 8043555121041219354652) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178124558541550665754) (lf 7822347327737772490804) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245066907) (lf 134151559610406) (lf 122610245066907) (lf 122610245066907)) (lf 3424567)) (node (node (lf 30239724216359) (lf 981879282806915102) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441185969646010416) (lf 9371927886321861476428) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 958573) (lf 1933420) (lf 958573) (lf 958573)) (lf 3539327)) (node (node (lf 97318524510375) (lf 7822320299542938452008) (lf 97318524510375) (lf 97318524510375)) (node (lf 12322848423588720623686) (lf 8707773006888699510796) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 16577880243) (lf 7600959357463881646096))) (node (node (node (lf 918828892453732493) (lf 7379535382582227583000) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 65424633258007) (lf 8043744281021662281772) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441649815) (lf 93468823470106) (lf 119311441649815) (lf 119311441649815)) (lf 14093884496544902398014)) (node (node (lf 101715094446217) (lf 8043591149838238384156) (lf 101715094446217) (lf 101715094446217)) (node (lf 7010609527555859234970) (lf 7822320307239519846454) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389369941) (lf 129753781469226) (lf 8389369941) (lf 8389369941)) (lf 3490125)) (node (node (lf 10920724719606218145800) (lf 963883575726948382) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 126458200129735) (lf 84671522357256) (lf 126458200129735) (lf 126458200129735)) (node (lf 1925291) (lf 134153975529546) (lf 1925291) (lf 1925291)) (lf 7379400270195359711248)) (node (node (lf 3288719401) (lf 9371873823335123632168) (lf 3288719401) (lf 3288719401)) (node (lf 8191291231262545068174) (lf 115458251046926) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1117027414004367540) (lf 6346382606463792283672))) (node (node (node (lf 9346855575561) (lf 9371873814539030609944) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968320663) (lf 7822320302841473335342) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901719) (lf 6272640672762163413028) (lf 8120901719) (lf 8120901719)) (lf 3457297)) (node (node (lf 14631010459) (lf 7822320292945868685340) (lf 14631010459) (lf 14631010459)) (node (lf 12685107381) (lf 9371927874227233570870) (lf 12685107381) (lf 12685107381)) (node (lf 6376087631) (lf 111062620389426) (lf 6376087631) (lf 6376087631)) (lf 3408225)) (node (node (lf 128655344124075) (lf 8043555127638289121320) (lf 128655344124075) (lf 128655344124075)) (node (lf 5235114059) (lf 1114120) (lf 5235114059) (lf 5235114059)) (lf 17114734827) (lf 7822176171160722800656)) (node (node (lf 16174686377) (lf 7822203208151649861676) (lf 16174686377) (lf 16174686377)) (node (lf 14027432137) (lf 7453286327881157722132) (lf 14027432137) (lf 14027432137)) (lf 140204310421719) (lf 927825091356770328)))) (node (node (node (node (lf 40134926016521) (lf 7822194189957278826520) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339638464533) (lf 9371765739143089799212) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610133) (lf 135249863294996) (lf 64327403610133) (lf 64327403610133)) (lf 139105067229371)) (node (node (lf 46182978256917) (lf 7822176177757792567324) (lf 46182978256917) (lf 46182978256917)) (node (lf 12416622745) (lf 9371783757939645825076) (lf 12416622745) (lf 12416622745)) (node (lf 67626072694859) (lf 9224317882944665042980) (lf 67626072694859) (lf 67626072694859)) (lf 3522847)) (node (node (lf 1351717) (lf 9371927859933582409756) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 9371873840927309676616) (lf 8523341855) (lf 8523341855)) (node (lf 1585318752055656528) (lf 137452242026566) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3391869)) (node (node (lf 130304007577741) (lf 7379517376979811090472) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 6567806579146423091212) (lf 130306155323533) (lf 130306155323533)) (lf 1657386792527724592) (lf 7379508356586416799760))) (node (node (node (lf 42334217805837) (lf 7822230218754297856024) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322573461) (lf 7600977387255553949740) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254295) (lf 134150485868566) (lf 65426915254295) (lf 65426915254295)) (lf 139105067245757)) (node (node (lf 12215058583) (lf 7527055294175667142684) (lf 12215058583) (lf 12215058583)) (node (lf 138001394393267) (lf 7896161325630509187124) (lf 138001394393267) (lf 138001394393267)) (node (lf 120410684874907) (lf 129753513033766) (lf 120410684874907) (lf 120410684874907)) (lf 3408193)) (node (node (lf 3624255527) (lf 918833285130780702) (lf 3624255527) (lf 3624255527)) (node (lf 1548473) (lf 9371927887421373104206) (lf 1548473) (lf 1548473)) (node (lf 2023655) (lf 134156257230956) (lf 2023655) (lf 2023655)) (lf 6346364587667236257808)) (node (node (lf 11879702695) (lf 9298059825442386935848) (lf 11879702695) (lf 11879702695)) (node (lf 114912858300559) (lf 7453250295785603809294) (lf 114912858300559) (lf 114912858300559)) (lf 2007157) (lf 9371846788543219826704))) (node (node (node (lf 43433863553039) (lf 7822320290746845429784) (lf 43433863553039) (lf 43433863553039)) (node (lf 93696104730989123407855638) (lf 7379508373079091216430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 108861986488346) (lf 135804116164807) (lf 135804116164807)) (lf 140204578889951)) (node (node (lf 972878684850667656) (lf 7527091322972686172188) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9224218816401005428890) (lf 9371846809433940754486) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832853205) (lf 7453376411968333201450) (lf 14832853205) (lf 14832853205)) (lf 3539279)) (node (node (lf 828759099802173604) (lf 1135024762163740702) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 48933166964745) (lf 7305649318299359805448) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 134156257230956) (lf 1941613) (lf 1941613)) (lf 7895909104260166680592)) (node (node (lf 3288702993) (lf 9371900844932887904296) (lf 3288702993) (lf 3288702993)) (node (lf 7583965263) (lf 7305586274501646270484) (lf 7583965263) (lf 7583965263)) (lf 69826975031351) (lf 7379400274593406222360))) (node (node (node (lf 10035389090457605750792) (lf 8855401009271242670104) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 9076653869361651826838) (lf 9371864819434403758126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385241) (lf 93469494558756) (lf 5973385241) (lf 5973385241)) (lf 3408153)) (node (node (lf 1286173) (lf 9371846795140289593372) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 8855337977568157040698) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 135251876560946) (lf 8523604055) (lf 8523604055)) (lf 3514795)) (node (node (lf 59926403964965) (lf 7379481348182792060968) (lf 59926403964965) (lf 59926403964965)) (node (lf 119860593524939) (lf 137448081276936) (lf 119860593524939) (lf 119860593524939)) (lf 16175128751) (lf 9371702673355143708688)) (node (node (lf 31889461510195) (lf 7379508371979579588652) (lf 31889461510195) (lf 31889461510195)) (node (lf 14027399313) (lf 115458653700116) (lf 14027399313) (lf 14027399313)) (lf 9372058511608756486326) (lf 6420223625954293252120)))) (node (node (node (node (lf 10268844169) (lf 6641611576436974796824) (lf 10268844169) (lf 10268844169)) (node (lf 64324987297813) (lf 7822257251347178405932) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262711230484) (lf 91269531746326) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 9372081034555501134010)) (node (node (lf 12147990677) (lf 6641602571436743295004) (lf 12147990677) (lf 12147990677)) (node (lf 16711622809) (lf 7896107282434980642868) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357961242) (lf 9224434976534976888868) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3391789)) (node (node (lf 3557138469) (lf 954855485616750622) (lf 3557138469) (lf 3557138469)) (node (lf 12819292335) (lf 9371900862525073948744) (lf 12819292335) (lf 12819292335)) (node (lf 1810649) (lf 134153975529546) (lf 1810649) (lf 1810649)) (lf 3506557)) (node (node (lf 6936768500368374268044) (lf 9371765736944066543656) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062963875027697804) (lf 108861046964236) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16175177905) (lf 7896017190651223769104))) (node (node (node (lf 41784394874893) (lf 6863008534118911098904) (lf 41784394874893) (lf 41784394874893)) (node (lf 6936804533563976614036) (lf 9371864818334892130348) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426781003799) (lf 7748542320551616135190) (lf 65426781003799) (lf 65426781003799)) (lf 139104664527037)) (node (node (lf 14362787991) (lf 9371729701549977747484) (lf 14362787991) (lf 14362787991)) (node (lf 105015911276699) (lf 9371909858729212428340) (lf 105015911276699) (lf 105015911276699)) (node (lf 8191345281055680184474) (lf 97867943788586) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3522881)) (node (node (lf 126455515512999) (lf 927841584031383582) (lf 126455515512999) (lf 126455515512999)) (node (lf 1630279) (lf 9372081014206750490710) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 137455329034356) (lf 16577781927) (lf 16577781927)) (lf 7600743184681767469072)) (node (node (lf 12819226795) (lf 7896125290236420390952) (lf 12819226795) (lf 12819226795)) (node (lf 13893198023) (lf 115458251046926) (lf 13893198023) (lf 13893198023)) (lf 139104933028083) (lf 8043708236831480463376))) (node (node (node (lf 42884040736783) (lf 9371846792941266337816) (lf 42884040736783) (lf 42884040736783)) (node (lf 135802102669491) (lf 8043591159733843034158) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571270) (lf 129752707727386) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1148555360443547838)) (node (node (lf 50029859676187) (lf 9371765730346996776988) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124077) (lf 9371864823832450269238) (lf 4094124077) (lf 4094124077)) (node (lf 14832804045) (lf 9076707904856236048426) (lf 14832804045) (lf 14832804045)) (lf 3490133)) (node (node (lf 32438747504683) (lf 6641602578033813061672) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912455614601) (lf 7453250292487068925960) (lf 114912455614601) (lf 114912455614601)) (lf 139104396091627) (lf 954842291477135376)) (node (node (lf 11879702701) (lf 9371909852132142661672) (lf 11879702701) (lf 11879702701)) (node (lf 5436448785) (lf 7748371182666264117268) (lf 5436448785) (lf 5436448785)) (lf 140204444672243) (lf 7895909108658213191704))) (node (node (node (lf 114908697059465) (lf 774704900767727644) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825655833) (lf 9371900848231422787630) (lf 3825655833) (lf 3825655833)) (node (lf 14564384981) (lf 7305712384087305895972) (lf 14564384981) (lf 14564384981)) (lf 3522841)) (node (node (lf 10478164998020038606860) (lf 8043699236229295472668) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980091053) (lf 9371864826031473524794) (lf 16980091053) (lf 16980091053)) (node (lf 8523603999) (lf 111062620389426) (lf 8523603999) (lf 8523603999)) (lf 3375473)) (node (node (lf 59926403915789) (lf 7895990182247599030312) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 111059801817096) (lf 1679437) (lf 1679437)) (lf 17114685647) (lf 7379472327789397770256)) (node (node (lf 102816619602099) (lf 7896017206044386557996) (lf 102816619602099) (lf 102816619602099)) (node (lf 5772050515) (lf 135249863294996) (lf 5772050515) (lf 5772050515)) (lf 136905708437720) (lf 7527028270378879615000))))) (node (node (node (node (node (lf 1220749) (lf 9371702677753190219800) (lf 1220749) (lf 1220749)) (node (lf 133053390700723) (lf 6863008545114027376684) (lf 133053390700723) (lf 133053390700723)) (node (lf 133055269994707) (lf 7748542319452104507412) (lf 133055269994707) (lf 133055269994707)) (lf 2056315)) (node (node (lf 29139004497941) (lf 1134992876326076444) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639529) (lf 9371765743541136310324) (lf 8120639529) (lf 8120639529)) (node (lf 16711885013) (lf 134151425392676) (lf 16711885013) (lf 16711885013)) (lf 3490077)) (node (node (lf 990895282651873428) (lf 9371873816738053865500) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228341791) (lf 8043744288718243676218) (lf 4228341791) (lf 4228341791)) (node (lf 17114587351) (lf 134152364916786) (lf 17114587351) (lf 17114587351)) (lf 3375481)) (node (node (lf 97318390292621) (lf 7527082322370501181480) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947084) (lf 84671790792716) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1144046262452797614) (lf 8043555114444149587984))) (node (node (node (lf 110512261177481) (lf 7600842268271616311320) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716973740197) (lf 7600959372857044434988) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269854716114) (lf 7453286328980669349910) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 68727731888189)) (node (node (lf 30238650343447) (lf 7600833263271384809500) (lf 30238650343447) (lf 30238650343447)) (node (lf 67623924949035) (lf 7896125296833490157620) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003542139035) (lf 108862791794726) (lf 138003542139035) (lf 138003542139035)) (lf 3424565)) (node (node (lf 12148121765) (lf 918828887084204062) (lf 12148121765) (lf 12148121765)) (node (lf 516145) (lf 9371900864724097204300) (lf 516145) (lf 516145)) (node (lf 1990887) (lf 134154512400466) (lf 1990887) (lf 1990887)) (lf 3441023)) (node (node (lf 25841409253391) (lf 9371783751342576058408) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523139655) (lf 137448349712396) (lf 44535523139655) (lf 44535523139655)) (lf 16443662515) (lf 7600896307069098344464))) (node (node (node (lf 11611119757) (lf 7896026202248525037592) (lf 11611119757) (lf 11611119757)) (node (lf 34638307680295) (lf 7896161321232462676012) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311441748167) (lf 135249997512726) (lf 119311441748167) (lf 119311441748167)) (lf 1139544861982818492)) (node (node (lf 10330573028832560988168) (lf 7600869292068403839004) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 138001260109995) (lf 7896044233139708969014) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241869901) (lf 111062083518506) (lf 6241869901) (lf 6241869901)) (lf 3490121)) (node (node (lf 22542605918217) (lf 963880277192015902) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575865450695) (lf 7305577260705321746440) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15906726059) (lf 135253218738246) (lf 15906726059) (lf 15906726059)) (lf 6198808649475800924176)) (node (node (lf 12819226767) (lf 8043708250025619996712) (lf 12819226767) (lf 12819226767)) (node (lf 122609439662223) (lf 137448483930126) (lf 122609439662223) (lf 122609439662223)) (lf 139104664330421) (lf 9371927853336512643088))) (node (node (node (lf 113261375783055) (lf 7822347312344609701912) (lf 113261375783055) (lf 113261375783055)) (node (lf 135801968418983) (lf 8043618181331607306286) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777753) (lf 111061009776666) (lf 1777753) (lf 1777753)) (lf 3547567)) (node (node (lf 49481915809819) (lf 8043618171436002656284) (lf 49481915809819) (lf 49481915809819)) (node (lf 4094009373) (lf 9371900852629469298742) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 135251339690026) (lf 16980353181) (lf 16980353181)) (lf 3490139)) (node (node (lf 1053944579064430763) (lf 7600833269868454576168) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 118761216090248) (lf 108860778528776) (lf 118761216090248) (lf 118761216090248)) (lf 1135039063399415980) (lf 7379454313390888255504)) (node (node (lf 11879686289) (lf 7379481350381815316524) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 7453250299084138692628) (lf 14027448521) (lf 14027448521)) (lf 136905775440087) (lf 783709901133430808)))) (node (node (node (node (lf 1122313) (lf 7379472332187444281368) (lf 1122313) (lf 1122313)) (node (lf 29140480991253) (lf 7822239236948668891180) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972369429) (lf 9224317874148572020756) (lf 48933972369429) (lf 48933972369429)) (lf 140204713140443)) (node (node (lf 28589181566997) (lf 7379454319987958022172) (lf 28589181566997) (lf 28589181566997)) (node (lf 12416639129) (lf 7822257255745224917044) (lf 12416639129) (lf 12416639129)) (node (lf 16711884953) (lf 111061680865316) (lf 16711884953) (lf 16711884953)) (lf 3440927)) (node (node (lf 10551960982613777399830) (lf 8855401011470265925660) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341879) (lf 9371864833728054919240) (lf 8523341879) (lf 8523341879)) (node (lf 761945) (lf 129755660517446) (lf 761945) (lf 761945)) (lf 3473785)) (node (node (lf 130304812884139) (lf 8043591156435308150824) (lf 130304812884139) (lf 130304812884139)) (node (lf 130306960629963) (lf 6567788564747913576460) (lf 130306960629963) (lf 130306960629963)) (lf 1144042963649282222) (lf 6641611572038928285712))) (node (node (node (lf 24740957921293) (lf 7379508360984463310872) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702859460787) (lf 8855337969871575646252) (lf 134702859460787) (lf 134702859460787)) (node (lf 1098999269653364884) (lf 115458787917846) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 14020088513050138345532)) (node (node (lf 47282624069655) (lf 9371720694350722990108) (lf 47282624069655) (lf 47282624069655)) (node (lf 94905178124558541550600218) (lf 7896134304032744914996) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003676356811) (lf 135251071254566) (lf 138003676356811) (lf 138003676356811)) (lf 3359035)) (node (node (lf 29689901285415) (lf 900815587817930782) (lf 29689901285415) (lf 29689901285415)) (node (lf 1564861) (lf 7896161339924160348238) (lf 1564861) (lf 1564861)) (node (lf 892965) (lf 1998964) (lf 892965) (lf 892965)) (lf 5756068777307456864272)) (node (node (lf 97318524510351) (lf 7896107275837910876200) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322848423588720590862) (lf 81373390077966) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 16846315731) (lf 7822320286348798918672))) (node (node (node (lf 1171471) (lf 7822257240352062128152) (lf 1171471) (lf 1171471)) (node (lf 65425170161703) (lf 9298122878036193493036) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804250415255) (lf 7305676349792728727578) (lf 135804250415255) (lf 135804250415255)) (lf 1720444884831944766)) (node (node (lf 828746454143238280) (lf 9371756723147742019612) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224227824150620029098) (lf 7896107283534492270646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241820701) (lf 134151828045866) (lf 6241820701) (lf 6241820701)) (lf 3359055)) (node (node (lf 97318121824421) (lf 1135020364117164062) (lf 97318121824421) (lf 97318121824421)) (node (lf 126458200178887) (lf 84671522357256) (lf 126458200178887) (lf 126458200178887)) (node (lf 16846250187) (lf 135253487173706) (lf 16846250187) (lf 16846250187)) (lf 7526974222785304559632)) (node (node (lf 3288719377) (lf 7896161319033439420456) (lf 3288719377) (lf 3288719377)) (node (lf 1712209) (lf 129751902421006) (lf 1712209) (lf 1712209)) (lf 1135041812513849524) (lf 6420169582758764707864))) (node (node (node (lf 26939175854093) (lf 7896161310237346398232) (lf 26939175854093) (lf 26939175854093)) (node (lf 7010591510958326464662) (lf 8855337970971087274030) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401625) (lf 91270471270436) (lf 5973401625) (lf 5973401625)) (lf 3490065)) (node (node (lf 119859250954395) (lf 7896107269240841109532) (lf 119859250954395) (lf 119859250954395)) (node (lf 12685107373) (lf 9298239977124063477814) (lf 12685107373) (lf 12685107373)) (node (lf 8523604059) (lf 115460666966066) (lf 8523604059) (lf 8523604059)) (lf 3440993)) (node (node (lf 1417261) (lf 9371720700947792756776) (lf 1417261) (lf 1417261)) (node (lf 6040420427) (lf 129751499767816) (lf 6040420427) (lf 6040420427)) (lf 16175161551) (lf 7895963147455695224848)) (node (node (lf 16174686353) (lf 9371729710346070769708) (lf 16174686353) (lf 16174686353)) (node (lf 16174948557) (lf 7748434233061047418900) (lf 16174948557) (lf 16174948557)) (lf 140204310192311) (lf 963853888912605208)))) (node (node (node (node (lf 40134926082057) (lf 7895981166252251250712) (lf 40134926082057) (lf 40134926082057)) (node (lf 64325255864357) (lf 7379535393577343860780) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327672045589) (lf 137448886583316) (lf 64327672045589) (lf 64327672045589)) (lf 139105067163867)) (node (node (lf 99516339658901) (lf 7895963154052764991516) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622837) (lf 7527172400960118521908) (lf 16711622837) (lf 16711622837)) (node (lf 50033349713947) (lf 129753378816036) (lf 50033349713947) (lf 50033349713947)) (lf 3424553)) (node (node (lf 29140078370853) (lf 9372080982320913285148) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325111) (lf 7896161336625625464904) (lf 12819325111) (lf 12819325111)) (node (lf 1827037) (lf 115462277578826) (lf 1827037) (lf 1827037)) (lf 3416479)) (node (node (lf 130304812884133) (lf 7527091329569755938856) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629901) (lf 93467883945996) (lf 130306960629901) (lf 130306960629901)) (lf 202317723467824) (lf 7527082309176361648144))) (node (node (node (lf 24191134990349) (lf 7896017195049270280216) (lf 24191134990349) (lf 24191134990349)) (node (lf 134702859460773) (lf 7822338316140471222316) (lf 134702859460773) (lf 134702859460773)) (node (lf 65427317907539) (lf 135249997512726) (lf 65427317907539) (lf 65427317907539)) (lf 139105067180253)) (node (node (lf 14362542231) (lf 7822203199355556839452) (lf 14362542231) (lf 14362542231)) (node (lf 103916399583387) (lf 8043735278220454035508) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003407855771) (lf 134151559610406) (lf 138003407855771) (lf 138003407855771)) (lf 3440961)) (node (node (lf 100617059377319) (lf 954862082686615582) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548465) (lf 9298122900026426048596) (lf 1548465) (lf 1548465)) (node (lf 1892551) (lf 135255768875116) (lf 1892551) (lf 1892551)) (lf 6420151563962208682000)) (node (node (lf 11879702671) (lf 9371846801737359360040) (lf 11879702671) (lf 11879702671)) (node (lf 14027448519) (lf 97866064740366) (lf 14027448519) (lf 14027448519)) (lf 8121131093) (lf 8043699229632225706000))) (node (node (node (lf 43433863667727) (lf 7896107267041817853976) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407757334) (lf 7527082325669036064814) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211661586583) (lf 111061009776666) (lf 118211661586583) (lf 118211661586583)) (lf 140204578889919)) (node (node (lf 972878684850651272) (lf 7822239228152575868956) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9224227823600260169882) (lf 7822338321638029361206) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853197) (lf 108863060230186) (lf 14832853197) (lf 14832853197)) (lf 3375445)) (node (node (lf 828759099802173576) (lf 1144031961552699422) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12101460473106039095304) (lf 90169080578056) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7584194637) (lf 135255768875116) (lf 7584194637) (lf 7584194637)) (lf 8043483056850111528976)) (node (node (lf 3288670225) (lf 8043744278822639026216) (lf 3288670225) (lf 3288670225)) (node (lf 5436465169) (lf 7453160227091591118868) (lf 5436465169) (lf 5436465169)) (lf 69277286588502) (lf 7526974227183351070744))) (node (node (node (lf 10035389090457605734408) (lf 9298122867041077215256) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1515577) (lf 7822347324439237607470) (lf 1515577) (lf 1515577)) (node (lf 8120901705) (lf 7305676355290286866468) (lf 8120901705) (lf 8120901705)) (lf 3424537)) (node (node (lf 15944730714125) (lf 7600977378459460927516) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058205) (lf 7600977394952135344186) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 137450899849266) (lf 6376054815) (lf 6376054815)) (lf 3539297)) (node (node (lf 33538124898317) (lf 7527055300772736909352) (lf 33538124898317) (lf 33538124898317)) (node (lf 128656686547147) (lf 7453376393276635529224) (lf 128656686547147) (lf 128656686547147)) (lf 17114734799) (lf 6420241635954756255760)) (node (node (lf 3624304691) (lf 7527082324569524437036) (lf 3624304691) (lf 3624304691)) (node (lf 16174948497) (lf 1212436) (lf 16174948497) (lf 16174948497)) (lf 1693419988264583256) (lf 6641584554839210524696)))) (node (node (node (node (lf 11342585993) (lf 6715398552731947221016) (lf 11342585993) (lf 11342585993)) (node (lf 93089501971846011145191444) (lf 7896044227642150830124) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704738771155) (lf 93468555034646) (lf 134704738771155) (lf 134704738771155)) (lf 9372081034555501002938)) (node (node (lf 14295474325) (lf 6715389547731715719196) (lf 14295474325) (lf 14295474325)) (node (lf 1531963) (lf 8043681235024925491252) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 93469628776486) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3457325)) (node (node (lf 28590255439909) (lf 963862685005709342) (lf 28590255439909) (lf 28590255439909)) (node (lf 17114325175) (lf 8855401035659521736776) (lf 17114325175) (lf 17114325175)) (node (lf 1810641) (lf 135253487173706) (lf 1810641) (lf 1810641)) (lf 3539325)) (node (node (lf 8707709976289488437388) (lf 7379535391378320605224) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 115458116829196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132506990543024) (lf 8043591143241168617488))) (node (node (node (lf 10537279629) (lf 7379517368183718068248) (lf 10537279629) (lf 10537279629)) (node (lf 9002857885867424645268) (lf 7822347323339725979692) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 9002920917566147346454) (lf 65426780905495) (lf 65426780905495)) (lf 1139548161054703836)) (node (node (lf 1253401) (lf 6715425576528734748700) (lf 1253401) (lf 1253401)) (node (lf 138001528610995) (lf 9371927873127721943092) (lf 138001528610995) (lf 138001528610995)) (node (lf 9224371956933029675162) (lf 7305712387385840779306) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3547567)) (node (node (lf 126456052383911) (lf 954863182198259742) (lf 126456052383911) (lf 126456052383911)) (node (lf 47834058006599) (lf 76974940848136) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 137455463252086) (lf 15503777959) (lf 15503777959)) (lf 7822104113566684741648)) (node (node (lf 11745452175) (lf 8043699242826365239336) (lf 11745452175) (lf 11745452175)) (node (lf 14966972619) (lf 1163278) (lf 14966972619) (lf 14966972619)) (lf 139104664576213) (lf 7896161305839299887120))) (node (node (node (lf 113811198713999) (lf 7600977376260437671960) (lf 113811198713999) (lf 113811198713999)) (node (lf 101717107859607) (lf 9371756733043346669614) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 134150754304026) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3416479)) (node (node (lf 50031738724379) (lf 7379535384781250838556) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124061) (lf 9298086854736732602422) (lf 4094124061) (lf 4094124061)) (node (lf 16980353237) (lf 9224281857446180896810) (lf 16980353237) (lf 16980353237)) (lf 3359063)) (node (node (lf 3087368235) (lf 6715389554328785485864) (lf 3087368235) (lf 3087368235)) (node (lf 119310502125705) (lf 93467615510536) (lf 119310502125705) (lf 119310502125705)) (lf 139104127639757) (lf 1134986279256309776)) (node (node (lf 11879702697) (lf 9371927866530652176424) (lf 11879702697) (lf 11879702697)) (node (lf 7583965257) (lf 90169885884436) (lf 7583965257) (lf 7583965257)) (lf 136905775538391) (lf 8855139800492854706200))) (node (node (node (lf 936845489248256140) (lf 810733698323562524) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 8120639543) (lf 6863008549512073887796) (lf 8120639543) (lf 8120639543)) (node (lf 14564384969) (lf 97867541135396) (lf 14564384969) (lf 14564384969)) (lf 3375389)) (node (node (lf 10478164998020038557708) (lf 9371864809538799108124) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 16980091037) (lf 7822347331036307374138) (lf 16980091037) (lf 16980091037)) (node (lf 14967070935) (lf 9224281861844227407922) (lf 14967070935) (lf 14967070935)) (lf 3457393)) (node (node (lf 90673421238059478307651620) (lf 8043564134837543878696) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388921869) (lf 129751499767816) (lf 44535388921869) (lf 44535388921869)) (lf 17114685615) (lf 7527046280379342618640)) (node (node (lf 102266796671155) (lf 8043591158634331406380) (lf 102266796671155) (lf 102266796671155)) (node (lf 6040485971) (lf 137448886583316) (lf 6040485971) (lf 6040485971)) (lf 136905708437688) (lf 7600815246673852039192))))))
set_option maxRecDepth 524288 in
private def p20474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14dc1a546cf875e1b3c2cb4ea19cea00245d08e9f82f2057a2e3c5a30b8e188a74ec52d1a5d3a6e12581f69d330fbc2cf4e978a5a2e9274ac45d016d39b62d8822d1cd93a2e21f8e8a9d2712240694e91848204ca747c3e906953a361898db79b6e193a745c2511cdd3a2611982029d0b10f47424e8782f200ea719ce3302813a161268e6e9d070a946b84d858b5e3612740c491086639f273fc35b0d8a1bba255c4a30956148a73ec5af0815188614486bc8c3f1884294861e9cf70e9403446498c920d12122c24f048a1af273cc6d10ddd39de10881f69ceb14bc6424e738b6239c62a48d948bb3069c0af45d78bb2175c1878e159c2a193a737c0c1015d39b615a82049cd70a341394e6985720b0c19d4e6789ce0bfc0854e658a7206d4731c14f0279398611a8dfa8c930e942ed86490b1d397e12081409cbb10cc1d2834e9cb7071409e4e2b88260ff2713c06d0075385e2a485371b913856379872a9c0f08cc6fdc5b1059208126dcc38306d9368e2c784911ac5367624b8400928714bc65a47e787560d12391c5950dfe1bba38bc30f1b711c361728da28e170a34385470188ea381a37dc4cf1bf51be63f389428def11d4715435787b20d5a37ac4cb1c2d1afe1498d9c8d471afc35146898d7e1a22373c6f50dcd1b4e37a86d28d8f1bd436346938dea1a4a368c7010da11b2e38086ca8d3f1c0434f46e18e1a1b8236dc70d0db51b0e38686c28d5b1c3435646e58e2e1b92364c7170d911ac638b86b08dc71c8c37145338df614ca378c6f90a65145637b85148ddf1bc428a46ed8dde1452375c6ed0a291aee3758514865b1aec19646b98d720cb22c6c3df0b19011e0238e269b8f132470a4dc187da371a6dfc2fb1b7d1a5e38686968d7b0cb428a8dc10d79323e6478e598a5e352a359c6b30659395e19686bf0d79395629b83c9069d394e206849107fd39462d2852a9c9f15442d7852a9c9b151c0c8816a803f007c030405b80da016a725c241053e081a724c4b506f5391e16282069c8b069c09a4e4382de04a2720c2510269067e020819e9c7f126c1b84e3d8932100271dc29f03f538e60d081349c6f05cc0b04e35887e0d12719c24103f538c615581629c5f10cc1a24e2d82f20582715c089050a0322714c5bf0a55389e04f82fb021538960f3807e9c470bfc3224e2187da135c2914e1f87ea01fa70ec1d10b2918be175862e873f145c28d839e9c3711fc28283e70a4538662a0858e9c2f0f641c44def8a2a37bc089435788e20d5a70ac2df01be03ea709c46f01520312708c03109a203fa707c2e7005e03fa706c5a5084a1022705c28908f619b628a866d0189382624180d29c0f02242678dea8cdf1bd43374e0589a60bac31880fb0e3a1a1e37a86869c0716842954e0186ce0d226ffc54507451a562d28d5c8ccf199c34a4dfd855605823accdfd0eb200d43c64dfd806200cc4574dfb88e60a240448df981921a0407d46998e021a6235bc32d018e1adc33bc70d0ced37de35b832c8d6b1ad41964df5819201dc36ec6770e1a19aa332c6650db91aae39186aa933b267407e467b8dea19ea6f9c0b301a937c617580fe9bdf1a2c3754ded8a2a19b633b870d0ddd198e331866c8d171c8c3454de39bc61b6a6f5c0c90d0203fa6f4c495080119c633386709bcf089435286748d031a0438b86748dff198c37f46c58e021b126f2c155000a055a34dc6670d3516660ed83e30b311c5638b87149bc71c3438c467d8cce19f22c6c1d90b31162e2c685250b1537862d882c9040d377e29b834e9bbb092409a4ddb892a0ffa6ecc5090a45375e26484eb1bab267407f4dbb8a2a36ec20e4dd18a2a37443264dd38a2a19446e8c7210dd5373e0ef813702ad37366db8d809b970bc46e2c31706751c2e18e81371b8a1c2a3f3c05500a61f9a6e4c5a30a55371e26e839a92871fb40288826925f250c02a8053125d250e4a1805114d536de6db832c9b8b09d42d682049b870a9c0fd4dc18cce1bda385c13704dd1986330870a933b145434087170dd925ce4ce831312e536f62628dbc9b33366407c46b58d6a1a7638b869c9b7b13ac6de4db5860636d26dfc4e5009604226dec46907f6145420c8dbb8dda1b6638b86d88de7199437985148d9b1bd43664db984f2175419686511b6f1acc390c7230e41325664a8497192136d616d827903e6087e1968db5043d1a9638b86a48cbf197c1124db58d4a1c5c35a4db38916180a6d8c2a9197936be15587e89b5b0fcc2cf4dab8a8615aa6d4c2bf04c2369e2d882069b4b150c2b4412183ca0bd4090819c9b4703fc11286830d4f1c343534da18b5214aa6cfc5430a7e14aa6cec2f503ca0cea6cdc5430a553666343832d0cca1aea6cbc5390386196c2c74d958a6e14aa6c9c54d0a5536462a68d8a9b1f154c1bd4d8d89ea19426c5c5350a55362632985350be9361e2a88d868d5f1c8c3574d87858e05b26c2c5490a55360e36587010d09360627c86509aff1c5c3404d7d8b2e0cb437f87010d7135ee2d6852a8dbf1c8c36f46cf8dfa1c8c367465f8d4a197c6bcc6b5065935de0d3816281cf04340734d75828604ca6b9c439068935c612581fa9adf10e42004d6d81ee02526b5c21103f135a610981f89acf03dc0724d65869e358e1d283709ac3115c1a74d5f81ee00f26aec4570815356e1ef81d90b2d) (ReplayFast.packedGroup 6 0x24da810c4072042102a811c3b70b363a3a810c4d50861407e26c863e8337066c0ca833a9bbf06e409e43bd877a0dec6ef8376a03b099c101501b853e3ffa80cc2c71c991ad635a8180a02f135426e8378a02b121c2fe50138422404612681f6a01f084474d500d87660e341bb500b8892101a781c3451e061002795c2c71ffd3c262598f091e560dea1b7c49706dd10be1628204885b10bc28e842c9f9f0a7c7e743918722148a0c3c187036205a2139c31704e51aae13d86aa9f5b0f4c7d64e8f8a6e3a3a79dcf3b1e8d3c1e2a48f069e433eac7904fed8b863fb27f0c47b1fc118b6269862ca01316cc2054f098a9e3c226c4c5a91b113c9e2d48f26a00f0b14079462f89a618ba6f8c4d31be1012e17d804a8b8b121c2e250058a7e0d3a801c53f06993c3614e8f0c9e2b0fdc78a4f13853a3c4a800c55302d900a624680289fff16cc102404789c2011a711c4e71c453ff6248843308153a262d38e889ff7151c0c68129000a05a46e782029ff3137c3224ff7846e04a27fac2b11f3506d60da81409fe716b413482029fe3169c2e64fef88ee17e27f6c2f9052e3fae321851d0c093fa626c86429fcf0bcc30a86429fcb0a0c6bc4fe383a2165a355c31308de02ac2ea812d018e095c35586729fc30a242fc4fdf8192107436c86748c63134c3184fdd9fae19727edc5d10c053f6629d83609faf16847e24fd581b623327e9c53d0a553f463c3803111593f3e0d0816c9f9b06340b54fcb8a6a380a7e4c5ab08aa102a7cac3c31f293f1e2d68fc58a82362a7e1c55d0a553f062b9852a8e47076c1f187228c4311ec3104ef59dea01da7dfc013142d3e1e1428f869dff13f477f4fbd805a0e8a7c3c01103ae3e1c0644fbb814a04ac13a4ee9851211ec77485f89f7316b41034fb7887238aa7dacc8708262f6a7d9c2b304093da67d38f6881370a5404d848901ad3ec62a685889f5f136c0844fad88d613cc28a404b80963d4a2e2c2970b8a18127d5c1e701053ea62a681bf02d9377e6ef8f3f1d453e9e1a683e7069d3e961bc83e506f53e8e2a185a30c66188a7d0c22d04093e7e11985a70b9d3e76294840a9f3706ec0d7833a9f33081414582069c03146428d8e009e570f942d782d70b5e39f479584089f2f108422484049f2b152c1bd4f93853e07e27c8c43d08013e3e21d84009f1b06340b44f8b841e07e27c4c0fb021e1a2c33f4f878cee37da7c2c68101fd3e0e27e8315022118b6175862c9f0303f477a80729eff169c1014f6187d63d827bec293051604fa139c33b056609ca7bdc0f301d6136c08546dd83b60f8c2cb44658dba01d2230c4650a3211827bcc3dd09961bb26e7c28d1b9d3dde242847d06993dd60cb819306753a3e1a785890b1615242f74dad9b5a3a3c2cf4f738a7e3cb41a7847f06cd396e29c8e5a9b4314f46d04f718a960f0c1bb4f6f890217f27b6c26b02813dae21d83fc9ed30d9c1a64f6789b219127b2c3eb01053d8e092813c9ec3078402f807e9ebf154c190831b02d93cce2a9831d1e653d76284831f0cb916162c2858f1eb7078c2cf4f3f89fe3cfa7acc18d0ad53d5e2a681689eab154c79b81690632077c19d4f5389ca042a7a8c4e102153d3e23e8462803301b400c4f4d8a7207140a043a188b602ea1cec3a10a3e0e727a5c4810c093d2614c80b49e8f14fc0a04f458182006a7a1c49506e13d060b682ef02d13cfe23f8e209e7b135c1cd4f3b8a7e05b409e81691e730c5c1468f349e6f154c0b5406b874a01ac0324f3583ca0bbc19d4f33862e05b2787c53b1e1d3cc62d984069e5f159c2b482f909c6190a796c53f06953cae23e8f298a0a148a793c5350ca617c2792c5b10409067e0f3819e9e4709240994f2181063c7e0f081689e3b12043014f1b88b216ac2034f19853618122f7c507063e17bc32e4f17891e0a7406b4f1583de020a789c48f01a53c46001800102153c3e22d834e8d031a040624f0d891e1812785c7f7131602244464f0989660de2783c5a91b150b5e26b84dd08110b5616a832f05ad3c160c481689e0712441d2837a9e03152c2954dd189fa0c546e84eff862a193a77ec4fd062a1af277dc885014e1f723e9c88101521f4a77cc7210c9d249625b80ec90fb21f449680df12493bde2a882cb02d53bd633186849c6706847194ef3851211ec2fc85971de31bfc3874eef85c21af2776c24903ed3b2e2a88eca8133026405d4eeb892e0ffa774c6610dd93b9e0d080689dcb12d41bc4ee38086020a770c0131be92676018899c9dbf043c76ec6670a293b6e24a836e9db335ec1674ed78a8214aa76ac5b3040d3b4e2a3852a9da3151c0c881689d9f00840414ecd8e2a1baa765c2cb02d93876162816c8e0b1c84328462783a2387437e87030e0a1c8472b86f30c4e193a764c6ff0e513b1e2a18dc89d8b15141c983769d871b443944ec18a82161275fc2910c053af637786ed0cc619dc03a832b01913aee17881089d73135426042318b6208c2014c0290532035a75bc5af096e102275ac06900c607840414e5f8342397a759c00917413ac61b3851b08bd3abe24180d69d5b1c546bc4ea180aa01d2118c231040900ee01d8ea09d5712dc73e4ea9849a07ea01dc1a11cea3aa40d38bbf00122e840bc838306da0e94032806b00753aa674e85491b923a9e29c8ca89d4b0bd40ee833a9d47)) (q (ReplayFast.packedGroup 6 0xa2407e8fef005a1e24063843f06b11e1e233852110fa003c5178787010600b43c58dd4945f003c233852109d6375c28a802d0d12020c6e38fbf0ef521f6233887d09d628bc28a4a3181be37e2517c6890cfa371c064828313e521f62338a2113fe0a0c6fc80db10f924b60ed80748f1713dc4964789801e020c88d87890f0e1324275878b0dd635fc517808713ea004c3bc4a2f9c1602a443e80fa8f1728c4009878a8f0f28b400987868f131e2451783e30ef91e2600983df0f11446e51580130f09446625b8de1014237ea04cc26d08b2026478d51178a023802850c53f200a3e9c8505111816e02f42449110a08f03b417882ce856f0adc823410789ce0bfc08346258b5215243124fb984d23ee288ac30f1bed0d061d583409e3f14ec26a842908aa3e9c850834e9c4b01fc7128f1ea22702f405b9111851e035a6d0c5431b41443e2d58d90a21b0b8c72b4efb9df62362885c007073544262d98425046a173a727c5371c9d039601a80e4a20f14ec6cd40e78936039a882c5411b29440e0d08130a20306e47ab50ff82e6057a6e4c5371b9143f60438854a1f716a42f950f9824e08f2701c53b1c0543de14f8fa8a1eb16c41638206a1e70b1c76a476392ea1d8c00987f4a1e3152c29a8d7aa1df22743e6808b115105960b2852aa1db051c09850eb8a723b5a874c5af1ce1409e2d490268e7f005c39f50e7834e04c2860c4e702153d2e0a882272181117e282845e8273149c09c82028c8f08cc7f844a38c82191c25184df219117162d990e5213617141198f4b1e6143963018f1d090e101a871c2f321c319047b384230c89437e14a90c2a1bb120c2448406a183430409f501d8b5a407286dc1eb010543667eb859ea1af11f426f85228c23184432e4f2587ca0e6c1ce84e30acd0ad615a8f24875f0cfc1d74ec98b2e3b2432750d58a4a1592788c4e705fe3c42869c3ef073543460f3819c89cb0fec24e4045808a1392867c4e71e2102860fe90c9014203c27a8c2f71ea1108e21190b698af0a3c62b503385163712731c5410b3a3cba6c3c1b31cc524e614590331272361a866c6330a863e8c30e850309aa12f2865c2a520723db608e81f88387070c7b64df389f60cb4349810e9a2f169c1024c618a4e04fa62bc4831be506f626a85030a4506c60de81b08933315c630849709323482630cd2b0936345a62bcc6118b2125462b4c95992a126c24c8c8ca19316cc20450ada02e42b27acc5471eb1431e2a98168a18b08cc0944f6388b209a405e41ad835a3d8a823d04701d5062e0c5822d02d614a41024f63829e3d8a85fc2db217d430e2d982028213139c08450c18a4e080a85cce2309ce3b4408444e589ca04227b1c185217214947b150bf85021aca04bc097020d42f6351872ca1770aec163865ca17306140d68168a16f169420450b5891617f2859c5a30b9e172424582970c0542c622690af81ae02d2856c47d1e51409e2a49026a157135423e84ff0a4542a61f98564a14f123c05b50a585160a442e550a3891e0a7430150a18a02148a097c12f02de050c094509f9f4a13941d1506da0da04d284ec049013a3d4a38bc4f50e2d3c262a78f0886bf14ec1af50318a7240c284dc5ab203940ce2a89032a01b152c80650998cde01ca84bc29f01e5425624880f2a04706e409ec539027906c60d8833a9d1f14fc7478e5b204636b60f68dac9acb14fc6b250938b46367a848c2ef0599186e319861aa11f0a946bb4f639ec604a26d5c6331b5542361258e44a117125c82850778a9e168c83b507b8b4641ea82fc54f20bd41062a79040a113094472250878a963f2a842c5a11b213f4e2d08fd2a0bb18cc2b241918a8e0642811c3c91caa3d340e2905d069611fc8118366a1070fd41b3508182de058283fc2a91ae141de3199076a0fb0a9c6b850778b9e172c80b9076832306441c98568a0f718cc2e74e038a8e380a0fdc24903f541e61538d76a0ef121c2145075855635da839c10d016141c633e872ca0df04240514f3b8372153479d41138ca2044c333872ca0db07ec0d0829f20013dce1f68f72a0d709440994dc98aa23722834c4e307453a3e1e481c51d1e3d32833c5cf0b92419614b8f1c877b152c1de445b88b63952831c6cb0cf1367610981f6872f09047a34395872a0e5a1dcc3c70772148a6b2c4971b3a10cc6b2506181ea025282fc4b906f141761e481c51cb60194013834a889738e40b4435f88960d7c1a64e799cf20eb282dc2a919b141667e78134a0af104c1ff505585221812829c0770ce21452828c3ab06e1413e36586eea09b068473d504b8876367234dc6db083505360a6869b0a2941260bc803c9c5f0e9471746258ca61892823c2fb02d541160df9043878601a2816c2132059410625c837aa07f10e41fe503d99a631841528cf6a0770504146813ca0730a940b04093817e024a0acc13d02820a340ac503784da04fa81ac213012540ce163816aa06306e40a0502f88fa10a21cbc3970a453f5621990049cd70d441d28f2c92730c74752493380221e521c8c0e9205d0e361c6839091830504735813c90ff2304499887f01be24e2499c0e11fa923064608a9301ba24ca817c2f1020d40b615281f89e530dec7d28f289e93097c7a4813ea057145c28c8430a053147c2908430a04f194c30d5025851e034a49bc8350152) (q (ReplayFast.packedGroup 6 0x2140a6891e837b27cc44e82871bf203ec237867f13fa1a2c5c3414d85fa0be419b80810106009c4ae800f1c3e00a4360880b06c610c417c82f31ffe00a429182ff05fa22744f9833505b20cdc197863d0b8216fc50183a3037a27dc23d828509d20d842cf83c708a2280480283db03b209bc0a68ee9048a27c21b1c02908510206010802905f20bf417f82f3066a0b6419b8081000e013c291889d00860d8c38589f709fe11445c3887f08521a346bf842a8e171c2c1b14b8789d227cc27f892310fe246618381108e170f1c70046c1866a0cdc246891880530bfc17e82f9113a0bcc4f9833505b20cdc28e84e309be13644fb89ff01be10ac342866300521b043858919804a020c00380d68e1727cc44e89ff01be028c0788bd88d8322744fb804d0ef200c44f9889d13fe037c0788b8683af115c2024029810a247c06b8029001e00944ae877900620f740eb8076885703f407d8031010a247c3bc802501ad0d66242848d123d036e17e82f900de00744fc82f313e60c1c17f889d01b60cdc261850f099e134426489fb13ee27fc28090ab0a4627f42448485101627d40548289021e1a3c33b911d001e004c771877880df0bf417982f913e60c1c17f889d01b601bc26889f707e20fbc1f28779140227e402981110d221bfc36e406f879e0bf417982f913e60bfc44e80db066a0b6407c806f0d1a1a2c6bf86bb01f611dc236847b010a27d44fe880b07da382421589f680df0f3c28f89f3060e036c088806f1afe1bac23b846d13ea27f470d83f513f2014c3bc406f93e60c1c06d8111021e0f3c16c80fd01f60214330880b0c4211ec060806f0dde1de436283f506b627d207cc9f301b60b644fd84730dd614546bf866701f60214330891e803b0bf417982f913e60c1c17f889d01b60b6419b80f913fa0d6400e867f1afe1c843458111009e014c3bc8081001e1b044fd84730df61bac40583d3004a27d2360c2fd05e60be44f983072156435c4ff8507140a1426304864e86b30be417e80f913fa0bfc44e84cf06b211f44fd401d85f20bf407c89fd05e627cc18382ff113a036c19a82d901f6021428489fb123e11cc7048661014a007419387788a130be417e80f913fa0bcc4f9830705fe227406d833505b2137c855847d21ae27fc2838a050a1211ec4058e09014a114c48c450985fa0bcc17c89f30c120c1c17f889d01b60b6419b8f130c9d03e617e82f305f227cc18382ff113a036c19a82d9066e11b407c868b0a121aec1ea83d10e15142619b82d9066a0be417e82ff113a0bcc4f980db060e03e434786e108da0cbc26784c913f627fc1ac85190912121440589f501520cfc22285d10ba62814307865c86b30bf417c82ff113a13244ff84c30a12148a07cc46d0222043c0278053014a02a43bc880b00fe0204016800f004a27d41e9833f06b21b043628d7f0dde03e426780851d2627ea789c7250e5635fc34986f301fa04441eb802d009e3e02284c2fd05e60be44f9830705fe227406d82d9066e13fc28189fd140a174c6c087250e5635fc3498111021e013c02980a5015a02a43bc89f1101601fc812802d010a03e20dec52309d2029449180db060e043c34786930dc21cac28489f91e260fe422989fd081611b422181bd0ba62812284c4e90a1214042828a0513fe27f430485d30c993c4e29184e9021e1a4c3958919099227fc85581bd13fa28142e98d8092333e2404284288c031704300442b814a0bf417982f913e60c1c087868d1afe199c3458521079e147c17f889d05b213447c480fd010a00c43bc83f507d627d44fc8fad0d7627f423b84791406202c2e0891908b210aa143c0db1245007616c868d1afe03f401686670d160bf417c808d081a247c0428335066e0a1c00e470b93ee28042b08e98850f1484247848d0906020c50189f513fa008c4ae8fad050e27e43598f61039a278a330c9f3060e036c19a82d9066e043c08880a5009e034c0678f131c121484233848d140627f44fa80ad13e21c2c3bc802300fe2574016828701fa1a0c34386890cc20cb47d685f9039a27e42e989e30b062812385c9f3060e036c16c805107c2278c3758d7f01fa01bc35e82870e162572890c3d90dd635fc07e802d00623e0603f8778923f073c405808913f5073e0468087102901d602881cf00e9242e48f890b11f2131447e490b898e132c485491f899e13442648b24864f0f5c02984fb1bdd0c8e19383231f012466247829d0c011f962ea864c814f1f940538803015a1fe2053c0a70152266a3f2c91f0fca02ac48c43af89e60eba88fd0ab09aa100c1f78377097517962f28f1c8c230c6c308492d87c624b243ec28310f9007600e80d69dc3022c770511d8152031a770c3e105063b8288dcd790d3a060a305c2ed06320cea2dcc1f907fe16e43054fbf87d6436a35bc46f062a02a435b4fb58806173a705c2df05ce0b944f94dd7822e1c32669c9cf099626f264ec4951f1d0ede1db852298273ed46414a2f997a334c1548c4c925333242098be49243347424b8c5e843b2484107821d1a0d2486609821117e121f604580c8855f03f4157817902e632723c5c32d0d0e03ea3c4c01500ed1a6e27583fb08d21a6c376405f810224a402f89208f0f119c29084330f0e021c04489ff13e627ec4fa84eb01be121c28a86ed14061a2433e86610d86) (ReplayFast.packedGroup 6 0xb6419b832f0a3a0354240848f13fa202c3c3860f0cba178c2ee85fb1dae18fa06ac2fd05f203544fd84670052281400e89f5009e28041ef8027065e280c07c86f30a2a1aec38887030d121b8c0a689fd048a19742e88597065617e2122c2ff05fa0be444e82f313e6181c30789ff01be13920a6c2ff05fa0be444e82f313e60b6419784831016247c0518dc7048a183c4ff40f985fa0be400e804f140603540148a05004e0bfc44e82f313e60b6419b832f01f227f4241880b123e028c122860f13fe13b40a642458cba17bc60b85d10bda3f84100870917e235fc15480fa81f30bf417c84f71245035617e82f90052281400e89f5009e28041ef8027065e435c24380f9091227f4501860f101619742e88ef31dd2074427989e30b0627e2014c2fd05f2009c014852301aa121c1228a0281ab009c014852308ce0bf417c801d13ea013c50083df05fe227417989f305b20c1c50180d50aaa18e41a384f513fa120c405891f0146305c3258fe11de2164a1a3c5550de61c0c2c9430788ce120424789fd123e13d4040c5150d120202014c2fd05f200744fa82ff113a0bcc4f982d9066e138c26f84d913ee27ec4ff84710051035617e82f9003a27d423b802705fe227417989f305b20cdc06a852309c613644fb802913fd035617e82f9048a0bcc4f98309003a27d423b804f14020f7c17f889d05b20cdc28e826f13fa120c405891f01aa0a2437686211baa19dc0ed802d01921de4007808284df13d42e986f30e561c4432685f70c0e16d431f424585fa0be400e89f5009e28041ef802709be435c29189fd091213d42e98ee9101506f617e82f9003a27d40278a0107be009c17f889d05e627cc19a82d9066e148c27184df13ee27ec2388029140a160c4f18fe30e061a1c3638dc706b6021448f800f01ad05364fd846713e622744ff80df13ea28041ef880b123e1e1c6e389fd0d0a35fc24086ff0dd6280c36e8fe309e21bec3bc805f801e017a07cc2fd05f200744fa804f14020f7c01382ff113a0bcc16c833721ae27f424487871015008e4fd847107be037c27686f30a2a1c0c3448d5b0dba371c07e895d0ef2247c016802321b5013e01382fd05f200741798337009e28142b685710af215dc0b3859f05fa0be44fc89f505e627cc19786390cba14ac6bd85ed13fa0d1c19f8ceb1a2a0a9c662404f85fa0be419b804f037a27da027c2fd05f2035417e82f9003a27d41ec802705e627cc184804f140611dc17f889d0d761c8432885d313fa435c07c892280530f6406f84ef005104462778e1481ab13f4491404f85fa0be400e89f505fe227419a83370b3e013c31e8561140a181478685ff13ee119c24384811016247c7e285e107b227f44f884f504fa02ac336404f866e0cd42cf85410ae218f429585dd0bfd009e17e82f9003a27d417f889d05e627cc16c8337004e27dc027851905fa0be419a847108ee27ec50180718b821812027c3d9050e13a4014d1210a2a013c333826e804f0be417e82f313e60bfc44e82870a3213a428b801d13ea009c3bc8923060e00a439680710a2a0f4c4fc8dd90a02281428489fe80e3146427482fd05e60be44f9833508e211dc23589fb140627f430084ff0a0e17444ff8a050c121932014c2d9066e1a2433380fd123200b4027807e804f0be417e82f313e60bfc44e8287003a27d41f08027101611e449184e9060e00a402989f90a0a27f40548ede80533b74088402785b20bfc17e82f9113a0bcc4f98287003a27d401480fb010a0cd401384e9066e248c3308071048a1a42038c3e109d2014c33089f90d1614144fe846b0d7500a61f084e90d120d64491805313f214144fe846b0a29009e4f9889d050e1464274800f0026202c06a80d7014a021407d867f0d16248c183810e803b0bfc17e82f9113a0bcc4f9833505b200a40138779029a148c143836301f603f4042802d006227dc00e800f01ae247c815863d0745007616c82f905fa0bcc4f982ff113a00a40138779029a148c143836301fa00c44fb807109d200745028dd9124627e4183811107ae1a44331892d00ea28042bc89e2803b0b6417c82fd05e627cc17f889d0052009c3bc814d0a460a1c1b180fd006227dc03884e9073e140479f892313f227f47c1801d07ae1a2c50186bb08d211bc4fd83c790161704786439f85b20be417e82f313e60bfc44e8029004e1de40a68523050e0d8c07d80fd006227dc01684e913fe18241e3849d093e0da41cf8dc10c7a18e44fd80ef082631aa1e3c2fd05e60be44f983090dce1cac3274071805a01c4491852309d20c1c02989f91c36376428089fd140a27fc30483c70dd21b8c37386670d761cac08784350c990f1e24e849f07f60da46e089fa86c727cc44e8523050e13a433f87210d161b8c1ac8923060e014c08789f91c36376428089fd140a27fc304864d087a12721acc67f0d1627cc44e828709d209be48c8922848b198c4968a01037b15842cf414d85f20bf4246880b0916280c144847f13fa0bfc44e835905e627cc16c814d01030a1c07d402785fe0bf417c889d05e627cc16c83370d82202c0138467091611fc1ac8a0313fa0a24040800f010600b407f814d8d0619dc709892281030a241438df8804f0be417e86c1101600a417f889d05e60b6419b85230102387c041804f001e009c4ae8285037a)))) (q (q (ReplayFast.packedGroup 6 0x13d41ec85d30bcb283c524830f0baa131c6e945d387b21bd4265904e8b7f227c45288a3115e242c455830f07b213d42cbc5d51ba5164e32186450b7a3b5a2afc4e30abe19122c8c6191ecd0c5618a864c8b070bdc84e44ed923e13b22bfcce30a5e31d22bec5b304ca144410145798b46150c30d44658b5611922abd0c30a2306d476a450b8952146c28b8e491bfe0dd2284ce891d7e191a0dac1b502823df43054507880603a4051428783aa0a1a278c5a50c323ed2276c5cd1e2e43ba272c5270b990fd623a8fde87cf0f9c1fa806286cb16a4295853b06c9117e1a6845f06950bc607680f305e2042a1e2c0bb1e2e17ca1dbc3c5076d132611a8ff2897f08d47bf448d89fe1302244c2a702c111ee0348e2f017911de13a814f0675055e199826102ad11ce5e0803b177511b612c8f4a88cb14ec22a845d88161106203834f1f4e140426a8f770a4510f60e982e30659042617880e9021110d613e80ab0189037606e80fa8863151c782442b85da40ca213c3dd1339106628083e50a4509be29a826e87bf08141ef820683233b440c8857b1d890fde07980ed05e23d4a1efc28b20023cdc7998ea487b714fc09f43c78dc21c9a1d8c0611f7e01a2023ceb7096e3bdc165804701e10e7e003906e873b402485690c886c708147cc8ea486b316c46f08939085d0d1e28985111f090cae27a87e4860f0bcc76c42fd85e6433a144c089099e1a0407d41d189de0b7c0e842879c1e00bc77a427f83da436478c426f8ca615242c3425784f604b412b407587c201d2122c3d3075d076e16d81d18c1236da0dec64321720b5416985bd062e080a089c4fd00ae044a0d5c651217a06aa0a6c3d50d9d03e6190865c81b7051c06ac24b0265020623280c880e31694212840680df0c6c7ee404f85d618c2014c4f907a61bca013c4d31d9a18ba011c4711b75007617e82f905e60bfc19a82d913e6227400e83cf0a42008c4fd84cf009e009c3bc83f507d627d44fc8029010a247c06b806f001e39fa014c2fd05f200740138779004627ec1f883eb05b20cd417989f305fe227402784cf0a360f3c28f80290a2a1bb434486db01f6371c20c80d913fe0fe425e84bf0c2e0dda014c2fd05f20074013877907d601bc4fc40278046007417c82fd05fe227417989f3066a0b64013802900e227d41f683e707e627dc4fc8a01006213e427984ed03b628144fe89ff0c1e17942f78a0313e209fc14383031b3101c616c833505fe0be417e82f313e600740118027005222744fd84cf050e03ec34286cb00e2280404089f907ca27dc01885570de9020617c82fd00dd01c616c82ff05fa0be444e802313f6133c179801d004e27cc14380fb0d0a1b2c34186db066a00a402783e907de27e44fb84f909da00c450289ff0dea107430785550b6a407a014c89d009e27ec26783cf0101009e16c833513e6227402789fb099e0f3c0138a0107d20fbc4fc89f700de00c40148514804f247c19a8521010a035c00782d913e6013c4fd84cf079e009c01889f707ca27e403786bb0d161984491406f89f6248a013c1db13f6133c1e780770cd235fc013404f93f6133c290850d08e211cc23489f5140627f41f685e513ee2814184804f050e10aa027c67f0e423f6c3284023803a0bf417c802314020fcc4fa804f08ee11e41e38a02809f0bfc17e82f9113a00740118a0107de27dc26883e913f20fdc3bc83f313ea146c1e782d9009e021470886890a2a3eb427c84ed13fa28144ff860f0ada447a027c2d905f20bf417989f305fe227400e83cf004628041fb877907de27dc01884d10a420fcc4fa802907d227e428f84290a2a3eb427689fd080627fa014c689004f0a1c07e402385fa0be401189ff004e13c4491402785fa0be400e802900de280a011c01d0a42147c17f82fd05f2227417989f30052280c01186070c7218d43078a050612009c4fb84d100e227f42018426804f0f3c1f883e50ef227e40ed84f91d91008e17e82f90052280c00e851b079e147c197804f07e20fb41f2877913ea27e40ed8477004618fc2aa838b0b2a12ec37e83f908061b7c4fe833f09e611042e885d30cba2812011c2fd05f2007402783e513f20fb44fa80291406148428d851f05e60cd431e80db09761094201839d13fa035400084f301ae202c01180271409036e17e82f90052280c00e804f07ca27e428d832f01b6281427c806e809f0bf417c80291406007428d851f05fe227419789f709a2013c06a84030976036c50280f90a1a01ba07cc36908060bfc17e82f9113a27dc268801d0a42146c1e7908708ba0cf41d889f909f239e206dd0870cb9035631e82fd05f2280c00e851b065e27f40388a050cba3f2c2be89f909e601be037892280e311b400e83cf0a3e0bf417c82f313e60c24137404f85fa164400e851f0c7e15042b44029803a148419a8070803b0be417e82ff113a0cd400e84cf13f600a4501848700e100a617e82f9003a142c06d8922804f0a244fa89fd0ba627cc1848fef0e0a1c1a011c289065e0bf417c82ff113a13244ff85030c1e197429a85d1099e27ec2888fef1de61c3c0e886ff13c6164c2bf85551c52407a00ec2ff05fa0be444e82f313e60b6400e89f5004e013c50080290a46137c26c89ff037a008c4fc402985fa0be40148a05003a27d40278a0107be009c17f889d05e6) (ReplayFast.packedGroup 6 0xc3c0468c950f15088638b8adb15ae087e04683fb17b908064de8987132e076e171871683a3028c19481d3137a261c4cb89bf137622443fe80ab011a11a41fd8289180e126c60741ab866e0ce47f540fb81f63f0c09dc59f066e190207dcfed022217442da85fb0b82436413f852b0666072419b81e903c607bc2ae855f0252388c7b3856d1b22421c2b7813b035603ec4f489f7114a259451a831305ca0a046e640fb9216174410084ef03a20b4c16780d903e2080c2f580fb116a23e43a788f7043e23ea07dc2e7044203ec3b489bb005e076a110ca57154e2a943cb8aa3043f0c4c23483d71ba503ee1738281022e088435486a50d0e35e407d8313011a29ca0e8c1d1043d080648588fd155226fc59285930f6d074610081d0843f2a2c4d08af911c2164c3d24201861218246c087250e4235fc35882af112242fc46241d1937223dc5518af705020c240e841ab809a242c09485d1053a06ac129820106d6088c3d38a8d15fe238c10f89a284470dac27783090c12194439287211afe1ac41578223217e231a157c2dd01be0aba100c201006a00cc3a587490e8e182408b8c9084a70c8c12983090626299a129cd810e4a094c6bf88e715262c0c3d5808d1c1d0c8e3de89031562271c598821f8066087a129c7290cc61c841e88323217e22643b8825312fd0c8e1e888cd0f3e2974129c03500aa01ca0d5c5d1035628844ff896d14860c2427c8705217d06ae2e884ef064a17ac0d5832304a506ae3bd8a1b140e25844f28055061e04b40d5425389de0c2430486510e4a1c9c37286ad093e0dac4fc896713d62834140812d03e6094a192c4ef064a0c2430483230ca21c94372849f093a0dac52083fb147d0c9650f877b13e6228450e846907ba382c018808d1ba90c8e277860901be22742f6888a853b013448581290ba20b4c16780d903e2432410185eb053a0c8c19284ef084e22a445588a707f60dac5d54427884e278c4fc89fd13f60c4c1e884691ba5109e17280fd03b619fc4f6872106261942192c8ad149227fc17281da86470c8c7e8836b191d0c8e45380310f010a7614e803500661d4c3aa87570e921d1c3a883fb022e0dac646429d84022e3414e8323119a2adc55d879f05ce11a427a8426864713bc1b588c7155e2ab43cc82e708d2109a14ec2e3022e088c0ed89d106d6270a111c89906d6224a0edc08d01fa19fc34187210d4e088c19282810ca2360427a89c482770134485813b0bd60c8c0ed829c8647270447f859715550a763ac829d0646281214ec57b04020a741b589151676087c4ef420184022e622bdca95157e297c559815d0af5076e48582d3059e03640f881db140a2aac55f8ab9157a1e84467846909d60b9c21341db809a242c0ed89c111fe165e3dc8a3d164e164e1408117011a0c0e017870c83b71d642bf832303b62604140830286471e344578a5314a2292c1ee808d0d35076e0ed820106d60a764838b33139a087e04682811bad08065d681751715076e1718b35122a2cec4ef87c707a20234140811700aa0c8c10f413b8276076c10182ce83b7076c0268201053a2b2c56e8aed142a2b84531815d0eb215ee1b58b98853b013414e89c112de269c4c0875903e605745ca429d809a242c14e8afd147a29d40f9815d022e31ca14ec2790eb20c0c0968b8f17120a740f9811714410c0e4f788bd14fa045c046870c853b2e4c5c4836b022e29120edc04d13222aac55f8a8714be2acc3ac812d06d62e4a088c1110c0617fc28e85bd0a5615742cf83370a92164a088c339066a09dc14e829705360a442cf85550aba15842b1852b025216f485a85fd0a3a119c24084870c863f9c303860d0b5e16c430985970222076c54a899115422aac55f8a87157a0b7418181d307b2131c27586bc83b715ec0ed8ad515ba2bb4573884b0bf22baa2bdc9c113be27544db89dd0bf2201a0edc1170baa2c145858b0907f6320a088c5bf0222076c17184f50af6074c38b85ed15922b0c562883d0bf30f640458dbc8bdb0c2477c90be8af717b4327872b0e5a395c0e5857b0bef17dc26384cb13a117de4df84c5137515ee379802907b226e42bd89768bdb0c24187899283b713d42f2864f0e56076c4c78987098e0f6437941db83a613d42f2864f0e5a395c16e882d002e076a2f2c309061e29fa0edc4f50c9e1c9c39686771cae031c16e80ab14fd044608881d303b62aec5538a9109de131c1ec830905ba1af2088c99b137a334c4eb830f07b204420edc2e303a6045c2f28ac715d20c2427781da8bcb0c3c2ea8b0715f613bc26383d90d7917560f98c7e8b7f16fc5678a9d162e215c57989af0116074c08b8db48b7f13d42df8a811512261418782dd03a636da2dfc5bf133e26544d685f7136116fe17181d3022e17542df87171599175638b8ad08b7f13d41fd8c930baa2b0418481da8b2f18042f2890b0b7e17b448f8e0b0b2e205c4b58a4d143e005c518459789ea17e41ec85970dda20544b48677002e0322300ca15140a294c5288a23149607cc1fd8cee8bcb17942f6ca09145227d45158a170bee28b22f2c5e5102e291c4b58a39149a27f400b84cb07b213bc6f6887c8bcb13d42fc83d90bda02142f2859787b2132c2cb8dbd1425165e27a830f0b2d17b6860802d0bd917e651b8a3b141628644fb85f787f617540f98d028bdb)) (q (ReplayFast.packedGroup 6 0x26244c881ab0ec905f63038215042e09540be896f12b61d8418980130c9e41c443e4215842e1ffc40387f50e6606ae1e9805506260ebc761864e82fb0b8c01582550506022c0d589cd0eea0cfc0098ee116f605f45aa41ab842e181c0158db703560c4c138876312f237ec19f839f168d076e12a880112f6262c4b489cf05060b8c0ed89bb0ac219142b885730c0e275410b8e8c83b71db400983e113160a0c4b4803300ee19ac33b911d1239073e29a90a3043e084411081d104aa0864293859f0ae615842b185710aea14dc09482230a3a146424081db13762754400897b1316270c4b489cf07b20c4c27a81cb05060cfc1718e570e2e073c39686d5133217dc32783ad0522181c1b490e50975076e851821f04aa08640ed898712ee1ff44b289c1137a0a0c04581cb05c60c4c6fb86771c26246a0edc3d90996085412989dd12d625f44c689c5062613e40ed425389960f64686833f12ce27344bc898905c6072c14181ce842f13cc27a89cc842b132c1ec87f70ffe1fcc40387f5100613e40e582e306260cfc37686bd19021b6c10a82170839088e2aa90a3043e086430185fd1d7e0cd413b85b50c76148c11183d909d2095412984cb004604ec042802d02163c2c045808d0f95094e27481ab13aa25ec4c5896905c6072c12986bc84ab11c423c880084a7132c2fb899909fe1c5c669422389d206ac4dd898712ee26e44b28997138211c41e981cb05c61c5c35e89bd09fe17da110c48b0a6e0d82108c1ed0a7208420e8c5350432428c3fd8985050607444d485611d323d6c0e4833703d225d42b8857312c626dc4d582e306261acc39084e30c8a13e4100c6070c9d074629a90a30ff6087c4d684750432132c0e8859f0ae6158c2b885750401087e2e0901484330a5c2e185fe84230a6c6f2420192c626ac4db8975130a1fec27c83d10626076e0e5828301f907460e4833903d2078c0f781ed1e3a180c6d9897512c626bc233848f130a1d9c3fd828305c60f740e78571136d073e18984f50d7906ae4b9830f061626020c0c3d908e2132c01182190d7904ee26584710dde1b2c37a4111822e2d5a07fc0331dc103f617186bc81f7037c39f87ae81bf0054008885481bb27540968ae6818b051c5af40a782e6176202fc929199d007600e8f070221007608885d11fda03ec29485a10b5a16ac2ef85dd0bc23c3409d85550ac2158c02f82d9066a0bcc17f860508ce121c24580a3014e00740628bf7011a022c3ee40c5818a02345fb40c5818a037447f87d711aa022c0ed40c591ea234c46f80c50fa9037626583d901ba1f8c46e88e90116060206ec4f51ba60c2418788d0803b0bfc17982d9003a03fc06e80fd155620ec5438aa1006a037c83186f481ff2a9c4658837153a132c01a80890dea360c07f40a7814606ac0538ab4835706ac46b8909121a1f6c47280c584f2031418780ab03e61c9c3568254835706ac0e88087039e08020e8c85510e6218442783d909ea13441848dd2839f021c0e78b2703b62b5a0e7c0870506134401a80ff0d0619dc21a8e13127d06ae4378ae31602021c0c0c1f317e1037646788c5118613d42f280dc81fb133c27a85e50ca21c943938d7f0cee03f404480df01fe00d454140fd906220bc01a85d281bf022421a40a7954a23245428ab91536134418784f5014d037626580a787b2374a02fc1ab0276158c2b08f0d1fda17443218fe90986147426f84e71e3218140518129066209dc0e880a7039e017c3e6880b102e205440c891f0301017e06f8a51115627f45238a4d14220c3c172891f08ea13bc3288dd31f0e1c94393872d07a21e146bf86771cae037437b81cd00bd037e23780df140a22744f880c5123e03f206fc0a301be22a445690ef03030fec0c040df88de0b9448f818101be080650781db1495037e06f83fb1425037e23780ab086a0a2433980d90e420b440628a5301be288a0e7c95d12de257c4b5888b0fe625a40e7846903b7031407ed0710869029e09d85610ac63fa432184c309be139c0e882770252028c2e880fd014e2644446898d1306262c78587f705ce00d427a84690401029e0538899112e22543e583fb011606065ee8c0d04222fba053c2e3006a060404680ff0cfe1a0c3908677014e1fe44018807018b0c3c6c640a788ea029c062418193a226644e789d5100213bc18780ab08de021c1a38dd281fb04ec2b085631fd2190c26184df09ce074413b8129014615540e981db01fa0b8c08b8181006a060c350869d0d0e35e407f830f011a021c4224181822e0b8c0e98c1311ae1c5c48440fd8ba203f446688cb11921f4445f84ef08d20fec18780ab0ca20f1c22140fd84ee0cc42e882e7006a060407e80ff01b20b442f2821f1cae02243968ab709de194210fc83901be20b20c0c27706621a14343869f065a06042f2815b060d076e05181db157e2ae455e88cf10762a1c23484eb05ce00d4044820181560d1c6ea41db83a6045c0ed8915121a244c3f183fb01162f720edc2e3006a060c350868701fe0234043887283a304a405181d11656270447f8aab147a2cb45938117043d074613b812903b60de40e841db814627dc4528a371476073c51c83fb1815074605181d10402088446288fb03b62352110c2e704422a9c5418aa51062445423480890cee10d2110c2e7022e088456c8b231652) (q (ReplayFast.packedGroup 6 0x45c17182812146219442f884106260a441008d791e3a1b4c34e8863011b09140d3817e809b11c485183d909963204026884b10da0a4419f8f1d10f101361898efd0d7a13e43f64031842214d410c80230b3e158c0948221043e15842ba85710aaa15cc07f90a30062003c046828102f60134411880f10aa2174429885105c6045c26584f907a20c4c85181d10d7a1a5c233814b1d7e04b441f417b83a607344f3404da146086410f800f011a0a040268b0d144a2c3c534811105c619dc0e8404da146086410f800f011a0a0402681110cee05ec5358b15144e0b8c0e8417b822219f4265847507a205ec0be8a7082f7044433c869908ea0a040bd817d1466045c03b814b0b6a04b42ff829115a905f627c8514809b28a402680351e2223b20bdc67d02222c7451483132219044623a887c811b2a6c4178a55154227d454c8a9708ea0a140e6831307a213e426586eb0a2a1af4364867d05b20b9c16e80c911862a2404284e721820e440168a9f00eb0dac1c340318aaa00c454d882f14aa2a8454c8a9708ea0f4427c84cb0dd61454364867100ea1e5478a802d071101d60e680111d4100c62aa803100ea0234514877d1466279c5138a2508ea022c008805507a213e42658ebc811b045c64240758aaa3c54016807503a6013203aca291466289c512847507a213e426586eb0d920e22026c28105c6045c0c186a10d3e1b340268b1d162a2c3c1e884cb0711013635c831314da29a4535847509960f4427c86f280630a04411880f10ba214c42881cd06260b8c08b80310e763c54016911a80630f440e6828100aa00cc84c843c804703fc11082110a6a087c10c90a30a4e149419981c9066e0ce40f481e303de3c7430185ff025200ac28e851908ce16d42b88023006201d4140804d1046203c42a88570e76217418982e3022e13d40e88e570d4e089404290c1009221441ee84cb0a290136046804d01f502360888077011a1df2088c281163a29b45148b1706261aac1718117087a2b340e8867b0d2e031c7dd814a811b21f433986770e4201dc5158a3313ce13d41898f7903b6289203bc28105c6045c0d540758ae22a6c4178a55153a1e5455089f5062613d40088075010a43040168049152e0f74265905280eb0044142852501923e1c33b82dd1ef22a2454b8561073216442b9837a806316d401880fb00ea24cc417407585020134407873b0faa045c04684cf06050136140801101161ed43c8877d06260b8c08b865e806316d4018873b0f2a073c3be4031814600c40268a9b105e230c14282e7005e1c02026c117168a0134476808b0fa9013604690fc8063028c40789f51466279c27688a306260b947c340238a6a0ce430185190bfe16d4233851d0442084485181ef005608640f481291e3a03fc10f8023002a00c402680a30a4e2d2408884ec809b14d419c86030a3a05f401880ff0a6a428c10c821f04420ce478e821103d204a40f7802b0c06147428c84670bfe16d4011801507c215c40f183370392013403a817b00ee19c40888817102a206c26584f50a2905ee1f0802d0066042c40b88151036021426584f51b7501d6140801502f600b4019810b010a032433c866300ea132c1fa407593da01d4495417b850200541f080771dc219a4335869d0cee05ec523911d125505ee17181170ab2060a026c281002a0f8419c860308ce078c0f481c92146013401680770cde08047708a3714e605ec593420185022194408882502f70c4c21e404d8672180c233851d066e428c085808503d200540268111102101360f481e3002a0a0406486790cc62d4c08b89e900ea249a018c0ff0a6a428c10c821f04420ce478e821103d204a40f7802b0c06147428c84670bfe16d4011801507c215c40f183370392149c2928031009a05f44188a57154e2aac4fb828506260804016810b010a3e1c0bd817702d22d42100c0770cd619dc0c3d11d126905f62b0804907450136051801503de07a4293852502fa2d040268561030e2d5c5bf8b4916be05d4276417d805a05f42b083a282fb27dc01788c4806300540f481ef025200ac1be817d009a2d040198031113905f600a83e103d20cdc0e4817d021602142038201106a27ec14280331be908061f084cb16e62cfc5b58dbb006610dc4fe417d802a0f840f181e9039200b403b86690cd61b2433b86c3005a05a4203820106ae05f45b98b6b087227f2100cab5106a0a1449b80c682fb085437a40238ae207a40f781e3066e0724292817d050a005c10081cf0f421e6c3c7879d09ea0c4c011808501121d24860802d02d201243cb83d9027608565a9817516b5008e06480230ce61e5c39081da84031e0c3bc87770f0a1e34045887d09ea0c4c339872100461dfc0edc56104021912011c3d90996008a0e8c3131bed073e14282e3022e06ac3c9816916a205743d486110f861d7435b87be8357022c6f3887c82fb07bc0f181e9066e07243a087390e6a1cdc14082e30ae216743a2864509ea0c4c3038db681ff08841088535043e086485181d1039e0ce478e86030a3a07bc0f181e906720cdc0e4833304aa076c0d5817d12d6200c4c680ff0edd06ae0e4833703d2078c0f781db04aa06ac40189bd131a1dbc2b08fbd1dc106ae0f781e303d20ce419b81c9066605f62ce81290c8a15c42b985370a72181c10b817d12e2) (ReplayFast.packedGroup 6 0x22e417482851cae0c4c48940458112215c40b8741100600bc1f08788805b2cdc59c8a47139e29e4437890905d20a141898ead0c5d009614b85791f460c6c17681108047150c31985a30b9241ec14b802308ce00942bc810b0c050096011850f0a1a119c83d8239010a36ac2a186330ace0fbc2d185c9052e15542da860709ae148c28184ff004a2cdc4a88b390c521c4c39086030ba20c52012c3ef08ce135c29184af09fe12c420c85130a1e0a5c2d185b50c0e11c423a80250c521c6c38e86630d0e0e6c0168df10212025c02288170fde21a43a0805303aa01ca084c8ef0a563f646d94025852e2c8452788771b660d9404b8025001e244414387c4804741ec11a8239021241ec11d8239010a36ac2a186330ace0fbc2d185c9052e15542da86070276135c291848f0902101c295814b02ce12f41c985390b3a15d47d7802306760c040be817f0303133c266891082ff05ec20d417d94f22cdc4a88b39139e21bc52381cd05d213f41428db682f71b5c33287210e3a18a44aa8eff1679059e26b84b92215052e2a186330ae2159a09dd07b0472150c31985670b46172414b85791f460c6c088c59d0675042e2f1852a8213042432c85788213146428b8dab0a8618cc2b383ef0b46172483d82970962140c257861d0736180c86c833303c63b441664107802e2db207fd09b04ce14f428840fda1e624e479540dd858a38741b1816a819307ac03040c7845608bc19d40a3896e3adc6fd82c90a92171a046c2351a2e01c42128e0d0146001c28384db1d75021e2d5840a810703040474077800e002411e40758b563f12026c14717c500d661a8c2f08262f4a019c3e10dd500c61888112804707b40aa401d803a149429385350432087c10880ff0046167c2b985550ac2158c2b885750a6e14e4094803100660a1423c8017009a00d403a89f7140a27ec4fc83d90996042c0be802d0cfa1bdc06480fd113901d610c821f0106005c23c82850aaa01dc0438313011a28dc51f83d909f2031c35e86ef05ca0b6c36588a9143a139c7338391005a01d452440c78626130c26384d1149222a41c88107143a036485f892b0d16015c7c1408d88f2044433d867d065a0b9416d808d146a229450c83d302fa139c1c884c51475023604584cb07ea086c5ed40879496022c5fb407788f2087c10c90a3010a028c06486730cea19e433b867d0e421b2436c86c500ee28f45228a4b09960d5c20e833f0b6a3dbc52840778626074416d8077010e286450d83d9099605f2043c555010e28d41ec84cb0dea1bb401684ef0212290a043c4e705fe0f4c27c817d0c9e132c2628607030228ea03bc4e705fe28dc51f8a1d07b213e40be864f098e181c0c08a48806b15540268219043e020c00b8479050a00d408b82e318e22d5c0968077011a07440438677010a0322046c21f01ba2ccc1488f1d0bfe2ce431e833f06760c5c0b38b0502ba31da043c2e3062607447f286770d3a03240c1817f010e00b40ae8e6711ca235c17982911b8900d600b8479050a155410f8219214600d45528ab9155a0f6418984f9011a04ec0be867d018e02940a58937156904ee26184c709a22adc46483911cce2a3c01682dd02ba1ad2046c0850146032417f84e70ce619ec33b8721065a1bb432782dd098e181c5478181156d00d600b8479050a155410f8219214604ec33986750cf219dc33e87210d921b643628035010a028c17f84e7011a0c4c0e882dd02f62a8c54583d302fa13e4262864f1552181c0c0c0e9037905ee1ec84cb0dea05f4376802d151a13bc0848ab0811b2aac55984cb06ae107419f85b51ede2af201ac17b15561bd401a808c82f7074417382dd011a1bd455188c515160f4c0be84e707221314554413b802e11e4142821f04321bdc06480c7010a0294046817b15662a8c1ec813b029613d4557417b88f2031c052821f0432052c0bd810b030e2a9a0bdc3d315562af4279813a8297120423184610bfa13fc85b410b87a613e409d408d805a399c46388cf118a0c4c26583d909f205f437686ef0d7a1a8c36186cb02ee0d5c1c283ab0351013610c821f0106005c23c8285009a023452f8a5b14ae29641ec84cb09f21bb409d8677005a00d406488b101fb0214733408d802e11e4142821f022e0b8c5ab807714e629f453b83d909f202340648085010e22dc17f84e7021600b40c186a10d3a00a46bc84c7061229ec1c88a64811b0b8c08b86750cf619dc34e843d0dda060c18484c709a200b45328a7b021222da03bc11700ee16d42fe84810006101c609404d88f20132041c01708f2074c0e6804d93da27a44f589e313de04441ec84cb0cfa05f2019d0a30066074c0e688088067087c10c90a3006620a440e882b104a2024413847105020f6426584f901fa04ec1878309006a207c41087cf0522372a019c21f0432428c0268c850066045c408808d102900ce41a883107b232140468117107620cc27c813b005a00cc0418738811b132c1ec84711016206c4098281062613e40c0821b0d79013610f8219214601344058811102a206c409828107b211c4265831309f21af417282db0f9a0bf4406404d843e0864851804d106a20ec418883307b213e409d80351e221f42026d0a305020b8c08b8c71025a052c0268873108a219c18982911cae35e478e86d50d3a0234437414b825a))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac30184670a32148428e90b321460bd42aa85b50c0e188c0898393200212e40ce812121a207240158539005a009c0188033009e03dc5a08017002a02b2027c107015a1f643ee87db07c213cc01487e0806700bc3ea874d11e223ac47788f311da22cc46f828507c613cc26683051ddd00be019804f005e037c39d403390b6022458d402f8e321c6c33b86ff0b32216458c80110ded009e08480270ece26d44d789b31356134c0744027805e042c1f0804f004e1c6c37f859913b213cc4e4402f8ede1dac0178772805b00ac03b8033021e00b2019c03101f6022401980ac81f703ec5a640778056042403b814b0c56055417088e482971f8408388f280ef1c4c38d86af0dfe01dc2cc858d0e9901de3ef810700ed0426449888f112a225c44d84f307a60422089cf31097a378418f819b0735043e0858e0505d6013c389871b0d5e1bfc087859901122012087c9a512f60c14156410b93a6276c4e589e1099e03a2016c7470e661db43b980890059037e04487bf0f761f0401787ae80ef2bd4537807711e100ce01980df002a216c42b885910a61334074c4f30e4502b63a0872f0e7a1cec0178742806702b443a887b0fbe21c44358859099a18bc2798715006502b61f185950dfa1c0c35786c706b6213441187d500ef0c1416f82ac80a341ec01182f50b4618cc2e4829700ee04ea026c0450b46160476b40458b4641ec31985c9052e008c2a18565004a4194301851d0a3218742bc90b300a20114851804d0666064c0c481e503ce42440158235001901362d1907b0c66172414b80230a86159401290650c06147428c861d0af2014402282f506760b0402640518af218cc2a185a30c3a41ec01185c9052e12e4734819502750136093819c808b0e4c20384bc804b18cc2a1856520f6008c17a85a30b920a5c2fd8045004a0cec32b861d0c1609ba022c38b071e148c25786550af100c65a4804d17bd00962d186330b92150c012810b0c3900a62348108804b168c2a1852b006200a401181e503ba064c0ca85a30c6617242fd85d10a86159483d82f5052e15542da86070bc614ec2f485e70af2009408984a701d2106406c82c9073608f41e78085008a2cdc5908b3d030211c46e840459c0a225c477890111b2242448788b9122609ec23884fb061a189a018c029004606542d186330b9217ec2a185650aaa181c76385e30a76179c2bc80250226129c0748419073625344428957128e25544a883cf09f211c401340298b4618cc2e485430aca10cc089810b20f6008c17a85a30c66172414b8193059208f404280d903ce07940ee81c90bf6150c2e885650aaa16d43038579094e12c40748523083238841e780290bd214aa014c14b08d200a4018810f008a0c3c19587250e521c543688155129624c44a7875f00aa0eba018c46909ee02b40848ad315be298457787a3067e01440a6402988d200a402284f702122b7c530803115e101160228880805300a4087830f065613d423487250e4e1c54370844502aa252c19f894e82ab1334314410f92b23814444402988d213dc1868109021e00a434584cf0d75052e0a584f702aa02b4186810f0d1e1a4c356872b0656275412b8a7c82ab235c7028ae48297220c7028952821313340844113804606240ca83330b4618cc2e4854321223cc46bd81130bc615e209dc51d0a420e6a012c02507da42a2089c4d7097a146c1cd411185ea06640cd82bf0479042637587150c5100ce235803281570c8475240978a8618cc2d181e91cd20cec32d861c804b122c1b04023a0f618cc2d185c9052e008c01240738df21cf439880570e6d014e77d87d3015a02ac3e4402d899a10746f186288053241448b88871176236c18781128047168c31985c90916123c28c8dab00a615e426b85430c3a008c1fc856720f600a411a8f9f05920afc25e80c7072607b40f7802b001900a62d186330b9217ec240848b091e119c7638dab00a615e426b849120f6150c30e82ed0046159c1f78297041215542da860700ee160c1cd809706e6167429c857508560cec01683011df600a4039823b02aa05f40c0817b083900a6042823d024a00a40be409789020a7c85381f9185100a60c0802880e73e445fe40538a86168c0a5852a8047150c2d1852b0a8618cc2d1802302961872011c5a30c6617240118f072145008e01184330b46101c83d82ed0c6617242a185671b560fbc14b85550c0e01cc199831b058643642b985790c06135c28c84bd07263ebc18b84330172014c6214073a0f60bb42d186330b92150c2b382970221014e233848b005b00b405680ab0fda1fac3e4802f0fe100b63e9804509ee02a441f8843005a2122022c93d12762504017c4f3005b0f4c01340238c66168c2e4907b052e008c012cf070c05008e83d85a30c6617242a185670046009429585a30c661724240848b091e119c6d584d70a86159c83d82970aaa16d4303814b0c3a0e4401685730856182c0228b371672291c53c8b1710de24245978ae312a20bac0e584d3005d01160c0817f0052244448988ef0fba22ac45c890111b2221417481cb005f0f4c13e8efc8053022442b887910ee21a431480290e3900b60e481ed03c607bc0168181008a2c84527887713b61f144888285002e00bc17380891bd5011631487190e361c7c36d8663083601143ee88ab112e) (ReplayFast.packedGroup 6 0x14c012827f015635241d5833d0fce01742198ce10aa214d43298d891e4e090409a81a104de163c1f4801d079a14048134053815634a40ab805301c2168c125814480a702ac13f80d901c235c4125829f00a6051673b8d5281c302ac0a28d0080bb069c1b8805d01c2058a0a2c0ab0b62042c1028ce0815702ac13f8bcb040209f2055c02504fe02ac845827f028a39642d485351b3505163038ced1a3e10e46b78493028902ae06c85b101560b1c298852f211635340298d4a815716c40858cdb0fce041c219843b19ce308c1348d88804b009413b8bcc804b09dc0ab82770156351414e80251c9a0a7c6808d6b0112354a012ccc9034e0094680429d815609dc80c8cc90b62042a100c5311dd608045e84277977e0a7413b82cd040a14bc6e482c0859b39cc297857f034e009468242c3849641646b842c19a0a35548078f071aad0ad674890f4855f16a488342ada1ea336a055c27f055a055c055852f174502ae72c80ab1a590ab6691829d84fe34641488011081a3baa0a2c24b01aa35c474d85db028a17b214dc24121e90a5e1249072809301240764293834e425c0b1405d834e0172148c5311a5d0a361078e9a85133c1c60a427f9e12348c13f854f01f63c1c69842878a5e355a142c531199d05fe21f817e844314d41104283828604c2140c52f1a5909fe1de8d0c84fb14bc5e742798bb2046487342778a5e343a138c1bf1ead095e12d820284ab315429f8c4a82974424706816504aa0bcc7b341218242052c7ff4255a2123834038863b0919094e21982411cdd09162d781e483eb0dc40fa8400847b0e542b4423b854e08e66e18e5f02c508be1a28e8106e1088e2a68ddf206206e46d681090b0d08863298549026604c412081a11b1238bc2c7421f88b23622102c20521e9086e08d81f68433169c76b421788ae07a210ac209203508162d882c712720812108c49121910806206801083fb11b47ba90c480ff16b403f41f5874a3f520f7c0c71a2d052e0a5816c82433fd415d812083db16cc1198e891ffe020418b80330c3218f47fd82d283d739b419d41e98b4a110434a41e78b66079622b84411ab907868158eb880a30634225404f8466169c7448081009e099402882f3040906562d58194839f14d43298f27090e073a0eec3791f4a41a20edc3711cba10020ecc403205d075615381f8805313fc014405784a2015a0e9d04701e5074617682ce833b14e40ce40d1a1ba03420e7c5f120aa17d20d5c1ab1dc907367ce8ee483970bcc7fc40ad876a02b2033c5b300cd0726242847f1e61070e2a5837706f20ecc04b41bda0c203c20dac52709ca06d42e441bb8b660f7a0d7c1af197e416c62741af837606bc1558cfa8377314c1538c64836b0be432241af85520a9466c41ab8a5210220d4c5b307be037c15882bb1e6a3d52069d02521be034a0cec5a51dad066e034806303c23b3a033c53f080e019c20541958a7a3f2422a8067080d059e5b681671951062e14f8207030506260bc9038812f12a404b4187871e0e2c29140f981f216120c1d03d03060aac1538c50830736c462641819d3a34e207cc0f90cba16241998e9882ff0944839417d8a5a14bc643417b97f234942098d3482cf051c642414f829e054419d4165846a345a0abc52f1aa10556125906c829b16cc7a38165040d052e0d781bb1d4a182c0b541218562044e218833a822316c42a48622821f128c17c82b4821735dc7258e44821317bc7ae834e8143432476a8fff01e202847a84107875635ca07dc4391e0503a62488d6680ef01dc10140df851a0a4c86140b187263dc202bc0b1068a015c09a40b9870603dc82440ad8782148a055c38306dd02a61cb8dc2812f128429140898a6e3b1a040c5cb0b9e121c75f407fa03a099c03bc1b5040d01ce85880bc80cf13547bb90a080a743340084051851a11da027c33102ad013623685c480970ac40c5404587923a8a019c2f30b2100c626b8418805f14e40e1402d854a07d2014c4810a45009e1c18eda804b0a940b1401580c60f2c00a40238786410200ac3bb0a4500462d1854300223f042d186330a8641ec01182f50b920a5c00881e90676005419083190c390056011907b05ea168c31985c9052e00440f4833b0a86196c30e82bf012e386429a86030a3a15e483282c10a3243e417a823b080e067476284bc802318cc2a1856520f6008c2d185c9052e15542da8607004a180c8519065216614842338045015601340168051072641046df802f0022009c35f8f5f024100466df8143005600440838143005602b400a8b6c802336fc00880ad10aa216c42b88590052214a017c1e700d201fa008cdbf009e00443d78b1716222c6c536894509a600ba008c4cf011200443d98b1f162629bc4a4802f862202a4193401180221e443d6875b07aa0c4402b87b109e602a46f7401183b20a14008892f07c60202016c04d20f6168c31985c9052e008c02280ab004a180c23390b320ca428c2a1856505ea15542da8607046a3e7c295804b005a0c6c0fe82c9058e044435f90d10a7200ac0138031006600bc027c74d11e223ac47788f311da00a61f184f3005100ce05c8033002e013c0298b4a809f005c5a080f7169d00ce03380ad00e600545a1402d8c66150c2b2802320f608d402585a30a563e7c2e4802520ca07c40268297008a)) (q (ReplayFast.packedGroup 6 0x321408885a51dae011c29780e11aad04461488c84821f07ec7e78ddc81cb05f40e74047808e001408885b31952011c005853f00ee0904033843303ce0392023c047022232a42d98d9f022232a4023853f021e39d40e64047822232a42d9853f00ee0904033843303ce011c005800501c906b60d6833b045a0ac47ff41eb9cca07aa0e6c53f03ce31a45e781cd1889083e7d0833a821f16cc0628d9b021d07a62a6809c80ab36e41c18e9f00aa3a1a0ecce9d1a59044665481110a7e36120e7cd550a62325a088ccf119523cec699853f0476332a087ce07096e0b240878110839b019c2ab8433048241ca055c517015504862a38120829b14fc0a6419589fe445a0b4c5471f99059e25a81cc82bb154c1ce407f8a7a01fa042c53d206d007608a801c8043153401040478a6e011c042845703d201940a3cf3b199501960328c70810b14dc0428047028e05740ce857f032a088a0aec19519e23cec63d8c2319ce404c67241478a6e011c6508c710a9a14c47288cb6826b14bc69c4109999e14b46664085808e021465440dd8a6e364a04ece4701ba0c7470e40858a7e155c12c824100ce06542be84331996021462d8c3120e62efa042c5b3058a10bc80380eb1da6100c71182f7013a419c11f4047810a32a40238c5b0a7e15f46998bbf007e30c205bc2f3010102ae26c90d72191011e64280ab00ce111c02383b68157065429f85570212019c223834b01560d9c1f980b681cb30c406acb6d1cde2fda05bc53f1d820a02055c06708a2111c1ae8523008f129402390c8810b02146548c8508ae14fc0f48290810b33c40428c710a7e08ec64d408599e2021429f809f847634ca042ccf1183a32ec1538dc3049a05846b58cb902ea32dc7eb8cb480cb14c4656404789c203b2020c4a5084500fe15580e6804b03940b040218a6e0f2402281bf1f6201940b483f3004201047d5401d803a04d4012803f199615441618047010a34c42d784591e3601c40e74047803a00fc0128ccb000615441618f23028e02aa00ec03f004a00740238e9b016e3e4c7d4409388b23c6c05d840d0125011e1078be90aa20b0c144403f804a432c62d8047004a432c62d801d025604d425b8eb7008600fc0008166808f011c6918eb7013e249202ec4b71d6e010e11a815c804b33c40128135003a031413f8c5b00ba346406a812b174200040b3852f045e04c469683a5034214c40328d2f0082010c6d540d581aa014c14840d582e62fdc2a4852f1a5a14c40b08d5f1a5e0a7c1be80111ffe171c06a841f095501761028cca804b0174012821a80bb011c02e419b87ce066a09ac0471a45035676386330b36435205bcf0719cd011e09580d5026a011c00181670a620a046978011081a3bac62d91031d95011e06a8135016e0074110840d1dd6316c1658f6b1862011c0799111094e0762110c531050200446974047881a011c7758c5a816f035405b812b1a1a0884001826e8443007406a8221016d09be0b3852f026634b4298824b1a5e380c698422184de029a06ac0d5016e332c5d0812b0002001c0b38bf7041e088206ac135016e332c0b990ff02c203840d0829f01aa34c2137c1bf1caa0f24022844d00ca008484140b799e209fc68c80b71cea14c46968d2f002210341ff4245881a104c0088d1c816f124424b8c5b059203ca023c0471d960b2c2a880f3016e129c81740b7816e0adc0658f9a846b027c076403f81da057401f910300c1057607684e105e104760a3811c823f3c8c08d8eec823b43b4099811f023a07cc0b0411f82ba047a110c11f026205760ae81f8843f1374214421d82e607dc87f812d023d080621c843b186d051601d8b6e814f30c40a28bf6803b2efc053801d00022db40a390e6814f00740538ba0803b007462d8ccb0596011c2988d231a5e055e1408fa31ca6004209ac27f1a3103562a485350ca6368c31240c5896e028c6fd8de105924464088828b047e18e408740ab9e0e2e02042cc230aa20b0c7838c4680bb35147398d00803b00745df40539c1a01c40b2823509e10076029801d04fe017404280ab043a051c09982411e460354616821f1a3d021602e8053003a16bc0428e71028e035409a4085a11e2de472780c501aa11945b0405d80ba014c00e827f02ae08740a390e7026609040428201097e0a1210ec0ab16f908060a382b481134444203405d80ba007410080ab011216bc2a48d950269080602e801d0156055e00e81570402086e8748cf88403051c2d78e73021604cc14d8cd682af014c00e815721d22d8a0abc0531ce62de202ec053003a09fc0ab820100ba2df40a38220840309fc0298b7d028e439c0998241055a33b20abc15700ba11946a0415799fa39cc6a040538006014a09acf071a8d0386125821b01a9014e09a8053003a02ac0704145841e3bb2070c5af011203847838d47188e14dc14b843308b903860448f0701c2351a044c1f1049614bc0fb820f043a300c0448c10826b09fc02980031e0e0176604828d1a9d014e00e827f00a60174042c0ab19d9017602e8053003a09fc04280ab875608ba042c27919b5014e0298cf100bb03f400e405380a600742d7805d010a02ac73980e1198630a48448d0881c314dc12240ab9f9211541af8f1f080d0176739800317e1014e00e85af19f2042c66b40259ce6343200ec0ab179a) (q (ReplayFast.packedGroup 6 0x54c027427d808e117a018c5210061059e023816684ef150c82e41ed8b4207b213ac369014d09ce00f80aa84df10e46f4425d89fe12ea12dc5ab1b15094e1df8d8e83c316cc08540d98a960782055cc85015614e406c4107887234c206cc29104320a02055cc8519e22efc14880ab01b2041c09ac5a501670eac0594107852203642d282551a31036614882530156096c09a8107075603641b6837103720d043f384c7054e11ac1ec84eb093a1b8c35d410787560dc424a8d33020e0eac1b8849106da0df412e81b9053e1894143425d9f4636ac122c29f210104d612d80ab052204d412281b9054e34aa122cd4902af168c12a41358b6a06e414f82a702ae04d46908545048903d61d58f42810703d4041425384a633c212dc1951995095629c8f0084a7316c0ca90cb1995091669e8d2b1fa603ec69f414d9a6203ec69140f1875638fa055c14d01e202ac6458c7d032a08e463b40ab829a31fc0a680ab029a03c464d40ab877a02ac79d853f035a02a463c41bd854e06e67b68160832b15340dc90232062440479c816c82e312440de41018b4a040485b415f854e05d40b0414d9a1a33c41de819481e334340a68c8480db153c25c905f213e03c202cc06d00b6057c02c81711be508fe0238d0c820714e46c240498092040a0a6c607029905661228bf2803f05640e2801f1cb508e615385390471065609581951a3107be73d8e34819303240f741599cb614e40e280c902b107be13981ee846b3dd42b440ed81e6372c07640c781ee359c10a808280c70cc403140b38fce3ff41b840638672096c03140ad8aa603ea046c51d0a3212ea038c4bf00e202cc0464049809202b406342298b4a06ae20f900a82cf43247a79008820712d4204840b08fa118c282850a8087010c2044101a15a102a063c4b507ee010c0d540ad896a010c0768f97080a102408085291e51012625a80ed0092040c0b38375089202b2031c0c71efd00c61f8803100c5026604c8228804b125c012836e810f1164043422b8b560dc47fe8344845314f42d5826d08b20f12107c1790911080e2d990dd084208a41cf41138362044a0c3c187038507b612e822a82bb023403884bf0006315a074c1bb02ba0a7c07441ad892a076a0cac0ab02e614ec0ed8495029a32a20b9cd3101c232a479d8ca90a7e332c11d814d85020a448498d32829730bc694845b1779042684a837081ab125467b40a799e23464002814b0212053400180ab190a34cc053849501a9053608481cd1909052e0848005003a3212084c1091951051e24a81f4821300140a38c8500020a041488ba1212605cc2448d3281ab358c78740ab808e348a033c2a71ad1011e033804708ae3952033c4651a62019c03bc3bd1a31019e618823504ea002c033827d0b6601dc2199009092212940ca837101560e9481081c9069102ae7988047083e0ee429183e70691019e11a827504ee002c1b48067025616cc0a6844708a20354084814b0a4602ac16b8f5903b104262d982331ff6042206ac23504ea0da413b800900160534219807701a9053680481ed02f9035661c8c1f18322e141118bd280ef09d413e800b00ce094406a406784ea08d40338ca9029a11b413081ac80cf011c11a82750b66019c654853f08da01dc6c3827304c2083a033c27d046a09d42d9833d0016080c6258bd904aa2d340338c18840709d411a827d047e09bc101406780ce094c03b42038012080c61c8c1f18662e14142c2ab1c59080e02380091d1e080a11fc047046a00241428c1b1896080e5ac8b910b66002c5f080c101ee0244047840d04123cc41018433048208fa142ce6d08da36a419d853f1b0d09f60028274845708ac10142779ce608d213ac1cf046a09be2d9910484b33a5c5d14235808e00846788ccb21d208d41378259186d09be11a804707923b9c6ee4235846a32a212cd07d189108fe5ac8e6f17c108d6747804684470aac110c49b1acd085e12680ae808f0ef402341eb8a5a346a0f3cd1b0a5a3472054c2a702c6068405441e588da07aa0f0c4b50739011e0238d188297147c81484c12191014e029814a82fb40240f08f30821f2dbc2968b70808f011c5df41098b663a241198fff062e09d419a90e12149037674e8bce808f43a402340518a8e3e32023c46500a214dc0be85b31dae011c74482330102438c7ff404780a2011c2d9810b0a6e16cc76b80dd02110146087853700a216ac0f28c250a6e01442d581e5021e011c6c88c3920f2307a028ccf10a6e043c02380510b4a085c06e8c37211a307a0ebcbf90a5a2fea028c04702fa043c11085410a6e01446b083a506e20db4248837d03ae3ddc1db84df09c23d640f38cd120f234fa028c541188e092c8468051183d0886023810f0a6e04bc0f28d610a520e941b8849103ae3ddc1db84e103ce086e69d852d1a6d079e6b8908d053e0b0c0788a2e825f30d42968c32821f1194023817d021e04bc67a9089197904be023817d021e04bc67a818d1c8206847ab412f82fa011c08785370a9a3944682852d1a0d043e124810f1dda08240f3812f19a1079e8448cca825f069c09785d8821f1534087417d82fa079c29b81658432073a0a5c14b02ca12fc04682bd051e09d20f3c17d0b664414072417d82fa14ec08885a51dae073e73a8281192d05f6678853702f907360708d3082fb) (ReplayFast.packedGroup 6 0x274217854704660762028c2c9096e0282018c23f00260364665803100a2004c02085b3009608cc744808121c200247ff82bd00be037c12290c480bf150419d8f750b3a431411a81df07363c9428d806f0b1500c60188d2e80a3019c2d985351dae0762018cccb0b660a2c76b8fc70b6a004c0258009001634c40f08bbf000a2fdc5b68e8b1862010c25684a51fd2022422485230b3600c486a404b845a3eca01cc1931cc5004e62d8013047d005e0f1860a8027004c07e8039002e004a022c33b030a00f66ba90c4802f002c5fb8eb300a2005c21987e71a66088414f8fff1f5208cc5e140398012002c00985b300720114028804b0a5a00f45fc405181d23462022c5b3009614b45d1803d9ff6014411381b0807308141b485b502fa10cc5fb87e7174234cc11090f7177d004e0028ccb18b608fc00980671a5d004e009803780162fda009c03d16da00245d080f7002e10cc0098342802f03dc7989009081a124404a82151acd004e1458fc71a620d4c1aa8f091a3208bc1d480450186005c0098133026200dc01c824f034605dc1c086bc808b02442dd808e807b332c11f8c5b001616cc01e805f008a2fec744823304d2098c7ff80b705a5011601e8067001234f40228e311bfa41d410481a102de2f0c1d8812880bf002400585b30216019c02f8bfa80cf3a2411982411ffe04cc14f81431c86058202fcba516e234f461a8bc3018e0aac11084911f2a347201ec00b17ee00f4004805f04123ffc8618241062e04cc169814305de04a202fc05f16da2e8407b8d6d081a105420b85b721923cc424884331ace038c1a18345055613ec1a985d71a7d017e1348092807b00240058bf70b6a30c402f803d09222db40638ba080bf16cc8788fc503ce096408781810936031a022cba51a7a35b4155840d0422359a01ed0c92056059a00dc0050035008e03a8d5880372db46788023077a006a011c01b007a002c011804717ca333c02f82131dda07dc74d8c1f0482334481a80bf0741008e011804500ce3c1c06e4067808e002c157821b00ce01ac5d7908d17f901ae109814d03f20a7c04d40679786423469d40458046002c0228d1d17e6079c6ce82af0496347a022c00b008e011412c81d700d634d4692817b1b3a38ac81a8241049210cc05f80bb025d01160058023055e34c41258bf71b3a34ba011c5370016011c022814903b6002c02380450292124424a849917fe06b469e401b99e2006c01e80670046332c00581a500163c2482084b91a5e0e940438b83025a2eba043c21303f20a7c0b882931779008e005802317ca333c6628b970426052c62680f71dda3a6c60f8cd1012a021c02f414b9e12017c6648f6b0296307a011c00b0336008c5ec8e830511066e0fd814d033507ee25c8d2f035b084c84b81f882e3084c04dd057082605c2033c00b00ce331c5f28ccf04263bb40fb8e9b183e0904668809300be3324775809b1899019e033800b034b066c0a68bf68337317c741828e829b40b462d406780162fdc0338d2f04263bb46184067801634bc1098d9d03f2090414f80bd016a3dec24180668037006c678414b999e2f94109809b83ee07e474d8241053e334405e80b51ef6113c033c33501ad01761e18f711f2a00c475a401b9996002c01e801b1a660a9c83c816300ce0684821401b801600f404d855500ba002c00d814880cf2f1c5d780671785052668e8d2100ce2fca00dc555003601d4698907d1a65006e005801b00890176005811500b9006e00d8d33092a0a4204dc1d7013606041078258813734d40338d38806b00d46ed8c38808b34ac693806717e900f601e8e17007a01142da800b022a33dc5f58b9b051a011c67780271bb63d0c6f48edb081e1044279809a808b0114665409b86fe1bcc3784045808a0ef45d08047013614dc0a5820f02f234842ec806b0291052e69c81ad1a3501161de804480bb2e9c5c182a70349011602e8fd7029614dc0228148829741e48468d3e82932f1c0d68bba80bb011c69582a720f207ec6b8814a807b066c02e8cf1199605347848d0d1a5a2e840a486070b6a05e47168e9f05460a840d1803d1a31052612181490265053610682470a9e421c0a642479a1e2e740bc90390bb231540118bb8841b34b45d081790bb2083201ec3831b7200f41d38d7d0ab63ab4316420d9a32082e0358bbe833733c402e8ccb174216d4699800b022a083c0cd8bf880d73a7c1c18db9034201ac743409b9a4a083c695405d99e2091c665800b0022150c02e8f09202e41dc8178209013607dc0fc8eed04820a7c15280bb0b8e12e460c405d8016049c7838d311d06017462d41278b46150c29586330022087c6d58277024e172c243842909aa15c42bc41a582c607e40b081a3034a082c106911a848f332c2aa85b5001604541238bf680370454686801b048f34cc0cdc19b0a650896695903f1a7d066e1538dc30336058a00dc00b022a2fd45f98bff1bd23d0c19f801a833707e412382430346083472b40878966021a022c0450792066a10fc13b043d04b60d3805a80370a9c6e181f902c605841238243034604b40bb822500361a947f2429780d201841f58f2085230a9c2dc428f9e0e34ea146c3bd19d90a2e2968d2c850f0804200421b9a5242345de40dd81ba423410d42038362162a038c3350405014e0388052809f)))) (q (q (ReplayFast.packedGroup 6 0xa2017c02f04e501ae08e80288073021c01c402d805a045c791406583e200a466540118022019c65440118022055c032401184e60024032819d01620042032c111002632a4032806b0012150c07984b901d6002c7bd8e67032e028a035c2b9005d0196045806519e20444009806b195200242a1806f0482368403d8e3b01e501ee08880131952124425c8d1920a22efc29c80051cb607144608d971f7e01ea045c11100260194678806b067a32a46d0810308c101be088801300d630c4654806f017e3c340458d310a7a43ea045c43f042d01be088801300d630c47558ca9001636845fb842d1a6210fc1268ae3108e022c808406b9a1a32a40378273001201ac2a1809307ca02dc0cb86390572159c2bb83bd1e7a187a05bc273055e002403583bd01260f94139853f02760d9c017827c80df09cc00582730a7e366c2a1800900de15ac73386150c2603ba037c06f008e0abc0358d3117ee2db46918e85186101be139806b00de0f6c0a880728163002c139819d0332049a008c0111b56002c10f407b83820182032c07b059208c41398e6106b207c40328029003a31d2051c56b0ace0fbc79e407b8a8601ec2d88543006214aa03dc5b10592028c25b807b0c450146062800900a102960148cbc814309cc654409b9ed23ac413e40979e3a36cc801409580fe3a24027826103f9024e7b98f2c802b05d481c8014809b169405580911d1208cc02682611a2e172c7f882d30c7a072a048c5a51d1208cc7d9826704c200dc02781fc811f099474440898062086203ec0470206350a01cc0b5017a3abc14a8038805f3994017833b04be01f2043cdcf076101be12f806e80fb14e4017814f027d01a60348f6500c1014e029816b02da063c0d8402b873a12a40dd82b1035201f429083b3038638841f883ef0056022406990f1019a021a044c2b11ec6032c043d0bb040501f61ce8e25012e16cc0d481c921ba00aa02bc43f00ad01ee2d7807b2052102203dc5af081239f481590d680f336a40f2406f84d63dd2035c00504e5019e00e805880bf004c63d405d83e200a2029c2b10576044a018cea70a6e014c00e8d330062332c0de80148063014c7538d230062346400e8d330a6e343429a8d310872149c0aa8cf11c7a07a462d4031803a34cc29b8d0d0a6a00c2029c0591d4d01260098ca8808b32a408a8272808700a429a85ad00263b5c2bf402999e20054009853702ca00f200ac0150026321413c8bbe802b33c400a80591a1a00a402180b10501010e82181a121fe2e82014cd191a4600a400e8d330063041c6f440299a3216b469180130a6a00c40218ff304d23ee417680b5052a00a400b84c90221010e6188c9d003a34ca018c0311f720a7c02f403180620a7c618904b1f1e425462d4031803a30c47c78e37092a2e9a014c079006202d406580288063071c0304029867606dc030401781ae3c5c22785f2802b33c401e801700b2007400a80310b4a152c7ca83c31ee202c480684a909420e3407c841f080e00a40da40318b4a00540248059003a34cc62d82ab02c2046403340159a1a016400a8c5b1a3200746998e3f209a38c200ac031000204ac029801500b900c6095805300b200c4686812b00a6010c62d801d174234645fb82231a65010e6988045008216940214045808a30c2033c01d02b604cc120818b00bf38dc5d0405d97ee34c45b68e8b186101660098c84802b00042d280410112114c224852300f60052021c043095a06ac291807d002901161288e3903dd00f600981108063004c0064017802e3f5c00d40178b563f1400b401b8026073a00bc0e50027002401880130036005c2a69085058634c200bc00b17ee005c6974039853204a201ac4a904a5005e0188213002e07e414f816903b100c60098cf0802f002400d80138016004c00b8039006208cc83b8009024d00c6018805f001643c41de8d3117ee34bc7db8d0c806300140048039002e16c4882801300163f1c02f8045006a00f40ac8030808b005c0058044806b39b42d89105006a0164113825680b3150c19d8f750b3a159c6d2863702760e6c06b851b1d2900f65fb8d31007a125c6318fb7124100c66a08f6b006100e600b82050071011673682c91ef500e6665803903b100d615f82631b4d005e00b85a7006a08cc7fd8e891a2e090415d82b1006e07b402240378466345c74485a70102072c322851d0a11005e01a81d9031a151c01b90c71e6e068402c8227002e3cba01bc013006a07640c68547006e017c005849907fe2fdc2098d2e80b30a0c0944037858a05aa01acccb001200e40028035077a00dc02f803500b2004c8788d3d1a2a104c112405980be00d4878806700ba02942a58d31177e03ec0d390e71c8a176483a8ba904f6093c0bb805916cd019e2a5803d09223e540338d1317724224615406784023c0a01ed057050e344201acccb006a00e61198d17053e3a24120816102de00f201acd19006a017c01b80671a7a125429b81da806b002402f80350016342c5f98d1d1f6e104c68f83fd03d616b421d8c2d02163fcc7dc826900722eea01ac00b17ee004c00580671a2234f45d2849501ea376c20080271f1e2f0c21c817b006a34c47f98fb904d200e611380390c1611ea033c4131bb634ca02fc0131a4500c65eb8c41187a3edc61f40138b66002400980510062) (q (ReplayFast.packedGroup 6 0xc640188140802300ac00980110046006414f800903a20b3c0cb8129003a2efc0228047007e33da00cc00b00460044002800906d200cc00c80430006004c1048d33008200da00cc023002200140048039032e04a40a1801d177e01140238b75174e042400c83a507560d447518d0c808f03d401e40458006004c67782391a55010e015800303a603ac04684db04ba444a00ec005003a004c001804319de34ac61782a71d5208ec29e8d28808734cc020cc31092a3e3c01ec1471a1900e6004800b1ef500ce1978f7a8047008c01983690012008c236800b1eea04a40a782b3009614a40758e67020a15ac8698566804711b4092822d0046399419d402384c23184011403783aa33ba01ac0a9002500ae0ad8013805614c46978ccb210a004a015c02b1995004e00980218006348a009c035002634c46788ccb0a9a000c6658087049600c401081bf1a1a10e43244013806e34c4665808700ce004c6428035007a34341de80a7007205cc06a403d9996021c0098c85007a010466580e1010d0106665808700ce00d45db8cf701ea33b201ec0ad199500de6658087006a00dc698815519e100de665808700ce00dc6868d6f1a3e2f1407a8d3e806f000c66580870026321401a80a7006e00e401881da807300d4665808719da036c5b44037806a05cc67a4035800600d4044803d199500d60498cca8067098415e81fe805f08cc68b85a71d12002403f8095009e431404082ef006600dc2a781dc803f04ac0438bb3015211cc5e3401b87b6050c7a381a100b639ac00c4007853e00440364003800e000c00d400784e6007c2d28255000d007e00181d88037006c65440038006007c02e85b321d632a2011c2bd0115007600581230071000e0018cf1003e007429c809e802b01246424003809233c40018015195201d400e8c9920fa326a001c003008a029400f804501c206f4011801d8a8616bc00e852b00263a9a00ec011000609cc00e8c5b18de31d403a806f1911007600e80a0801b06cc0e0833a800f34640098007033a32a2003c00900160034003802f0006316c665801320720a9401f8035195500fe29c802c806b05e45d0402f800632f46798beb173602e4628400d801600240068049005e08dc2d28335000a026487285cb1cce17340818035039603aa01ac0410b4a003402182290a4615042cd8035033208f201ac00d0452001c0058011007e00d2021c453095a102a01fc00306620cd41678f7a806b004c0ce8011000e32ec0018035048232846e18ca4806b001400590af0019001e0068007011e0122003c273000d0036006803f00a2007c02e815d008e00d47448009000a08cc048824117222d647ff8ca718362f84737829f087e38b40214035807e007c02e8035195100fe678801f007e14e4081809e807f012401f404399563f5c657403f803e3214139803f00863f5c0e68ca88087010c00e89428087010c2978c331a7209246e140439976057c655403f8052328a01ac5390156071481d8e5b1e9a003407f826101910036006801f8006332a006cc5b003e003401a819d1e9a396c08182410012010c001803e808703fc027403f830600fc6e18ba71c5a34e201fccf719e60a145cd40358092003200fc00d002616940018047003e00fc6598c67179230ec66a807d020604341558005009a0b540058b7701a200d4600403f803e00340018047008614e4081804d035e2efc02b803f19b2039c627403f800a002c0238057000606bc16a803f005a314a01fc5a501a2011c029803e80af011c6154053808e04343f480c116cd00fe5ea803f1809010e00f800d008e004c658401f803e010c2d280b3177d010e2d2800d0026000c6598bb518ce3084081810d000a013416a800b19be2d740688cc117ce0aa401ac0c10fd1007e0068013003e2efc09a8cb318ce14e4152802d9c66058a00fc00d0026007c625800302060134628401f8b4a00340098003003e32cc0818005009a0b540058b6501a22efc6138cff17da03040868dae803f000c00f8103009a2efc828849b19ed007e0068013026a2ec2006cc5b001a02ac11f801f005a00a45d88135196500b68658c84803f08fc00680ab190a316c00f80ab190a16940018bbf1942000c021802d01663082016c00302fe015c0788cdc801b09cc00640158006017c636400d990a003462d801f002a306c6519039054a05d47548cab00ea32ba00ac0470052038400a802d186e01d4619402d805240e4124802c803f000c64f8cbd023e307a006c01f000f32a40328003806a30c40018007177e06fc2a68f41007a09c4043801300c604840304007801a000c2d980b3047d000e01e85a5001a08fc0598bbf0a9a33c4015805317ee000c00381bf052d014e7d4829f1f1500d68878087005600740068047006a16cc0f48c5b1a1a34c469980f11c822efc0d081ee806b021c01a8eed19e100d610480870056046c791813320d609048618cf480570164043400d814633c468c80350aa6021c00985b3013a024c0c88053030e00ac038800c814734642a9803d020212d4043827f04b634cc62d907f1a61015e00e805704f233a466f83ab045500f601e80868127006c043408b84c2081a043c195195101ee0028b6c80c3067c030402b8aa641140154017802e033a021c1f10085014e2a6805280e31474038406f9d06) (ReplayFast.packedGroup 4 0x4c01d8006803b004c00383691a7200245d381790706389c747801e800b009400e8007000a343413a803500450016002808502a62db2002c007000a00845b9826f16e90066642801500220064012c01d19e1006600c8c85002a00440128c311d0a34c2012c0130a7a30c4016829f054a316c012813f02863d141a88027080239bc24881f3010603ba013c43308760d346864025800e030412080af0876343484a81f480472dd4010c145002500760098021000e00745fc803b17fe009c0048b82803b008400e800500fe008c7478d0d040238ac697807f009e396a011c07f000e2efc0118d0d028e0a2c001853f00fe11b404b809b1eee01e43238d3c804708043f340218006004c0038d2500122e7c02a820a803b023c0ec40079a32001c01781d8800f33c468c8009002634b45d0820f031238b4699800718b500360068ff705f60bbc0754011802a004400980771a1a008468c854501f60074698853d1b42027a00eccf100fe34c200cc07b190900466428015002200646d0802118b6125c6b28d0d1ade34c200cc003002200646918d3318b6000c0098369093238c40d0813d024a04e40a08265007a3e3c61840198022002c004802b0006060c1b48499003231645fa8d67173d006601581831742004c0128c5a8023000c00c8011062e))) (q (ReplayFast.packedGroup 2 0x440038019000a003c0048d0d03b20034698853d010a09b42d08151002e02d2006c0131a5a10e401d8de91a6500260028025006a00740108025000a001c01a801d06d200245d1800d003e006c1208d9d1c2e34d2006c0071aca3174004853f000a003c6c380691e9201cc09b80ed001a124482b8d348043) (q (ReplayFast.packedGroup 1 0x2db2003c013000e000c00281b903e6046c09940098026001c002821d0005001e0028029002500166548273022a000e642800b0006348c5fb8c85002a) (ReplayFast.packedGroup 0 0x300022e8400380088007004c002800300d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20474 : (runProg 6 (evenMask 217) (s20474,get4 s20474 0) p20474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h52 h66 h79 h98 h116 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u32 := Z1625
  have u96 := Z1626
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
  have u55 := (R u119 Z2787 119)
  have u16 := (R (R (R (R Z6545 u34 34) u52 52) u98 98) u116 116)
  have u80 := (R (R (R (R Z6546 u34 34) u52 52) u98 98) u116 116)
  have u64 := (R (R (R (R Z6547 u34 34) u52 52) u98 98) u116 116)
  have u128 := (R (R (R (R Z6548 u34 34) u52 52) u98 98) u116 116)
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
  have u153 := (R Z3559 u200 200)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u182 := (R Z3810 u194 194)
  have u187 := (R Z3852 u196 196)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s20474 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z4945,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R Z1302 u81 81),Z5439,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7257,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z404 u80 80),(R Z5061 u79 79),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u32 Z1424 32),Z5588,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2274 112),(R (R Z7522 u34 34) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3452⟩,⟨⟨Z704,Z5166,Z704,Z704⟩,⟨Z1572,Z5732,Z1572,Z1572⟩,⟨(R u112 Z2429 112),(R (R Z7712 u52 52) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3830⟩,⟨⟨Z1119,Z5339,Z1119,Z1119⟩,⟨Z1933,(R (R Z6872 u52 52) u116 116),Z1933,Z1933⟩,(R u119 Z2830 119),Z4805⟩⟩,⟨⟨⟨(R u66 Z180 66),Z4968,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨Z1329,Z5459,Z1329,Z1329⟩,⟨Z2166,Z7335,Z2166,Z2166⟩,Z3155⟩,⟨⟨Z504,Z5091,Z504,Z504⟩,⟨Z1471,Z5616,Z1471,Z1471⟩,⟨Z2326,(R (R Z7572 u52 52) u116 116),Z2326,Z2326⟩,Z3533⟩,⟨⟨Z920,(R Z5208 u79 79),Z920,Z920⟩,⟨(R u96 Z1607 96),Z5777,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2481 112),(R (R Z7747 u34 34) u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3880⟩,⟨⟨Z1148,Z5364,Z1148,Z1148⟩,⟨(R Z1975 u98 98),(R (R (R (R Z6995 u34 34) u52 52) u98 98) u116 116),(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R u113 Z2921 113),Z4837⟩⟩,⟨⟨⟨(R u66 Z285 66),Z4993,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨Z1360,Z5482,Z1360,Z1360⟩,⟨Z2210,Z7375,Z2210,Z2210⟩,(R Z3206 u128 128)⟩,⟨⟨Z567,Z5116,Z567,Z567⟩,⟨Z1507,Z5653,Z1507,Z1507⟩,⟨Z2345,Z7635,Z2345,Z2345⟩,Z3653⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R Z5256 u79 79),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R Z6725 u52 52) u116 116),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R (R Z7770 u52 52) u116 116),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z4745⟩,⟨⟨Z1191,Z5389,Z1191,Z1191⟩,⟨Z2018,(R (R Z7132 u34 34) u98 98),Z2018,Z2018⟩,Z2984,Z4887⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),Z5022,(R (R (R Z347 u67 67) u69 69) u79 79),(R (R (R Z347 u67 67) u69 69) u79 79)⟩,⟨Z1397,Z5530,Z1397,Z1397⟩,⟨Z2239,(R (R Z7452 u34 34) u98 98),Z2239,Z2239⟩,Z3333⟩,⟨⟨Z634,Z5139,Z634,Z634⟩,⟨(R u32 Z1523 32),Z5686,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2387 112),(R (R Z7667 u52 52) u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3719⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5316,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R Z1865 u98 98) u116 116),Z6827,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,Z2774,Z4784⟩,⟨⟨(R u96 Z1235 96),Z5413,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2048 48),(R (R Z7217 u34 34) u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3029,Z4919⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z4952,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1307,Z5444,Z1307,Z1307⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z7266 u52 52) u116 116),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3121⟩,⟨⟨Z472,(R Z5072 u79 79),Z472,Z472⟩,⟨(R u32 Z1432 32),Z5598,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2281 112),(R (R Z7529 u34 34) u98 98),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3458⟩,⟨⟨(R Z721 u80 80),Z5172,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u32 Z1576 32),Z5742,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2435 112),(R (R Z7721 u52 52) u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3859⟩,⟨⟨Z1125,Z5344,Z1125,Z1125⟩,⟨(R Z1950 u34 34),Z6946,(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R u119 Z2836 119),Z4809⟩⟩,⟨⟨⟨Z187,Z4972,Z187,Z187⟩,⟨Z1336,Z5466,Z1336,Z1336⟩,⟨(R Z2184 u98 98),(R (R Z7347 u52 52) u116 116),(R Z2184 u98 98),(R Z2184 u98 98)⟩,(R Z3179 u64 64)⟩,⟨⟨Z519,Z5095,Z519,Z519⟩,⟨Z1485,Z5620,Z1485,Z1485⟩,⟨Z2332,(R (R (R (R Z7591 u34 34) u52 52) u98 98) u116 116),Z2332,Z2332⟩,Z3569⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z5214 u79 79),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1633 32),Z5802,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2515 113),(R (R Z7752 u34 34) u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3884⟩,⟨⟨(R Z1172 u55 55),Z5373,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1988,(R (R Z7003 u52 52) u116 116),Z1988,Z1988⟩,(R u113 Z2930 113),Z4852⟩⟩,⟨⟨⟨(R u66 Z291 66),Z5000,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1374,Z5489,Z1374,Z1374⟩,⟨Z2219,(R (R Z7387 u52 52) u116 116),Z2219,Z2219⟩,Z3211⟩,⟨⟨(R Z591 u16 16),Z5120,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1511,Z5658,Z1511,Z1511⟩,⟨(R u48 Z2352 48),(R (R Z7645 u34 34) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3672⟩,⟨⟨Z997,(R Z5273 u79 79),Z997,Z997⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z6758 u52 52) u116 116),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R (R Z7797 u52 52) u116 116),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z4755⟩,⟨⟨Z1201,Z5393,Z1201,Z1201⟩,⟨(R u119 Z2022 119),Z7137,(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R Z2993 u114 114),(R Z4904 u79 79)⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),Z5030,(R (R (R Z352 u67 67) u69 69) u79 79),(R (R (R Z352 u67 67) u69 69) u79 79)⟩,⟨Z1402,Z5542,Z1402,Z1402⟩,⟨(R u48 Z2243 48),(R (R Z7474 u52 52) u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3393⟩,⟨⟨Z654,Z5147,Z654,Z654⟩,⟨(R u32 Z1534 32),Z5693,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2401,Z7687,Z2401,Z2401⟩,Z3741⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5320,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1871,(R (R Z6840 u34 34) u98 98),Z1871,Z1871⟩,(R Z2783 u114 114),Z4790⟩,⟨⟨(R u96 Z1242 96),Z5422,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2064 112),(R (R Z7232 u52 52) u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3034,(R Z4926 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z158,Z4957,Z158,Z158⟩,⟨Z1316,Z5448,Z1316,Z1316⟩,⟨Z2143,(R (R Z7278 u52 52) u116 116),Z2143,Z2143⟩,Z3135⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5079,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1446 96),Z5602,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2295,Z7545,Z2295,Z2295⟩,Z3464⟩,⟨⟨(R Z748 u16 16),Z5181,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u32 Z1580 32),Z5761,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2462 48),(R (R Z7738 u34 34) u98 98),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3863⟩,⟨⟨Z1131,Z5351,Z1131,Z1131⟩,⟨Z1959,(R (R Z6961 u34 34) u98 98),Z1959,Z1959⟩,Z2840,Z4816⟩⟩,⟨⟨⟨Z262,Z4982,Z262,Z262⟩,⟨Z1341,Z5470,Z1341,Z1341⟩,⟨(R Z2188 u98 98),(R (R (R (R Z7356 u34 34) u52 52) u98 98) u116 116),(R Z2188 u98 98),(R Z2188 u98 98)⟩,(R Z3184 u64 64)⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5102,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1497,Z5627,Z1497,Z1497⟩,⟨Z2337,(R (R Z7599 u52 52) u116 116),Z2337,Z2337⟩,Z3591⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R Z5233 u79 79),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1644 96),Z5818,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R (R (R Z7757 u34 34) u52 52) u98 98) u116 116),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,(R Z4734 u79 79)⟩,⟨⟨(R u119 Z1178 119),Z5377,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z2004,(R (R Z7101 u52 52) u116 116),Z2004,Z2004⟩,(R u113 Z2937 113),Z4862⟩⟩,⟨⟨⟨Z308,Z5012,Z308,Z308⟩,⟨Z1380,Z5498,Z1380,Z1380⟩,⟨Z2226,(R (R Z7434 u34 34) u98 98),Z2226,Z2226⟩,(R (R Z3236 u55 55) u64 64)⟩,⟨⟨(R Z613 u80 80),Z5127,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1515,Z5667,Z1515,Z1515⟩,⟨(R u48 Z2363 48),(R (R Z7650 u34 34) u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3684⟩,⟨⟨Z1017,(R Z5292 u79 79),Z1017,Z1017⟩,⟨Z1818,Z6794,Z1818,Z1818⟩,⟨(R u113 Z2725 113),(R (R Z7818 u52 52) u116 116),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4760⟩,⟨⟨(R u32 Z1210 32),Z5398,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2032 48),(R (R Z7160 u52 52) u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2999,Z4908⟩⟩,⟨⟨⟨Z357,Z5038,Z357,Z357⟩,⟨Z1408,Z5550,Z1408,Z1408⟩,⟨(R u48 Z2253 48),(R (R Z7495 u52 52) u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3399⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5153,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1548 96),Z5707,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2405 48),(R (R (R (R Z7691 u34 34) u52 52) u98 98) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3761⟩,⟨⟨Z1098,Z5327,Z1098,Z1098⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z6845 u34 34) u98 98),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,(R u119 Z2818 119),Z4794⟩,⟨⟨Z1254,Z5431,Z1254,Z1254⟩,⟨(R u112 Z2071 112),(R (R Z7242 u52 52) u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3046,(R Z4935 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z4961,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1324,Z5455,Z1324,Z1324⟩,⟨(R Z2158 u34 34),(R (R Z7297 u34 34) u98 98),(R Z2158 u34 34),(R Z2158 u34 34)⟩,Z3141⟩,⟨⟨(R u66 Z500 66),Z5083,(R u66 Z500 66),(R u66 Z500 66)⟩,⟨(R u96 Z1456 96),Z5609,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2314,(R (R Z7555 u52 52) u116 116),Z2314,Z2314⟩,Z3512⟩,⟨⟨(R u50 Z896 50),(R Z5196 u79 79),(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u96 Z1600 96),Z5770,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2473 112),(R (R (R (R Z7742 u34 34) u52 52) u98 98) u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3876⟩,⟨⟨Z1140,Z5356,Z1140,Z1140⟩,⟨(R Z1971 u98 98),Z6974,(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R (R Z2866 u52 52) u64 64),Z4830⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z4986,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1352,Z5475,Z1352,Z1352⟩,⟨Z2203,(R (R Z7361 u34 34) u98 98),Z2203,Z2203⟩,Z3193⟩,⟨⟨(R (R Z561 u73 73) u79 79),Z5109,(R (R Z561 u73 73) u79 79),(R (R Z561 u73 73) u79 79)⟩,⟨Z1502,Z5637,Z1502,Z1502⟩,⟨Z2341,(R (R Z7621 u52 52) u116 116),Z2341,Z2341⟩,Z3617⟩,⟨⟨Z971,(R Z5242 u79 79),Z971,Z971⟩,⟨(R u96 Z1652 96),Z5842,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R (R Z7762 u34 34) u98 98),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z4738⟩,⟨⟨(R u119 Z1187 119),Z5382,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z2010,(R (R Z7128 u34 34) u98 98),Z2010,Z2010⟩,Z2965,Z4875⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5017,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1388,Z5513,Z1388,Z1388⟩,⟨Z2231,(R (R Z7446 u34 34) u98 98),Z2231,Z2231⟩,(R u119 Z3251 119)⟩,⟨⟨Z618,Z5132,Z618,Z618⟩,⟨Z1519,Z5674,Z1519,Z1519⟩,⟨(R u112 Z2377 112),Z7659,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3708⟩,⟨⟨(R Z1041 u116 116),(R Z5312 u79 79),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1843 u52 52),(R (R Z6808 u34 34) u98 98),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u50 Z2753 50),(R (R Z7842 u52 52) u116 116),(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z4767⟩,⟨⟨(R u32 Z1219 32),Z5404,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2041 48),(R (R Z7192 u34 34) u98 98),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z4913⟩⟩,⟨⟨⟨Z380,Z5046,Z380,Z380⟩,⟨(R u32 Z1414 32),Z5566,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2260 48),Z7504,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3436⟩,⟨⟨(R Z692 u16 16),Z5158,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u96 Z1558 96),Z5718,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2409 48),(R (R Z7699 u52 52) u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3782⟩,⟨⟨Z1105,Z5332,Z1105,Z1105⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z6850 u52 52) u116 116),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u119 Z2822 119),Z4800⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5435,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2083,(R (R Z7252 u34 34) u98 98),Z2083,Z2083⟩,(R (R Z3077 u52 52) u64 64),Z4940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4946,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5440,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2110,(R (R Z7259 u52 52) u116 116),Z2110,Z2110⟩,(R (R Z3103 u116 116) u128 128)⟩,⟨⟨(R Z405 u80 80),(R Z5066 u79 79),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u32 Z1425 32),Z5589,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2275 112),(R (R Z7524 u34 34) u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3454⟩,⟨⟨Z706,Z5167,Z706,Z706⟩,⟨(R u32 Z1573 32),Z5733,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2430 112),Z7716,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3831⟩,⟨⟨Z1121,Z5340,Z1121,Z1121⟩,⟨Z1934,(R (R Z6907 u34 34) u98 98),Z1934,Z1934⟩,(R u119 Z2833 119),Z4806⟩⟩,⟨⟨⟨Z184,Z4969,Z184,Z184⟩,⟨Z1330,Z5463,Z1330,Z1330⟩,⟨Z2168,(R (R Z7337 u52 52) u116 116),Z2168,Z2168⟩,Z3156⟩,⟨⟨(R Z508 u73 73),Z5092,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1477,Z5617,Z1477,Z1477⟩,⟨Z2327,(R (R Z7578 u34 34) u98 98),Z2327,Z2327⟩,Z3543⟩,⟨⟨(R u66 Z921 66),(R Z5209 u79 79),(R u66 Z921 66),(R u66 Z921 66)⟩,⟨(R u32 Z1627 32),Z5796,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R (R (R Z7748 u34 34) u52 52) u98 98) u116 116),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R u112 (R Z2487 u80 80) 112) u128 128)⟩,Z3881⟩,⟨⟨Z1149,Z5365,Z1149,Z1149⟩,⟨(R Z1976 u98 98),(R (R Z6996 u34 34) u98 98),(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R u113 Z2924 113),Z4847⟩⟩,⟨⟨⟨(R u66 Z286 66),Z4994,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨Z1362,Z5483,Z1362,Z1362⟩,⟨Z2212,(R (R Z7377 u52 52) u116 116),Z2212,Z2212⟩,(R Z3207 u128 128)⟩,⟨⟨Z579,Z5117,Z579,Z579⟩,⟨Z1508,Z5654,Z1508,Z1508⟩,⟨Z2348,(R (R Z7637 u52 52) u116 116),Z2348,Z2348⟩,Z3654⟩,⟨⟨Z989,(R Z5269 u79 79),Z989,Z989⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R Z6742 u52 52) u116 116),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2712 113),Z7775,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4749⟩,⟨⟨(R u119 Z1192 119),Z5390,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2019 119),(R (R Z7134 u34 34) u98 98),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z2985,Z4888⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u79 79),Z5023,(R (R (R Z348 u67 67) u69 69) u79 79),(R (R (R Z348 u67 67) u69 69) u79 79)⟩,⟨Z1398,Z5531,Z1398,Z1398⟩,⟨Z2240,(R (R Z7455 u52 52) u116 116),Z2240,Z2240⟩,Z3335⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5140,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1530 32),Z5687,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2388 112),(R (R Z7673 u52 52) u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3733⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5317,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R Z1866 u98 98),Z6830,(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z2775,Z4785⟩,⟨⟨(R u96 Z1236 96),Z5418,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2050 48),(R (R Z7221 u52 52) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3030,Z4920⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4953,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1310,Z5445,Z1310,Z1310⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z7272 u52 52) u116 116),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨Z475,Z5073,Z475,Z475⟩,⟨(R u96 Z1440 96),Z5599,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2285 112),Z7538,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3460⟩,⟨⟨(R Z723 u80 80),Z5173,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u32 Z1577 32),Z5746,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2456 48),(R (R Z7733 u34 34) u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3860⟩,⟨⟨Z1126,Z5345,Z1126,Z1126⟩,⟨Z1953,Z6951,Z1953,Z1953⟩,(R u119 Z2837 119),Z4810⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4978,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1337,Z5467,Z1337,Z1337⟩,⟨Z2185,(R (R Z7353 u34 34) u98 98),Z2185,Z2185⟩,(R Z3180 u64 64)⟩,⟨⟨Z522,Z5096,Z522,Z522⟩,⟨Z1486,Z5624,Z1486,Z1486⟩,⟨Z2333,(R (R Z7592 u34 34) u98 98),Z2333,Z2333⟩,Z3572⟩,⟨⟨Z936,(R Z5215 u79 79),Z936,Z936⟩,⟨(R u32 Z1636 32),Z5806,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R Z7753 u34 34) u98 98),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3885⟩,⟨⟨(R Z1173 u55 55),Z5374,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1990,Z7009,Z1990,Z1990⟩,(R u113 Z2933 113),Z4854⟩⟩,⟨⟨⟨Z293,Z5001,Z293,Z293⟩,⟨Z1375,Z5493,Z1375,Z1375⟩,⟨Z2223,(R (R Z7413 u34 34) u98 98),Z2223,Z2223⟩,Z3223⟩,⟨⟨Z599,Z5121,Z599,Z599⟩,⟨Z1512,Z5662,Z1512,Z1512⟩,⟨(R u48 Z2359 48),(R (R (R (R Z7646 u34 34) u52 52) u98 98) u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3675⟩,⟨⟨Z1010,(R Z5275 u79 79),Z1010,Z1010⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R Z6773 u52 52) u116 116),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R (R Z7803 u52 52) u116 116),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z4757⟩,⟨⟨(R u32 Z1203 32),Z5395,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u119 Z2023 119),(R (R Z7146 u52 52) u116 116),(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R Z2994 u114 114),Z4905⟩⟩,⟨⟨⟨Z353,Z5032,Z353,Z353⟩,⟨Z1403,Z5543,Z1403,Z1403⟩,⟨(R u48 Z2247 48),Z7487,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3394⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u79 79),Z5149,(R (R (R Z665 u69 69) u73 73) u79 79),(R (R (R Z665 u69 69) u73 73) u79 79)⟩,⟨(R u32 Z1535 32),Z5697,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2402 48),(R (R Z7688 u34 34) u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3758⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5321,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1873,(R (R Z6841 u34 34) u98 98),Z1873,Z1873⟩,(R Z2785 u114 114),Z4791⟩,⟨⟨(R u96 Z1244 96),Z5423,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2065 112),(R (R Z7238 u34 34) u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3035,(R Z4927 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z159,Z4958,Z159,Z159⟩,⟨Z1317,Z5449,Z1317,Z1317⟩,⟨Z2146,(R (R Z7280 u52 52) u116 116),Z2146,Z2146⟩,Z3137⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5080,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1450 96),Z5603,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2308,Z7550,Z2308,Z2308⟩,Z3465⟩,⟨⟨(R Z749 u16 16),Z5182,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u32 Z1581 32),Z5764,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2465 48),(R (R Z7739 u34 34) u98 98),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3873⟩,⟨⟨Z1134,Z5352,Z1134,Z1134⟩,⟨Z1960,Z6963,Z1960,Z1960⟩,(R (R (R Z2861 u52 52) u55 55) u64 64),Z4819⟩⟩,⟨⟨⟨Z263,Z4983,Z263,Z263⟩,⟨Z1342,Z5472,Z1342,Z1342⟩,⟨Z2189,(R (R Z7357 u34 34) u98 98),Z2189,Z2189⟩,Z3189⟩,⟨⟨Z548,Z5105,Z548,Z548⟩,⟨Z1498,Z5631,Z1498,Z1498⟩,⟨Z2338,(R (R Z7606 u52 52) u116 116),Z2338,Z2338⟩,Z3614⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R Z5236 u79 79),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1645 96),Z5822,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R u50 (R Z2548 u34 34) 50) u52 52),(R (R (R (R Z7758 u34 34) u52 52) u98 98) u116 116),(R (R u50 (R Z2548 u34 34) 50) u52 52),(R (R u50 (R Z2548 u34 34) 50) u52 52)⟩,Z4735⟩,⟨⟨Z1180,Z5378,Z1180,Z1180⟩,⟨(R u119 Z2006 119),(R (R Z7108 u34 34) u98 98),(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R u113 Z2939 113),Z4864⟩⟩,⟨⟨⟨Z309,Z5013,Z309,Z309⟩,⟨Z1382,Z5502,Z1382,Z1382⟩,⟨Z2228,Z7435,Z2228,Z2228⟩,(R u119 Z3248 119)⟩,⟨⟨(R Z614 u80 80),Z5128,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1516,Z5670,Z1516,Z1516⟩,⟨(R u48 Z2364 48),(R (R Z7651 u34 34) u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3686⟩,⟨⟨Z1018,(R Z5296 u79 79),Z1018,Z1018⟩,⟨Z1825,(R (R Z6796 u34 34) u98 98),Z1825,Z1825⟩,⟨(R u113 Z2726 113),(R (R Z7820 u52 52) u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4761⟩,⟨⟨(R u32 Z1212 32),Z5401,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2035 48),(R (R Z7178 u34 34) u98 98),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3005,Z4909⟩⟩,⟨⟨⟨(R Z377 u16 16),Z5041,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1409,Z5552,Z1409,Z1409⟩,⟨(R u48 Z2254 48),Z7501,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3432⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u79 79),Z5155,(R (R (R Z670 u69 69) u73 73) u79 79),(R (R (R Z670 u69 69) u73 73) u79 79)⟩,⟨(R u96 Z1549 96),Z5711,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2406 48),(R (R Z7692 u34 34) u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3762⟩,⟨⟨Z1101,Z5328,Z1101,Z1101⟩,⟨Z1899,(R (R Z6846 u34 34) u98 98),Z1899,Z1899⟩,(R u119 Z2819 119),Z4797⟩,⟨⟨Z1255,Z5432,Z1255,Z1255⟩,⟨(R u112 Z2073 112),(R (R Z7249 u34 34) u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3049,Z4937⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z4965,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1325,Z5456,Z1325,Z1325⟩,⟨Z2159,(R (R Z7322 u34 34) u98 98),Z2159,Z2159⟩,Z3152⟩,⟨⟨Z501,Z5086,Z501,Z501⟩,⟨(R u96 Z1457 96),Z5610,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2315,(R (R Z7556 u52 52) u116 116),Z2315,Z2315⟩,Z3515⟩,⟨⟨(R u50 Z898 50),(R Z5199 u79 79),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1602 96),Z5772,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2474 112),(R (R Z7743 u34 34) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3877⟩,⟨⟨Z1141,Z5357,Z1141,Z1141⟩,⟨(R Z1972 u98 98),(R (R Z6982 u34 34) u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R u119 Z2869 119),Z4831⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4990,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1353,Z5476,Z1353,Z1353⟩,⟨Z2204,Z7362,Z2204,Z2204⟩,Z3201⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5113,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1503,Z5638,Z1503,Z1503⟩,⟨Z2342,(R (R Z7622 u52 52) u116 116),Z2342,Z2342⟩,Z3618⟩,⟨⟨(R Z984 u81 81),(R Z5248 u79 79),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5846,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u113 Z2615 113),(R (R Z7766 u34 34) u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4741⟩,⟨⟨Z1188,Z5383,Z1188,Z1188⟩,⟨(R u119 Z2013 119),(R (R Z7129 u34 34) u98 98),(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R u50 Z2966 50),Z4876⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5019,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1389,Z5514,Z1389,Z1389⟩,⟨Z2235,(R (R (R (R Z7447 u34 34) u52 52) u98 98) u116 116),Z2235,Z2235⟩,(R u119 Z3252 119)⟩,⟨⟨Z621,Z5136,Z621,Z621⟩,⟨(R u32 Z1520 32),Z5675,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2378 112),(R (R Z7661 u52 52) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3710⟩,⟨⟨Z1042,Z5313,Z1042,Z1042⟩,⟨(R (R Z1844 u34 34) u52 52),(R (R Z6819 u34 34) u98 98),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,(R (R Z2758 u53 53) u182 182),(R Z4774 u79 79)⟩,⟨⟨(R u32 Z1221 32),Z5406,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2044 48),(R (R Z7205 u34 34) u98 98),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z4914⟩⟩,⟨⟨⟨Z383,Z5052,Z383,Z383⟩,⟨(R u32 Z1418 32),Z5567,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2261 48),(R (R Z7506 u52 52) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3437⟩,⟨⟨(R Z694 u16 16),Z5159,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u96 Z1559 96),Z5719,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2410 48),Z7704,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3783⟩,⟨⟨Z1112,Z5333,Z1112,Z1112⟩,⟨(R (R Z1923 u69 69) u97 97),Z6851,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u119 Z2823 119),Z4802⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5436,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2084,(R (R Z7254 u34 34) u98 98),Z2084,Z2084⟩,Z3081,Z4942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4948,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5442,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7264,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R (R Z3104 u116 116) u128 128)⟩,⟨⟨Z459,(R Z5067 u79 79),Z459,Z459⟩,⟨(R u32 Z1430 32),Z5591,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2279 112),(R (R (R (R Z7525 u34 34) u52 52) u98 98) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3455⟩,⟨⟨Z707,Z5170,Z707,Z707⟩,⟨(R u32 Z1574 32),Z5737,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2432 112),(R (R Z7718 u52 52) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3832⟩,⟨⟨Z1122,Z5342,Z1122,Z1122⟩,⟨(R Z1945 u34 34),(R (R Z6922 u34 34) u98 98),(R Z1945 u34 34),(R Z1945 u34 34)⟩,(R u119 Z2834 119),Z4807⟩⟩,⟨⟨⟨Z185,Z4970,Z185,Z185⟩,⟨Z1333,Z5464,Z1333,Z1333⟩,⟨Z2172,(R (R Z7343 u34 34) u98 98),Z2172,Z2172⟩,Z3157⟩,⟨⟨Z512,Z5093,Z512,Z512⟩,⟨Z1483,Z5618,Z1483,Z1483⟩,⟨Z2328,(R (R Z7582 u52 52) u116 116),Z2328,Z2328⟩,Z3564⟩,⟨⟨(R u66 Z923 66),(R Z5211 u79 79),(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R u32 Z1628 32),Z5797,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2511 113),(R (R Z7749 u34 34) u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3882⟩,⟨⟨Z1159,Z5366,Z1159,Z1159⟩,⟨Z1977,(R (R Z6998 u34 34) u98 98),Z1977,Z1977⟩,(R u113 Z2927 113),Z4850⟩⟩,⟨⟨⟨Z288,Z4995,Z288,Z288⟩,⟨Z1369,Z5487,Z1369,Z1369⟩,⟨Z2214,(R (R Z7383 u52 52) u116 116),Z2214,Z2214⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z588 u16 16),Z5118,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1509,Z5656,Z1509,Z1509⟩,⟨(R u48 Z2349 48),(R (R Z7643 u34 34) u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3656⟩,⟨⟨Z990,(R Z5270 u79 79),Z990,Z990⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z6750,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2713 113),(R (R Z7776 u52 52) u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4750⟩,⟨⟨(R u119 Z1193 119),Z5391,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2020 119),(R (R Z7135 u34 34) u98 98),(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z2988,Z4892⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5028,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1400,Z5535,Z1400,Z1400⟩,⟨Z2241,Z7460,Z2241,Z2241⟩,Z3337⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5141,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1531 32),Z5691,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2389 112),(R (R Z7675 u52 52) u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3735⟩,⟨⟨Z1083,Z5318,Z1083,Z1083⟩,⟨(R Z1869 u116 116),Z6831,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R Z2781 u114 114),Z4786⟩,⟨⟨(R u96 Z1238 96),Z5420,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),(R (R Z7228 u34 34) u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3031,(R Z4921 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u98 98),Z4955,(R (R u66 Z87 66) u98 98),(R (R u66 Z87 66) u98 98)⟩,⟨Z1313,Z5446,Z1313,Z1313⟩,⟨Z2136,Z7275,Z2136,Z2136⟩,Z3132⟩,⟨⟨Z478,Z5075,Z478,Z478⟩,⟨(R u96 Z1444 96),Z5600,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2286 112),Z7539,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3462⟩,⟨⟨Z735,Z5177,Z735,Z735⟩,⟨(R u32 Z1578 32),Z5754,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2457 48),(R (R (R (R Z7735 u34 34) u52 52) u98 98) u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3861⟩,⟨⟨Z1128,Z5346,Z1128,Z1128⟩,⟨Z1954,(R (R Z6953 u52 52) u116 116),Z1954,Z1954⟩,(R u119 Z2838 119),Z4812⟩⟩,⟨⟨⟨Z247,Z4980,Z247,Z247⟩,⟨Z1338,Z5468,Z1338,Z1338⟩,⟨(R Z2186 u98 98),(R (R Z7354 u34 34) u98 98),(R Z2186 u98 98),(R Z2186 u98 98)⟩,(R Z3181 u64 64)⟩,⟨⟨Z531,Z5097,Z531,Z531⟩,⟨Z1489,Z5625,Z1489,Z1489⟩,⟨Z2334,(R (R Z7594 u34 34) u98 98),Z2334,Z2334⟩,Z3575⟩,⟨⟨Z941,(R Z5217 u79 79),Z941,Z941⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),Z5810,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R (R (R (R Z7754 u34 34) u52 52) u98 98) u116 116),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3886⟩,⟨⟨Z1175,Z5375,Z1175,Z1175⟩,⟨(R Z1998 u55 55),Z7011,(R Z1998 u55 55),(R Z1998 u55 55)⟩,(R u113 Z2934 113),Z4860⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5002,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1376,Z5494,Z1376,Z1376⟩,⟨Z2224,(R (R Z7424 u34 34) u98 98),Z2224,Z2224⟩,(R Z3234 u64 64)⟩,⟨⟨Z605,Z5122,Z605,Z605⟩,⟨Z1513,Z5665,Z1513,Z1513⟩,⟨(R u48 Z2360 48),(R (R Z7647 u34 34) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3677⟩,⟨⟨(R Z1014 u52 52),(R Z5286 u79 79),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R Z6783 u34 34) u98 98),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u119 (R u113 Z2720 113) 119),(R (R Z7805 u52 52) u116 116),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,Z4758⟩,⟨⟨(R u32 Z1206 32),Z5396,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2025,(R (R Z7152 u52 52) u116 116),Z2025,Z2025⟩,(R Z2996 u114 114),Z4906⟩⟩,⟨⟨⟨Z354,Z5035,Z354,Z354⟩,⟨Z1406,Z5544,Z1406,Z1406⟩,⟨(R u48 Z2248 48),Z7489,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3395⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u79 79),Z5150,(R (R (R Z666 u69 69) u73 73) u79 79),(R (R (R Z666 u69 69) u73 73) u79 79)⟩,⟨(R u96 Z1546 96),Z5701,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2403 48),(R (R Z7689 u34 34) u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3759⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5322,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z6842 u34 34) u52 52) u98 98) u116 116),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,(R u119 Z2815 119),Z4792⟩,⟨⟨(R u96 Z1245 96),Z5424,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2067 112),Z7240,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3037,(R Z4929 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z160,Z4959,Z160,Z160⟩,⟨Z1321,Z5453,Z1321,Z1321⟩,⟨Z2152,(R (R Z7281 u52 52) u116 116),Z2152,Z2152⟩,Z3138⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5081,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1451 96),Z5607,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2312,Z7551,Z2312,Z2312⟩,Z3467⟩,⟨⟨Z883,Z5186,Z883,Z883⟩,⟨(R u32 Z1582 32),Z5767,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R Z7740 u34 34) u98 98),(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R u48 (R Z2471 u16 16) 48) u64 64)⟩,Z3874⟩,⟨⟨Z1137,Z5353,Z1137,Z1137⟩,⟨Z1966,Z6971,Z1966,Z1966⟩,(R (R Z2864 u55 55) u64 64),Z4828⟩⟩,⟨⟨⟨Z267,Z4984,Z267,Z267⟩,⟨Z1343,Z5473,Z1343,Z1343⟩,⟨Z2199,(R (R Z7359 u34 34) u98 98),Z2199,Z2199⟩,Z3191⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z5106,(R (R (R Z559 u67 67) u73 73) u79 79),(R (R (R Z559 u67 67) u73 73) u79 79)⟩,⟨Z1499,Z5632,Z1499,Z1499⟩,⟨Z2339,(R (R Z7618 u52 52) u116 116),Z2339,Z2339⟩,Z3615⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R Z5238 u79 79),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1648 96),Z5831,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R (R Z7760 u34 34) u98 98),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z4736⟩,⟨⟨(R u119 Z1181 119),Z5380,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2007,Z7110,Z2007,Z2007⟩,Z2946,Z4867⟩⟩,⟨⟨⟨Z310,Z5014,Z310,Z310⟩,⟨Z1383,Z5511,Z1383,Z1383⟩,⟨Z2229,(R (R Z7444 u34 34) u98 98),Z2229,Z2229⟩,Z3249⟩,⟨⟨(R Z616 u80 80),Z5129,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1517,Z5671,Z1517,Z1517⟩,⟨(R u112 Z2375 112),Z7652,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3688⟩,⟨⟨(R Z1037 u116 116),(R Z5301 u79 79),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1827,Z6797,Z1827,Z1827⟩,⟨Z2734,(R (R Z7834 u52 52) u116 116),Z2734,Z2734⟩,Z4762⟩,⟨⟨(R u32 Z1215 32),Z5402,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2038 48),Z7179,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3018,Z4911⟩⟩,⟨⟨⟨(R Z378 u16 16),Z5043,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1411,Z5558,Z1411,Z1411⟩,⟨(R u48 Z2255 48),(R (R Z7502 u34 34) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3433⟩,⟨⟨Z671,Z5156,Z671,Z671⟩,⟨(R u96 Z1556 96),Z5713,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2407 48),(R (R Z7695 u34 34) u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3763⟩,⟨⟨Z1102,Z5330,Z1102,Z1102⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z6847 u34 34) u98 98),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u119 Z2820 119),Z4798⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5433,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u112 Z2074 112),(R (R Z7250 u34 34) u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3051,Z4938⟩⟩⟩,⟨⟨⟨⟨(R u66 Z178 66),Z4966,(R u66 Z178 66),(R u66 Z178 66)⟩,⟨Z1327,Z5457,Z1327,Z1327⟩,⟨(R Z2162 u34 34),(R (R Z7326 u52 52) u116 116),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3153⟩,⟨⟨(R u66 Z502 66),Z5089,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨(R u96 Z1458 96),Z5611,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2318,Z7560,Z2318,Z2318⟩,Z3528⟩,⟨⟨(R u50 Z901 50),(R Z5201 u79 79),(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u96 Z1603 96),Z5773,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2477 112),(R (R Z7745 u34 34) u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3878⟩,⟨⟨Z1142,Z5362,Z1142,Z1142⟩,⟨(R Z1973 u98 98),(R (R Z6992 u34 34) u98 98),(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R u119 Z2870 119),Z4832⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4991,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1354,Z5480,Z1354,Z1354⟩,⟨Z2205,Z7370,Z2205,Z2205⟩,Z3202⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u79 79),Z5114,(R (R (R Z564 u67 67) u73 73) u79 79),(R (R (R Z564 u67 67) u73 73) u79 79)⟩,⟨Z1504,Z5642,Z1504,Z1504⟩,⟨Z2343,(R (R Z7633 u34 34) u98 98),Z2343,Z2343⟩,Z3619⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z5250 u79 79),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1765,Z5862,Z1765,Z1765⟩,⟨(R u113 Z2616 113),(R (R Z7767 u34 34) u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4743⟩,⟨⟨(R u119 Z1189 119),Z5384,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u119 Z2015 119),(R (R Z7130 u34 34) u98 98),(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z2973,Z4878⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5020,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1390,Z5516,Z1390,Z1390⟩,⟨Z2236,(R (R Z7448 u34 34) u98 98),Z2236,Z2236⟩,(R Z3260 u128 128)⟩,⟨⟨Z622,Z5137,Z622,Z622⟩,⟨(R u32 Z1521 32),Z5679,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2385 112),Z7665,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3713⟩,⟨⟨Z1044,Z5314,Z1044,Z1044⟩,⟨Z1851,Z6821,Z1851,Z1851⟩,Z2762,(R Z4777 u79 79)⟩,⟨⟨(R u96 Z1229 96),Z5407,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2045 48),Z7208,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3026,Z4915⟩⟩,⟨⟨⟨Z386,(R Z5058 u79 79),Z386,Z386⟩,⟨(R u32 Z1419 32),Z5571,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2269 112),Z7513,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3439⟩,⟨⟨(R Z695 u16 16),Z5160,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u96 Z1560 96),Z5724,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2411 48),(R (R Z7706 u52 52) u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3826⟩,⟨⟨Z1114,Z5334,Z1114,Z1114⟩,⟨Z1924,(R (R Z6857 u52 52) u116 116),Z1924,Z1924⟩,(R u119 Z2827 119),Z4803⟩,⟨⟨Z1281,Z5437,Z1281,Z1281⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R Z7255 u34 34) u98 98),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,(R (R Z3099 u116 116) u128 128),Z4943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z4951,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5443,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R (R Z2133 u73 73) u97 97),Z7265,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3105⟩,⟨⟨Z471,(R Z5071 u79 79),Z471,Z471⟩,⟨(R u32 Z1431 32),Z5597,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2280 112),(R (R Z7528 u34 34) u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3456⟩,⟨⟨(R Z720 u80 80),Z5171,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u32 Z1575 32),Z5738,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2433 112),(R (R Z7720 u52 52) u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3858⟩,⟨⟨Z1124,Z5343,Z1124,Z1124⟩,⟨Z1948,(R (R Z6936 u34 34) u98 98),Z1948,Z1948⟩,(R u119 Z2835 119),Z4808⟩⟩,⟨⟨⟨Z186,Z4971,Z186,Z186⟩,⟨Z1335,Z5465,Z1335,Z1335⟩,⟨(R Z2183 u98 98),Z7345,(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3168⟩,⟨⟨Z518,Z5094,Z518,Z518⟩,⟨Z1484,Z5619,Z1484,Z1484⟩,⟨Z2331,(R (R Z7588 u34 34) u98 98),Z2331,Z2331⟩,Z3566⟩,⟨⟨(R u66 Z926 66),(R Z5213 u79 79),(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R u32 Z1629 32),Z5801,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2512 113),(R (R Z7751 u34 34) u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3883⟩,⟨⟨Z1160,Z5372,Z1160,Z1160⟩,⟨Z1978,(R (R Z7000 u34 34) u98 98),Z1978,Z1978⟩,(R u113 Z2928 113),Z4851⟩⟩,⟨⟨⟨(R u66 Z290 66),Z4996,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1371,Z5488,Z1371,Z1371⟩,⟨Z2217,(R (R Z7386 u52 52) u116 116),Z2217,Z2217⟩,(R Z3210 u128 128)⟩,⟨⟨(R Z590 u16 16),Z5119,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1510,Z5657,Z1510,Z1510⟩,⟨(R u48 Z2350 48),(R (R Z7644 u34 34) u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3658⟩,⟨⟨Z992,(R Z5271 u79 79),Z992,Z992⟩,⟨(R Z1812 u97 97),Z6755,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2714 113),(R (R Z7785 u52 52) u116 116),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4752⟩,⟨⟨(R u119 Z1194 119),Z5392,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2021,(R (R Z7136 u34 34) u98 98),Z2021,Z2021⟩,Z2991,Z4897⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u79 79),Z5029,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,⟨Z1401,Z5537,Z1401,Z1401⟩,⟨Z2242,(R (R Z7462 u52 52) u116 116),Z2242,Z2242⟩,Z3339⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5143,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1533 32),Z5692,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2390 112),(R (R Z7676 u52 52) u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3739⟩,⟨⟨(R Z1090 u81 81),Z5319,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R Z1870 u98 98) u116 116),(R (R Z6839 u34 34) u98 98),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,(R Z2782 u114 114),Z4789⟩,⟨⟨(R u96 Z1241 96),Z5421,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),Z7230,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3033,(R Z4923 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z141,Z4956,Z141,Z141⟩,⟨Z1315,Z5447,Z1315,Z1315⟩,⟨Z2140,Z7277,Z2140,Z2140⟩,Z3134⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5078,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1445 96),Z5601,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2287 112),(R (R Z7540 u52 52) u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3463⟩,⟨⟨(R Z747 u16 16),Z5179,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u32 Z1579 32),Z5760,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2461 48),(R (R Z7736 u34 34) u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3862⟩,⟨⟨Z1130,Z5347,Z1130,Z1130⟩,⟨Z1958,Z6960,Z1958,Z1958⟩,(R u119 Z2839 119),Z4813⟩⟩,⟨⟨⟨Z261,Z4981,Z261,Z261⟩,⟨Z1340,Z5469,Z1340,Z1340⟩,⟨(R Z2187 u98 98),(R (R Z7355 u34 34) u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5101,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1490,Z5626,Z1490,Z1490⟩,⟨Z2335,(R (R Z7595 u34 34) u98 98),Z2335,Z2335⟩,Z3589⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),(R Z5225 u79 79),(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R u96 Z1643 96),Z5817,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R (R (R (R Z7756 u34 34) u52 52) u98 98) u116 116),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z4733⟩,⟨⟨Z1177,Z5376,Z1177,Z1177⟩,⟨(R Z2002 u55 55),(R (R Z7043 u34 34) u98 98),(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R u113 Z2936 113),Z4861⟩⟩,⟨⟨⟨Z300,Z5005,Z300,Z300⟩,⟨Z1378,Z5497,Z1378,Z1378⟩,⟨Z2225,Z7425,Z2225,Z2225⟩,(R (R Z3235 u55 55) u64 64)⟩,⟨⟨(R Z612 u80 80),Z5126,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1514,Z5666,Z1514,Z1514⟩,⟨(R u48 Z2361 48),(R (R Z7649 u34 34) u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3680⟩,⟨⟨Z1016,(R Z5290 u79 79),Z1016,Z1016⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z6787 u52 52) u116 116),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2724 113),(R (R Z7806 u52 52) u116 116),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4759⟩,⟨⟨(R u32 Z1209 32),Z5397,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2030,(R (R Z7158 u52 52) u116 116),Z2030,Z2030⟩,(R Z2997 u114 114),Z4907⟩⟩,⟨⟨⟨Z356,Z5036,Z356,Z356⟩,⟨Z1407,Z5547,Z1407,Z1407⟩,⟨(R u48 Z2249 48),(R (R Z7491 u34 34) u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3397⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z5151,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,⟨(R u96 Z1547 96),Z5703,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2404 48),(R (R Z7690 u34 34) u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3760⟩,⟨⟨Z1095,Z5326,Z1095,Z1095⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z6843 u34 34) u98 98),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,(R u119 Z2816 119),Z4793⟩,⟨⟨(R u96 Z1247 96),Z5430,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2070 112),Z7241,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3044,(R Z4931 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z161,Z4960,Z161,Z161⟩,⟨Z1322,Z5454,Z1322,Z1322⟩,⟨Z2155,(R (R Z7282 u52 52) u116 116),Z2155,Z2155⟩,Z3139⟩,⟨⟨Z497,Z5082,Z497,Z497⟩,⟨(R u96 Z1452 96),Z5608,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2313,(R (R Z7552 u52 52) u116 116),Z2313,Z2313⟩,Z3510⟩,⟨⟨Z894,Z5192,Z894,Z894⟩,⟨(R u96 Z1599 96),Z5768,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2472 112),(R (R Z7741 u34 34) u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3875⟩,⟨⟨Z1139,Z5354,Z1139,Z1139⟩,⟨Z1970,(R (R Z6972 u34 34) u98 98),Z1970,Z1970⟩,(R (R (R Z2865 u52 52) u55 55) u64 64),Z4829⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z4985,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1351,Z5474,Z1351,Z1351⟩,⟨Z2201,(R (R Z7360 u34 34) u98 98),Z2201,Z2201⟩,Z3192⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),Z5108,(R (R (R Z560 u67 67) u73 73) u79 79),(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨Z1500,Z5633,Z1500,Z1500⟩,⟨Z2340,(R (R Z7620 u52 52) u116 116),Z2340,Z2340⟩,Z3616⟩,⟨⟨Z967,(R Z5240 u79 79),Z967,Z967⟩,⟨(R u96 Z1649 96),Z5841,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u119 (R u113 Z2613 113) 119),(R (R Z7761 u34 34) u98 98),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z4737⟩,⟨⟨(R u119 Z1184 119),Z5381,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u119 Z2009 119),(R (R Z7118 u34 34) u98 98),(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R u50 Z2960 50),Z4871⟩⟩,⟨⟨⟨Z320,Z5015,Z320,Z320⟩,⟨Z1385,Z5512,Z1385,Z1385⟩,⟨Z2230,(R (R Z7445 u34 34) u98 98),Z2230,Z2230⟩,Z3250⟩,⟨⟨(R Z617 u80 80),Z5131,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1518,Z5673,Z1518,Z1518⟩,⟨(R u112 Z2376 112),(R (R Z7654 u52 52) u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3707⟩,⟨⟨(R Z1040 u116 116),(R Z5302 u79 79),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1840 u34 34),(R (R Z6800 u52 52) u116 116),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u50 Z2746 50),(R (R Z7835 u52 52) u116 116),(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z4763⟩,⟨⟨(R u32 Z1218 32),Z5403,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2039 48),Z7180,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z4912⟩⟩,⟨⟨⟨(R Z379 u16 16),Z5045,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1413,Z5559,Z1413,Z1413⟩,⟨(R u48 Z2259 48),Z7503,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3434⟩,⟨⟨Z676,Z5157,Z676,Z676⟩,⟨(R u96 Z1557 96),Z5717,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2408 48),(R (R Z7696 u34 34) u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3764⟩,⟨⟨Z1103,Z5331,Z1103,Z1103⟩,⟨(R (R Z1920 u69 69) u97 97),Z6848,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u119 Z2821 119),Z4799⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5434,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u112 Z2076 112),(R (R (R (R Z7251 u34 34) u52 52) u98 98) u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R (R Z3073 u52 52) u64 64),Z4939⟩⟩⟩,⟨⟨⟨⟨(R u66 Z179 66),Z4967,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨Z1328,Z5458,Z1328,Z1328⟩,⟨Z2165,(R (R Z7333 u34 34) u98 98),Z2165,Z2165⟩,Z3154⟩,⟨⟨(R u66 Z503 66),Z5090,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨Z1466,Z5612,Z1466,Z1466⟩,⟨Z2319,(R (R Z7568 u34 34) u98 98),Z2319,Z2319⟩,Z3531⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),(R Z5202 u79 79),(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨(R u96 Z1605 96),Z5775,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2478 112),(R (R Z7746 u34 34) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3879⟩,⟨⟨Z1147,Z5363,Z1147,Z1147⟩,⟨Z1974,(R (R Z6994 u34 34) u98 98),Z1974,Z1974⟩,(R (R Z2892 u116 116) u128 128),Z4833⟩⟩,⟨⟨⟨(R u66 Z284 66),Z4992,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨Z1359,Z5481,Z1359,Z1359⟩,⟨Z2209,Z7374,Z2209,Z2209⟩,(R Z3205 u128 128)⟩,⟨⟨Z565,Z5115,Z565,Z565⟩,⟨Z1505,Z5646,Z1505,Z1505⟩,⟨Z2344,Z7634,Z2344,Z2344⟩,Z3620⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z5251 u79 79),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1770,(R (R Z6721 u34 34) u98 98),Z1770,Z1770⟩,⟨(R u113 Z2617 113),(R (R Z7768 u34 34) u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4744⟩,⟨⟨(R u119 Z1190 119),Z5385,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u119 Z2017 119),(R (R (R (R Z7131 u34 34) u52 52) u98 98) u116 116),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z2978,Z4883⟩⟩,⟨⟨⟨Z336,Z5021,Z336,Z336⟩,⟨Z1394,Z5520,Z1394,Z1394⟩,⟨Z2238,(R (R Z7450 u34 34) u98 98),Z2238,Z2238⟩,Z3331⟩,⟨⟨Z628,Z5138,Z628,Z628⟩,⟨(R u32 Z1522 32),Z5685,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2386 112),Z7666,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3716⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5315,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1853,(R (R Z6823 u52 52) u116 116),Z1853,Z1853⟩,Z2768,(R Z4782 u79 79)⟩,⟨⟨(R u96 Z1232 96),Z5411,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2047 48),(R (R Z7209 u52 52) u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3028,Z4917⟩⟩,⟨⟨⟨(R Z403 u80 80),(R Z5060 u79 79),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u32 Z1420 32),Z5587,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2273 112),(R (R Z7516 u52 52) u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3451⟩,⟨⟨(R Z697 u16 16),Z5164,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u96 Z1561 96),Z5725,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2428 112),Z7711,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3829⟩,⟨⟨Z1117,Z5335,Z1117,Z1117⟩,⟨Z1928,(R (R Z6869 u52 52) u116 116),Z1928,Z1928⟩,(R u119 Z2828 119),Z4804⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5438,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R Z7256 u34 34) u98 98),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,(R (R Z3100 u116 116) u128 128),Z4944⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20474 ok20474)
