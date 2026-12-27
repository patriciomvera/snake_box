import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s29019 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 8855364989270316662824) (lf 1138823) (lf 1138823)) (node (lf 97318390292621) (lf 1157559254720086038) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432137) (lf 1125976880844161036) (lf 14027432137) (lf 14027432137)) (node (lf 1153061709118423230) (lf 909811792090529818) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 918820095555379338) (lf 8043618185729653817398) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 65424633258023) (lf 107756703334433) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711885015) (lf 78068681326606) (lf 16711885015) (lf 16711885015)) (node (lf 3309867) (lf 6979731492) (lf 3309867) (lf 3309867))) (node (node (lf 87421443301523) (lf 9150566955237920948296) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228243487) (lf 882780298318872584) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 137447141048340) (lf 17114587295) (lf 17114587295)) (node (lf 3514795) (lf 111055641034790) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572614550798350) (lf 88520081571852) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 113813212455051) (lf 909801899438981128) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528305913909) (lf 693636808537489430) (lf 66528305913909) (lf 66528305913909)) (node (lf 9371765728147973521432) (lf 9224317900536851087428) (lf 9371765728147973521432) (lf 9371765728147973521432)))) (node (node (node (lf 10134560903) (lf 8043564137036567134252) (lf 10134560903) (lf 10134560903)) (node (lf 11879702699) (lf 8657354788) (lf 11879702699) (lf 11879702699)) (node (lf 981902380739747986) (lf 882782499758440460) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 3416479) (lf 7231889373497756303386) (lf 3416479) (lf 3416479))) (node (node (lf 96217938911371) (lf 8043744286519220420662) (lf 96217938911371) (lf 96217938911371)) (node (lf 8120639529) (lf 141300800766022) (lf 8120639529) (lf 8120639529)) (node (lf 104576584825608357357895706) (lf 1062927584633176078) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3359035) (lf 129749620408356) (lf 3359035) (lf 3359035))) (node (node (lf 84628054252200188107210772) (lf 9372026966613175435342) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548465) (lf 8707538817509052563464) (lf 1548465) (lf 1548465)) (node (lf 9445732885817342951584) (lf 945849385739436052) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3506545) (lf 1126015363751493670) (lf 3506545) (lf 3506545))) (node (node (lf 1319065) (lf 78067741761550) (lf 1319065) (lf 1319065)) (node (lf 100344827939109294114897932) (lf 76968364245004) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1684412239320891446) (lf 765694402843951126) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 7600977378459460927516))) (node (node (node (lf 110512261243017) (lf 8043708252224643252268) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686381) (lf 141303082745892) (lf 16174686381) (lf 16174686381)) (node (lf 134704738771141) (lf 909805195020632078) (lf 134704738771141) (lf 134704738771141)) (node (lf 3293463) (lf 1098962979258941466) (lf 3293463) (lf 3293463))) (node (node (lf 44531361882121) (lf 7600977394952135344186) (lf 44531361882121) (lf 44531361882121)) (node (lf 94905178124558541550665754) (lf 141303082745960) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869909) (lf 82468069883924) (lf 6241869909) (lf 6241869909)) (node (lf 3293511) (lf 134148204068900) (lf 3293511) (lf 3293511))) (node (node (lf 102815008792731) (lf 9372063014101892137072) (lf 102815008792731) (lf 102815008792731)) (node (lf 13691846853) (lf 1062924286098178056) (lf 13691846853) (lf 13691846853)) (node (lf 1941613) (lf 945863679390810132) (lf 1941613) (lf 1941613)) (node (lf 3187075) (lf 1125993373518839850) (lf 3187075) (lf 3187075))) (node (node (lf 57727649128457) (lf 88520752545812) (lf 57727649128457) (lf 57727649128457)) (node (lf 8117504253868195217548) (lf 675616914617319436) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727732002875) (lf 9002776802378071228438) (lf 68727732002875) (lf 68727732002875)) (lf 9150485867354883948574))) (node (node (node (lf 13624500363) (lf 9298077843139431333934) (lf 13624500363) (lf 13624500363)) (node (lf 93091568025198314593337364) (lf 8657895462) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976631447) (lf 693632411296284686) (lf 122609976631447) (lf 122609976631447)) (node (lf 3408159) (lf 7919157284) (lf 3408159) (lf 3408159))) (node (node (lf 29139004497941) (lf 9150666026733141884986) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107381) (lf 630578719320277000) (lf 12685107381) (lf 12685107381)) (node (lf 6376087639) (lf 84669374873620) (lf 6376087639) (lf 6376087639)) (node (lf 3195219) (lf 1125993373518610470) (lf 3195219) (lf 3195219))) (node (node (lf 85837127663781805736280076) (lf 141296371548168) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 99135164195684672269221896) (lf 765686710423339016) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1135039063399170220) (lf 1098989367538040852) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 8043483056850111528976) (lf 137447141326898) (lf 8043483056850111528976) (lf 8043483056850111528976))) (node (node (lf 102816082665643) (lf 111061479538708) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893197967) (lf 909804095509135372) (lf 13893197967) (lf 13893197967)) (node (lf 2072701) (lf 1098960780235685910) (lf 2072701) (lf 2072701)) (lf 7379517376979811090472)))) (node (node (node (node (lf 106505) (lf 9150548923247225389096) (lf 106505) (lf 106505)) (node (lf 1062952877965025450) (lf 141297579245594) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 14027399313) (lf 765688909446594572) (lf 14027399313) (lf 14027399313)) (node (lf 1056889) (lf 1098962979258662938) (lf 1056889) (lf 1056889))) (node (node (lf 1171471) (lf 9371783759039157452854) (lf 1171471) (lf 1171471)) (node (lf 65424633159703) (lf 141300800766002) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711885001) (lf 945833992576614414) (lf 16711885001) (lf 16711885001)) (node (lf 3359023) (lf 137447141163044) (lf 3359023) (lf 3359023))) (node (node (lf 118208171548823) (lf 9372062992111659581512) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325087) (lf 74773770174472) (lf 12819325087) (lf 12819325087)) (node (lf 1827033) (lf 4697931796) (lf 1827033) (lf 1827033)) (node (lf 3228003) (lf 134148203790374) (lf 3228003) (lf 3228003))) (node (node (lf 105014031999119) (lf 141296639983628) (lf 105014031999119) (lf 105014031999119)) (node (lf 981897982156300426) (lf 639588114242846732) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1675405039931916340) (lf 82465922514966) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 7527046286976412385308) (lf 9224434994127162933316) (lf 7527046286976412385308) (lf 7527046286976412385308)))) (node (node (node (lf 22541666230281) (lf 8043591158634331406380) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719405) (lf 141298653020196) (lf 3288719405) (lf 3288719405)) (node (lf 1744981) (lf 76973733363724) (lf 1744981) (lf 1744981)) (node (lf 3547567) (lf 945840589646479386) (lf 3547567) (lf 3547567))) (node (node (lf 113810124955783) (lf 9371909859828724056118) (lf 113810124955783) (lf 113810124955783)) (node (lf 16711622837) (lf 17247944774) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066955) (lf 882783599270068238) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375425) (lf 945866977925742628) (lf 3375425) (lf 3375425))) (node (node (lf 828750302635278472) (lf 9298140915524447191126) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515681) (lf 693629112761401352) (lf 1515681) (lf 1515681)) (node (lf 62129453998121) (lf 93466407550996) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309941) (lf 137447141720102) (lf 3309941) (lf 3309941))) (node (node (lf 3557138469) (lf 1157518572252381198) (lf 3557138469) (lf 3557138469)) (node (lf 121509793849541) (lf 76970511728652) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528440295513) (lf 909809593067290646) (lf 66528440295513) (lf 66528440295513)) (lf 9372026939125384740892))) (node (node (node (lf 900812294652502150) (lf 9372026947921477763116) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 168228903354419) (lf 137449758998564) (lf 168228903354419) (lf 168228903354419)) (node (lf 1098999269854716100) (lf 1098956382188765198) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3473689) (lf 9002956948562189631514) (lf 3473689) (lf 3473689))) (node (node (lf 114908697059469) (lf 8043708259921224646714) (lf 114908697059469) (lf 114908697059469)) (node (lf 138001260044443) (lf 141303082827884) (lf 138001260044443) (lf 138001260044443)) (node (lf 8389369933) (lf 1062931982679457812) (lf 8389369933) (lf 8389369933)) (node (lf 3457353) (lf 129750291808292) (lf 3457353) (lf 3457353))) (node (node (lf 102815008776339) (lf 17247944737) (lf 102815008776339) (lf 102815008776339)) (node (lf 1468220762757857351) (lf 765686706262556680) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 68726792233005) (lf 107760058925076) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342715) (lf 107756837699634) (lf 3342715) (lf 3342715))) (node (node (lf 11812544648) (lf 10804822036) (lf 11812544648) (lf 11812544648)) (node (lf 44535523139655) (lf 693631310845132812) (lf 44535523139655) (lf 44535523139655)) (node (lf 69827243499579) (lf 909809593067388950) (lf 69827243499579) (lf 69827243499579)) (lf 9372026940224896368670))) (node (node (node (lf 42333143965709) (lf 9150666020136072118318) (lf 42333143965709) (lf 42333143965709)) (node (lf 134153036562613) (lf 17247944742) (lf 134153036562613) (lf 134153036562613)) (node (lf 118761685926038) (lf 78067876003854) (lf 118761685926038) (lf 118761685926038)) (node (lf 3211559) (lf 93463186325540) (lf 3211559) (lf 3211559))) (node (node (lf 46732801155093) (lf 9372062984415078187066) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058221) (lf 639585915219591176) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 1125984577425457172) (lf 6376054815) (lf 6376054815)) (node (lf 3342675) (lf 115454224252966) (lf 3342675) (lf 3342675))) (node (node (lf 8117414157133615939724) (lf 1157540562082611208) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 118761216090308) (lf 909801896485994504) (lf 118761216090308) (lf 118761216090308)) (node (lf 2089167) (lf 1062964968028782612) (lf 2089167) (lf 2089167)) (node (lf 6862972500923845558288) (lf 1126029657402867762) (lf 6862972500923845558288) (lf 6862972500923845558288))) (node (node (lf 102266125508746) (lf 141303619682324) (lf 102266125508746) (lf 102266125508746)) (node (lf 5436465225) (lf 1098955282677268492) (lf 5436465225) (lf 5436465225)) (node (lf 114852675792886373586534460) (lf 8707773012386257649686) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 9371765736944066543656)))) (node (node (node (node (lf 172045) (lf 9150666016837537234984) (lf 172045) (lf 172045)) (node (lf 26941189349415) (lf 141297579507738) (lf 26941189349415) (lf 26941189349415)) (node (lf 185823237144659) (lf 909804095509250060) (lf 185823237144659) (lf 185823237144659)) (node (lf 2105593) (lf 84665751093274) (lf 2105593) (lf 2105593))) (node (node (lf 1216014782356914191) (lf 9371846809433940754486) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12349530262) (lf 141303619682354) (lf 12349530262) (lf 12349530262)) (node (lf 67626206978131) (lf 765690005334343694) (lf 67626206978131) (lf 67626206978131)) (node (lf 3195187) (lf 107759119400996) (lf 3195187) (lf 3195187))) (node (node (lf 118208171532423) (lf 9150566957436944203852) (lf 118208171532423) (lf 118208171532423)) (node (lf 516145) (lf 1125974681820758024) (lf 516145) (lf 516145)) (node (lf 1810649) (lf 129749620146196) (lf 1810649) (lf 1810649)) (node (lf 3211625) (lf 111057654333478) (lf 3211625) (lf 3211625))) (node (node (lf 8191210140627843104910) (lf 1157540562351046668) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1679437) (lf 7453124193896525578252) (lf 1679437) (lf 1679437)) (node (lf 136355885252788) (lf 82468069998614) (lf 136355885252788) (lf 136355885252788)) (node (lf 6715425576528734748700) (lf 7919697990) (lf 6715425576528734748700) (lf 6715425576528734748700)))) (node (node (node (lf 92918464454791) (lf 7379535393577343860780) (lf 92918464454791) (lf 92918464454791)) (node (lf 3288703017) (lf 107762944606244) (lf 3288703017) (lf 3288703017)) (node (lf 64327135158293) (lf 675618010907705358) (lf 64327135158293) (lf 64327135158293)) (node (lf 3375377) (lf 882790194058133530) (lf 3375377) (lf 3375377))) (node (node (lf 7600842271574581174410) (lf 9298276005921082507318) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 33539064487963) (lf 1157554860163170378) (lf 33539064487963) (lf 33539064487963)) (node (lf 138003407855819) (lf 9224281842053018107918) (lf 138003407855819) (lf 138003407855819)) (node (lf 3506497) (lf 111058593857572) (lf 3506497) (lf 3506497))) (node (node (lf 1269787) (lf 9298276023513268551766) (lf 1269787) (lf 1269787)) (node (lf 2105505) (lf 74769341120520) (lf 2105505) (lf 2105505)) (node (lf 1621357445551554600) (lf 111055640870932) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3309943) (lf 7453367404769078444074) (lf 3309943) (lf 3309943))) (node (node (lf 161631833489447) (lf 141296774201358) (lf 161631833489447) (lf 161631833489447)) (node (lf 121509793849485) (lf 1062926485121302540) (lf 121509793849485) (lf 121509793849485)) (node (lf 113643749955257345633878072) (lf 1125982378402299926) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 6420241643651337650206))) (node (node (node (lf 10403029131) (lf 9150404811357684154414) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579237) (lf 3355754529) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254343) (lf 675618011981463566) (lf 65426915254343) (lf 65426915254343)) (node (lf 3244315) (lf 3355754532) (lf 3244315) (lf 3244315))) (node (node (lf 7674638256168252850316) (lf 8043744288718243676218) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9224227824150619963546) (lf 141304022384758) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353243) (lf 84664811470868) (lf 16980353243) (lf 16980353243)) (node (lf 3244363) (lf 137447141720100) (lf 3244363) (lf 3244363))) (node (node (lf 6862900449933387776138) (lf 675614713111035912) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1646665) (lf 909801896485896200) (lf 1646665) (lf 1646665)) (node (lf 13429788191944845393964) (lf 6979895316) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3506557) (lf 1062957271447273522) (lf 3506557) (lf 3506557))) (node (node (lf 1400875) (lf 17247289364) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 7748326142271943819276) (lf 43435743043599) (lf 43435743043599)) (node (lf 13946306040904549089338) (lf 1125982378402398230) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 7379481348182792060968))) (node (node (node (lf 112709673787531) (lf 7896026217641687826484) (lf 112709673787531) (lf 112709673787531)) (node (lf 1499191) (lf 1157532867782803498) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 78070023487502) (lf 8120901719) (lf 8120901719)) (node (lf 3326247) (lf 1062942977795899428) (lf 3326247) (lf 3326247))) (node (node (lf 1237015) (lf 8855355999663247949896) (lf 1237015) (lf 1237015)) (node (lf 16980091037) (lf 7231763262812585050120) (lf 16980091037) (lf 16980091037)) (node (lf 14967070927) (lf 107756703219732) (lf 14967070927) (lf 14967070927)) (node (lf 3490133) (lf 107756837699622) (lf 3490133) (lf 3490133))) (node (node (lf 34636696870935) (lf 141296371941384) (lf 34636696870935) (lf 34636696870935)) (node (lf 1663051) (lf 74774709944328) (lf 1663051) (lf 1663051)) (node (lf 139654084542638) (lf 129749620686868) (lf 139654084542638) (lf 139654084542638)) (node (lf 7527109330774125920272) (lf 1126007667170000964) (lf 7527109330774125920272) (lf 7527109330774125920272))) (node (node (lf 24741897609229) (lf 141297310793750) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965261) (lf 76969169698828) (lf 7583965261) (lf 7583965261)) (node (lf 9445872513900345000124) (lf 1125982378402840598) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 9150422822457658785832)))) (node (node (node (node (lf 565269) (lf 9372062974519473537064) (lf 565269) (lf 565269)) (node (lf 34637770711055) (lf 141297579900954) (lf 34637770711055) (lf 34637770711055)) (node (lf 118211795902611) (lf 1125976880844259340) (lf 118211795902611) (lf 118211795902611)) (node (lf 3285391) (lf 1062934181702844442) (lf 3285391) (lf 3285391))) (node (node (lf 113809185431691) (lf 7896134305132256542774) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825655849) (lf 1157536168062566468) (lf 3825655849) (lf 3825655849)) (node (lf 50033349713947) (lf 882783596854001678) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326259) (lf 1126007667169984548) (lf 3326259) (lf 3326259))) (node (node (lf 7896026205551489900678) (lf 9372081008709192351820) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564849) (lf 675614714251886600) (lf 1564849) (lf 1564849)) (node (lf 2105561) (lf 93461844148244) (lf 2105561) (lf 2105561)) (node (lf 3285391) (lf 1126010965704917030) (lf 3285391) (lf 3285391))) (node (node (lf 270361) (lf 88520215658510) (lf 270361) (lf 270361)) (node (lf 59929625469003) (lf 639588120819515404) (lf 59929625469003) (lf 59929625469003)) (node (lf 66528440148023) (lf 1062931982679572502) (lf 66528440148023) (lf 66528440148023)) (lf 9371765730346996776988))) (node (node (node (lf 110512261111943) (lf 7527172396562072010796) (lf 110512261111943) (lf 110512261111943)) (node (lf 7583703057) (lf 6979616801) (lf 7583703057) (lf 7583703057)) (node (lf 119311307530437) (lf 765690004797292558) (lf 119311307530437) (lf 119311307530437)) (node (lf 3490065) (lf 882790197279359002) (lf 3490065) (lf 3490065))) (node (node (lf 9346855575561) (lf 8043681238323460374586) (lf 9346855575561) (lf 9346855575561)) (node (lf 32439015923739) (lf 141301337882706) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675210) (lf 82465922400276) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293509) (lf 1098993765584617508) (lf 3293509) (lf 3293509))) (node (node (lf 50031738740763) (lf 9298276025712291807322) (lf 50031738740763) (lf 50031738740763)) (node (lf 5704851525) (lf 74771488604168) (lf 5704851525) (lf 5704851525)) (node (lf 7315742763) (lf 7919255572) (lf 7315742763) (lf 7315742763)) (node (lf 3449251) (lf 9224254835848416624682) (lf 3449251) (lf 3449251))) (node (node (lf 22542605918217) (lf 1157554856136638478) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306960629957) (lf 675616912335618060) (lf 130306960629957) (lf 130306960629957)) (node (lf 69827377979499) (lf 7453250300183650320406) (lf 69827377979499) (lf 69827377979499)) (lf 7896026205547059920926))) (node (node (node (lf 11476787339) (lf 9297996778346138517550) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412517) (lf 17247551526) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426781003799) (lf 675618016410648590) (lf 65426781003799) (lf 65426781003799)) (node (lf 3391773) (lf 115454224154660) (lf 3391773) (lf 3391773))) (node (node (lf 14161207443) (lf 8855419042361449857082) (lf 14161207443) (lf 14161207443)) (node (lf 4094124077) (lf 630578717038575624) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 882790193923571732) (lf 14832803997) (lf 14832803997)) (node (lf 3457357) (lf 909820588183601190) (lf 3457357) (lf 3457357))) (node (node (lf 1286173) (lf 74769341095944) (lf 1286173) (lf 1286173)) (node (lf 57729796874311) (lf 74774709846024) (lf 57729796874311) (lf 57729796874311)) (node (lf 138554573168844) (lf 137447141326868) (lf 138554573168844) (lf 138554573168844)) (node (lf 3408255) (lf 115454224416818) (lf 3408255) (lf 3408255))) (node (node (lf 10994736881380318609451) (lf 107762944606228) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 114912858300559) (lf 765688905285795852) (lf 114912858300559) (lf 114912858300559)) (node (lf 139654890217658) (lf 9224254824853300346902) (lf 139654890217658) (lf 139654890217658)) (lf 9297942731852075089960))) (node (node (node (lf 112710479126669) (lf 9372026952319524274228) (lf 112710479126669) (lf 112710479126669)) (node (lf 65424767508519) (lf 141298653528106) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901705) (lf 1062927584633061390) (lf 8120901705) (lf 8120901705)) (node (lf 3522857) (lf 107756703334436) (lf 3522857) (lf 3522857))) (node (node (lf 47832447049751) (lf 9298086864632337252424) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341883) (lf 74769206771720) (lf 8523341883) (lf 8523341883)) (node (lf 17114587351) (lf 6979616788) (lf 17114587351) (lf 17114587351)) (node (lf 3375457) (lf 1062957271447273510) (lf 3375457) (lf 3375457))) (node (node (lf 52231030431767) (lf 88520081440780) (lf 52231030431767) (lf 52231030431767)) (node (lf 1486246156383649867) (lf 74773770584072) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1153054011597390000) (lf 1126029657402867732) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 9372026932528314974224) (lf 9224281871739832057924) (lf 9372026932528314974224) (lf 9372026932528314974224))) (node (node (lf 59927477723173) (lf 141297311072278) (lf 59927477723173) (lf 59927477723173)) (node (lf 7583965201) (lf 945832893064986636) (lf 7583965201) (lf 7583965201)) (node (lf 14093889002893577273406) (lf 765696601867190298) (lf 14093889002893577273406) (lf 14093889002893577273406)) (lf 8043681228427855724584))))) (node (node (node (node (node (lf 1204359) (lf 9150512894450206359592) (lf 1204359) (lf 1204359)) (node (lf 103915460059277) (lf 141297311465494) (lf 103915460059277) (lf 103915460059277)) (node (lf 16174948557) (lf 765688905822715916) (lf 16174948557) (lf 16174948557)) (node (lf 2105473) (lf 945840589646364698) (lf 2105473) (lf 2105473))) (node (node (lf 918828891648401546) (lf 8855274924974350483510) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 65424633258007) (lf 107760797122610) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564384921) (lf 882783596853903374) (lf 14564384921) (lf 14564384921)) (node (lf 3326251) (lf 129749620244516) (lf 3326251) (lf 3326251))) (node (node (lf 100615582834835) (lf 9298239987019668127816) (lf 100615582834835) (lf 100615582834835)) (node (lf 8523341871) (lf 74771488473096) (lf 8523341871) (lf 8523341871)) (node (lf 778329) (lf 93461307244564) (lf 778329) (lf 778329)) (node (lf 3539297) (lf 115454224416806) (lf 3539297) (lf 3539297))) (node (node (lf 86441664369572614550765582) (lf 141296639705100) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 120410282221707) (lf 945830696458010632) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727329169461) (lf 693636809342795798) (lf 68727329169461) (lf 68727329169461)) (node (lf 9372026936926361485336) (lf 1062957271447568452) (lf 9372026936926361485336) (lf 9372026936926361485336)))) (node (node (node (lf 10134610055) (lf 8855220876281263800364) (lf 10134610055) (lf 10134610055)) (node (lf 105015105904783) (lf 17247289380) (lf 105015105904783) (lf 105015105904783)) (node (lf 117661972979858) (lf 9224254819355742208012) (lf 117661972979858) (lf 117661972979858)) (node (lf 3449251) (lf 765696603746287642) (lf 3449251) (lf 3449251))) (node (node (lf 113810124955787) (lf 8855401025763917086774) (lf 113810124955787) (lf 113810124955787)) (node (lf 8120639513) (lf 141301337702470) (lf 8120639513) (lf 8120639513)) (node (lf 121510733439179) (lf 1098956382189010958) (lf 121510733439179) (lf 121510733439179)) (node (lf 3391803) (lf 134148203790372) (lf 3391803) (lf 3391803))) (node (node (lf 84628054252200188107210760) (lf 9372081009808703979598) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548449) (lf 9224047651573859532808) (lf 1548449) (lf 1548449)) (node (lf 2900074) (lf 93465468026900) (lf 2900074) (lf 2900074)) (node (lf 3539313) (lf 129750291808294) (lf 3539313) (lf 3539313))) (node (node (lf 1319057) (lf 88520215789582) (lf 1319057) (lf 1319057)) (node (lf 114912724082885) (lf 765688905285664780) (lf 114912724082885) (lf 114912724082885)) (node (lf 1684415537855774774) (lf 82466727837718) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 8043699236229295472668))) (node (node (node (lf 756688309946753158) (lf 9150512896649229615148) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 16174686353) (lf 141303619682340) (lf 16174686353) (lf 16174686353)) (node (lf 134705007206597) (lf 945833992576466958) (lf 134705007206597) (lf 134705007206597)) (node (lf 3326231) (lf 84670314758170) (lf 3326231) (lf 3326231))) (node (node (lf 82209907429036952849072136) (lf 8043699252721969889338) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 94905178124558541550600218) (lf 141303619682408) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869901) (lf 909809593067159572) (lf 6241869901) (lf 6241869901)) (node (lf 3342663) (lf 7919697956) (lf 3342663) (lf 3342663))) (node (node (lf 102814874558611) (lf 9372081028500401651824) (lf 102814874558611) (lf 102814874558611)) (node (lf 14228717765) (lf 1098953083654012936) (lf 14228717765) (lf 14228717765)) (node (lf 68727060930637) (lf 107759119400980) (lf 68727060930637) (lf 68727060930637)) (node (lf 3219847) (lf 9224281857446180896810) (lf 3219847) (lf 3219847))) (node (node (lf 89464347826477860678582280) (lf 141297310679060) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8707854109071898132620) (lf 7748308127873434304524) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727731871803) (lf 9224137731262988501014) (lf 68727731871803) (lf 68727731871803)) (lf 7600977379558972555294))) (node (node (node (lf 7453250302387237781643) (lf 8855401021365870575662) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025198314593222676) (lf 17247830054) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122060287959250) (lf 7231817309306648477710) (lf 122060287959250) (lf 122060287959250)) (node (lf 3490079) (lf 137447141064740) (lf 3490079) (lf 3490079))) (node (node (lf 46731190542357) (lf 9298239979323086733370) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107373) (lf 7748263089678137262088) (lf 12685107373) (lf 12685107373)) (node (lf 6376087631) (lf 1062934181702746132) (lf 6376087631) (lf 6376087631)) (node (lf 3227987) (lf 107756703334438) (lf 3227987) (lf 3227987))) (node (node (lf 85837127663781805736230924) (lf 909801896485855240) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 99135754527527676485861384) (lf 9002776794681489833992) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2089201) (lf 111058593857556) (lf 2089201) (lf 2089201)) (node (lf 9371648630159615164432) (lf 1062960569982206002) (lf 9371648630159615164432) (lf 9371648630159615164432))) (node (node (lf 96218878664843) (lf 111059332055060) (lf 96218878664843) (lf 96218878664843)) (node (lf 14966972559) (lf 945832893064970252) (lf 14966972559) (lf 14966972559)) (node (lf 68727732084845) (lf 82471291502614) (lf 68727732084845) (lf 68727732084845)) (lf 7896026211044618059816)))) (node (node (node (node (lf 172041) (lf 8855419032465845207080) (lf 172041) (lf 172041)) (node (lf 8707709976289488486540) (lf 1157518573057687578) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16174948497) (lf 765688910386118668) (lf 16174948497) (lf 16174948497)) (node (lf 1056881) (lf 84670314479642) (lf 1056881) (lf 1056881))) (node (node (lf 25840603766799) (lf 7896107283534492270646) (lf 25840603766799) (lf 25840603766799)) (node (lf 93696104730989123407757334) (lf 141301337702450) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564270233) (lf 78072305205262) (lf 14564270233) (lf 14564270233)) (node (lf 3457327) (lf 107756837699620) (lf 3457327) (lf 3457327))) (node (node (lf 118209782161559) (lf 9372081006510169096264) (lf 118209782161559) (lf 118209782161559)) (node (lf 17114325179) (lf 1062924286098046984) (lf 17114325179) (lf 17114325179)) (node (lf 1827025) (lf 111055640772628) (lf 1827025) (lf 1827025)) (node (lf 3260771) (lf 7919419430) (lf 3260771) (lf 3260771))) (node (node (lf 122606218043535) (lf 909804095509110796) (lf 122606218043535) (lf 122606218043535)) (node (lf 113263389532298) (lf 639588115316588556) (lf 113263389532298) (lf 113263389532298)) (node (lf 1675407238955171892) (lf 765694402843934742) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 8043555121041219354652) (lf 1126007667170394180) (lf 8043555121041219354652) (lf 8043555121041219354652)))) (node (node (node (lf 40133852274697) (lf 7896026213243641315372) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719401) (lf 3355738145) (lf 3288719401) (lf 3288719401)) (node (lf 48933972369429) (lf 1125976880844423180) (lf 48933972369429) (lf 48933972369429)) (node (lf 3383707) (lf 1062934181702942746) (lf 3383707) (lf 3383707))) (node (node (lf 6420178585566483398790) (lf 9298140897932261146678) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416524441) (lf 141304022384710) (lf 12416524441) (lf 12416524441)) (node (lf 138003676356819) (lf 78072305467406) (lf 138003676356819) (lf 138003676356819)) (node (lf 3408193) (lf 111057654333476) (lf 3408193) (lf 3408193))) (node (node (lf 972878685320454294) (lf 9371927891819419615318) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 2105529) (lf 7231817306008113594376) (lf 2105529) (lf 2105529)) (node (lf 66527500509225) (lf 1125993373518610452) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211639) (lf 882798990016790570) (lf 3211639) (lf 3211639))) (node (node (lf 1315079681447624741) (lf 78068681285646) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 130305886871749) (lf 909804095509004300) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528440295481) (lf 945838390623125526) (lf 66528440295481) (lf 66528440295481)) (lf 9372080982320913285148))) (node (node (node (lf 7379454317793767399558) (lf 9372080991117006307372) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 168229171789875) (lf 141304022384676) (lf 168229171789875) (lf 168229171789875)) (node (lf 1761367) (lf 78073244581902) (lf 1761367) (lf 1761367)) (node (lf 3490073) (lf 945840592062660634) (lf 3490073) (lf 3490073))) (node (node (lf 97316511015049) (lf 9150512904345811009594) (lf 97316511015049) (lf 97316511015049)) (node (lf 855787295844155546) (lf 1126029660020228204) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8389369885) (lf 1098960780235292692) (lf 8389369885) (lf 8389369885)) (node (lf 3490121) (lf 1126029657402867748) (lf 3490121) (lf 3490121))) (node (node (lf 120407194820755) (lf 1157502079175065608) (lf 120407194820755) (lf 120407194820755)) (node (lf 179225630408775) (lf 74770146443272) (lf 179225630408775) (lf 179225630408775)) (node (lf 13429788193594314408012) (lf 1126007667169984532) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3391869) (lf 909834881834975282) (lf 3391869) (lf 3391869))) (node (node (lf 12349415560) (lf 17247272980) (lf 12349415560) (lf 12349415560)) (node (lf 44535523139599) (lf 693631310979350540) (lf 44535523139599) (lf 44535523139599)) (node (lf 67627146502203) (lf 945838390623223830) (lf 67627146502203) (lf 67627146502203)) (lf 9372080983420424912926))) (node (node (node (lf 42334217707533) (lf 9298239972726016966702) (lf 42334217707533) (lf 42334217707533)) (node (lf 16376070325) (lf 141304022384678) (lf 16376070325) (lf 16376070325)) (node (lf 122060287959190) (lf 765690004797423630) (lf 122060287959190) (lf 122060287959190)) (node (lf 3227943) (lf 909820588183601188) (lf 3227943) (lf 3227943))) (node (node (lf 5704491029) (lf 9372080998813587701818) (lf 5704491029) (lf 5704491029)) (node (lf 16980091061) (lf 639585916293333000) (lf 16980091061) (lf 16980091061)) (node (lf 8523604047) (lf 2550431764) (lf 8523604047) (lf 8523604047)) (node (lf 3375445) (lf 129749620244518) (lf 3375445) (lf 3375445))) (node (node (lf 990895282853224588) (lf 141296371826696) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 972891882211803272) (lf 74773770420232) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2089135) (lf 1098993765584617492) (lf 2089135) (lf 2089135)) (node (lf 7896026197850478526480) (lf 909834881834991684) (lf 7896026197850478526480) (lf 7896026197850478526480))) (node (node (lf 102266259726474) (lf 17247944724) (lf 102266259726474) (lf 102266259726474)) (node (lf 7583965263) (lf 76973733085196) (lf 7583965263) (lf 7583965263)) (node (lf 139105067245805) (lf 9002920917566147346454) (lf 139105067245805) (lf 139105067245805)) (lf 7379535391378320605224)))) (node (node (node (node (lf 303117) (lf 9298239969427482083368) (lf 303117) (lf 303117)) (node (lf 26941189349391) (lf 1157536165243994138) (lf 26941189349391) (lf 26941189349391)) (node (lf 185823505580115) (lf 76972793675788) (lf 185823505580115) (lf 185823505580115)) (node (lf 2105585) (lf 882790193923670042) (lf 2105585) (lf 2105585))) (node (node (lf 1216014783430656015) (lf 7896125297933001785398) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 104465954168982) (lf 17247944754) (lf 104465954168982) (lf 104465954168982)) (node (lf 51133398212635) (lf 7231889366900686536718) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227955) (lf 1062957271447273508) (lf 3227955) (lf 3227955))) (node (node (lf 6715326495144419672198) (lf 9298140910026889052236) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 96718788214909369626001440) (lf 675614713312362504) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105565) (lf 134148203528212) (lf 2105565) (lf 2105565)) (node (lf 3342697) (lf 1062960569982205990) (lf 3342697) (lf 3342697))) (node (node (lf 8191210140627843072142) (lf 141296640262156) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 59928820162635) (lf 7748272099076415275020) (lf 59928820162635) (lf 59928820162635)) (node (lf 138554908508340) (lf 909809593067274262) (lf 138554908508340) (lf 138554908508340)) (node (lf 7600869292068403839004) (lf 134148338384966) (lf 7600869292068403839004) (lf 7600869292068403839004)))) (node (node (node (lf 110510650499207) (lf 7527109346167288709164) (lf 110510650499207) (lf 110510650499207)) (node (lf 3288702993) (lf 10805100580) (lf 3288702993) (lf 3288702993)) (node (lf 64327135043605) (lf 693632409685622798) (lf 64327135043605) (lf 64327135043605)) (node (lf 3408145) (lf 7453367395972985421850) (lf 3408145) (lf 3408145))) (node (node (lf 7600842271574581174406) (lf 9372062982216054931510) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 67624059232307) (lf 1157559258209747018) (lf 67624059232307) (lf 67624059232307)) (node (lf 120410684874907) (lf 9224434964440348983310) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522881) (lf 1126010965704917028) (lf 3522881) (lf 3522881))) (node (node (lf 32437673631771) (lf 9372081014206750490710) (lf 32437673631771) (lf 32437673631771)) (node (lf 9445588753034933305504) (lf 765686706262540296) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1621361843598065704) (lf 115454224252948) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3342711) (lf 7748515309948968140842) (lf 3342711) (lf 3342711))) (node (node (lf 161631833538599) (lf 1157536164438687758) (lf 161631833538599) (lf 161631833538599)) (node (lf 130305886871693) (lf 1098955282677137420) (lf 130305886871693) (lf 130305886871693)) (node (lf 140754200461528) (lf 765694403380854806) (lf 140754200461528) (lf 140754200461528)) (lf 7527046288075924013086))) (node (node (node (lf 11476770955) (lf 7527109347266800336942) (lf 11476770955) (lf 11476770955)) (node (lf 33538661834789) (lf 8657453094) (lf 33538661834789) (lf 33538661834789)) (node (lf 65427317907539) (lf 675618012786769934) (lf 65427317907539) (lf 65427317907539)) (node (lf 3277083) (lf 107756703236132) (lf 3277083) (lf 3277083))) (node (node (lf 7674638256168252850312) (lf 9150548933142830039098) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1126003273486385306) (lf 5239505895649074839560) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 14832853149) (lf 84664945688596) (lf 14832853149) (lf 14832853149)) (node (lf 3260747) (lf 93461844148262) (lf 3260747) (lf 3260747))) (node (node (lf 8043492070650799079562) (lf 675614719553486856) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 48933166964805) (lf 945830694041731080) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104396091565) (lf 129749620408340) (lf 139104396091565) (lf 139104396091565)) (node (lf 3539325) (lf 107760058925106) (lf 3539325) (lf 3539325))) (node (node (lf 32438747504683) (lf 93461307203604) (lf 32438747504683) (lf 32438747504683)) (node (lf 52232104501263) (lf 9002704739286475030540) (lf 52232104501263) (lf 52232104501263)) (node (lf 139105067032763) (lf 882787995034877974) (lf 139105067032763) (lf 139105067032763)) (lf 8043564134837543878696))) (node (node (node (lf 95118293049483) (lf 9150404814656219037748) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339772796967) (lf 141298653249578) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385289) (lf 909805195020763150) (lf 5973385289) (lf 5973385289)) (node (lf 3408169) (lf 1098971775351734308) (lf 3408169) (lf 3408169))) (node (node (lf 30238650343447) (lf 9298077857433082495048) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341815) (lf 639585920856735752) (lf 4228341815) (lf 4228341815)) (node (lf 17114587355) (lf 4697915412) (lf 17114587355) (lf 17114587355)) (node (lf 3391835) (lf 909834881834975270) (lf 3391835) (lf 3391835))) (node (node (lf 52228882915351) (lf 639588115115261964) (lf 52228882915351) (lf 52228882915351)) (node (lf 50033081294923) (lf 882780300735184904) (lf 50033081294923) (lf 50033081294923)) (node (lf 13577380161132188794928) (lf 7919697940) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 8043618164838932889616) (lf 7748542345840383574084) (lf 8043618164838932889616) (lf 8043618164838932889616))) (node (node (lf 59926403964965) (lf 141297310810134) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436448785) (lf 882782497342275596) (lf 5436448785) (lf 5436448785)) (node (lf 9445872513899808129212) (lf 9003074039953478221846) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 9371783751342576058408)))) (node (node (node (node (lf 565285) (lf 9372080988917983051816) (lf 565285) (lf 565285)) (node (lf 11142112670088899674126) (lf 1157562553523453978) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 120410819158163) (lf 882782497476739084) (lf 120410819158163) (lf 120410819158163)) (node (lf 3318163) (lf 84670314496026) (lf 3318163) (lf 3318163))) (node (node (lf 96216999387271) (lf 9150512902146787754038) (lf 96216999387271) (lf 96216999387271)) (node (lf 8120639543) (lf 141300398358596) (lf 8120639543) (lf 8120639543)) (node (lf 67626072694811) (lf 78070023602190) (lf 67626072694811) (lf 67626072694811)) (node (lf 3375413) (lf 111055641034788) (lf 3375413) (lf 3375413))) (node (node (lf 7896026205551422750854) (lf 8855419053356566134862) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564833) (lf 675614715594063880) (lf 1564833) (lf 1564833)) (node (lf 1777825) (lf 882798990016725012) (lf 1777825) (lf 1777825)) (node (lf 3375473) (lf 1062964968028782630) (lf 3375473) (lf 3375473))) (node (node (lf 270353) (lf 141296773791758) (lf 270353) (lf 270353)) (node (lf 59928551710733) (lf 675616911396077580) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826975031351) (lf 1098960780235407382) (lf 69826975031351) (lf 69826975031351)) (lf 7527109337371195686940))) (node (node (node (lf 92919001391241) (lf 7600977387255553949740) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702701) (lf 8657895460) (lf 11879702701) (lf 11879702701)) (node (lf 134704738771155) (lf 78068681179150) (lf 134704738771155) (lf 134704738771155)) (node (lf 3522833) (lf 9224254827052323602458) (lf 3522833) (lf 3522833))) (node (node (lf 26939175854093) (lf 8855337977568157040698) (lf 26939175854093) (lf 26939175854093)) (node (lf 67623924949035) (lf 1157554860700041298) (lf 67623924949035) (lf 67623924949035)) (node (lf 8191345281055680184474) (lf 765694402843820052) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3211591) (lf 115456640434212) (lf 3211591) (lf 3211591))) (node (node (lf 1270064576834273307) (lf 9372063002007264231514) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1459212463857270853) (lf 909801896485879816) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8255266891) (lf 137447141163028) (lf 8255266891) (lf 8255266891)) (node (lf 3473785) (lf 909820588183830570) (lf 3473785) (lf 3473785))) (node (node (lf 57727112241189) (lf 1157559254183215118) (lf 57727112241189) (lf 57727112241189)) (node (lf 121509793800333) (lf 675616912469835788) (lf 121509793800333) (lf 121509793800333)) (node (lf 69827377979483) (lf 7748398205363540017174) (lf 69827377979483) (lf 69827377979483)) (lf 9150404802561591132190))) (node (node (node (lf 13624270987) (lf 9371783754641110941742) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412501) (lf 141300800765990) (lf 64324987412501) (lf 64324987412501)) (node (lf 65427317907479) (lf 675618017350172686) (lf 65427317907479) (lf 65427317907479)) (node (lf 3440925) (lf 6979633188) (lf 3440925) (lf 3440925))) (node (node (lf 14161240211) (lf 9150566947541339553850) (lf 14161240211) (lf 14161240211)) (node (lf 8389107765) (lf 630578717172793352) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 84667093172244) (lf 16980353229) (lf 16980353229)) (node (lf 3490125) (lf 945849385739436070) (lf 3490125) (lf 3490125))) (node (node (lf 15944730714125) (lf 141296371286024) (lf 15944730714125) (lf 15944730714125)) (node (lf 57730333745223) (lf 1125974681820905480) (lf 57730333745223) (lf 57730333745223)) (node (lf 138554573168812) (lf 945866977925742612) (lf 138554573168812) (lf 138554573168812)) (node (lf 3473791) (lf 6979895346) (lf 3473791) (lf 3473791))) (node (node (lf 1342130966160048171) (lf 10805100564) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 14027448463) (lf 76969169682444) (lf 14027448463) (lf 14027448463)) (node (lf 1144052860663316666) (lf 909809593067552790) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 9371729708147047514152))) (node (node (node (lf 112711552868493) (lf 9372080995515052818484) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638307680295) (lf 1157554858015686698) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901657) (lf 1098956382188896270) (lf 8120901657) (lf 8120901657)) (node (lf 3195179) (lf 4698030116) (lf 3195179) (lf 3195179))) (node (node (lf 1252030385236410391) (lf 8855401035659521736776) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228309039) (lf 74769340989448) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 129749620129812) (lf 14967038111) (lf 14967038111)) (node (lf 3408225) (lf 1098986069003108390) (lf 3408225) (lf 3408225))) (node (node (lf 86440483642843358226989070) (lf 141296639574028) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1486246157188956235) (lf 1062924286098456584) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 2007157) (lf 1126034055449444372) (lf 2007157) (lf 2007157)) (node (lf 9372080975723843518480) (lf 945863680867319876) (lf 9372080975723843518480) (lf 9372080975723843518480))) (node (node (lf 59926403915789) (lf 1157540563022135318) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448525) (lf 76972793577484) (lf 14027448525) (lf 14027448525)) (node (lf 14093889002893308837950) (lf 84665751076890) (lf 14093889002893308837950) (lf 14093889002893308837950)) (lf 9298059825442386935848))))) (node (node (node (node (node (lf 1204363) (lf 9298086847040151207976) (lf 1204363) (lf 1204363)) (node (lf 130303739125901) (lf 88521021095962) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027432081) (lf 7231889365801174908940) (lf 14027432081) (lf 14027432081)) (node (lf 1056895) (lf 84669374955546) (lf 1056895) (lf 1056895))) (node (node (lf 918828892453707914) (lf 9150422830154240180278) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 34638307581975) (lf 141300398063666) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368585) (lf 78070023503886) (lf 14564368585) (lf 14564368585)) (node (lf 3391789) (lf 134148203626532) (lf 3391789) (lf 3391789))) (node (node (lf 118207768879251) (lf 9372026963314640552008) (lf 118207768879251) (lf 118207768879251)) (node (lf 8523341855) (lf 909801896485748744) (lf 8523341855) (lf 8523341855)) (node (lf 106390194915959185433296928) (lf 3355754516) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3162467) (lf 6979895334) (lf 3162467) (lf 3162467))) (node (node (lf 87421577519247) (lf 141296639721484) (lf 87421577519247) (lf 87421577519247)) (node (lf 120410416439435) (lf 1062924286098735112) (lf 120410416439435) (lf 120410416439435)) (node (lf 1675407239156768852) (lf 693636813906198550) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 9372080980121890029592) (lf 107760059220036) (lf 9372080980121890029592) (lf 9372080980121890029592)))) (node (node (node (lf 82472902656135) (lf 9297942734051098345516) (lf 82472902656135) (lf 82472902656135)) (node (lf 11745452175) (lf 93461307228193) (lf 11745452175) (lf 11745452175)) (node (lf 119860996235410) (lf 909804095509413900) (lf 119860996235410) (lf 119860996235410)) (node (lf 3482023) (lf 882790193923768346) (lf 3482023) (lf 3482023))) (node (node (lf 113811198697611) (lf 9150548930943806783542) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416639129) (lf 17247830086) (lf 12416639129) (lf 12416639129)) (node (lf 138003542139091) (lf 1125977980355887118) (lf 138003542139091) (lf 138003542139091)) (node (lf 3522875) (lf 7919419428) (lf 3522875) (lf 3522875))) (node (node (lf 84628054252200188107194376) (lf 9372026969911710318676) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2105533) (lf 693629111821877256) (lf 2105533) (lf 2105533)) (node (lf 66528037642313) (lf 1062942977795899412) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178869) (lf 1126029657402867750) (lf 3178869) (lf 3178869))) (node (node (lf 3020234789) (lf 78073982910478) (lf 3020234789) (lf 3020234789)) (node (lf 130306155323595) (lf 76969169551372) (lf 130306155323595) (lf 130306155323595)) (node (lf 2039929) (lf 882787994900414486) (lf 2039929) (lf 2039929)) (lf 8043708243428550230044))) (node (node (node (lf 900803498022609030) (lf 9150548925446248644652) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 32439284441139) (lf 8658010148) (lf 32439284441139) (lf 32439284441139)) (node (lf 990910679573217476) (lf 78072305057806) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3408153) (lf 1125984577425817626) (lf 3408153) (lf 3408153))) (node (node (lf 82209907429036952849055752) (lf 8855355991966666555450) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 138001394393259) (lf 17247944808) (lf 138001394393259) (lf 138001394393259)) (node (lf 8389369947) (lf 945838390622994452) (lf 8389369947) (lf 8389369947)) (node (lf 3375433) (lf 137447141605412) (lf 3375433) (lf 3375433))) (node (node (lf 120407060603027) (lf 9372081032898448162936) (lf 120407060603027) (lf 120407060603027)) (node (lf 14228750533) (lf 74774709829640) (lf 14228750533) (lf 14228750533)) (node (lf 68727060930605) (lf 1062957271447273492) (lf 68727060930605) (lf 68727060930605)) (node (lf 3244411) (lf 9002956957358282653738) (lf 3244411) (lf 3244411))) (node (node (lf 89464347826477860678565896) (lf 88521021014036) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8707854109071898083468) (lf 675616916899020812) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69827243630683) (lf 882787994900512790) (lf 69827243630683) (lf 69827243630683)) (lf 8043699237328807100446))) (node (node (node (lf 1155085) (lf 9150548926545760272430) (lf 1155085) (lf 1155085)) (node (lf 12617973941) (lf 141303082745894) (lf 12617973941) (lf 12617973941)) (node (lf 999917878962176150) (lf 9002704740385986658318) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3522847) (lf 93461844148260) (lf 3522847) (lf 3522847))) (node (node (lf 3556974613) (lf 9372026955618059157562) (lf 3556974613) (lf 3556974613)) (node (lf 12685107357) (lf 630578721601978376) (lf 12685107357) (lf 12685107357)) (node (lf 6376087583) (lf 1098962979258581012) (lf 6376087583) (lf 6376087583)) (node (lf 3277139) (lf 4698030118) (lf 3277139) (lf 3277139))) (node (node (lf 990879889489084556) (lf 909801900177178632) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 114912455598217) (lf 882780298319118344) (lf 114912455598217) (lf 114912455598217)) (node (lf 1974447) (lf 1126010965704917012) (lf 1974447) (lf 1974447)) (node (lf 8043555114444149587984) (lf 1126010965704917042) (lf 8043555114444149587984) (lf 8043555114444149587984))) (node (node (lf 102816082649227) (lf 17247830036) (lf 102816082649227) (lf 102816082649227)) (node (lf 999913480378728590) (lf 76972793561100) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 114852675792889672658419772) (lf 7748542320551616135190) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 8855256902879259574312)))) (node (node (node (node (lf 303113) (lf 9150566937645734903848) (lf 303113) (lf 303113)) (node (lf 1062952877965025420) (lf 141297579343898) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1728595) (lf 882782497342373900) (lf 1728595) (lf 1728595)) (node (lf 2105599) (lf 1125984577425539098) (lf 2105599) (lf 2105599))) (node (node (lf 43432789811215) (lf 8855337975369133785142) (lf 43432789811215) (lf 43432789811215)) (node (lf 104465954168982) (lf 17247830066) (lf 104465954168982) (lf 104465954168982)) (node (lf 1794139) (lf 1098956382188912654) (lf 1794139) (lf 1794139)) (node (lf 3506479) (lf 909834881834975268) (lf 3506479) (lf 3506479))) (node (node (lf 100615985488019) (lf 8043708269816829296716) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226783) (lf 1098953083653881864) (lf 12819226783) (lf 12819226783)) (node (lf 2105567) (lf 115454224154644) (lf 2105567) (lf 2105567)) (node (lf 3309923) (lf 137447141326886) (lf 3309923) (lf 3309923))) (node (node (lf 8191075032088930599054) (lf 909804099200434188) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 119860459298954) (lf 6272532573176966791180) (lf 119860459298954) (lf 119860459298954)) (node (lf 138555110105300) (lf 82466727821334) (lf 138555110105300) (lf 138555110105300)) (node (lf 9371720694350722990108) (lf 111057654333510) (lf 9371720694350722990108) (lf 9371720694350722990108)))) (node (node (node (lf 40134926082057) (lf 8043600165833586163756) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719377) (lf 10804936740) (lf 3288719377) (lf 3288719377)) (node (lf 64327135158341) (lf 909804098462236684) (lf 64327135158341) (lf 64327135158341)) (node (lf 3244303) (lf 1098962979258777626) (lf 3244303) (lf 3244303))) (node (node (lf 7600770206283894702214) (lf 9150666024534118629430) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1531963) (lf 1157540566511796298) (lf 1531963) (lf 1531963)) (node (lf 138003676356811) (lf 8707773007988211138574) (lf 138003676356811) (lf 138003676356811)) (node (lf 3440961) (lf 1062960569982205988) (lf 3440961) (lf 3440961))) (node (node (lf 7969822190145161576584) (lf 9150666042126304673878) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1450145) (lf 9002704737087451774984) (lf 1450145) (lf 1450145)) (node (lf 1621361844068098120) (lf 107756703334420) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3252619) (lf 93463186391082) (lf 3252619) (lf 3252619))) (node (node (lf 30239724216359) (lf 141296774037518) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713566560397) (lf 945832893064839180) (lf 112713566560397) (lf 112713566560397)) (node (lf 113643749955258445950812216) (lf 1062931982679588886) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 6420223629252828135454))) (node (node (node (lf 900812294652559497) (lf 6863008546213539004462) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 168229171806259) (lf 93469293232166) (lf 168229171806259) (lf 168229171806259)) (node (lf 48934106587207) (lf 1125977980355641358) (lf 48934106587207) (lf 48934106587207)) (node (lf 3522841) (lf 1098962979259219994) (lf 3522841) (lf 3522841))) (node (node (lf 114908697059465) (lf 9298086856935755857978) (lf 114908697059465) (lf 114908697059465)) (node (lf 1126004373065261226) (lf 1157562559026380908) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14832853205) (lf 82471291109396) (lf 14832853205) (lf 14832853205)) (node (lf 3539273) (lf 134148338384932) (lf 3539273) (lf 3539273))) (node (node (lf 120409073901723) (lf 88519813005320) (lf 120409073901723) (lf 120409073901723)) (node (lf 179226167279687) (lf 882780298319020040) (lf 179226167279687) (lf 179226167279687)) (node (lf 13429788193594314407980) (lf 111055641034772) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3416479) (lf 945863679390810162) (lf 3416479) (lf 3416479))) (node (node (lf 101166882300040) (lf 2550407188) (lf 101166882300040) (lf 101166882300040)) (node (lf 44535523106831) (lf 693631311784656908) (lf 44535523106831) (lf 44535523106831)) (node (lf 13946306041455445885018) (lf 82470351814678) (lf 13946306041455445885018) (lf 13946306041455445885018)) (lf 6862963506918730334248))) (node (node (node (lf 42334217805837) (lf 9372026949020989390894) (lf 42334217805837) (lf 42334217805837)) (node (lf 16376103093) (lf 93469293297706) (lf 16376103093) (lf 16376103093)) (node (lf 122060220809366) (lf 78068681310222) (lf 122060220809366) (lf 122060220809366)) (node (lf 3260711) (lf 945849385739436068) (lf 3260711) (lf 3260711))) (node (node (lf 46732801187861) (lf 7600977402648716738632) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992669) (lf 639585916427550728) (lf 12684992669) (lf 12684992669)) (node (lf 8523603999) (lf 93461307228180) (lf 8523603999) (lf 8523603999)) (node (lf 3391829) (lf 134148203626534) (lf 3391829) (lf 3391829))) (node (node (lf 1302559) (lf 1157554855733985288) (lf 1302559) (lf 1302559)) (node (lf 118761216090248) (lf 1062924286098292744) (lf 118761216090248) (lf 118761216090248)) (node (lf 1695919) (lf 115456640434196) (lf 1695919) (lf 1695919)) (node (lf 9150404794865009737744) (lf 107759119417412) (lf 9150404794865009737744) (lf 9150404794865009737744))) (node (node (lf 1417261) (lf 1157509776696098838) (lf 1417261) (lf 1417261)) (node (lf 5436465169) (lf 1125976880844144652) (lf 5436465169) (lf 5436465169)) (node (lf 139105067245789) (lf 909809596020375574) (lf 139105067245789) (lf 139105067245789)) (lf 7600896320263237877800)))) (node (node (node (node (lf 565261) (lf 9372026945722454507560) (lf 565261) (lf 565261)) (node (lf 34637770743847) (lf 141297579786266) (lf 34637770743847) (lf 34637770743847)) (node (lf 185823505596499) (lf 1098955282677383180) (lf 185823505596499) (lf 185823505596499)) (node (lf 3219847) (lf 84667093270554) (lf 3219847) (lf 3219847))) (node (node (lf 1216014783430770703) (lf 9150503894947532996662) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12752183446) (lf 141304022384690) (lf 12752183446) (lf 12752183446)) (node (lf 52232909905995) (lf 7453250295785603809294) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277107) (lf 1098986069003108388) (lf 3277107) (lf 3277107))) (node (node (lf 7895918115861830975622) (lf 9372026965513663807564) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564861) (lf 675614713446580232) (lf 1564861) (lf 1564861)) (node (lf 1810593) (lf 7919157268) (lf 1810593) (lf 1810593)) (node (lf 3178861) (lf 1098989367538040870) (lf 3178861) (lf 3178861))) (node (node (lf 270367) (lf 1157554856002420748) (lf 270367) (lf 270367)) (node (lf 59928551710789) (lf 639588119879991308) (lf 59928551710789) (lf 59928551710789)) (node (lf 69827109511255) (lf 945838390623109142) (lf 69827109511255) (lf 69827109511255)) (node (lf 9150395794262824747036) (lf 115456640614482) (lf 9150395794262824747036) (lf 9150395794262824747036)))) (node (node (node (lf 92919001325703) (lf 8043618180232095678508) (lf 92919001325703) (lf 92919001325703)) (node (lf 3288670225) (lf 111061479538724) (lf 3288670225) (lf 3288670225)) (node (lf 102762974726248130400632852) (lf 78067741655054) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3440913) (lf 7748515301152875118618) (lf 3440913) (lf 3440913))) (node (node (lf 7600842271574514024582) (lf 9372080996614564446262) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34638576115755) (lf 141300801126474) (lf 34638576115755) (lf 34638576115755)) (node (lf 138003407855771) (lf 693636807732150292) (lf 138003407855771) (lf 138003407855771)) (node (lf 3547567) (lf 115455700910116) (lf 3547567) (lf 3547567))) (node (node (lf 50029859676187) (lf 9150666044325327929434) (lf 50029859676187) (lf 50029859676187)) (node (lf 1613893) (lf 74770146426888) (lf 1613893) (lf 1613893)) (node (lf 8255283307) (lf 6979731476) (lf 8255283307) (lf 8255283307)) (node (lf 3408249) (lf 882798992432857130) (lf 3408249) (lf 3408249))) (node (node (lf 1384489) (lf 1157540562485264398) (lf 1384489) (lf 1384489)) (node (lf 130306155323589) (lf 76973732954124) (lf 130306155323589) (lf 130306155323589)) (node (lf 140754200232120) (lf 7231889371298733047830) (lf 140754200232120) (lf 140754200232120)) (lf 8043555122140730982430))) (node (node (node (lf 13624254603) (lf 8043618181331607306286) (lf 13624254603) (lf 13624254603)) (node (lf 64325524299827) (lf 17247387686) (lf 64325524299827) (lf 64325524299827)) (node (lf 65426781003847) (lf 7231799294908138962958) (lf 65426781003847) (lf 65426781003847)) (node (lf 3293467) (lf 4697931812) (lf 3293467) (lf 3293467))) (node (node (lf 7674638256168252833928) (lf 9298122885732774887482) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1126004372998013082) (lf 630578715964833800) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832804045) (lf 765696601867108372) (lf 14832804045) (lf 14832804045)) (node (lf 3293515) (lf 882798990016725030) (lf 3293515) (lf 3293515))) (node (node (lf 8043618171440365453450) (lf 1157509775756574728) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729259987013) (lf 74773770321928) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057627309) (lf 134148203790356) (lf 132507057627309) (lf 132507057627309)) (node (lf 3359103) (lf 1126007667169984562) (lf 3359103) (lf 3359103))) (node (node (lf 58827831894059) (lf 10804936724) (lf 58827831894059) (lf 58827831894059)) (node (lf 12322848423588720590862) (lf 693631316348059660) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 140204578660539) (lf 8707745990788493377558) (lf 140204578660539) (lf 140204578660539)) (lf 8855220874082240544808))) (node (node (node (lf 112710479093899) (lf 9371765743541136310324) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339772796951) (lf 1157536166317735978) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120901717) (lf 945833992576598030) (lf 8120901717) (lf 8120901717)) (node (lf 3424553) (lf 93466407551012) (lf 3424553) (lf 3424553))) (node (node (lf 47830836387863) (lf 8855365006862502707272) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341807) (lf 675614712372822024) (lf 4228341807) (lf 4228341807)) (node (lf 14967070879) (lf 111055640756244) (lf 14967070879) (lf 14967070879)) (node (lf 3539291) (lf 945863679390810150) (lf 3539291) (lf 3539291))) (node (node (lf 34636696838159) (lf 639588121557712908) (lf 34636696838159) (lf 34636696838159)) (node (lf 58829979639883) (lf 8707745983091911983112) (lf 58829979639883) (lf 58829979639883)) (node (lf 13577380161131920359472) (lf 137447141605396) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 9150485859658302554128) (lf 909834883848290372) (lf 9150485859658302554128) (lf 9150485859658302554128))) (node (node (lf 59927477723179) (lf 1157518572789252118) (lf 59927477723179) (lf 59927477723179)) (node (lf 7583965257) (lf 76970511876108) (lf 7583965257) (lf 7583965257)) (node (lf 9445872510601273245884) (lf 1062931983351250966) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 7600959370658021179432)))) (node (node (node (node (lf 9592613182896179609608) (lf 6862972516317008347180) (lf 9592613182896179609608) (lf 9592613182896179609608)) (node (lf 11142112670088899641358) (lf 2550431777) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 120410953375891) (lf 7453367388276404027404) (lf 120410953375891) (lf 120410953375891)) (node (lf 3350935) (lf 1125984577425555482) (lf 3350935) (lf 3350935))) (node (node (lf 113809185431687) (lf 7896161326730020814902) (lf 113809185431687) (lf 113809185431687)) (node (lf 3825639465) (lf 141300398473284) (lf 3825639465) (lf 3825639465)) (node (lf 67626072629275) (lf 909805195020877838) (lf 67626072629275) (lf 67626072629275)) (node (lf 3391797) (lf 115454224416804) (lf 3391797) (lf 3391797))) (node (node (lf 1253401) (lf 9298140911126400680014) (lf 1253401) (lf 1253401)) (node (lf 2105535) (lf 7453160220494521352200) (lf 2105535) (lf 2105535)) (node (lf 2105553) (lf 93463186325524) (lf 2105553) (lf 2105553)) (node (lf 3457393) (lf 1098993765584617510) (lf 3457393) (lf 3457393))) (node (node (lf 1319071) (lf 1157507577135939598) (lf 1319071) (lf 1319071)) (node (lf 44535388872717) (lf 693631310173995020) (lf 44535388872717) (lf 44535388872717)) (node (lf 1684415537923154006) (lf 82471291224086) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 8043618171436002656284))) (node (node (node (lf 110511187435657) (lf 8043699245025388494892) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702673) (lf 17247830052) (lf 11879702673) (lf 11879702673)) (node (lf 121510330785989) (lf 882783596853755918) (lf 121510330785989) (lf 121510330785989)) (node (lf 3211543) (lf 84669375234074) (lf 3211543) (lf 3211543))) (node (node (lf 44531361898509) (lf 9150485882748046737466) (lf 44531361898509) (lf 44531361898509)) (node (lf 67623924949019) (lf 141301337997394) (lf 67623924949019) (lf 67623924949019)) (node (lf 9224371956933029675162) (lf 82466727706644) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227975) (lf 1126015363751493668) (lf 3227975) (lf 3227975))) (node (node (lf 1270064576834289691) (lf 9372081016405773746266) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 117111747322053) (lf 945830694041714696) (lf 117111747322053) (lf 117111747322053)) (node (lf 8255266859) (lf 107756837699604) (lf 8255266859) (lf 8255266859)) (node (lf 3506553) (lf 1062942977796128810) (lf 3506553) (lf 3506553))) (node (node (lf 57727112241161) (lf 141296774594574) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886822541) (lf 675616913275142156) (lf 130305886822541) (lf 130305886822541)) (node (lf 69827377979451) (lf 765694407004733462) (lf 69827377979451) (lf 69827377979451)) (lf 9371765731446508404766))) (node (node (node (lf 11476885643) (lf 8855337970971087274030) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864357) (lf 141301337702438) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 693632410356760590) (lf 65426780905495) (lf 65426780905495)) (node (lf 3490077) (lf 129749620146212) (lf 3490077) (lf 3490077))) (node (node (lf 115459056910483) (lf 9298140900131284402234) (lf 115459056910483) (lf 115459056910483)) (node (lf 8389107757) (lf 630578717978099720) (lf 8389107757) (lf 8389107757)) (node (lf 14832738461) (lf 909811792090447892) (lf 14832738461) (lf 14832738461)) (node (lf 3359055) (lf 1062942977795899430) (lf 3359055) (lf 3359055))) (node (node (lf 51131384569877) (lf 141296371384328) (lf 51131384569877) (lf 51131384569877)) (node (lf 57729259986953) (lf 765686706799460360) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957301805228) (lf 111057654333460) (lf 131957301805228) (lf 131957301805228)) (node (lf 3506559) (lf 134148203790386) (lf 3506559) (lf 3506559))) (node (node (lf 1342130966965354539) (lf 17247551508) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 14966972619) (lf 882782497342259212) (lf 14966972619) (lf 14966972619)) (node (lf 138555311210682) (lf 82470351978518) (lf 138555311210682) (lf 138555311210682)) (lf 7600869298665473605672))) (node (node (node (lf 112711552966797) (lf 7379535399074901999670) (lf 112711552966797) (lf 112711552966797)) (node (lf 65425170161715) (lf 141298653642794) (lf 65425170161715) (lf 65425170161715)) (node (lf 14564384981) (lf 78073244712974) (lf 14564384981) (lf 14564384981)) (node (lf 3244331) (lf 111055640870948) (lf 3244331) (lf 3244331))) (node (node (lf 1252047979033067543) (lf 9150548940839411433544) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228309023) (lf 765686706262409224) (lf 4228309023) (lf 4228309023)) (node (lf 17114587343) (lf 134148203511828) (lf 17114587343) (lf 17114587343)) (node (lf 3473761) (lf 107760058925094) (lf 3473761) (lf 3473761))) (node (node (lf 86441664234464075638292494) (lf 1157507577001721868) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1486246157188972619) (lf 1098953083654291464) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 68727597867093) (lf 137447141720084) (lf 68727597867093) (lf 68727597867093)) (node (lf 7600878297068635340824) (lf 8707809066472044118084) (lf 7600878297068635340824) (lf 7600878297068635340824))) (node (node (lf 90673421238059478307651596) (lf 141297311350806) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027448521) (lf 1062926485121449996) (lf 14027448521) (lf 14027448521)) (node (lf 17114816735) (lf 882790193923653658) (lf 17114816735) (lf 17114816735)) (lf 9371846801737359360040))))) (node (node (node (node (node (lf 9799024774) (lf 8855401018067335692328) (lf 9799024774) (lf 9799024774)) (node (lf 846773498580123788) (lf 141297579229210) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16174948553) (lf 7748398199865981878284) (lf 16174948553) (lf 16174948553)) (node (lf 1056893) (lf 1062934181702828058) (lf 1056893) (lf 1056893))) (node (node (lf 918828892453732493) (lf 9297996782744185028662) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 65425170161703) (lf 17247551538) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564368537) (lf 909805195020779534) (lf 14564368537) (lf 14564368537)) (node (lf 3506477) (lf 7919255588) (lf 3506477) (lf 3506477))) (node (node (lf 100615985504407) (lf 9298276015816687157320) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819325103) (lf 945830694041583624) (lf 12819325103) (lf 12819325103)) (node (lf 1827037) (lf 107756703236116) (lf 1827037) (lf 1827037)) (node (lf 3195235) (lf 129749620408358) (lf 3195235) (lf 3195235))) (node (node (lf 122606218076303) (lf 1157518572118163468) (lf 122606218076303) (lf 122606218076303)) (node (lf 119860593524939) (lf 1062924286769856520) (lf 119860593524939) (lf 119860593524939)) (node (lf 1675407239156768820) (lf 9224065673668950442006) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 9371657643955939688476) (lf 1126007667170279492) (lf 9371657643955939688476) (lf 9371657643955939688476)))) (node (node (node (lf 1122313) (lf 7600869300864496861228) (lf 1122313) (lf 1122313)) (node (lf 855780697969082510) (lf 93467145748516) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 119861130453138) (lf 1098955282677547020) (lf 119861130453138) (lf 119861130453138)) (node (lf 3514795) (lf 84667093368858) (lf 3514795) (lf 3514795))) (node (node (lf 96217938911367) (lf 9298122883533751631926) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416622745) (lf 141303082745926) (lf 12416622745) (lf 12416622745)) (node (lf 138003542139083) (lf 7453367389375915655182) (lf 138003542139083) (lf 138003542139083)) (node (lf 3350935) (lf 137447141326884) (lf 3350935) (lf 3350935))) (node (node (lf 119307280507017) (lf 9372081013107238862932) (lf 119307280507017) (lf 119307280507017)) (node (lf 1515697) (lf 693629111956094984) (lf 1515697) (lf 1515697)) (node (lf 66528037642281) (lf 1098971775351734292) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277173) (lf 1126034055449444390) (lf 3277173) (lf 3277173))) (node (node (lf 3557105701) (lf 141296773939214) (lf 3557105701) (lf 3557105701)) (node (lf 114912724082829) (lf 882782497342128140) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528440393833) (lf 82468070014998) (lf 66528440393833) (lf 66528440393833)) (lf 9371927859933582409756))) (node (node (node (lf 900812294115631238) (lf 9298140892434703007788) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1378133375436881971) (lf 17247944740) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1098999269854716114) (lf 1062927584632930318) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3424537) (lf 8707809043382299934746) (lf 3424537) (lf 3424537))) (node (node (lf 79724190736521) (lf 9298077849736501100602) (lf 79724190736521) (lf 79724190736521)) (node (lf 138001528610987) (lf 141304022384744) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241820749) (lf 82470351585300) (lf 6241820749) (lf 6241820749)) (node (lf 3408201) (lf 1099008059235991588) (lf 3408201) (lf 3408201))) (node (node (lf 102814874558603) (lf 17247830049) (lf 102814874558603) (lf 102814874558603)) (node (lf 47834058006599) (lf 1125974681820889096) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129722466349) (lf 1098986069003108372) (lf 62129722466349) (lf 62129722466349)) (node (lf 3277179) (lf 93466408058922) (lf 3277179) (lf 3277179))) (node (node (lf 12349472937) (lf 141297579147284) (lf 12349472937) (lf 12349472937)) (node (lf 1695823) (lf 675616917838544908) (lf 1695823) (lf 1695823)) (node (lf 69827243630651) (lf 82468070113302) (lf 69827243630651) (lf 69827243630651)) (lf 9371927861033094037534))) (node (node (node (lf 24740957921293) (lf 9371909855430677545006) (lf 24740957921293) (lf 24740957921293)) (node (lf 134153036562613) (lf 141303619682342) (lf 134153036562613) (lf 134153036562613)) (node (lf 999917878962176150) (lf 693632415859687438) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3178789) (lf 882798990016725028) (lf 3178789) (lf 3178789))) (node (node (lf 5704458261) (lf 9298276008120105762874) (lf 5704458261) (lf 5704458261)) (node (lf 16980091067) (lf 630578722541502472) (lf 16980091067) (lf 16980091067)) (node (lf 8523604055) (lf 84670314397716) (lf 8523604055) (lf 8523604055)) (node (lf 3293523) (lf 111055640870950) (lf 3293523) (lf 3293523))) (node (node (lf 990895282853224602) (lf 1157536164036034568) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 119310502109321) (lf 74771488718856) (lf 119310502109321) (lf 119310502109321)) (node (lf 16174932143) (lf 115455700910100) (lf 16174932143) (lf 16174932143)) (node (lf 9371720687753653223440) (lf 115456640434226) (lf 9371720687753653223440) (lf 9371720687753653223440))) (node (node (lf 95669055742090) (lf 141303082745876) (lf 95669055742090) (lf 95669055742090)) (node (lf 5436465229) (lf 1062926485121433612) (lf 5436465229) (lf 5436465229)) (node (lf 114852675792889672658288700) (lf 909809595080851478) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 9150404808059149271080)))) (node (node (node (node (lf 565257) (lf 9371927866530652176424) (lf 565257) (lf 565257)) (node (lf 1433647) (lf 1157532866709061658) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 76970511974412) (lf 50033618231379) (lf 50033618231379)) (node (lf 2105597) (lf 765696601867206682) (lf 2105597) (lf 2105597))) (node (node (lf 43433863667727) (lf 9150485880549023481910) (lf 43433863667727) (lf 43433863667727)) (node (lf 12752191671) (lf 141303082745906) (lf 12752191671) (lf 12752191671)) (node (lf 51133398278219) (lf 78073244729358) (lf 51133398278219) (lf 51133398278219)) (node (lf 3162419) (lf 945863679390810148) (lf 3162419) (lf 3162419))) (node (node (lf 118208171532435) (lf 8855419052257054507084) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114325151) (lf 74774709698568) (lf 17114325151) (lf 17114325151)) (node (lf 1826977) (lf 6979633172) (lf 1826977) (lf 1826977)) (node (lf 3342691) (lf 945866977925742630) (lf 3342691) (lf 3342691))) (node (node (lf 8191210140627843104918) (lf 1157536164304470028) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 119860593516682) (lf 639588116256112652) (lf 119860593516682) (lf 119860593516682)) (node (lf 138555110105268) (lf 882787994900398102) (lf 138555110105268) (lf 138555110105268)) (node (lf 6862972507520915324956) (lf 111058593857606) (lf 6862972507520915324956) (lf 6862972507520915324956)))) (node (node (node (lf 84122371432583) (lf 9371765739143089799212) (lf 84122371432583) (lf 84122371432583)) (node (lf 7583703087) (lf 8657453092) (lf 7583703087) (lf 7583703087)) (node (lf 46734814781461) (lf 8707809035685718540300) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293455) (lf 84670314594330) (lf 3293455) (lf 3293455))) (node (node (lf 7600842263877932630150) (lf 9372026953419035902006) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33539064487979) (lf 141300801011786) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003676356763) (lf 909805197973864462) (lf 138003676356763) (lf 138003676356763)) (node (lf 3473729) (lf 1098989367538040868) (lf 3473729) (lf 3473729))) (node (node (lf 972878685320454280) (lf 9372026971011221946454) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105521) (lf 693629117324804104) (lf 2105521) (lf 2105521)) (node (lf 1621361844068098088) (lf 4698030100) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3277175) (lf 909820588183666730) (lf 3277175) (lf 3277175))) (node (node (lf 161631296618535) (lf 1157532865903755278) (lf 161631296618535) (lf 161631296618535)) (node (lf 130306960629963) (lf 76972793430028) (lf 130306960629963) (lf 130306960629963)) (node (lf 113643749955258445145505848) (lf 82471291240470) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 7379454321087469649950))) (node (node (node (lf 9597722763) (lf 7896026214343152943150) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 141298653020198) (lf 1482805) (lf 1482805)) (node (lf 65426915254355) (lf 675618011847245838) (lf 65426915254355) (lf 65426915254355)) (node (lf 3195163) (lf 93461307244580) (lf 3195163) (lf 3195163))) (node (node (lf 114908697043081) (lf 9371873833230728282170) (lf 114908697043081) (lf 114908697043081)) (node (lf 1126004373065261210) (lf 141303619698804) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832853197) (lf 1125982378402168852) (lf 14832853197) (lf 14832853197)) (node (lf 3195211) (lf 1126034055449444388) (lf 3195211) (lf 3195211))) (node (node (lf 120409073868947) (lf 141296371138568) (lf 120409073868947) (lf 120409073868947)) (node (lf 179226167328839) (lf 74771488620552) (lf 179226167328839) (lf 179226167328839)) (node (lf 13429734148749316948012) (lf 115454224416788) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3441021) (lf 107759119401010) (lf 3441021) (lf 3441021))) (node (node (lf 101166882300040) (lf 10804838420) (lf 101166882300040) (lf 101166882300040)) (node (lf 52232104534087) (lf 7231817308207136849932) (lf 52232104534087) (lf 52232104534087)) (node (lf 13946297033705294348346) (lf 1062931982679687190) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 9297933724652820332584))) (node (node (node (lf 95117487743115) (lf 9372062977818008420398) (lf 95117487743115) (lf 95117487743115)) (node (lf 134153036562613) (lf 141298653085738) (lf 134153036562613) (lf 134153036562613)) (node (lf 5973401673) (lf 882783596853886990) (lf 5973401673) (lf 5973401673)) (node (lf 3309863) (lf 93465468026916) (lf 3309863) (lf 3309863))) (node (node (lf 5704687637) (lf 8043699260418551283784) (lf 5704687637) (lf 5704687637)) (node (lf 16980091053) (lf 639585917232857096) (lf 16980091053) (lf 16980091053)) (node (lf 14967070935) (lf 3355738132) (lf 14967070935) (lf 14967070935)) (node (lf 3424597) (lf 137447141163046) (lf 3424597) (lf 3424597))) (node (node (lf 17044242358287) (lf 1157559253780561928) (lf 17044242358287) (lf 17044242358287)) (node (lf 972891882211803272) (lf 1098953083654127624) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 17114456239) (lf 1126015363751493652) (lf 17114456239) (lf 17114456239)) (node (lf 9371765723749927010320) (lf 1062957271447289924) (lf 9371765723749927010320) (lf 9371765723749927010320))) (node (node (lf 59926672416811) (lf 88520752660502) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436448841) (lf 765688905285812236) (lf 5436448841) (lf 5436448841)) (node (lf 139104664527037) (lf 9224281846451064619030) (lf 139104664527037) (lf 139104664527037)) (lf 8855274917277769089064)))) (node (node (node (node (lf 303125) (lf 9298275998224501112872) (lf 303125) (lf 303125)) (node (lf 25841409253391) (lf 1157554856941944858) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410953392339) (lf 76973733199884) (lf 120410953392339) (lf 120410953392339)) (node (lf 3252619) (lf 945840589646381082) (lf 3252619) (lf 3252619))) (node (node (lf 96216999387275) (lf 9371864823832450269238) (lf 96216999387275) (lf 96216999387275)) (node (lf 3825655861) (lf 141300398080068) (lf 3825655861) (lf 3825655861)) (node (lf 67626072694859) (lf 8707628892800135020558) (lf 67626072694859) (lf 67626072694859)) (node (lf 3309875) (lf 107760058925092) (lf 3309875) (lf 3309875))) (node (node (lf 7896026205551489900690) (lf 9372062994310682837068) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564857) (lf 6272568599774962565128) (lf 1564857) (lf 1564857)) (node (lf 1777873) (lf 137447141064724) (lf 1777873) (lf 1777873)) (node (lf 3244397) (lf 111058593857574) (lf 3244397) (lf 3244397))) (node (node (lf 270365) (lf 1157562552583929868) (lf 270365) (lf 270365)) (node (lf 42336231399437) (lf 8707502790911056789516) (lf 42336231399437) (lf 42336231399437)) (node (lf 69827109511223) (lf 82470351699990) (lf 69827109511223) (lf 69827109511223)) (node (lf 9371756723147742019612) (lf 1126034055449444456) (lf 9371756723147742019612) (lf 9371756723147742019612)))) (node (node (node (lf 110511187370119) (lf 9297996777246626889772) (lf 110511187370119) (lf 110511187370119)) (node (lf 7583703081) (lf 141300800765988) (lf 7583703081) (lf 7583703081)) (node (lf 102762974726248130400518164) (lf 78067875872782) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3457297) (lf 882790196339834906) (lf 3457297) (lf 3457297))) (node (node (lf 1187857) (lf 7527172404258653405242) (lf 1187857) (lf 1187857)) (node (lf 67624193450027) (lf 1157562556744679498) (lf 67624193450027) (lf 67624193450027)) (node (lf 138003407790235) (lf 82465788182548) (lf 138003407790235) (lf 138003407790235)) (node (lf 3178821) (lf 1062964968028782628) (lf 3178821) (lf 3178821))) (node (node (lf 50031738724379) (lf 9372026973210245202010) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412161093) (lf 882780298319003656) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315742795) (lf 129749620244500) (lf 7315742795) (lf 7315742795)) (node (lf 3424633) (lf 882798993372381226) (lf 3424633) (lf 3424633))) (node (node (lf 26940786663461) (lf 141296774479886) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724033677) (lf 1125976880844013580) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056315) (lf 765694404723032086) (lf 2056315) (lf 2056315)) (lf 7600878300367170224158))) (node (node (node (lf 10403045515) (lf 8855274920576303972398) (lf 10403045515) (lf 10403045515)) (node (lf 29140480991253) (lf 4697931809) (lf 29140480991253) (lf 29140480991253)) (node (lf 47834326425623) (lf 7748308128972945932302) (lf 47834326425623) (lf 47834326425623)) (node (lf 3375389) (lf 111055640772644) (lf 3375389) (lf 3375389))) (node (node (lf 10403111059) (lf 9371909862027747311674) (lf 10403111059) (lf 10403111059)) (node (lf 4094124085) (lf 5534653800828964536328) (lf 4094124085) (lf 4094124085)) (node (lf 16980353237) (lf 84665750994964) (lf 16980353237) (lf 16980353237)) (node (lf 3342667) (lf 93463186325542) (lf 3342667) (lf 3342667))) (node (node (lf 8043618172539877081226) (lf 88519813136392) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 40136939708425) (lf 1098953083654029320) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127393965) (lf 7919419412) (lf 139104127393965) (lf 139104127393965)) (node (lf 3383707) (lf 111055641034802) (lf 3383707) (lf 3383707))) (node (node (lf 1342104577880981547) (lf 17247387668) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14027448523) (lf 76968364376076) (lf 14027448523) (lf 14027448523)) (node (lf 139654890217690) (lf 9002893895968383074326) (lf 139654890217690) (lf 139654890217690)) (lf 9150368779262130241576))) (node (node (node (lf 95118293082253) (lf 9371864822732938641460) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424767508531) (lf 1157540564364312618) (lf 65424767508531) (lf 65424767508531)) (node (lf 5973385241) (lf 78072305188878) (lf 5973385241) (lf 5973385241)) (node (lf 3506473) (lf 1125993373518610468) (lf 3506473) (lf 3506473))) (node (node (lf 47832447000599) (lf 9150512912042392404040) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341791) (lf 693629111150739464) (lf 4228341791) (lf 4228341791)) (node (lf 14967038159) (lf 115454224138260) (lf 14967038159) (lf 14967038159)) (node (lf 3318163) (lf 107759119400998) (lf 3318163) (lf 3318163))) (node (node (lf 52228882882575) (lf 1157503178955145228) (lf 52228882882575) (lf 52228882882575)) (node (lf 1486237360290627659) (lf 909801896486158344) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16175177937) (lf 129750291808276) (lf 16175177937) (lf 16175177937)) (node (lf 8043699229632225706000) (lf 8707773037675025088580) (lf 8043699229632225706000) (lf 8043699229632225706000))) (node (node (lf 59926403964941) (lf 141297310908438) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436416017) (lf 909804095509151756) (lf 5436416017) (lf 5436416017)) (node (lf 2089087) (lf 84664945770522) (lf 2089087) (lf 2089087)) (lf 7896107275837910876200)))) (node (node (node (node (lf 9597689991) (lf 7527055302971760164908) (lf 9597689991) (lf 9597689991)) (node (lf 97318524510351) (lf 10804838436) (lf 97318524510351) (lf 97318524510351)) (node (lf 119861130461395) (lf 7748515293456293724172) (lf 119861130461395) (lf 119861130461395)) (node (lf 3375365) (lf 765696602404110362) (lf 3375365) (lf 3375365))) (node (node (lf 113810124972175) (lf 9371900852629469298742) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639541) (lf 1157562556342026308) (lf 8120639541) (lf 8120639541)) (node (lf 104576584825608357357961242) (lf 78072305303566) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522871) (lf 6979895332) (lf 3522871) (lf 3522871))) (node (node (lf 13745439023113) (lf 9150666037728258162766) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548473) (lf 675614717875765256) (lf 1548473) (lf 1548473)) (node (lf 1712289) (lf 909820588183601172) (lf 1712289) (lf 1712289)) (node (lf 3482023) (lf 115456640434214) (lf 3482023) (lf 3482023))) (node (node (lf 1319069) (lf 1157509776159227918) (lf 1319069) (lf 1319069)) (node (lf 59928551661581) (lf 76968230027276) (lf 59928551661581) (lf 59928551661581)) (node (lf 1684415537923153974) (lf 1125982378402283542) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 9371783744745506291740))) (node (node (node (lf 110512261177481) (lf 9371864818334892130348) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686289) (lf 129753177489444) (lf 11879686289) (lf 11879686289)) (node (lf 134704470319301) (lf 78070023356430) (lf 134704470319301) (lf 134704470319301)) (node (lf 3277079) (lf 1062934181703106586) (lf 3277079) (lf 3277079))) (node (node (lf 26939175854089) (lf 9298059835337991585850) (lf 26939175854089) (lf 26939175854089)) (node (lf 67623924883483) (lf 1157562557281550418) (lf 67623924883483) (lf 67623924883483)) (node (lf 9224371956933029609626) (lf 882787994900283412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260743) (lf 129749620686884) (lf 3260743) (lf 3260743))) (node (node (lf 87421711769747) (lf 9298276037806919712880) (lf 87421711769747) (lf 87421711769747)) (node (lf 116561924391109) (lf 74773770305544) (lf 116561924391109) (lf 116561924391109)) (node (lf 7181262891) (lf 909834881834975252) (lf 7181262891) (lf 7181262891)) (node (lf 3539321) (lf 1098971775351963690) (lf 3539321) (lf 3539321))) (node (node (lf 57727112224777) (lf 1157562552718147598) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854109071898132676) (lf 7231799293808627335180) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727732002907) (lf 8707628897198181531670) (lf 68727732002907) (lf 68727732002907)) (lf 9371783745845017919518))) (node (node (node (lf 13624369291) (lf 9150485876150976970798) (lf 13624369291) (lf 13624369291)) (node (lf 64324987297813) (lf 6979633185) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748119) (lf 693632410490978318) (lf 119311441748119) (lf 119311441748119)) (node (lf 3359007) (lf 134148203528228) (lf 3359007) (lf 3359007))) (node (node (lf 1946361877) (lf 9371927876426256826426) (lf 1946361877) (lf 1946361877)) (node (lf 8389107741) (lf 7231754255613330292744) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 945840589646282772) (lf 16980353181) (lf 16980353181)) (node (lf 3162451) (lf 93466407551014) (lf 3162451) (lf 3162451))) (node (node (lf 85837127663781805736280084) (lf 1157532865501102088) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259970569) (lf 7231889363602151653384) (lf 57729259970569) (lf 57729259970569)) (node (lf 138554371571884) (lf 1062960569982205972) (lf 138554371571884) (lf 138554371571884)) (node (lf 3539327) (lf 7919419442) (lf 3539327) (lf 3539327))) (node (node (lf 1342130966965370923) (lf 111055640731668) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 122609439694991) (lf 76970511859724) (lf 122609439694991) (lf 122609439694991)) (node (lf 139654822838458) (lf 1062931982679851030) (lf 139654822838458) (lf 139654822838458)) (lf 6863008542915004121128))) (node (node (node (lf 774704907479523466) (lf 7896044233139708969014) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 30239992635415) (lf 1157562554597195818) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384969) (lf 1125977980355772430) (lf 14564384969) (lf 14564384969)) (node (lf 3260715) (lf 115454224252964) (lf 3260715) (lf 3260715))) (node (node (lf 1252047979033116695) (lf 8855419050058031251528) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8523341879) (lf 74770146295816) (lf 8523341879) (lf 8523341879)) (node (lf 14966972575) (lf 7919140884) (lf 14966972575) (lf 14966972575)) (node (lf 3490145) (lf 1126007667169984550) (lf 3490145) (lf 3490145))) (node (node (lf 86441664369572614550798358) (lf 1157509776025010188) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 120410416455883) (lf 74774710108168) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727597867061) (lf 693636808403271702) (lf 68727597867061) (lf 68727597867061)) (node (lf 7896026202248525037592) (lf 945863681806843972) (lf 7896026202248525037592) (lf 7896026202248525037592))) (node (node (lf 90673421238059478307602444) (lf 1157554856673509398) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027448465) (lf 1098955282677284876) (lf 14027448465) (lf 14027448465)) (node (lf 17114816703) (lf 84667093254170) (lf 17114816703) (lf 17114816703)) (lf 9371864816135868874792))))))
set_option maxRecDepth 524288 in
private def p29019 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdfc1f2506d8d560c4a7d1c5231f46076a835c217035d41a61fe83e4a01718a4381463da01618f2833c6fb0dff1d3437646db8c4e1bfc28246878a0a1be43158755209107fe16e81fe899314241f241ff899215240ff83a10d0e1c0436d50658eae1d52831c7430c79418675e84991d651a763a6869c8ca31cb4328505f857a3caa525c40d01b9260e4c18981066529265248a4b066541760d0812d0a320cca82dc2b919d9099e1748266825306840944a6d87a20d2a527ca6f14da0cca526ca4d149e0cca819d0330c79416638c867ea0af14fc0ed5055801633d27e8c53f06f23f440ee50538a720772096c1a10259414629c8eaca09f40cc33446198a6e1862826d02f0dc51af631686bca06f115c81b834c8c5b1cb4316504b8eae1a82275c60509d617ea824c6050bf5411e3a68658a08b182c2ba83130e3a1c7c35746078c0e182c2a64619827a194c30c86d306f9410e3968744a0831d5c36e47158e821c5281ecfd106f540c680881ae8fdf1c1c291463f8cda172e38c863e8297144c2868331063a052c25e80d9031d171e24d903a8b831474198832f00f603422dfc60f0c1a16fc2e085c70b9624f23f5c6130c221fc43f585250fdd16fe307860d2062237c2df88eaa06317142dc88dca00724c41a550018dee1b0230ec671082a18743744fff842e077a7fec5990a560d321bbc6130c1e0df41bb85370722156453d4acf800e007c0e64a9d82da04f2476c6130c2223b2341c61d0d052a1629f837d1fa2077a4f5cfc30695210e30e86708da319c41a7864f8c3a1b0a30dc6bb069d185618e86130c1e183419288430da215c410785d70bb2123415682cb03c208942ad861b13ba0a0450c89bd15922b144f68ab509622af452381af0cd2185432786910dc204ec125841301da27aa523c1bb148d27b61e8903093bb40040d9461b891a186c5548aa709620a0455085371fc11b46307860d0da2175a4b8c2811ffa3fca4aac1af12631b0437b866e8da30f1c421831d06560a3c24686d109620dfc30d8931157a255430a86bb06962b144aec35106aa0d0454e49558c22183c370841308520d1454e842d0b1a2b3a498c60f0c1a0a044aa86150d2224c412649558cd21aec0d8834f069611544968ab88c372a8c5548a110c36183c3068931855a176230dcff30d261a5c30b861b0ca21b9c09d841301d62772368c48d078e210c18e832b051e184c307860d0a3a143419285d9055a0b2c1f2805912622aa45508ff30d26185c368837706fa0e4429b8559154d24c6289850d097624c450c8a15050225741a7834b08ba0d744f6904112a925767ff86ba92631234309860f12622ad4562895d06961aec30a86cf06ee0df41c885370ab22b224aec35106aa0d7454e8971003e400c1a149319fe60a0434886930c2a185c33486bb0ca206c41a7834b0896117449689fd01b2008c09e816d023524b630986110a5214ac45648438c1e1834289850d064a0c7454985d70bb212341658843125a12ec4988a8c925b0f1c24684b1207a2a2a422d035069d210e192831d0c1e183442185d90596175c24686110b1a2a4c30985190a1a15c410781e1044a2a1c546855b135a21142588a8b08c6115420a86e10c2a19a435d81af069a23b6294852b125921165478a8d150e147428c85130a1a12ec544843f07a22a141b483bf06aa0e5447648439526184c308860f0c1a0c9418e8a91108a2a2c2eb85d9091a12c41658a89150e2a342d389310ae20784112855b135a2a3c1e88fe71086151c48f4931950e2a2428e850d078e0f9402c89310d9e185435d834b069e0d7422e895d13ee410600f903f81b2001a498c6130c1e0ddc1be83910a6e1564547484595222a4c307860d108a175c246903e908b103454986130c22183c30685190a1a0c9418e85710bb22a1c2318a8d0596078422a85a70ab624b442289310a8a2a3a81fc3c7207b2a1c81dc45520730d3c81bc415206b1aec819c7430dc140c629b8fd2a05f1cb4368502d95121264506502b888e227a814c3ad0689409e0ad813aa04b0a04811c455201d40861b6901f8042001a80ec57f0afa406e125900d0825406637b86e6a02b405429150178a46104c80ac70b0dcb1c64372501385723f82808c5230cd21d0c383500f882a0934806c6e70dee1a5a805c7430d2140260dd81b0a00f0a047f0c5231fc20932802cfd50ab1400e20d8006a00319a47ffc6150d2209327fec1b31ff73e6c3484ff984923fde34886150cd206c27fac27f14053fce140824c9fe31c2c2914fef8e82199a7f6cfe91fd73f842914fe984b2092a7f3c5371f953e867d086d09fcb096c7f1c52304963f863858fdf8e321a527eec03301a53f6e7d281dc9fb3031c00f8fd7809e02ba7eac3911f9521be2cd886e9fa73f1c1be48259f9e0df2411c6130c1e20944114fd18d023f3e37b86d49f9b28dc0dd8aae9f973f1c1bd4fc9818e0db27e3cfab0da13f161a78fc39f621b3a35bc7410d6d3f06027886b818e02ba412c6130c1e151c2a4886a904720942a188229f7f0a240d84fbd8046001a7ddc04f1f73007c0034fb7809e001a7dac523069e3ece3838fb18e861aea7d7c5231f46077a7d6c72d0cf93eae30b8fa98e12148a7d3c1f7073620f27d2c5231f4719f47d0c72d0e113e7e0d98f9d8cf63e6e3a186689f330fd411b85290ae9) (ReplayFast.packedGroup 6 0x197431586270cbe1d440bf85e709ca16dc25f89369feb18343098325063a3e8609982cb11c92b3e30686130c1e250c308894106560c942bd8abb8afe09a443c4a9b8a260cc41928a9701ae059a417c51306620c944174a9786620cac28c812a8707184c306851d0a260cc4197832507820e0c02d805f070224dc068816920fa24843bc87a90f92023409a899e9523115c49749158e02192a2b9c2fd0625058e16f816285b715fc16d435f86be15cc54b835d153521de5488a6706560c74500828d10ed1ff6309860d0ffa149448a47fd8c2618343fe89048deb18a437a4a438d760d2a520c69113cf1d0c395495f857a3f82459c411201a09221afc57306be22ca45acaa715761154564489f8c26183c306889f116a250a48bc0d50ef1245629588148ffb149c3fe48b58a8e212a44fc6130c1a227a459c357154922be30986110c1a25043c18815120a14ac016896a91532a4c7fa8a68913f150c2a4884890ef09fc0a1483f8c1a420430989150c1e2464192832f041a20fc2a28a410656279c43b8a8e8fff184430689170c26245444b87ff0a4e2a3451e832b064a279443bc26510ed225e19788918656071a43bc25710ed22267d98522905f01440b347e984c61a7432247bd865e0cac01c81cc8f331474198832f007e03523cbc60f0c1a0a0456885d90f030b2430a476f8e0a148a39bc5231f420de2364c6110c1e163a342c6590e9a1912312c32b064a17962bd826e82b305640f6854500ce021c4ca457392c2257c1aa896a85bb16c41b1873b0e3e1b22133c0e901c61e5a0fec32f06562b3a0e7c32b064a09920a1c60d0c2622bc30888b3028622442928a42828714740a1802702f314641b641438c1a18444598613115e0cbc19587370a4e1fa40e7860d0c2622bc30888b30e6e149c3f4860f116a180c8518041007e1e043b7819907f2050c44b854302f2019406286390c4e1c842b941798c1a184c457860f116a150c133899500d20b720a1c60d0c2622bc30888b30e6e149c3f4803f0ede01043c08039214a428c0a1817903fa20bc03382dda12a1e620fec267065e0c9410641798c1e183445a82670c2622bc1978325132a1514106882e8287183430988af07f21844459847b0332099c30788b50c06144c198832500ca031431986350c6e188431186250cb21a143a586470d5e1bf409181790f3201f403a8167105e001c06d81430a8a0b740fe902b151e222415d85e482f303c4307860d116a180c2868331063a132c16f850502c20c4c0bc8131031e1ef239bc2670c1a18444598613115e183c45a851d0a32144c198832b214e15142a1882f112e227c39b909f077e0f1402a806500f601f43b78799033608e426582df213a18cc310865902c2058c84d844508e211ec45487810832428480f812a913f183430888b30a320cc419582a3214a426239bc60d0c2222cc44f84750c1e22d42be8613115e429c2a188970a8a20bc1338603065e0c942d887370c4618d4855908b0ede08e485450ab8c1a1844459889f08ea183c45a857d0c0616c439b86230c6a184c45790a70a86225c2a2882f04ce0cbc19290a32153083484ec06500f61dbc0cd909ca14f099c56050a585420a8c3f480410f01428e11b82390fd200fc3b750a18a320cc4195812ea13f099c3068613115e183c45a833d112e150c560509b8262099c30686111166184c457860f116a180c28e85190a260cc4192844902ce15ec3cc85b12136056c39b85450a86188c41788970c6a0f1403d876f047242761fc80c485b70b6c2f4502b8c1a1844459860f116a1464289857b0afa40aa84dc2df099616c42f487350e9a1d2a84cc12f0f01422e28e8331065e01ec06a426784ce290e51e801713c91ae637b86b884cf183430888b30c2622bc307851d0a32149444882670ab2163443ac33d06d1099e30686111166183c45a86130656156c13388750afe2a4430686111166183c45a88750afe422c52150978a320cc4195812b004204ba84ac51306620c940b5509381b6001a848c325063a1854167508b84ae27a2841c1bb1029244630986111222150c49a49ff8576403a30bc05702ad0a4e8408ab121060a4c55d86170c1e183424684970bae2b3230bd08305262aec84589ff2122185c3715091882a2aea4ffd08314f614fc33e81df055a423c4ff8acca11f183c30685d8a1172b2422a8aa693ff14fc33e909092db40440d942938c26183c306832f063a15642b88ac9044e299455382930efe422c847800701b227fa3bfc60f0c1a175c25a861485272a9c532832f06560c9418e8023003e026c4ff896d20ba1464286832b063a1174144846b05261dfc0d9876b0056193e338864f069942460ef82bb151d423e53d83d113722994845800701b62a3c50b82b9211b09fc4ee508b94f62b34289850d06620cbc192831d009e015c04b8995041605a450b82d1097e127415f879d0ee6019c41a508983b6421633e86170e124212843c0db00ae001a842c53f0a45420e84086130c1a2ac42b88225154e0f444dc50818c26183c2ac44fd8c1a13f4290507f8c1211c42708504a0ef100483b507d863a14340c84147828e050c003507b80a2020a83cc19f02cd419e2829067086d41de19e836aa0eb1aec1a6506987fa13c483890690a420dfc839c485068915e63098578a0e313342678344a0df)) (q (ReplayFast.packedGroup 6 0xcc40c787c90a3203d4497841708cd02fe3068613063a143403380f10662063c3e4813311ca0c9416784b101b900f6307860d0c26250c16f84cb032e00c430889410c061474198832f0afa11d42f3874b0e9e1d4431086230c4e191437d86ef0cba141421b8163073a20fc1bf892107da0fa43bc890501aa1e6401e8027102a1e0c150812481771834309831d0a1a019c0788331031e1f24033816f006202ec4bb815b133502ee078832f06560c9418e801f20ba18a2033c60f0c1a184c4a182df099618444a0860306560c9405d86210e96019c2a082db0bd2179443c4067821602ec31080310c26183428e8513065e0cac192831d041a0f141e188490242019c4be898303e6261c030812d203e02f405f8925067a2412096c60f0c1a184c4a180bb0c421964018897d06560c94145878304ca058443c4067824218343098031064a0cbc10688490a26147408583c30662019c0fb81fb0ef228a44f880d500c2407c0f480d72122288a090c60d0c2602ec310874b0c1e250c16f84cb0c22250430182db0bd2189443c410b8062184c306832f064a1ffc840820d1092227c083c06d1329040e00f8102820b0184003410380b2001a05ec60d0c2614741978331006203543bc874b0dda1964307894305be132c0cb86111282180c289857d08ea17a42a080bd02c610dc0348335078a20fa05ec6130c1a1464198832b01c602f205fc60d0c2614741978331006203543bc85190656252c01580bd825e1e0a05dc60d0c2602ec0e7887881771aac33086450c1e1834309894305be065c01886111282180c28e8331065e0a7c0908783017a140c2388479125e241454b810902161f240a182fd0626060c04480d10ef202fc309860d0a320cac1888235017620540c180410f92042409640bf8c1a184c3088941017a11e44828471125e140c32281210f060a7c35586610c1e250c16f81970062180c4be810902161f240a182fd0626060c11a80bf102a01044a540bd8c1a184c30889410c8a04843c1829f0c1e250c2bf87350c66065c301851906620cac2d685b1020a03b40979097025624940138103000e02f4083877902fa05ec062417d8062184c30683f307ee20fc482833d070505ee01886130c1a0cbc1928233045a212443681e3040d041e01d803d0ff902f6198832b0c1a184c30889410c8a04843c18519020a04ac14f860f128615fc30187350b5a1aac33082df032e00c428e832f02b602f4497810902161f240a182fd02f60c4c04480bb038102f637d86610c1e183430989430996065c01886111282180c28e8331065e16640a181070f9213a4282817d011202f40e0c0d10ef1040e30686110c26040c4a041058c1a184430989410c1e250c2bf824f0d9227a2081c105020624bc2cc814282430a7c0cb847b01c204820b0c199099603840b1410f8c22183c21f858c821b035c07bc051000d01c64b7811f13d101be2898331064a04fc0b3404d859e2392018c0310c2618343088941009a01bc00380d700e21f24086810f028624bc2cc8a1914d22a4c30a909115a20af447240718c1e18343098943064a0134018806f000e035c289833102ce1ea416f829b0f0603dc2bd80f10c222504151847b0332180c197832b063a01c431086450d561cd409185b1004e07341478815028607042b940718c1e18343098943064a0134018806f000e035c289833102ce1ea416f84cb05361e0c07b857b01b2066403286030a1a19643a581610bce04d42db84bd126d01be309860f0c1a0cc4197831d00a6013c028873f044e41f443687c901161de4038806f0ffe158444f8a7b0c6a299207bc60f0c1a184c4a1861112821464289833106560c9406c80d704d2111c0b38879124a099c2bf89e8809b00c4306861305361e0c1958325009a1a7c39f8007105e09a430986110c1e183428c850d06560c74146858d028603dc497841908c920be30986110c1e183443c858f0c1e183430989430c2225042bf88768e7f183c30686131286144c2868325063a014c027805100aa269c30a82d1097e26fc47285c3126d1a7e026860d0c260a6c3c1850d06620cac18e80890326195e07987c88c8f099443c46358c261834197831d0112085c113886c809b183430989f3065e0cac4fe81c7210627c2018c60d0c260a6c3c1804d0062026c04e8570806318343088613128214742868331065e0cac18e80d3004200cc01881930ffa1f2407989fc809b225c14d804d115e05e628e8178809b18343098779102a08d414d8783005218444a082a308f60664032850d06620cac18e801f004201340c987c90cae031431a86230c8e048c079c0f3051a050a32bc60d0c26147428c850d07e60fb43ff892107ca0eb41b4462b8332049406286470e7218d2314c51d0a320cbc19581cd06da22ba14dd097152e18ac145c0f10c26183430789430c22250430181011536041408180d901ae1f243d4892f028611c42cc829b05fa286455e8a93026a04cc80e88e50b5a424439f828b0c521a7a315ca9701e20194309860d06620c9418e800700a6013c0288055105e41f43d487c9159e3fd40a1810b125e13a47d0860f0c1a184c4a182df0996065c3018325063a058432b865d0c56189c32f875102fe179c17b85b705a223927fac60f0c1a184c4a182df0996065c30185130a1a0bf47fa81610cae) (ReplayFast.packedGroup 6 0x1e14090812d81be183c306832b064a27a413789cb10f609644eb412181be183c30683310a260cac192816b007709bc3d580e110f500d601a80370052183c30686030662147428c850d065e0da401d857507f20fac1f8877b1246246406883ad07c900ee01a80df158600dc013860f0c1a18444a2832b064a1c74391871f0d6a19e401d87850082206c15081c501e72794137825f10f500ee324873b128e2a94307860d0c22251430185190a1a0a8c23d85af024611740788120806f00a4307860d046e08e440d803f0ef500d601380df0c1e183430889450052180c48583f508f200d43c28ac313ca00dc1b186cb0e021c842ba8f990472206c01d877a806f037c307860d0a32144c19a843302f500d601a80f10c1e18343088945121611e401483f5004e180c0cc82a30246192c32687010d6a1cf436685b106c60cd406f860f0c1a18444a285190a260cac192826f089221ec2c08926806b18343078a970f0a242c01380370c1e183430889450546037c01486030a32144c195832504de21ec01a80f313d20cd4074817a806f18343078a970f0a143418e833103261f2c09689f0806b183c306850d063a0cc40c987cb04be04b44e1402f8c1e183430889450052180c19885190a1a0c7401b890b07ea149423c815f0042064c3e58aa513fa04b43c2802f006a1dec40d8239054215d438e871f0e7605842d7412d8c1e183428c850d025905ee224892682c31174090415f8052183c3068611128a00dc48585250a3a14344db8aa502be2abc1f283d11245057e306860f0a3a0cbc19880d30ef600a43088945006e242c29289b712d60d7c05c8341075a264a01bc51d0a320db4014860d0c1e04dc3bd83f90472066c30889450c060cc428c850d063a009c0108039006e064c40d87850f96149c150847b0aea1c7438f8649025a048a09bc3310a3a0cbc7ee412d81ea0486235893282170db448540df8c1e183406f81cf10f503ce1fa852508f20b7206fc6110c1e093c2c740c180d21e9c3cf81390f0d01a603487bf026a237a05fc0290c1e18343d587a70f3e170c05dc543159901c603880bb057a0afc53740bb94fe0ae454a40719416286c15d8a0c807b184c30787ff0ac2227c01e406b8052184430688e90a4e1fca034c13702661f1a033c2bf03b9013609b8a1a807b18341978325132a082c01e876300da1d9a01ec06900d61e32018ca63158a0a0454640298c2618342898331064a00c4014816b0f5100a6018860d0c261474198832f06560c9418e806701e200f406a905d0ef21e0c01487ff00d2252c08f897a80531834308861312820c94195860f128600a455d80290c1a184c197831d064a0cac03380f1007a417403887828053147401880290a260f041e185410c1a18443098941065e0c74192832b00ce03c401e905d0f060a8c23d833101aa1de4307894305be132c0cb86030a3214342bd810f0bd21d2c31086fb0e6a16b4233892f08b2116c4c889690182141201ec60d0c26009c026892502f61e0c307894309960b7c05d8611128211ec15180df007902f6509839b12fd00f60cb803c8177019c07886130c1a1464286833106560c74098818f0f9204d40968936809b00a403380f10c1e1834309894305be132c30889410c061464289850d06620cac18e857d08ea0134098818f0f9204d449b84bf097616dc20685e70e9e188c377843501c60482026c60d0c22184c4a0860f1286019c07882df09961464198832b024211d40cb82a301c600f6092868502bd00a6014803d0c26183402689370966017c03380bb01e2184c30685190a1a0cc4195831d000e007c0c984650f9224bc07a8120817712dc07886130c1a1464198832b063a052c09587c901e61e0a014c03d0c2618340268937096e019c078832f06560c9418e905d0f0600a40a58656815302344dc40298c26183401e8131015200a449240a98c1a18443098941065e0c74192832b00ce03c482e8783054611ec28e8331006203543bc860f12860b7c26581970a3215f407180bd02be188432d86450c460494377802b086e241419a836e80531834309832f063a0c94195806701e241743c1851d066200c406a8779007a013449b84b300be001c05480bb00521ef440a40bb8c1a184c28e832f066200c406a87790a32252c0349077107d02a63068613065e0c74192832b01e241743c1851d066200c406a87790a321434482802b12d211945488960809b00f402f806701e2183430985190a1a0cc418e804d09c6139427089210f9224bc0c980a921261192026c03d0262013403380f10062184c306851906620cac095897b01761e0a026c06701e2184c306851906620cac192812b0f060384323403d80ce03c4309860f0c1a1434198831d031e1f2401e8937026a01342eb8a1a809b183c306861312860c9418e85b70b86013205dc60d0c22184c4a082a308f6183c4a182df0996065c01886030a3a0cc4197815f0cb2188432286fb024a141401380c1122d00f603380f10c1a184c28c8331065604843068613007a042c49280e3138d00f63068613063a143403380f10662063c3e4832502e604cc47280bf02c224940bd878301c600f42db82d100c202ea0bdc06701e22a5a0b0c60d0c26019c07883310a320cac096c10b024304ac3c140bb8176001a085c60d0c260c74286806701e2))) (q (q (ReplayFast.packedGroup 6 0x2f450b41838a7e42220bec8350b7a211a0bcc99707362b320bbc371026a051a0bad03d03b905ae29f8fc682bf07b409a81450a7e184c3068571041e422209ac51d0a1a016403083e5026a183430785d90c2607942b841358662016402e907d00a60cbc28e80d100c2184c307860d0a26143425f83e50ae2083c0f181e50ab60f0c0af8175026a2adc52d8ab10a6a148c38387430cd23f340d741358a260c94198816902d605dc09a849d0eca1ddc036876082eb016402e806100a6184c306851d0a1a0f942b881e30c1e156c0af85130786079410784bf066241f40ba81b502f22adc52d8ab102f714d481841798a260c94198816902f205ae4ca897f132e05ac4c4417982ee04d424e817b10821e94036890c826b2aac56683d1073624343d081350f8505de50d8a11142e0f441cd87ff121a1724460417580b2017403080530c26183428e850d07ca15c40f1860f0ab6057c28983c303ca12fc198907d064a05a419780d102ea05dc5098ab714b62ac451b80c11f9a07ec3e785bd0f9905de2898325066205a40bb817882eb05d44c441778c26183c0bb849d02f6246c48e87a502b221020bdc3d1011a2a9c1cd87c482ef0cbc1958325063a2aac5668177149105e64bf8a11142e281c0bbc3d1073607ec41d4175932a25fc4c7899702d712744f6415f8a3a144c1e1850d097e184c30789771366267c4df89b9093a0e6c0b541458c26183c0af8a7b0ab205141d58a7507220cbc1958325063a051c52680571416185453f8167893a14ec7e5415f82be261c309860f0a3a144c286832f06560c9418e8541041629340b38a750786051c1cd80571416185453f84bf093a05ae489890f0a8a20f20b3c32f063a0cac1928a4d14e6051402d805f025a18541e3838114fe0d0429a835102c3148c7d9834a82bf0154027814682bb184c30783bd0ab1051e28e850d028d051628e850d028a0154027814787ca04b20a2ca710c26183c28e8513065e0c944c3814514ea0f041cb855914f6082c53c8a710c26183c28e851914e60da41aa88f310721514478414580b604b4192805f0a3a261c53c8a710c26183c3068519063a0e041c285590bae29ec53f82d1073e29cc1b4835511de23cc2e188b6825b184c306832f063a089c2b8412390a221bc432412185020aec0d98f9d03b1047e205824301a5042e1fd906e81e71004267852081db0684084819281c7067c0b5409b8136051a070c60b05ea08bc18940df8a0e142c1e140c588fe13dc1fe85208187008c05540758c1211d4282406f82fe127c01bc6f50cc900d612c825f1a5d00ae062802b009e0224307860d00520cc42898325006a009c00f80c7000e1dec03a819b04720fe406187ab0c62059c0a3806f028a1d5c09888eb0f9624f432f82f709ca060201ac0df06560c94306860f0a3200dc2898449124e18444a280350c1a183c198832b0a3204bc3c280df006e144c224892700560c944b789e901c6047c3d58a0102ce008c08640c58c1e183484a87ab00eb00dc06f860f0c1a1464289832b064a1124493812d01da0582020c51d0a260cbc192820b078600f201dc64f036100de015808901be183c3068611128a00a428e851906560c9403a892708ea00ec29285271216206c1b6803f0082009c01b877b0f0a066c1fc80c3054618dc38f8649024a03a40b0403b8c1a183c03a89270c22251406f803b158502e6003801f06d901d603a80b90056022406f860f0c1a18444a280290a3a146428985250a4e242c40d836d067a00e401f8027006e2464003877b07e2066c061863b0d6a1c0c2238419083624cc49e84c320fd02e601580890c1e1834308894500520cc428e85190a260c94027805702d21eac0cb80b90a4a149c485881b06da00fc013803700821dec3c283f9054611ec06186370e3e1924090812481732a34015860f0c1a0c9418e805700b20b2c50a8a79057223aa054c053000d01d606f8ac3147a183c306832b064a03ca039c9bb136e169c4de403b86560c9401ac58102c100ae06f860f0c1a0cc428e85190a260cbc1958325006a034c3bd802b025e05ac3c287ab01c225ec4a780b9133500be1d68055010100ae307860d005e1eac032851d065e0cc401a80d30ef618444a280290a320cac097878500760cd4085847b07f208e40cd8525005603141b1863b0d6a1b3201dc60d0c1e0cc41958519025e1e1406f851d0a260dac224890b124e00ac071894e805f00bc307860d007601d43e58073000d01d601783310a1a0c740c9810d032100ee307860d0076242c28e832f066200d4069877b005e037c307860d06621464289850d06560c9409781670f0a043406d81450056111c232893d12d2249c207893280e71834307851d065e0cc401a80d30ef600a4309850d00aa01cc03a83e51096158448c89230a8e02a201dc179006b00bc307860d0c22251401483310a32144c2868325063a009c01a85250a4e242c40d8037008200fc3c2877b03320a8c23d83f902be031431586390c7618dc38086b50e3e1ac43818649024603c40c987cb01ea24cc232815d0076059c06d80f68077037c307860d06560c9401d40e181c20586137887a82bb183c306850d063a0cc407881930f96180c289832512ee05ac0ba81770f560c4c0ae850482bf0194014860d0c1e18444a280350a4a242c293881b0082) (ReplayFast.packedGroup 6 0xcac18e8a89051e0a0405e40c1956e2ad429e8a5b0a26143424684b901b6025c05285230e0e1c243a1872d0d7619a43a2834f0362166c2e840a5955e00f40de8fb912cd025e15d8a8880d3184c3068571078e051c192831d0a7e01a40528097059a030209ac44b069d048630986110c1e15242a38107927e204c2958902817300f428e851901710306083832b063a0a3c05e80c1017d041e309860f0ab2156c1c881ed1fa1030629f86130c1e148c38687090dee1cb436a867d06f207742a4854711c502fe5328ac905022a3a05ec60f028622042dd8886812f14fc04b802b8b92170c01540a58a7e123404bc16b06f901a601e86130c1e147428c8fc706f20e442ac8acd02f20e5454f834106da007c0638007010204fc05540418a261434192831d05a212fc020806914fe29d450585bf093a184c307832f06560c9418e8a79149a29f45398097200a29ea04bc6110c1e148c383870d0e861bdc35d86690daa06cc0d7837b1ffa0e44488893880d3144c28684bf064a0c741688069156e284c2df82bf1f5d01a629f80711f5d0106289850d097e0c9418e82d1041e010453f8a75141616fc24e86130c1a15c41e38fc706ed0136307860d1192233c2dd88cc8083083c192831d05a2184c307860d0a3a1464197832b0ae20f1c020804d0ab205741c88369038e027c55b8a13155e296c7e682bf0fd50136020820f0c2618342b883c7028e0c9418e82d10c22183c28e8513009a01a41df8097156e284c5578ab515422ac415f85c7155a043c55985e30b4e239a04fc53f0e6d025e10786130c1a15c41e38325063a0b440a38041009a01a429f80a080d3144c28684bf0c1e147428c806906d2025c04f80bd014a2abc5508ab115320d544188549117d02962df80a51fb502f630787ff118e16ec46140a58c261844052849d11b2236c45c85470a4a2b02052c0a5142d027e28c851d06d22adc5638aab159a2a7c1ca8355116d025e289850d097e074c04b82bf1426285c5078395039e1ffa04bc5190a3a0da455b8ac715562b3454f839506aa20e2034c03d0a3a14641a08fc90105013610786130c1a15c41e385130a1a12fc192831d05a207b40348391013e083c309860d009a15c2034c32503da083c309860d0ae20f1c289850d097e0c741688071012e01a2052c395141d01a655b8aab159a14fc7e8839503ba2a7c33d83410e860d445214041841e184c3068571078e051c289850d097e0c9418e82d10c1e01042ac855b072207b4034809f9fa2025c55b40698c26183c0a3820f0c1a15c40208559072201361e381d50a461c3437b86d506f22adc15f8a128083144c192833102d2143425f831d05a2184c307851d065e082c1e18041009a074c03480a50b76027c47188c70a8e2ac2052c6130f3a23644618547020d027e30781c10b76231a034c99703ee2b32026c51d0a260f0c28684bf0c1e013441a8837106607042dd8ab6809b147428983c3064a0cc40b4850d097e013405e815f057e2ada026c1cf107a01343c440418a3a144c1e18325066205a428684bf063a0b4430680410ffe02fc04f80690179028e29c8fda812f16fc7ed403d812e022409a81450c26183c30683310a3a144c1978325063a051c096856d00aa017c1c0838501a205a42ac85d704160b4401e80a3014a085c06088570f1e21640ac87688183025c09a8089028e183c096805f070a18342eb8070814b26140fb8a6481470cc4044907d0146085c40f88210f6220744118139142d028e3078a6b0242282204cc2171f45025e09a81450c26183c30683310a261434192831d012e02640ba804f00ae016c0518169131e284c52d861505a212fc55b817701820afc2ad8ab103ee02920bbc17500b6144c09a832503da015c04b809914260514286831d05a212fc55b85bf057e3f6a0bac097013204d40a286130c1e1834198851d0a260cbc192831d1366015402f8381070a03444bb8169133e15642eb820b137226fc168803d03ee048615f80a582fa16ec41b4099878e04d41b88147009e015c04c80a3014a04d40a2853f0c26183c30681210ab605dc30a85d90bae261453282ad091a0e6c0fb817482ef0dc42898325066205a4020851d0786184c307850d063a0b4425f8177030606440e087710f3623140ac88c683830dc405e849d02f10646309860f0321060e0bb851d06e2144c1e1860f03a6057c43085bd038105de1b885130a1a12fc3078177017a05e424e817c82ef0dc4289850d097e14741e181cf0381057e1b880bd057e05e2090c135028a14fc309860f065e0c94105855901430e4439b4097826a0514309860f012e0284027805700b6263c0af855b156207dc090415f80b6015c0f68121826a0514309860d0a261434192831d0ae2296c55a820f0c2a0b4425f8ab70b7e048454440a1826a04b204bc15f02ee015c02786130c1e156c09a81450a7e18342b8820f012e02840c186150bb2175c4c28a65055a12341cd903d03bd060e1b88513064a0cc40b480410a3a0f0c307850d063a0b4425f81830382073c0ec85bb0b92231a0ecc6130c1e243c3d1891302b21dda0e7c8330b9220f20e0c3710a26143425f851d0786265c50d8acd1f4e07dc41981390f65060e1b885130a1a12fc192833102d214741e186130c1e05e40c180bd057e12740c8c8d90f3a23740ac8772817b)) (q (ReplayFast.packedGroup 6 0xa2e18e832b051e146428684630c1e05ac05e8ac700620a2c2dd88a6870700f428e851920410bde0c8803901121434198831d0326076401e820f03d60ab40f3832b051e146423186130c220cbc04588a3114a17041c6848d038e0bdc14543819f4a3ffa1bbc183046a1f5c29287d086df184c308886310ca0d3c2938954847308e41b5c80d0a4a1fe21b1ca5908aa297209fca7708aa29ca05ec611027e02f21afca79042e298a188d03b14b90bf67d8867a80f30cc428e832f00f20342045c76b01161ee217bc5270fc507f62de881683c7115455f413f8c22078c476813e817b078c47e85270fed02e652a82ad0c22183c0fe40298c221834014893b0a4e203a015c0bd0056183c0a180bd0b7a22aa039c02b017a01cc1408a19093a2ad2039d02d151500e601c860f0c1a01cc2ec82c90c2a02e44d341fd8496093c2c78a6704b6274205cc60d0c1e1764164861505ee0c74195828f007a298c0fe80b903823ef40ec42f78c1a183c2ec82c90c2a175c534831d06560a3c52c86130c22183c30685130a1a298c112857107c212ec06c841d083607644f9858d08ba299c2d388a485bf123420a42dd900a14a447c42338c2208cc11a818285b7400c0d941598c1e18340ac802b11ae16ec46a42d18b8a148a150c53b093a0df20acc60f0c1a0564468429f8ba209be7d5874484d3126c10542398c26184447f89350a56202a0c1c6130c22060a117c2bd1429057629388bc829f008c0a5410f95a229a45498a19057a2772039c31d06560a3c039803903a200f4309860d0a32143419282250ae207ac1e382ad059e04c408780d7029e052406d846b03b2050c0ae8191832209bc5544191847209a20aec84f11461ee44508303045e065427281810436198c380868c821f0c74195828f007a07f405c815d03b207045318ac5151a27f47f986910e862a9422e861a80e726fc4d689b1134e183c28c850d06560c7414789bd0502050c14f807308c626d422a88a70b7a16e47f040738c26183428e850d00e60f944d985710a76083c4b64073936e064406b89b1007a147428c81790966112c1c6842500e606c40da8875038101ce33886a70e6619bc37b86c1136e26f41a685a106aa043c039429f937e26b401c803d064a0c74167899f03d60af414dc20f13b909be551845913f108e622a845d13f5078e3098238807300e4137860d0c1e175c24685d9055a00f428c850d06560c9418e828f059605340a784b5017207f4231828b0382078c0ecc1d913e622a41418a5485172a345528ac50062408c55c416b82d60482137c60d0c1e00e42eb89a70c2a12dc0a3410782d6184c30881070b7a1fac470852b1175041e30986110c1e041a134cabd08ae280a133d001069d08e640388ed11f505ae308860d00521ff40b58529121108d6293852910bd08ce307860d0fb61f642dd87d2830721a43ea852b10b905e625984268297035c0c2811a817f035c7de4041863a0cac14786130c1e183442d885910ae21342dd885506fe15644298543017d00e6020814b135205e41f0803d071e0c9418e82d114fa0cbc1958a4d14f2293c1478071050200e20a5c0410296060a116c4550417405420a41e58e8641d20e0c6130c220704496888d0a4e223a0f1c0230235057e37b86e70829052e01e83e1071e1234192831d059a052c25981e302be07944f98a6b14d2296452a82830415079624681e3063a0cac14781d90072079455582bb150d079624681e30c2618342b8820f03ca082e28c850d08c60c74195828f0c1e050c01c82bb0b7a2a4c5458455114d07965688a95157e0a0422a861d0365078e5638ac5154a00c45468ab90576408a0a5c31d06560a3c19282cd0c2618342b8820f0a26143425e8071039e00e40f18a6b0a7a3eba01cc03d0c261844197832b1106221429385250fbe21f40fe81cd0072052c01f80ac83c700f40ec8023207d07664548281051227da0e7ca63006227745464183936e060c4d8410f821e26ba0e0c6130c221f943f385250fc106464d889bd0c26184428c850d133a11ac144845d114a228c29385250075060e4d389bd137e184c308832b064a0c7416689ad051e0a0415d8883110a050c29385250b2a00ea034d01103610106020806902f226a20aec02302b905f645187e30a4e22920bcca7d065e0c741958325149a29fc1668a4f051e0a040bc815f8046057a0bcc14314e629f430785190a1a27d4235845d10fe05de2de88a680d301a402041759002200c29287f482d7184430687fd103105a613f8fe082bf035c0aec03d000d048e308860d024605742cb8595109d057630686110246050c2cc8866828b008c0c280b482430cac18e828f0062050a052c883110a149c3ef40978da206ca034c5130a1a0c9418e814700d2083c0908ab714b614f405284b9012d04fe2928808814b036c0529030824301a410781470a7e04fc0a28121210a077a090c60f0c1a146428682bb005604845438a931516118c22a8159925216f44954145828e01a4107813f0a7e144c286848d09723ebc090c0db017200f40fe853f0c26183c15d8a55151a148c383870d0e121d0c37b872d0cd21b5433e81b306f6076c1c881210ab202fa09fca6b15a22a5429f828112d90306387852280d3051c309860d064a0c742b883c700d22adc55080c1012f025c1668ab514b6) (ReplayFast.packedGroup 6 0xe4044814702ba00ac052831d06560a3c19782270c2201ac05c8383009a07043f580730b2e041c29488bc817301ac18e832b051e184428c850d03b211ac442859501a1029618e832b051e00fc01486130c22183c306832501b2036c0ec82cb0bb201c4052408d8c22183c48385bb120101ce53f821714d500fe0148039007a0c9418e80b90ada043c52c8a6314aa023401f83d114b605740be8a6b059e282408382bd0fd614a4039408d807202e40878a6914c62964309860f0c1a02342ec85d702ba07842468a5b0ab627b4532410f80720c7405c856d041e00a401e860306561dfc0908ac515522b441478a93021e05ac01f813703820f440f0827b156a041c275817d0eaa28643ab82bd0e361fac7cc8072821f00a43bf8aa9027e00e401e83510706076408782db02fa0f4455a413f8052036406d81d9021d04de014877f15a2184c307855b148e05ec564412180521dfc01c831d017215b4107803d0c220cac1478137154a2b1c5468121006204fc1e88aaf02fa08bc0e7413f82ea025a09bc03901120c7405c832b051e00a43bf856d007a18443078331064a02340b5803f0382165c1408a95150e0f44544838b02fa0b3c83e81e9020e170409f852903fa1fc2046c03901120c7405c832b051e15b401e86110662146428681770706001c23581d9032604dc06881430b2a226c3dd808d0ed905de28c803901120c7405c851d06da0cac147856d041e00a401e86130c22183c198850d064a000c06c80db08d6076409582cf01a2050c02181e90b2a170444d88ad11620e2c1498543112905662d385a0827f1f040468774807f184c01f813f0a56149c47a413f8c26184448f852911ed02e605c8a69027e02e401e81eb0052424406d80390112184c306851d0a3214342b88ac507ca01340ac838308d504fe05c8a69017200f40f580292122036c01c877f0112184c306851d0a321434195831d0ae22b145548ad1051e0f1c1f281590966112c235834f07061aec0b581c10e8606b438382d1047102e60bb8a59027e184c3068a630ae201341e3835101720d2a0bbc13f007a07ac01485190a1a0cac18e828f2122048c06d844b02ee11aa0bec4b3071d05de309860d070615c402683c7154a00c404b41758b2a226a09fc03d03d600a401c80890c26183428e850d064a0c742b883c707ca04fc52c815d059e02e406d813502f102e601e81eb0d761d0c34880b882bb00a4307860d0962175a0acc029064a0c74213817909620b3a09fc31d06560a3c15680290a3214343bf909101b612cc0bc844b08d60e0c0b5810b154a2a341a786bb0e8604b63488ff28217184c308860f038206b41408597102e20441b585bb152902f61a785a10d7e02ee38c872e81171c643a3404d8c220dda01fc6130c2205d2014c31d06560a3c28c850d08c600e4044860f0c1a0cbc0148227028e04b401585d9007e01340bf808b042e048c02082bb1525022e09f8a7c807f18343078029007202240a3802b0bb20cbc18e822706560a3c28c850d08c606441af80bb017a073401f80d705ed00fe18e832b051e02243098611066214340ec8193114622940458525007e222a05ec31d06560a3c05e80d103b2035c1c140d18c2618440be40bb8c221834289850d00e212f446b88d310fe05642cb8ad08057183c3068325063a0b3416584b70bad00a618e832b051e00f4307860d0c06042c06880bb060605fc0bb81eb0bb215b4026802901ae0e0c17b816b0382041c2cd84e705fe25245548a930bf609cc3aa87570d5200ac1a38073056616f418982370ff501ce308815d0fd500ae08386110c1e0b742de87ed0a4e232a014c60d0c1e1764026803902fe0c0c18e832b051e00f4289850d097a0e3c01585bf005206d4818404d9556078c568402980e600a42cd8aa91526286455a82bd07a201320bbc0bb02fe1e040bb417f86c629a20bbc0bb06060344078810b063a0cac14786130c1e180c19282cf0262035c1c182f702d607042cd84e705fe25245348ad10bf61d74380866302fe05dc0f0855b148e05ec45a41778c22060c1198235029a1eb205dc0d10a32143423185130622423c05d8a6314d6056425e80d707060bdc05e40bb8a321434231831d06560a3c08580d10622423c30780bb01ae0e0c17b816b017a0a2c563803102ed02ee18e832b051e00e404483310a26143425e907d02b202ec3cb8a948623183c30683850bae0b24246909114ba105437386f70d2e02e217bc03d065e0cac80f81cc8323184c30681230ae22aa45348ac5078e0dba068c10b063a0cac14785190a1a118c01c8089066207640c981910177050c01c8089007a184c30783310a3a0cbc42788a3114e1ee42b68899011a1dac06882f703d2423c43f85c1040a16f405d889285ef213c30788a70c26228c15681e10ab620ac2a28a8f13ba2992085c31d06560a3c01c8089007a184c306851d0a1a0c94107857103d60f1c1f282f701e20c44167838501ae0e0c44b816b06060704085859b14d10c0e5528ac508aa2ae2085c4e7060604c401c80890c0614340e081ad0b3625245548abd0bf62b443aa875d0eae1c0437c866302fe0d6411c810b029a25743d742398c2208e21acc6110c1e16ec24887fb102e0d6483f43118c1e18342eb82c9091a424452c831114d10e161568325063a0b3c06b8383112e)))) (q (q (q (ReplayFast.packedGroup 6 0x5140cb8415091a12540a1859d0c0e149c2d480e10a9d065e22a8d0881a307cc0688fa280df0654037407980be01e20bec05f02f9058e0cb8162833318142fc41258332049216ec7010cc50b463538698859b1a9c32142cb8dee195215ac6f70c810ace38f86d885271c7c345428b8e9a1bca139c74d0d45098638c872684a31c6432942398e5a1c5a11ac7430e2108ce3a08724845f1c3429142278dfa141210ac6fb0a0907f63578312830306540c040d583460352069c1a301a505960cf8164832706740c9418f833a063a0f1c53f06f504be0d0812e8257068409541e18c1e17d20ecc6110b69073e30885b2831b06740c641cd8c1a18020e1c60f0be5070630785f080e3014c038411f8346047a0d6c061071d051652f8a6103860c4c35687390ce903b6126814703b903861cc814481a3148c7f087070e1a1c2c15682af056a0ae43a186f70e321cac37386950492094412c82570306034422a8f0481a3148c384872d0e2e1c3437b86e70daa1c1c3a1872b055a07cc0c18455089e116407680d1091a123c2ef85f70b3e321410980e0828b0e4c4e6810d8626141480586b281c318242468a570626177435985e10d6a1544381839320fd0346291870d0dee1b9c36a87070e861c441bd80d107260e5437886ed0e021d3400681a70d621b1c1b0853114ae0382076c08901da12346d381211c2901d65108e5b1cb228747288e5d0a461c1c38687090e861bdc396872b0daa1b9c33e807503be076c15682af056a0ae40f78df7021a104420a84c1091a12540a2828304ee362418981c10d6631a435a870319d610ac0e7850480eb148c38686f70dce1b5438387430e56287451081ad04fa09dc0e681ef03ea0c4c35486b30eae1ad43aa86890e0608740868411082a130424a85f90b3a01d40e7c3cb07260de20e6c2831b1209dc13e85230e121cb438b867d0e1a1bdc37387070e861cac50e8a2103ba0ab415782b91bee0704634821306261aa435987570d6a1d543818753021a104420a84c1092a17e42ce85a700ea179c1c985508383043416f8120835b148c38686f70dce1c1c3a1872b1fc20ab40c1810d88aa395200ec01d021a39f40c8c0171a6104360ba82811d52401c29182ad0e0e1c343a186f70e561b9c08681838b4610542fb817f891a177a086c4551d35007600e810d1d06005c69b410d821a05ee73f8179802e34ca086c10d02f207cc7d14179945628bc291870d0e121bdc39686d50dce19f40ed81df03de07d44b6828704f20c4c35486b30eae1ad435087030582126420a841306f6114c22784c707261412086c215042e04340f985230e0e1c3438487050e861bdc39687410d7619a4388872b0daa1b9c33e866703ba05e413c81ad0356006c00b800d1a6a0b5c0bd8415092a126416086a50d421ad43ab875f0d3609842d3852f0b3a182c2fc417b88a6115422785990a6614bc1fa83610d8a1d5c36e86a107aa0b0424c837c82f3085c10790090362327c0da81b916d6007c0098c13009e031c0578047078e3d6c0a5c3510695043610b82150422083c7408c6d0a461c3437b86e7021a105424c8dfb02f209c41448d8d0046035c0c2814b0172044c24184f708c505e629187090e5a19f438387430e5628bc51585a30b4216ac2fb848d092a177c2fc82ad0eaa07743ab81f502ef1aa4189410d88aa39ea00ec01d021a05d6140810a82d706ec034410d85023adc086896c82bb09340ef8147a0b21a52086c21718f2083c1408523200e1c1c38682ad05721d0c37b8e070e561b54373810d091a04846cc8459028b168c0a1c5f70bbd043620a837d08b20f1c05c8d98803b0a04085810d0a461c1c3a18669003a401c15c8e0303660ab4291870d0dee1b5438387430e5619a410b8c750286123409085df1b2a17dc2d1845d1d39050e10b8c7500ae083c1bd837d07360f1c5f181b1037a2cf400f886a803b148c38387430cd20a04803801d027f074c0d94137809e031c041401da00e0ab414085230e161c6434a82490216148c384872d0cfa076c38b87070e861cac334801d091a177c2fb859f0362149c2a681238bc21772090c0d7030a185a00ec2170a461c3437b86e70daa1c1c3a18669082a104c1bd837d08a611541f3839b072a0f5436e87570c3e06c40de80ef00390436140810b0a46401c383870b055e0ad43a187190cd21a54124810d0365043e06380ac821b08440d88a3914760a7418986ad0e7219d40e2800b19f1042e29187070e161d0c38c86690d2a06c4083c1a7049103b61bd841506fa03441f3845308aa0f5482086ea81a30dec20a841307320e5422784368173015c0a2408d88aa0232052c3951fcd023624b903880f30e3c0a680b480e7115c7da4071840a07a2035cfc306f9013602c80b48097008408640419f621a4201fc355067500f615689dc80731bdc317403188ba0d3a015c49b082900a61978891007e00a4197831d0072022411386130c1a0cac2b8802b14c60d7c5528031051e0f1c04b844b024500a601f802900570cbc18e80390112089c309860d0ae2051c53e8a69152600ac0ae821715a20aec0204029814a0c74195828f065e00fc01c8089044e00a401e85190a1a051c015815d00d601c40bc84b308d60e340ab815507060444076807902d601340e0810b009601cc2cb8a5912b60d74046406b807e) (ReplayFast.packedGroup 6 0x140e1568ff2803b01d42a083710b6e007203ac0631caa01d472c822f0a06149480084a518d2007c17f452580ea39647d4822f1f5a40bc11c900109062f5c2818fb7094a31a2281c0db01b237dc6c48e510506404a247c52b0b4111e621f834280df139403743f3837a06c21c9c43d06890d6e2d68cf885ff2cc40058cea82ff10f41f940638036018c0bf81f305fe3ea43f78fad1f36076c10b835b0726007c010847919510e4e0f981db042e00345788b730046140a1adc1f31f523eb40ed82170fde3e6c1ad801f00420e4c23cc1f303b6085c2dc90088727005c622435b9f5240bc7d68239001a1fbc7cd822f20020d6c01183930a0611e41c8848e8a070034804828905022c62247cb1f08ba123c1a64393801a2c6c2df8b7886b707cc0ed8217001a2bcc804828115dd0bfe001822f20020bfc778800d094a2d3400f8c8285ff3ea47d687ef13ce08e4817822f08f2400400182ff003e09dc2528017186d0bfe1c983990722400400185b70a2612940068b5512b22bb40118b1508ba00c41a683cf06a20d6c19f82ff087e169c5ab44a587a227b41a783f1891a112c2134373801a0c7600b8afa82ff018c03a822f200215041b885b7003a3c0c2dd801f004232241f88daa80c7170c03181f31f523eb40ed8217041e077415687ef13ce08bc8008239205e11e42418391063a05fc24684b506fa0f1c1b984a51f822f3c15c8c0c894b318c15c8c9886e707cc00681dd16560ae45b2417f9f5240bc11c8fad090607cc0ed8217041e0774156800d0fde279c7cd85df0bee17f42ff817f06e6109c00280db01b2063c05a8c550b7e32a21b9c44b0b460a045b28c0d1f82326218ec77f001a0c741a08345090a106c1b983650266105e0d0832d03460ca40e3c1c700850dce1a48fb7002e2b521a4c01715d10c763bf820f001a15042ef85dd0bee17f42ff817f06820d4418e844b08fe168c1a6846b050203646078fb719350c76213841f0b6a001406d80d9090a10f40f0818f06460bc417780b50a4202141b28ad28427005c6974133894a12ac290406383e63ea47d681db041e077415687ef13ce08bc8008239205e170c23c848300c63bdc7788bf3001a2d34099848d06e6177c2ee80310bee17846d2854d01b2109c225859d0a4a0d22099cfa9205e0df44f683c71f82320a031cfa904723eb48178479072207cc0ee82ad045e4004014817f06820d14031841708fe112c1a885410bbe17742fe846b01b2109421e843f03c20c8c29083650a4d018e1a88fa904723eb481784790722120c0f981db03ba1dbc11987ef046a08bc80085410b6a140c1b98133096a129425583450852121420d800700c63edc18e8bfa80c715041b881d100c6084c29083650a2627b42ba4213865a0c8c0cf81a30412021a099c20f055a07cc2a085b70bbe1774213841f0bfa17fc00280db01b210f40c7829503c202d417582f105de20a43c587b5105a091409982128a070ab41be848d0bba109c20f80db01b210f428181e100620bac1778f09006a209a0bfc3c70ad205fc1be45c380ea15041b885b7003a170600b8d0c8b7f0a2480445bd8e2a1dba2ddc00d16a516e6144828118a516d621f83448b67003c59c426787a2099a2d8c00f166916be0078b128b5b002c59f45aba09a104a2d4c017001a2c0a2cdc01b0b35167e21884108b37005c69e4597801a2d9a2cac429082515fe14480fe8afb005c683447983e611e22bac00d15d915ce729856d803233aa2a7c289036515261e3816d0169151e05d8182827f1fbc7f08f9b027d151673d82810365150e10b81b28a633e7c0ed452f91120fac1a18429062514b6444834c8a4f0d342894523872a1cda12ec343068211f426a852084270b5c17a8a5314a2320477682c104260974139906c8a3b09dc72a451980262fd2289c00d169d14362868b31001e394a286c01b001a2d32282c2590491140e6d182b91b0101d6206854106e216dc00e807489d70d44214834289d337f4273c01919a1127e2d084918a5606c2247c35106810fe61a883f90685120e0fb839b08f3116c23ac48d06f511c67028331802e338217fc5a10b3a181417f83310331119e063804688cb0d741a6445b83ba1544156812288a7104c227c39108520d1221ac5a70b110c4e189822e88570f447e28378883b0d041a28351085210661a6840fa06a10421fcc42908210fde12d824887e70eec1a243f187a200c21f6c34307d70d441a643e988520f56127859087972c4c0078d8e8783115422c8d90877f39e41cfc01919dd0e76216843119e10e1674a842f19f90e0e745801919e50dde24c8145209a078a1b5c01706d50dbe17781e086d7006c6a143638862096c4594361803233e21afc5a706b31fbc4f385a0868f10b420843318db61d72197c283049a0ab40c141218172048410782ad03bd07f614981fc8657169c2188588864b07dc1cd8550863b2ffc068c5a70b0a150c296407581a210342db8074862740642084311a02a051205fc057017d0c0e1bc835107220d0217bc0ef01ce092431e80fc855f126415c837d04fb093416886d681a303440cb4277802e34220cbc0171a09051624c841481a30344070414387a20d3a070c0171a2103460f98fa301a209dc13e81f30fde08bc7d4876f13ce40647d682391fde07741568245055e06ac1158017001a)) (q (ReplayFast.packedGroup 6 0x15ac2ec46bb88b2403a2a8c45704fe403a236c5e30866097c2c543058bc61542059c4ed060a0602058c0b1000202ca234c46d0a1211a2280c50103251ad61d683408d670f841c546b188ae1042357c40901a51ab626f90788d57070c2c946a989b61aa20e6c4f30baa0732354c65b03860b9c0f446a780c21a8c34c46a589de0b5423f847d06851a8e1a2838d0682121427884cd07fa0b52079c4ef01e51a862f1858a8d3f1374071469b8006008c213842508fa11aa34cc06107151a5625884268d1b07ac17181e681e711fc079468ba09a1052162c2c503d11a2627d81928d0b115c81c467d81fe0d3c33cc2cd0d8519d623e84f705a917ce29e85f28ce312c41c6414d861213d40a6818e8cd33e6c7d8834d0b3206c2333c04f018e04dc040866585da41e2331c48103b10a5e179829720d919860f581e705c608fc106465f8a72076a32ec3ab0715196e17785570385180e12180d4823306f429986030361045e08b800302311966258838d000a109232bc3bd0681148626784d5084909760428081047e034a014c02904b904ce014813281e700a407940c580520312199c02920d10b56014852085a700a4199426d85a60c5416a426b84da0c7c135465582de0a0c3dc45878c1e161a329c48d0359193680c87288c970aec7f14649878e0d2a323c431202d191683281988c87036c25a8152803b14dc00e4641818e011231ec2c903d118ee15f81de8c731174144803a8c6f09fc124426f8bc609bc2e7415d8576057231ac2bb1f5d18ce29c8fa88c6306ec317c537206118ae0dd90308c53014c04146279fbe0922312c16d041e02d2311c05f09660e32310c06103d1187e02a80068c3b01840f5461b80aa0eb41c54617841201fa2e3c3d10b8d18561c885c68c271154189435985060d62308c305033116f600f90868aa316f42a8460f84661dba306c281012d182e15d81de8c1306ec0d746078a7e0572301c8430e25180616480708bff103c1a745fb86aa05822fcc20500a6079a2fac8250d0117ce15d8fe08be3125c4ff45e9892e1052105c4970415179e7f582488bcb017416481ea8ba30cd400d82948b8f27ac1bc45c380aa0ecc1c545bf857603b22ddc01f008d16b602d80068b3b12d406d84248b0b08f406a457f8b4a16822bac0191971010602082488a9b1164208452f83ee3f6a295c2810361149e22584290845149622584e3896a036c21344c585060932252c18f0169124e00c8d0c89230a041244403880615e2247c42d1a25120e7d4822f205e400403a4467817619b2230c4550a5d117e6418019186d116e1e8837887d711446e3437786ee05141c886e106823ec41f5445188b215fa1f6c45506990f2615c815c86b72c9c15c8b4a8607005c6a74295852a003c0058cf0852b2cdc00c8af883c3177c2eb82e703c10a4606c8cc6850f3a3c13cc01919ed01d61e8807483eb006c0f7c0171a8104fe00b8d6682430774084c1470495034620f844b07d9033614a8317052101d6181834a80c70ae47f9401d80ea0334291810907a20f2400e8fa9205e0e541bd848d09c60f1c117900104723eb4031845b03de07d4068813f073d0346068828704f20a0409080db08a10486140828904f20a1c068848d072a109c225834d06aa0d6c22f81211b19117e1408279050e11465178a2b1bf6124c086435b934a26840869045098a152a084c01d00ea3ea481780cd072a0dec24687ef13ce3e6c11786b900c6149474f8109084e109422584290b42124419d410981b637fc8098e7a81a30d4c228834c819b01d43f78f9b045e4004031801d019a3a2c06884a518de0424011801f1b1e2cdc14481b1037a3a42084cfa91f5a40bc11c848317ba08bc80080d1094a3edc63740d181b603646fe8d8f08ce39e2066c07500c6033400187ef13ce08d47cd822f20021dfc06884a506b60a240848023003e365c589835d037a0d342cc85328213000c4d18109189e10fc211842506860d1422f846101e50d6e80081b10a4e008c00f835b037a123c589452798ee06f45758021189e123e22e848f0699042663b8c4f02120084575835d037a14ca084cc770b4e31ea068ce9f01a20a246c880230a4e31c2068c1b1036606f410b8b39003e31c2066c0750ede08cc3f789e7046a3e6c11782b520023ea411c902f1f5a018c2418109019a001406d80d901a20a2422e803101fe06cc0d8834d0b420f1c1e8816d041e14ac05a8c7681a335fc6c68281202503363bf854106e21294068854d17162f9406681b105022f6a066c981036a06f456c8049008e0d041a18487019a135406f85208a9b3edc1a08343134631dc1db84d5085210e421f8521026631ec2fe85a70bae17842c240d186a215341a68fb7089631dc2118427085210fc2468c7b01a2078a2a6c351069a112c2118427085210fc2468be903c603445f2410980ea3ea47d6902f0472120c3f78f9b00c62f7c74f810901b603646ff8d911cf6119e144901282131dfc084854d1b220a240d881b3036a06f410b8b3908ce31c22a6ca3306820d0c1db84d5087204cc290854588c2109a084ca330efe04246c88289036206cc0de820f042e2ce4638836706ca3f0409983e308d6109a084ca330a4e31c40278e7b050206c40d981b5037a083c59c836706ca031c09980c3008604242134527842e1512292c2811cf5) (ReplayFast.packedGroup 6 0x36465e406b87a201ac0a14847802e34fa422c44b0285210642080db01b235fa420ce0301ae365241fce8f01b2363a415c225105520f66c780d71bf920ee6c980d71c0120e665d80d91a4120de65f80d91a8120d665c80d91a190a461488d66906732ec06b8cd4906314dc060482f9b8203647a2472b8a7e1caa416c13101b920ae001800503d601341568a9c90530dd420a4549841e1522413c4570289209668680db19a5051e15c8773028e3fa2411c415104303fc09c824c903f356c06c8cc2903b32dc06c8cf6903709fc675481986aa198240bcd6901b2332238ecbe71ce22d0438e8c78902b3adc06c8d988fef204c3fb80d91969204e09880db0fed204663a8b3d0e3a2f8a407c3d10a4520363248fd89017006400a8baa901314d46b2480780361f12402c01919e9200e0088be68f77210c16887ba900307dc0ee47ff855a19d23fec1f720a51e860b787a08ff7004467b47f9802e2eb23fbccc501ae337a3facbad01b22e6a3f9c4ff031d04d61e381348fe3005c5cd47ed802232da3f5c01119dd1f9e00987e5802e2e923ebc0130fad1f863e68bdc8fbf005c5d147db802e2eba3ecc01318191f3600987cc8faf005c5d347d580361be23e9c42d0d611f4633090350d6114be29c852e8f9f2f6400a8e668f9b0044678440f88ae10b420786608f971f2c00a80111a951f2e6118019176d1f265ec801119d9095612a81fc8f8f126c15e826f8a6a09ba3e2c01500322e7a03cc675044a0f8403c47c384fe1f0633786970f751efe12085788f7b095c5d947bb800a1c123dcc25904ae349a3dacedd03f62fba3d9c2bb1fc91ec631b8ffb0ed91ebe6fe801719b104f609e82cb0d2d1eb62d3845d050602f239ec0050e7a0e3a3d5c45d050619f23d4c21721191e9e00d8cf68f4b1e5c73c47a380360e7a3d0c45d01fd15b600d856c83df07bc7474279803609e23cfc4b7071d1e7629c853d1d951e6e00d87968f33036c09f4797802e34b23c7c53512bd1e361e387428e231154140871103611e2e79c8e3b05723d523c4c535045d052e3f790171f6210a40a547118e2219ba3c3c3c70e251db60dd876c8ec71d8c1c747858a721caa3bfc27f0efd1e0e31f84508f031d0407f808f03651dfe07f85cb20c61afc370870e8ef7031c021477981e203723bbcfb10e811dd665e80d719ad1dce15c81dc8ee332dc06b8cd08edb09fc0d8476b8d861ba438747678ece37ea3b4ccc701ae33823b3c0d71b191d967d883ec8ec719d4112814d0169052e0a5833e8ec3095c2f3475f857a14d47f6474985a21d223abc367067d1d56679800b16711d4e1818e9c8ea3005c6a6474f802e356a3a6c01b1a7d1d2e00b800d16091d160058cb6808f031c001804682c30d740b042ab801a006c3a240478c820aac02341298252010a39ec003000a031c39e84f501591d1e0068745802e2c0239ec003000a1cf23a1c20f1fb11d0622b834e8e27115c389473f88ae2114358473d818e3f64056873b861a063a38ec2251fb11be600c8cb68cc3115c1a6412b803604aa310c6f918dd137600b8c4289171984637812b802e30f2094c1290256122c023407f80fe020c26e90788b17178c29a858a85d30ba417086208e371c6c29b871c8e73178c2e74735a01a10421d8ca4102b10e9e1d383b08e5f169c1ac46ad85ca41e22b0c5d30e5d0b9e2b0808505ce1ab2397c2e703811cb614185e68e570ae47f6418d89ea0632393c7271892095c651420380a6080a394c1ed055a1882393c25904be30ea392c4990572406a391c49906f51c8681980fc8e0717e47cd87028e3f133426a838c8e3306ec38c471d8a7e325a38dccad0a72325238cc2890362119c0ac471780aa0f5c1d3838a8e27123481c4711a0024064387c34f05bf0f1c16f838e8e1b12c4338870b8a420e3a384d04f08211c1e83180fc8c6f096431b47058ca60932381c20f0c111bde24b853b202d1b167f28c348d470aec29e8fec8ca706cc156820f03d50b161e386528407080c162464d857a126c80743b187620b522c4c64d0b1119a615e849b2035198600d86f88cbf015425886710dda0ec40f04221802e30fa100c2010442079a291c5370a450abe29f82ae852f0b5c14b463d80c21982280c6a307150c9629b832489970fec37b41cb87561b1204dc057013507260e5832703910e2602a838885db07dc32f41638996058a03ec2ed00f90c3e18785008c07102c301430b80ba18f20e6c30b0399196e26d865a8a6719a4299470187da1bf622a840e85570aac09546fb80c20e3237cc01918691bde1fe83408deb11741a646f387460d041fe838a8b171dbc119858a8de301541c644638a36143c23145db8ade176a33ac0590ce91bbe1f0838e8ddb01541d9838c8c673eb431946eb940a005c4e2468b8d160dea373c4971f950c1629a83048c23115430644ed89da184230bc4550b3d0e761968323033e068c30b423b847608321c2c39d0709199626986648dbb0d54296407d80fa1a7a36dc23f01a91b66220844305a91b5e1d5838c8dab0ba413240fb82de03ea366c38d07f60e3a365c5eb0bb91a9626783c28447133c1a184010d49087e111821f05a50e261d68388813708142fc8071077a18a404d80848ceb08940f5452187f61484213867508491b2621c83428d8f10bc20946c58cba13c41c646c18bd6))) (q (q (ReplayFast.packedGroup 6 0x71c28d851f06d9071e0d1819f01020004194832d0342071a0edc5f503b514564508514919f228419683230412081c1de85159462005c4ec41518a1e06740cf851502a6054416484b8919b008408248a1803622822d6c01f0b59232e26c86ac918f016c05a44d789ae175a1b4c34506d10a2e15f82bb1bf5044e0108112842b085414584a08603274c00b8a2483030c040c044cd837a0d7431c4109857204243b944bb8bd61b2c2ec84f3099a12ea24fc9e71f363ec422a8281093e0fb2334c4310cd122ee45d88c70932126c7bc48c79f0212747b948bb9c7638d424b8e32916322c47068e03092e3802458d061093a126c75443c18782115c75248ad899e0dfc25f448f891e3bd477d84311a0d123e456848f1a1922b6219842f1e392216288846a8fe702ac3f980ae82ef0b5c14e817686430c8483c486180061b34211485984921a447d886f4904312240e745938b26163424482a903b10ffe04083ff013a097240dc55d0ab20bbc26b81c08f9b10fc211470b8e160e32366c7cd068513f636684fd071d206622b82668fa703cc1d480c5071d1f361a280f308491e7e15e8ee08e87393c358c0171a051a7600d8ed4807b085c01e46738a72218a0eac0190036005401586730cee22dc22b876b1162210c16881d48cef015402f8bc88ce709fc45b86b10cab19bc34b8885036516fe29e85be8447088c1a240678a7a019a320c0150f9918ee29e863a8403014c100461d803e19022ddc05f10c1103e02f879e86a7031c2dd41258a6a3832015c02b08ae04941aa8819003240dc35f85cb1fbe006c40d8820824b0494015418d8032340a052c019174100ae015801b014a3a6c7348e55057214fc0b440a58056006c00a8e9b1caa2f7c13f829b014a3a82015c01b1caa005400d800f0056063463888591cd106367348bdf16720ae41f08743211900ae007801b026203c4197840d03a201840038b39003e31c423480cd115a3954752845900561954156818c856309fc0e242638bd6175a0e2c0c11fc2210c30e81b2824b15b400780190036115c13f86b10cde1a5c0d981b1049a092411582b1053a071433b8673122a1a7413187d3081e1b841a9812480571314348869720c63e6c4f39019005522d6757853f1ce522b600d80f1116a3a9a303c2b90c0d228600c89c8913f00545ef485f801e2d1a3a4c24b0e92173a429c01517d91eee00a8b8a8a8717ac2af43398502150a197c01906720cbc44f4339803222b400c83388ecb15642b185d6867322843b2885f11760ce44298499204a006c82d476591760a0442f845506721eec36186e907da05141aa8d5c8e6b0d543804707878e17fa19cc8a110be22ec383801b19da1cd403183390eca1a42383c85f11761c1c45048c5885a106245dc01b19fd1c1e22a800505021eec3b5432f80360064677801900360cbc45b88b1118e33b429f8cf483ab0754676432f8032006c00a88bb116e115c383835510321b7481b86b10d7e123433786970e621b944638b9f0dda0cbc29c81d51a210cbe1978d288e0f006400d8cf883ab09fc0d981d50499049609287069177006445d801b1a011fa63f481249177006c00c8cef1176006c00c88c50ee12326117900108aa0d3419c8312918b006400d88c90a7a2312464c019003633b4463c01b003233cc35887c319d523164588cf2918737fc06b8d909183388c06b8db68cc30d44330473588aa1cd245fc455082122ee45d88bd8036006468046b1a002406433083390d610b16162841491771e8c2b688b709360af481288b98036006467f487b90f60d2a39cc5350e7117867ef808b049617842e748b78032217a45acea507820a0c32646bb85061aea458c45706261fbc7d883390cc122be00c8d1e915b006c677485d90ba07a2455c20500e21bb41d985d30abd22a603885f9055a083c4b846538ca63fca453c00f16891cd639a80628d83001436081ea914b08141d9855c91471b8420848a1803633aa44fc01b0ee1226e00a8bfc90af0ae442b48998bd6164a42bc28110ad225e70d80d71b5d2256754853b1d7916ae24c85ab0e45224e00d80190ee119a612d866890fb0afc7ff477b850621f23adc0030ef51c2612c85e6852735bc06d8ce8833335b406d8ce682e735b406c8ccc82e3153c22c870880571164228854f051200ac2d1817102de05cc0d8819904561d6c149821a9123339c06b8ccc87ab16941ea488f9c16035c6ce488d9f5a07b43b9482d881a20b2445c0191a15221e6cf80d71c192216126861d841e0ab430e415d842e05721bdc49d06f51a8612d86a0910700545fc48818b261634331c2a90cc521f66c2827f1c3517862f0887c8aff15fc2c8487f85720af473b487d849e164a31ec3e1044a18f4057487b878e0e4434c4879998203646a7487784b63a8a347c68f10eb08cc21a486f84be10d2436c01919d90a6e2fc829b00e121ae1448d3890d3096c2f3486783e6076a432c4b70dd904f609e824c90c740442a14861896e0e32052c4990149217e00d8cf290bb079c14dc2ad0535216e2d3845906b1216615c87a890af085c4ee47058cde1a5c3824855857a3d023b1c003000a0f843b1404d829a0132429c01b19e9214600b8848909f00643f043118a6e0c42187c1310ef1063e184818e831b0c3c0c685de909b005c65f484b9b8a035c71248499a66) (ReplayFast.packedGroup 6 0x3ec4456834c91f7000c0028225016923e6240828c915b3e6c83180fd005a06c2305c53f1e3112e629e860a86ff133c278837f0972036c45648ef91de07c40f98b9691ef07c40fd8c96909f005c42740b3816613b247ac0171871076e29f81da8bb3006c77140ad815a0f8c2ec403590ee3d7401a8e7a8aef0f84207450f968a002c67f42f98afa0be42878bda84e70bcc13945598aee1562312c62511ea3c2c22b8f1e91eb116422e8f0291e736041408d8490ef21dc12b82591aa921de43b8cf2918f0d941da83409133399436ac0171a311a9e00b8cbc8c8b3aec00b8d6c8bbb04cc21345d987b60a322b1c01f118d13ce2ee84f30bb106fe32281bf0d4d0b862f5858d11320aa436a82e08ab700445df42e18bd60b842ad85d885c322642f5858d05c20aa4132455b8bd6158c2ad48f189620e1a477cb8b03ee31e2476c3ab20e6146a2bec2f904b609645cf45758aea36922b6c56d0afa394a39dc22500b2079c0cf80ae8d13007c02780c70fe517b62f585ed07850c36056873b015d055e0028450814f017416485e5000e055c053830d0d1106fe0dc81bf1a1d23ae6cd8d8d04b632da410c01317391a1e30286868f7b190c65e468b91121bd2322cb090d162be219bc3ef098e0cda205ce531cb60d5472a42f997d21ef460a42438c0a0be4322817681e7102c1218578805303cc27780288d930e8c14643fd90421b240e7433d8c361ad481483fd067923a621f8424833b067402d832307b21972473c05b0659239621e828c8c1f183c21a46658102199404148e38b3a036c27f85ba91c30a2403448df802e2bf235ec3d90715066e0cd819501221af41a744178a76105a169c05505a523760118fb6817b14ec1e884168083115405e834f0bfe160402043c984fe0f2246bc15901fe0b34399406b891a01aa469c2b91509234627784be8c9714f432547b785062162202c53d05760482178c5370f6d053e1aa83ec810f021c2af907b05e1047e08f80d3080a157209ac0b9026a053a28bc517119f006400a800f15a9145e28b8b0100122e9a28bc01100162b7a264c0111a7902861e880a106890b0628b84c8852f40047e7807484e70b5c122829704e60b02452c05506591a7e00b8d248d1f096c3478490867b0c8c19e84ad0719159e2fc88a50ace170a27fc4b3075a0e8c1d4805f08720a340a984ff02f9054e0ab815305ca1a7a450c6ed0b8613c41d9851b09960d14242907105190fce14083f290c31c2c3e9c3ab0d651d76030832c82ab054c3ae815482330a0408c41118222055a3dbc3950b8d1df606480808d5f12c4212423d847a1aba294c52905324112204c4090066034a183c2cf04da0c1c0f3433788e60cdc833475d8612064a386c4010519067e202819e8b073f7c372808b0496104c2c185ce8e17197436b82a50a351c1e21c828c8bb7103c2f284b70592176a377c3fd06d91bae152838c85a70eb416946db91120fb236cc28908ba03f21d3c43f074d0b761fe828c81671d7416e80b28d9b37ac6c982591b911a9e67581bd19f11a2e0dd8afa8c8709fc1408ccc8c4b369c6d784551b5517d624b85508a9f005c69445219b3a147e00b8ccc8a2b005c674450f84be2e92253c4a70719140600d8f2a89fb06ec691448799ca095c716412f9a7609646bd411b83e22ff208ac1150236121c09743f988aa1a4434b8fb120320fe226fd0290c3610a438342f189be0bc483c446388c62cd45a1825b15f1118e2318b6f04be2bfa231c25904ae2c32228c43f01e900a61db8028882f125c7e940f581ea108a0d7c6d1035d03d607a86cc87cb03d427e43a781ea21821cec0f50e150cce07a87d2865b03d4386432981ea0e9a191c0f50db1087e07a821e81e703d4079422381ea088a18dc0f50a410b5607a86a685a703d4280402981ea00a2099c0f50265031607a80c4854b03d4199428d81ea0b520e5c0f505a5071e29d84970d15068e22886250a9d068602d86ee833f01ec36d419d80b6072a097c2a5025d054629f837c82271a542588005071d03d6089832906360a3445085f5082e000c28a819f03460c8c017832d0112143c28f81a107ca0e7402981c7077a235c0ce864302de1bac0a98151091a118c51f8a1f146628b429b83d100d609fc07a877c88c7228428a832d0646071c1de801708c6276a321c8a10a2a067c0d18323005e0cb4044850f0a3e0f9446b819d0f6e005c4e789db0c862752450c515033e068c191802f11411ede46b819d143e28cc516864387a209fc3db439d864614540e383bd073a000420b85f4865b233c1918515038e0ef4027839d044a190c2fa43238646004c469432386520c8c196831b11a2260a321c1a3033a007c055406d80da04ea0e3c1a3033e021c0408053038d05460ce819f00ba190c0a846b380b61aca1fcc3f907d9236e21485fe91b30f1c0be48d78226270400b89ee8f23056c3c848d5844a17920d5c1bb0355193e32781b291a7005c4bc48d180222722147cf9d03bd045e0f88fda8227045c06c8329033a0c6c0d085f5051e044a0f2c1e50d21233e4cc8017134522864f08017146917d62fa894d002e255a2fac00d0016272228dc3ab0681118e1e889ed1fa614ec56541178652067418d81a108c60a3c08b4209873607dc1824207842e40c208cc5a70231071e191832d0412081c46785150cae)) (q (ReplayFast.packedGroup 6 0xa0411a833903662c9462e820f136237f41dc8982936721a470449b1881a0d542fd86f5078e21047ec8bc9072f0e5c01f465b80a6407a0f4c65b03d1208600b8820908b3ec44224137877a04da30ac3510c2926be15d81dc91a30364468426784ce08ba4d6c4590bd126a60f6820f20ad07760608683031607724d3cbd51f76319a4d1c9a3202d26960098bca8def125c37b89a388523f541a24987841e17e44c349a186861104023499f802625f24cec4651649165637285950bc123164628e0284e706ec0f9876f1f5240c40348fef1f5a08440d5827320a51ebe00d87ae9337005c66949718a7625c2227c6e7089e1bda4ccc7ef01823e6c168894b050206c40dd8ce107ee39324cbc01719b5265622a849f0dc217a2468c43f0f9a23a426d88d093273f7c4b04991820631824c7c01719c5262622a841c930f004c5e648298dc220a2281c5030ce91d8629d820b88aa082a0ccce4b01b20664717877b0ec120963b08824872b0e5422d49858a7614524c1ce0910d233424c0c0d9019925fe14082891b05231600b8cde86eb37f47028dff08aa23120afc37502bd25f65948c611f762f324bdc01719cd25de4bb8df892f3006c71c4977803a381a4b8c28100d106e60dc806892df115c20ec3bd083925b61a883ec89d713ac1f6496b8c7e3efa4b4ce01002e3372462c3550dba1064462853b0a6e10a47048e0d05c2381a178c35505e1259e0078b2492c314dc7f8433386ce0cca2bfc34306a20d3435f86e512c2382c70189670afe381a4b3c2e11c12185c6684961a0520f9248fc01119a1216629c80988aff380429b822f2002050c62e8103123d088e140840d089603d41a1822319a221041a880d10762216435f8e09049e02ec2bf43e599a200445e443c5878a0f0c21f843907ca07824afcb9f175e2e945d087b1176523e6140827f1bd913be27788f890d7006c43647bd891a0aec812438185760e02321c64310d61ef24aecb6704fe2c6a4adc01719a9256643f8df892af09fc3684955803636d2368c6d10361253e12b8cd490c70a04431494d877a199a4a5c01719ad246e69080171cd924164828d3c8347116400180051f62418c7cd834f078e068a3a4c2590e910f5e02a8664870f0e1c1eb891a880f101c28d492d857a092a1ecc3d9125925262428fb68d33015438544f18d321bec27883d7064513de34c82a50df50ebe21e83af051a0e3427b8005084d1d5e21c8756927b0e2c1c683d7075d1c1e14085be8d571354383458d8266107a154c1c303b20c7c15486aa838716440e1858c84db09b40a681ac90ab10e41d742eb85d63cb442a8e2285d70bac49e82bf1ec10bae71382bb1c89070e17581c2928f10fc20f4153875a017c06d8152927b0af415c8f4091cb11f4472470d81b624f22c2c2830761136e44084db0b69129621f85b502fe1c341a143bb887a0eea199c36505190b76364843d11e20b741a043199b8e326c0b78e26861b055c2da833308f1035618680d50b0a0c6425246c987521b224a2cbab002e2f8227bc4ef09ee0e1a35ec05b0d790ec61d883f692870d4432b4215898208524a0cbd7127f005c5d043b9887e0b821c9c3b90725151614681330a8910d63b78233086a10a407a493d80be12cc1ce45af803616ba222c0110026002457c43af895211121d2c3af074a0a323c5c78b127a0afc15d8e24927b417c71047a985761ea247bcb9b002632da477cceb00262e82233c2891f7e119c2d144bd909e19045d144479e56326410b8ee285df23bc5c688f718d5067602d83ab11da1b5c1a29071033a111a0c5c1a91fc502e602d86b303420f8426780b905de062c25e4589850219520e5c4550285032e0e5821f003e016406587f2868f10b42c48346927714ec06042078376081a49cc01b183524de00b8ba88cf31bd414486790f4109a622a8268811b0f4404643818a7a0e020aec53d0502057249ac05f01b60cb243dc4550ed501ae3e688e9089601aa379c45701fd155e12c84048677400435c887b06750bbe01180b484770bbc2ab823a833f325c15d8ca0831f0ecc359414180c2068435983e10cea08940a681e7033e02c2040cfd70162008c0c7814101011bae1b08e91000a1bcc49386b5075a186c24286ea926700446754921924233ca497cbeb002233fa38fc01117b5121600290290d6a186c38f8485125b0f7c1464929925233aa495d029075a106c37d492980222f5a493cbe5002233e2492c00b1669248e0088be8924300445ef47498a6e0af42f1849d0e91247e7058df9003a380248ec3ad0d65246e1ee828c9233003400b8afe922f005c69d4915801a004c56e4913802e342a488c0171a25243e00b8c3a921b005c69a43bb87760cfa3b4c0170ed1242e00b8cca880b07cc20248ff850223fa484c459050603fa483c53d0a7e3de2482c0171d15240e808876c92030a040dd88ff9fee141247ec0171a9123ce0068b5e8613000c00280c70d120c240554867802e3a422acc0ef082114ce00b8d4a864f005c68d4307864e0c7c10681e9860e07a2222c4a3051908d61ae81bd046a14ca1dac28d088a0ed42ac403f86aa00fc293834c897712ec170477b8ef623ca053c4b5014d0cf602a833c8dcf14ec37343ff80020ffa1e0c0f107811dee078877a8ac314e443344ff81b613fa268c4d10ac1091e15c8246915b) (ReplayFast.packedGroup 6 0x1fec73f87eb0b6215e473c45b1813a0cbc7dd85b092971184743473d87c21cf2222c44515b2002c5cf48f1845e1c3e80c900108aa1c3a3fdc09d18da1fec3f5809d1cfe23c410f8e7891e30274740832f06aa003c59a84bb1b1a19e474348299b1612ec59947fb813a39ea3f5c09d09591b4629c81f701311af63fd8be2895b1fac5ed44a797160f7e0088c3487171f1404ec09d10520c8625881a084bb0a2422e86d083af01540eb838b071e12b419441d780aa0f7c1ec8329094d027612e81d70d7a027419088290eba24ac00d8017106e30f46a4827f0b120ad43d0482984ba075c02a801b002e00346a08829160d09760eb80550d7a04c412e857911e124e67dd8b0084bb075c02a813104ba075c02a86bd11e31e6c00d80171a9221ec3888281104b0b4408347f990f60b44031457980aa0eb430d84cb0de215e44a4432183ae015409887f904bb0eb430d84cb0de2129c1eb882504ba0c840694825875a1bc42568055094e20923fcc09d0ff2006c00b8c3d10ae35223fcc01b064d18ce3fc86331ba91fe66ea87f918a902760eb805502621e6c1d6861b09961bc433288f1013a2522478c1d7043e1e6a39ec73d1f75075e0eb80131296004c47886bd12721f9a478c1d7002623c44a5c7d700b6005c5d684b1065a0c344af87f491e3005c35e81d700261f7c5d28bb503420ae424690248daf1b5c32e848d078e40ea0ebc6bd03ae1f5c00987e71272005c0068baf11e2252a4adc4b10619252e3fa894b0eba2b8a478c76d0cde40044788bac92971fd43ae810500422f0a49cc01700c22ebc0dd8711176923c603088f0926f400480c84ea91e312c433883c501a11dfe22b816f0efd075e4748891042e004c3ed86090cd619b47d68fdf042e005c5d282b903ae06a412548e98026005c5c447d780361f5a27cc6e90d8613ae27588be878b0e8c26a83ab096213e400283c489f312c4474869511ca078627c81e091b70a243d048d18026005c0068ad4918b069404c489180261f7a42cc01b002630823fcc2170ac11af600680170026006c3fc8ba916063eec69e8485875a1af424247f98036005c3fc83ea90530eb437884a7095a209619986b48ff3087c69e477b83e6216235bc3ad09ee1ad22bcc09d0cc90fae009893686330b84613421f8d6a0eb430d82a50de1073638b820107c2068433a82250af207342b841eb9ebe0c641f540cb8196087c16381ea861b0c344a344d7896223c41c3856909ad151e0098c1e8a2b004c3fc45058026301a273c01b0026301225dc0210c3d11c60098938872f25a470580751c06088c23883971c0a26546fd44718a2a38321cbcdff1c8a14ec71e81bb072d10d602c822503cd0e5e72187ef1f3614ac713437580ea2312111c969044611c41ba8397086a266c0dd894b0d6e06ec3f7801700d2127c13f8890886b0cbc6fd8dfd1c1637dc22a849f05021a443708ff3117e0ab421480e906861afc4b6439792d201d411184711c0638a470b81bb1c9614ac14080170cda01a43fb8fdf0a6e1ec47f984bb1c8d0dd64cb8dfe844701d44b4847106ea0e5c70a82231c1e385c21a85371c36386422a801b0026384c20e8bca886b38543f78fb11c3611540e584650869088e29f8222872f11c44b4807506ea0e5c27385050a8e06ec35bc97b0aff115424f828110521b422a3c7ef002e127c673450580ea25a42388375072e139c0dd8e4b050214ac034866d0a6e3f7c723824d0a0a12ee15684bb1c91139e0dd8e291c5e11542a38e1f09ce14dc715800d1652040c63083d1130e06ba273c00d0fde2ca47d884e68a8f14fc103800d133d0e5e238896900ea0dd40dd8e271c860a0447f8e410a5601a433685371fbe38fc1cb8ff286eb380c6fd8e0b1bee37fc1ba8455093e0a0434886e11fe622fc156842901d215fc35f899c89cf072c4c8448780b23ef21cbc2ad0975088e3f78fb10026386c70b8e151796072c0068c5f1f762c9a07fc45511b60b82074c6e50a8d01d603a899b01d101d6074897b12d201d4074898512d201d423880e901fe06ec3f789991f3623447df8d830ef601a207fc9790376006c71d89711c4903a66fb896900ea38346fd853b1c160a0466889b31bf625a423880751c1a382c6ff80ff1bfa334414088d1087e11e46bf80cd04460d4422e86f50f6e227435f80e90b961b6207fc53b081a03fc36e845d108103fe29d85fb045e1fbc1e890010d7208d462e8397164a3eec5e4407592d201d407f8331133510d6593810318bd0cc6198896900ea03fc21a81bb129625ec00b828100d206c429b866d1fbe092412c8cd9131e0ee4243443592d210d403a433192d201d419880fe886b006c07fcdf71c0a37ec6ff84e71bfa10347058281086a21043e0845d20020ad4018814301fe0f1c62e816d11f510d61408cd108a238240ccc3b10a4e1a3a03ac9690d6e209400d833100ea03644ad853f0332103421a407592b625dc228853f045e3f3c800876f0466003403a49779c2606664ad853f03761034006820700d2004c4bb80d912fe06624bbc97d050225ea437c0d911b920964cb86b68a8b03642a244359c221dec4124075802610d407a80750852269c4bb8fbb173a21bc5e94977986621bc6324435965a2cbc57b825f08691ade4b48e051bfe382c6fd8df912ee37dc29f87ef1f3608bc800876f0d6e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3400b8b050056005c6b181eb00561284272801700260604282c281002e3574661876d0c7e1e820c0c02b0302407a250c02b002e139425084e990ae358a272c017005634c2250c017094112de00b8d1e894300ac68f4447802e006c18d83d1093240ec6a4440f842e234a0edc1db02a206943678f9b20d50f7e1e886848637005c3a64207801a005c58741eb840e0c6c2cd8499001a004c098802b03d60f7c2078f9118522dfc7c980530f62407c6f1440f801a0f2c20a8459081e2de44808b7c881f005c0098ba900a6407c1f2cddd120237821efc0171aae126400683cb082a104c22c842905c20d141a183910802164c7e585ed0a6e014c5bd901f1bbd07ae0068013181e3d6c5b38f5f00a606ec80f81eb12d6371a1e5c6e905a21b847cd852b073f069c24843958026006c60d828105363dbc1c5c5370215081e103831a84872d845b187b1162d081e00b82431a3a14fc42b82071f21090e7ad82431e590c6e015831b002600346128f8d16ee3d5c029901f1bb605bc3b6866f056a24247c7431b80563cec7c788571ead0bf600688de85db005c68e42438a7e081a0c0c0531755049e29b8394813b0a043294037850214ac7f984910b4606dc121402b806e02742588127114a1bc406d83ad030200ac274418186420272015c09d024e22942588055071e0f1c37883ad01b200dc1c1802b18de39e46c7816f0f563a5a015c0370056027409388a509621bc41d683830dd600641aa881d186a19e467f4127813a00dc093818111cd049e04e8037024e0bb40c0832c85db017c48f8676824f027401b8127030307d43e2412785da060404e84b1006e109c212847d024e1eea176c09d006e1f140fa875d0f9107d625880050ce20e3c1e283a9083e03141a14181806e12b2093c43d078a0e1a04ec0370056049c17680370056060409381f5057202740c78eb71d7614e480342ed8aee380a0fac037005639fa0e6c0111039060601b802b1cda027445581cd024f00ac01b809d043e0a1a082c01f0281027601586bd006f00dc2bb8037064200dc04e802b003638d4009857917a100de0828037114a027406d80550ce20eb43d741058056027401b81050b760eb40fa41058036087c71a40378056049c20785bb096e00dc082801317250416015801b024e04140c084b7081e16ec01b82170026307c1d58c2f0ac219ec7cd86090fb5060625b840f0b7600dc2824127813a208201bc0db063500ae1768577006e00ac09382ed0b760eb420783c7071606047338c6f1cf2085c3088e96830300ac0c082fd03aa1be217ec02b073d060609382ed0096174201bc02b024e0bb42dd83ad1d1600ac01b818103aa36420c0c02b1cf500de09382ed005616ec1d68e8b0056049c176804b0b6500ae09382ed00560f2c2bb85bb075a103c1e3886500aa0dc42db838b07be006c1f282fd0c66115c13f86850e7e025c33e84e50982085c0c0803709410bf66e284471ea21d0417e856087cb36d4795845704fe255c412876a87bf0e2c2dd83ad10ca012c00d88f3001a2bc43bd8b748797049c17685bb075a166a1c5c4b7081e0b242f2856f0bbd0bb6093802b05da0e2c1e585791bf90f2e01582ed024e0e2c1978fbb12cd0e2e093821f005613a4176c12705da15e41c542a5854a1ad21c5c127043e0bb601587ae824f0bb42bb812700560f92176c3cb024e00ac2d882ed17162f2410b840f078e2f6c3088bea85db049c1ef838b0bb616ec1d5840f078e017c2d883cb024e085c00482ed0c221b442dd83ab1d910bb67418b3505da075c33d87771b19176e093802b123d16c609385b1020a1f222d8c02b024e0f2c6fc8dfb12e2382a166c45704fe1dac32a82cd108640043c043cb824e24821c5c1270f8908ee197883c824f08ec2bb81268617005c65d41418282008c3fc427388ae255a020c281008108ee0158013024e16ec08287d707561f7c2db8017047625d44b98b97172a14e4139423b8ef62ec204bc27f08ae025a0ebc0d7203d04162dd85e5020a0c2a093c02b1041041611d85da80571034098809d020a16c402d838b0ff618f409381d7079600ac13f8457166e1dac45682cd05a21b8441141d7881a03747dd4127813a103408285b10716075c3fd863d00b6008c0038295065e049c3ad81b50e223a5a31ec63d05291fee2068105071604c42bc47f987c21cec359463d9f760cbc745438b881a16c4082805b013a25b41c587f9125d0e2e2068105026202741c5844501ba16b21c5c38b081a041404e80230f92067431e47c58f8a1f8231ec05b0c790416082821f013a129c2d887fb10ae0274497487b97ce004467d47fb8ff616c404e87c9105325c4497477f84b633fa082c7fb0b620274082805512fa1dfc41487f910f520a604e897d105225ea4becc6f065e00ac007861f189e0084575497b80aa02743bf887a919f2d0425d8d9890f73a5c6ce832f001e12ec5a2482980aa0a0443d8971059a399c63587a1065e1f3e0078828820b16c404e81050f771eec42b89768f771eec63741058ff616c404e87cf00c204140ea877f18dd04163f0832f119e00540828021177125e6749801517cd25de74b801517d525c6030870f0b111fee3fd821f12db027449047fb813a3a2c1c585b1013a0cbc015800f0c3e1fac59c438b813a0e2c3f047eb804236422d8c09d0262) (ReplayFast.packedGroup 6 0x1794300820f012e0f340068017037e18bc58543cd80963332139c091051e00ac0198223066e0b0c006801715fa0f440258d23197606ec1394337802e347c2f2820f002e16dc4f189df0426358a161c00d002e004c2db8bab07a200dc605805d0bca083c04b8ae70026075c5e3428f802e00ac019822307d6353417685e50c02083c00b8d510c62354a0cdc017003600ac10a8017003600ac01982230fae346c2f2820f002e006c6a181db0c5500de1e88455039640ec0cd86bf0d8612547ef80bb108600da129c2170a7e0a5c1ef4219802626344c5821882ef0f2c22a84eb200205da10cc2131859085608f853f1a7d084e1e5828108aa184445f84150c9e0f341e984730429076e69f8d1b0a6e18046a241b78a7e047e10b811e82ef0a042db866f0d2e1cc429581b309223fcc2d181b7041e086412986050bca0b0c180904b02ed044668f8d5b008b0b2402e84b5008a138a07dc56b0bbd029e79f82e11e79024600b8c3b005600cc111800d002e004c6988ba515fe012c65e8d2f07a2084c69a40839112072a022c0a70222001a019c02b0066020c20680d903b613a400d80170a0a01141ca8c3d00d619bc1dc85b5087e40047e78c470722034429b8474808b003400b801300060f442b081bb051e0cdc13f816f09421db4337900100720ad4536809101f60d4405b811d008a2c3a2b0c3d1052212846b94505802e0be42828d6289d3005c6988c3b1a6a21241e882138376097469c41db8066020c01582130036005c6a6840d10f235443b687b1108634f46aa83b91062354a041c033005613a42b0808303b6137400b83491895076e00680170026020c00183d103b615940dd828f066e09fc0b7876d094219bc8008039056a29b404880fb06a202dc08e804517050cde3fa83371071176e14b866e8acb0f4414884a11f29076e00b80130036001409884990692076c4f68d490b6234a22aec3bd0bf208142b2855c8b632ed46bb856f877a0b9e2fc8071040a159417340838036004c00b8083188631145d28d2d1a7211541bb8461028a324429b86e10e0634da041c01707a2020c1e88017093240ec69c4561802e15846218561005613a464d8cab088e06ec18c4561802e00ac01984e90262084c2b0877910f10cde0b9828100d20a6c19b45618ac206ec14783198932005c0098d1d1aae0f2c14088ff082601a421485371aa60a6c18c4561802e004c5d78d730502215c691829b0a8b0e2c6b844e98ea2005c6ad80171a62006c1ffcd3f002e35740dd8d63079614ac49884ea87f71e0c7df43c987f2124219bc537102d020e424816f066e3d9a019c00d079200cc041801b002e30f461d845100d50f26019808300560be400d8013002e2e245748c3b187a008480f80a902ae30e43958c488777231c1c980f5087215121cacc3118761db462242f9802e3102035cc49188a1ec4618403385f2003400b8013003600cc041813100561d1c56a8b0507a22bfc0358afd0406014c0038025074e09ac23181c9037e1f7416086ef077641e42a283fb07fd01ae29f872b00d62c32147c2170a7e0ae4147860885f300cc2d441af80a6033e42182d1013900ce27481af01060be41ca8033042e14fc15c81db03be123433d8845084d00ce2748083035e0be41ca83d1002e004c00d81310792153c6a4803302de09fc33e844b0846109c3e684390266257c06783b700a61992019c01711ee02a401981eb1991153e6918d1b197606ec3d889571a4e112c3e643c98042153c0548bb4872b005c009801b072a33042b0854f042e14fc1e445618ade34f21cac561042e14fc15c81df0cf63e6c3048d5085f3005c009801b10ae0a0417c839507a2128465d8cc711ee06ec14d80690a6e33221cac01b0026005c42b828105f2330468e83950adf2ea46a880a90f620e9c6aa42f98042001c2b780a9175e2e9c80481570cda0be4313456f9a46346c80481570cda1ee43134561804234740548ba889d306bc041802b09d2006c0098017175634fc02980a9203e0e9c6618d610f623572274c1af0056005c2748d1e835f00ac10981af03220f440098017174a014c80f8cbd02de0cdc69c41af8426020c01580171a3234c410b81db07a21234213844b035e06ec69a433788ba0a2433e418188ba0a2446b4083802e020c621808303020cda1a4c4550796051219bc00d0691060619b8083002e004c00d802b030204ac2b08c41093215bc029901f0aee15e629b89a2806708141de8657006618a22bbcc4712de30c22b7c973172a25d40dd856f060623fc5cc456f8afe2e622b0c12b002e004c2b08447187115865c88c950572077438d841d08aa32ba223c53f0572077219bc083121d0c0e7e58fd30fde405c1f383cf1f62131c19b834d089a419a0c0c2210107003400b808303022c1a0f5c537090506060f581810106005c009802b088e0c0a250c16f0f55111e6ad8bad07a2014c80f8cc502de1eac6b641eb802e020c699418181060604015874f1236085c0ed83df0a7e085c1e881ea87bf19bc340906b034a415a0f5c039012a04e47d7418181060c0a08fc8c52061020e0068013005607ac223818107a2126481d83df094215845738053040227b45c38205077a047c0414561802e333400b8013203e014c5da44a183d6060424c81db07a240ec2a741db87a2085c0ed41818056)) (q (ReplayFast.packedGroup 6 0x12ac06841db8a7e076a101c00d002e004c08380910066080c08580dd01e205ca101c1070122005c04b8d2083b709fc3b6866b0cda3eb47ef87730352091a022c0db008904ae7dd8b02820f0244019810701e204ac00281db0026005c0068d3301b62e9468c8aff0197080c0658317044a1a220edc12b020e03c404880330056004c00b800d0f3634c469a853f037634cc06d8ba515fe05fc33383bd1a6e07cc3218d391a5e14c43c6825c80ff031c0948317063e1fcc4d4807e833724e45d34111866e2eba085cbad1f762c1a083c09110a2041c01980130729041e009803300463edc3f240a7817e088a048c19b03b6042c13f80a708ae02440dd81108123066c0ed810b014e024401985b70426085413f8089034602cc3488106842709fc2238213104e40643e08f46814f076c085819b006600ac053822311aa09fc12281bb002e01a429f8d1c814f076c085827f0336024401980a704361db43368fdf0ffe093210dc49904363e42053c005000609fc139849904363d1c0dd87b10eda01a43378537014d09ce24c82b90c0e0abc2a4813c843711641e58414842b005c6b9410b83b602444868017021502ce22c846701660fea085c32f0b6e042c69c41db806600ac0ed821504e6086c0ed819b01220cbc00281310932005c00983491a92268c29b85b084e7076c019802b042a066c0ed821b048a06ec0e88318848b005c6a8421b83b6066c04880330026005c5d2877509320cbc69689a30a6e08942fc8d3683b7066c04881db048a09cc1478447043509ce12281db03360244139828f812e005c4194273888e0bb2053d019082610a4053424583b6066c0488769002e111c69141db833602440ed80171a321dd429f81d38932268a09bc205026d066e27280910056005c19783ff1a99057e1a8861c821706ec14484591f7e119c1fd87190cde13b415a90190eb203f420884150dfe11dc2608436812300cc015809102be0cd40e980591f7209cc08582450376005c009800d000e008c0cd827f08ae04463b6811100d1066e4a8895315ae089433a85e50bf20ab4111819b16410916139803303a601647dc8091002600340038ae500462c7c13f829b07162e12085c2730066074c02c8fb90122004c006800700462b844ae829b021614dc5bd41d3812200cc0098017001a09cc0e98097006d074e139800d00260244019802b058614fc223822300ae02fc7dc8245163d066e24c85371fda0c0a0afc0330056057c0e98059002e004c00d8747174e007c06382250cea17947ec85f901560ab411183c71a8a05b424c861882bf005c00d809100560c6c1b580971a3504464ab815f0cdd025e0dd8110812300cc015819b012201647dc8013001a2454147859708ae08942f285f904460c445b64091833600cc0158013001a025c048853f079a06ec4708c171f762dc21e6cc131f762daa19bcfbb16110b0e6048fbb16c10a3e0068096833700cc0cd80591f720cdc019819b00b23ee446e89148337004c13982c303361e6c019828f072b2ef47dd8337801a2c62147c03311ba0a3c60b42c3806636cc46e801318050a3e29f846084e700ac0198013001a005c0bb419b801a005c009819b0065094e02b8fb882e7005c00987f502e60a0414d838b102d091613f810a8437005c1a48d2883fb07f410d42199eb203646e3421591aa088a109c1a30dc2209a0edc32f0f2d074e015831a836f2ecc3958ba48357004c608419b96063eec5d4417797563eec582412b806601ae0098017001a01aa04bcc111f762da2048cc031f762d72035cba51f762bfa01bcba31f762bf2019c02b0066088c01b806b05f2035c048853f002e40441ca40918026005c5c48395187218044218831188d01ae0158033044600dc06d806b0036005c0488d411a660a3c0158033044600dc0358091002e036c69980d70036350412982190ea5024606b812b012206dc04b412b802e006c06b812b033606ac0e982c90bca1804107817703761824818866f0cda14dc80c80bb199209fc6bb8459030505de00b8d73002e05dc6a841d39a4632ec3b6866f103234720d5ccbf1a86076c481419b802e006c69f8d6302ee3532095cd191a6a34c42f286010376083c3178d36812f005c6a6877b04e5024600b801b042901ae0158033044600dc06b8013002e23dc5d28bab175e09fc4af81bb00d214fc29b8ba317620b2436040518036151a01bc02b0066088c0488017001a00dc04b812b01ee01446208ae9187e075c1ca806b10860e9c26e88310aed044629f81dd20621dbc034824503a63fbc0d5409791d200de048802b0066088c0cd8037012e084c088828f801a005c0db8b050096094e6ad8d5d1986167421f87b11ac104460cd802b0066088c0488037012e005c088802b04260144006801704a6407c583804515f9094e1e8802b0426005c00d8219008a153a10cc0171ace246c66286010eda35a43378537052d084e00b80130426005c00982531755084e5d680451745025e01b819b012200ac019822307d6003400b8b030096353c6a88cc10b3a10fc3d88d54806f066c0068091005600cc11185b7006e085c04b811f0a7e14e410c828f12ca258c1098b80851f005c02582739abe25bc66142198b6e086204bc037002e00ac0db8d4c806f024400b802b0066088c2db828f05860cdc1e8803704e6) (ReplayFast.packedGroup 6 0x1fba05bc0b720f511ee0068b5888ef1ba42f44475967a002c67b44738026005c5d54469915e3cc2233c2810be111661408046888b0e6c3734437802a2f92210c9131cad104667a840f80222f821ffc03b00663ad21fdc2170c750fe60088c0087e73ac47558e7d07e62cea1fac53d0c150f7e00d8d9e87ab005c65c43d38506179c1ea8358879b0aec15c8d868797057c73543c9924a33ba1e2c00b1a050f068438074877700545e543958a6a3dda17cc2f918e50e2e0fa869486f714f431a43798a7a26ba1b5c00d16a10d264298e98866f005c6674327802e359218fc01318310c6612b892c862f005c626431188961082187c01b0fb10bde00d853285eb202c60e80131d190b76643803318e50b5e6c980331b510b2e7588e5710c639aa161c28906bd0abe00d8ec4855721ac12242a785462bfc0068cee8547005c49241db83b62e8214ec8d108890a5614a801704b6397a14acceb04b2344a147c7d504b909f645c81b684bb21346c74245864e399a121ce5300262fca11dc5331d3108de15582948457213c4038641174d086e10d800b00222b5a10dcaf500122e6a10acb4b00163412101c5d116ca002c69641fd96b6002c68b41db80122bea052c015014907263a28b12837b229c74b413d857a04f20dbc8fd1d2d04f624e813c8347033c49d41878576401a0c2c5370a763e220bbc22b05ea0b5c14e81fc82e714ec0b5415f8a7e14ec73b41598a6e14ec76541538a6e14ec7b44143819e31b209fc01d18f104de2cc8586826710e416e412f88720eba040c04f0101032e11b80ca8253135c32c411989ee0d0208ac43f09b5044606c83ba821708ec4204107875a0f12080c3a30689039e259815281cb0ea41a240d78a760dea065c3f50a51030e15e827d054102ce12b8d06812f155c688409184ae04ba02bcb3d00122f8a01dc033050e00cc73f8e9d00863aec01d8e6d00ae31d404881eb1d6d02460198e7f1d760a0414d86bc80af040c02c8b3d000e13340118d94807700cc29f801d1d6e00ec63a85db067100ee140802b0076404c111403b8502010c01980571f722cf40de84cd06ba00ec6ca8119089606140118eb9022a0b82021c0330056010c74d8043005600cc75480911d620cbc746849f07921b8445f80ef19e90246021802b006639f2043c0cf1cd1011e22c80968087010c0238033010e02446798cff01661dc2048c0330086011c043832f0016004406180cb012208ec0598e8a8123010c0238033010e004400580c301960244461849f07921b8407788be8123010c0238131093203742bc80910167127c22a80b281230a04019892101223a84638829b10ae39a2065c32f0066223c7528e9717d612640658c7d07a227b42078ec90aba39d2065c9a30a7e14dc73a81371d91030e019802b16262ce45a280d7093e115411180b38dc20512043c32f01e209fc1e08469010e009c04b8cf319fe33c424f86e104fe0f241fc8ff305ae13ac35f85cb01761b640ac85a1054611ec3f4409785ee22cc20880e50e41021e07880cd078209fc0e487e3037a06fc59c8b4505ee127c451404780663a740238d95108200cc67b80191d1e00445f180431d760a04043885712361f0414d82970a6e3ada043c04300663aec1408cf700323a3c0088be300162cf4001800518ea031c043891b0f8220441129001078e02ac1a5810102bd021e29f82b9003a03b475b81ed077a021a023c04301e2037413f803319ee0064747801117c6002c59e8e9d1d7611a4066845d07620bdc75c889d088611040238c7502860f44800860d0f86085c7364047800600140638047015a061c1994043812e030c02180330ece12641978e791d0e115481d814506ee0f1c1e886e31cca19444158c6c8087025c061830f006633bc22b80f10b6e3a1c06684690086072c1e886bf0bfe172c07386d880870a24677801117b6002c59a845701e2000c63680b30346031c0da86e10252010c45f82a701de21c2061c0331cf5025e0198e7e81231264001800500663a9414082731cd2089433a82ad1fe604f434b816d0596030c81380c717bd00ce0158017012e357404b800d002e004c08380910066044409f800d002e004c00d80db0522350c5d78b0904fe05fc33383bd0a89025e006801700260244019802b012e356c06580db02ed032e01580330122041c0098017001a025c0bb801b0026005c6ad80d9103e353469f8bab0e961ec43b6817f1ac219bc333843f134240041db80d106ce04ca04bc00d002e004c00d8107012200cc065810b008a421c05f801f02e615ec04b824282e7007c06d81b68217042c09881bb0fee035c3d88b071a822eb46b589a106a2353c31c8d6c8197003400b81070066080c065817300b2040c003802315ea01640038103001a005c009801b0f6206de0cd83a7161905ce06582030056088c00680170026006c083803302e6066c01b81db1f723eec0ab81b683b72b5446e8af482e7003400b801303b600da065c2030056088c0838091006608540b980330122041c01582230406085400b80130f621db4337866d1f9e3f7c10d80d9000a032c2818bb48437000c006801700361d1c58683b90b6a2c2c1c8853706f20f1c39d4215802e085404b8838842b036400680170026006c3d8876d0cde40040ed8afd1a362e8c693817f087e268468e82138666))) (q (q (ReplayFast.packedGroup 6 0x3afc1aa8a6d12f206bc36142f18ada0b663e288a904f9099e03782aa832b080c037819505b2099c022807505e6036417883d110090bce3f78ff107e23e6c7ef82f51cae3ac4029809c85e317ec76184a11b2d0b663d182679d2e099c74641959cce065473542319cc614ec72b420380de080c1188e991cce14d429d8e9305b23a32118c2030ada08c41788ed10a6a3b22178c2db0cb2039c2068019001e162415a8031103a0bc411540318cb2039c030803111b60f1c0be812485e3039c467853509ca367a16dce890a6a3a0a145cebf0a6a3b12092c1251c0d08c6101806f046239d4768853b05150a663bf892c846301bc2b68203055608c4140829909d60a0414d82f485330f4429d8ec506aa0b6c10785f910a508c6744853b09a100c601880cf0d85080e037856d040608c473c8e971d320a0414c8e930f1e099c6fe870d1d19099e20683f104ce117441f42d98ace1f8214cc28105130a6c3e2423180de15b410182890462134413e8281053207147594299838a0a043f78f9b1d5a3aac1f982f50f1e0d5403a868b0096364a144c06f0ada080c11884d105120a2e758856712ed0a2614087ef1f3606cc10785f9038a0bd2118c3d10bf60d82101ce651cee39d41408e67032a39ac1018e710f1e1c346fc42039cce39bc2fd83c70b8612f20cac3d10bf639ba09cc8d91bed043629d83f080df01bc72a8ea5021a3a9c093c02b1d3614fc4318e7a821b395404ac15d1cf501be037810d012a00ac31381390056189c09388631d2e203c76441279cf23a041788e82812b394c7308e5d003a14e472b80950dd62294052410d80de074432c810d042e044c7438e891d0619cc04c8faf051207dc1458d8d17b6012c101411383a2196407c410d83a201bc32c8e631ca2394c7308e5d05763ea40608fad205e0b444008127098a2f5c72b8d8901b212ec286406f80de043410b802b022614fc2688e8d1d563ac41aa828110ae193c2928330822704340158113027313444318eb082270fc413380d90bbd04367298e5b012a14fc72b84b10dda029204ac5fb0dba0f1c1e8844b0226395a037c06f03a2134404a853d0796398c74c8ed11d8a085c140885706aa383446c82da812b01bc268809501f3085c431837b1da1025611790011ca6102c72b834b078e170c052406f8a7e0f4420682670e6e3ea4060822f1fa61384261862d1f5a210c8008a6d08160fbc2378217206202647ff81b3012a0a6411882d905e6065409c80f9021a01bc522815d145d191e6798ea3092e191a311cd250a6a34aa0f2c35503c9172e2fd8ec283cb11740f284c48753120c759431589da24ba0c9ce751ce639bc3d68d8a82b3172c75741558c4e194c73540e782b23acc29a8eac81c7036c02f84b302fa188c1ee80e7075205540c9831501c519663ce8e770a6a39c2329c6270a6e39c21e5c15f079614f47594615887e16d430a8342875f40ec13e4369918e0da21c5c0bb055a060a099c43d09620e2c0f0813286d3146c47683ab075e0da20ebc05d03ad0fc61e8826707e23f4a31fc5b10b3100060008003065918f6152861e84b3096449642a187a20a820b1c7590b9e411c0b1463b887e40a231cc3ad0c4518d6030870a8b770ee4245438d875616ea195c25b06550a96002861b075a0a941c646338fce12b2318cb23001e37622cbc00d162114260098c2a855311742c24115887e0454211841f068a036c26784bf0a120aa208ac43f022a165c154462f802e357a315c4990af1114e7e790190e461264229462985c217ac27983228c1b115c1178313200218322d5c01700262ec22a1c49905c210a42d5841307221b8c44685428c4f14fc828418388aa060a30ec2bb0145186648b86f70321183621486610685028e0f980a28c17004c303c017176d0c7e18f8e888c0b005c6ac4601802e004c5da452d86ba14b2033c1f100cd02462f38fe101220aec3dc413f827e31f22f6c8e7090a07d2217cceb085e394a2efc28f08ba09f22eec3d70df5176e02985da847b08f414e45db82fe0ef410280710d5a02122e5c3f719e916c63ae892b03e9166627f8100851b03642a74101887e0c340728343020212a414684890385165e24081c28b0f25c44bb458380222ee22bbc06111e115ae24b85788acb0af4812423d877a195c10285f9047a18a2137c26f0e520c122b0ce67065e39b22abcfb70a2d153e02d8fbc8a9314fc2414547924633f2271c4e31a011516759815d1d61142e2c186d2825f0eac32c812f0a1604ca276c455075613b2298c2b91c1914a602f81d68a0b10c4350450383ae0a7227fc3ab0b6913462688e7c89ef10e42ee44d189a23942276c51b068a0d4421486fd06991346268802b1d1214d4741853d1cca13b41df42df85be01c2276c06110c110de21b8e9089d7159c11544e999da006473344e589762d1a268c4d11cf513765ef8fbb1671134673e84dd1d02252c73c83550db63a1a16fc3b30dda0814268855e80e708bc80c845705be01ca26ece511cfe0efc1178fa91f5a1374636891d09591376272800509b91396800802b1d120c446fd887d1cca018426eccef0022002c5ed8b35075a136e3ab893c862312cc0be8623078e13fc188834e807f08bc80086b9007d06060088b8a82df05bc0c044d790be3a62266cd01098300445f644b59666002c6764495846a) (ReplayFast.packedGroup 6 0x1bc746813980562012037c039006201bc085ce59012700ac1ff8ea880df01bc0498e571cc2115404185371cba107449440939cc2115449984df17ad01be0858093007200ac0378e7d090614fc0aa89891ce9042e01c802b00de39f404981eb0aba3a0a05bc53f1cc9024e01c802b00de39f4497845503961afc3728e850b3e33ba037c06f07a200e40158093016e120a037c06f012600e40158e6b042e3ac422a828110c6193c4a18626816f14fc45a80411ce9024e01c806f0126120c29b80a180a615740428ec88127014c0158eb1010b033c27c406f80de0f44042801100e502165f4804117d501ce67e804119fd01be01c802b082100e601880a100de024c039856d00e601bc0508031016e021401c8348816f0284039806f0062026405b8e99065e075426b84bb1b3d02de1c08e670ac207543e7409986920e0425e407380de028401880730127396475e83811cd901ce03780a100e60f2c0858e4f1cc6397c72b82bb07a2125c285815080730f2c117808500723f3c73b8eb3042e02641e88fd308b6024c0f688b1072202da085c3cb075202161c080bd1cd501ce0378073126602145eb407380de01cc042c3ad0d32186c3788659078e12340a54073814201bc3e48381099901be0428031050e0214037806102b20b7c0858e531cc6397c72e832f085a1e2429a833b00e60d5c09c8d88821702140ac806f05be028409e815b02163a546cd832f0975042e085832f003212ec65b410b9d323a4c6c787c7021612ea0adc085046d056604287c4827b0184166408580de087c042413989762cc2042c0a1027201bc0308085027a39747318e5f17ae1f1c29a80091bee01cc59885291b1104f6050813900de018416680a100de04e40428547053a133409e85351b3214a4703866919f504f62668ff104c204f42828802827b33ec03087c70ee2407c47b413980de087c0188be300de3af472c80a1010a3adc29a81c5002209fc02b881d119a3652042c63500dd01c602983bd00e208141a280850abe136417281c080df00c40508139027a01bc073823105320f4429d80411da101be11787ef200201bc72b8eb1093e3aaa037c3d1039601ba09cceb91d763aa444a8eb507a205843d68139167a075c6ca413d9d9e02f475741399d52225445883d11fa504de727853d1cc5049e05e8ed08143028408cc37109a102860188e7f1cfa021e744808d1d0d01be20b8ed0806301bc0188e55023210fc0ab80a100560ee42ce8e9b1d4237fc75285371cf6215c04380c08143395473d85991d4e3a940ae8e690502028408a41198062395408c81371cd2049c75241378062046472a810180563a6c7528e7b050200d4080824913263a8208cc0311caa3a9c73d81191cd20574752411980623a940188e5502323a9c73d82811d4633cc0088bdf05be3a8429a8868812b39a404a8ea4823300c47538e9b0a763a8c72a8ea51cf60a044348cf281870af4061813d011e2772080ce7b0502028614d8920806301bc0508159006204bc01588e30b6212c47278e5d19d637dc186853905723f9472f4031814201bc0b2810102ca00c432c81590232393c7318e5f0f6633aa08cc03102b20464092ce7507023b4208cc06f014205640b281190c72017c28180e282331964075c86312b2401a018c15902ca02840188e611cba398c72f8ceb052a1e242f1853510d240047f28137057a04e41a7403182b20594050806f00623b247688cff0a6a00440608beb05a218e40ad407d87ba06b2018c0a102b20184140885d0b120ad4800816500de10340e2828b006201f40928841062101f60b28159050209ac050806f02320ff403e816f01d634043c78cfa81d7169c12d868f01d61e520b7cecf0f1e3b1a0b2c0a100de1a641b4829c82b70a247054159814201bc10f84ac814301bc050815902b6059472b8eb10326011403a816f087e055c0678cf50822002c361834302fe084c59d416f9d56395c757816f05ae036467a8199850206620c9ceb11d5a039c759828101821e3c03a805d019d05960ad8159014201bc0c9804500ea05941e881cf0a6e18520e7c3d1081a3b24250881508a105961e8840d090614dc7648e5d1d8e33ec75f84a105021a3c1d888150a4d056e0ac80a1059601bc10183b902b209ac05080450bb60e4c0b2807507a208f47308e5f19d6396c4a0829502b6169c3c987950582073a11ec06f0406028402285db125e0f4403782030772056413580a1008a176c1c9816500ea0a04250823d0222033447b88eb0f222ee2101c1590142080c165ce5705333ac41408cf50536103a101c1590142080c118853b1da20a04680829b09810a2676882991d99099e12d892c82b302840378e7d02b2080c29b8e828407120c037419381ce120a0acc159008a0ee474080750bb639447438e8517b605bc0048d8d02222cd20acce7d090614ec74440a180de099c0508155059602840aa848281430a2405083b9032639ac758828106723fec0ac419381420ee41e885490406064a050c3cb01420bc62a28e6a8143028407c8e751ce633b414083f7052e1a5a050c43f01410a2672785491cad099e0378e7d0a923992101c111096906be16f892080df0e0c101806f032b00ac2b6406f80de06541df81af1ca63a5c7338e8d050214dc1448e92835f0efc0ca826705e2201429b8e5d1d92)) (q (ReplayFast.packedGroup 6 0x1f41d186ab0295041629b880880f3041403c40d58296035203ec4a900f902a614680a882cb125c80d40df86860d1407a80df08021a9406c83c3110a107a0b0c0550cbe12c42b4838e819340a421c863900ae0eb41ec838910aa03241eb409f9986002c58e40398a7e3ea47d6866700720e440da809f0f1a40c20aec22f2032074c0a28d3d08aa35220adc53d0a7235e2045c30507221aca023c4970a7e08bc7f886e7082e406404583e7079e17a411384550566011c1d04159865224f20a9c1531752006460d4153802a13220a8c6f71a55052e1a2834306ce1b22077c49b0b29030e00880c3092e03bc209414381b6114209fcaf515ee02fc574413383ea114409781f502661aba09ec3ab11da146c1a2836d080e206a093c5fd076904962f48f4a824714f429f8d64824334ac29d8d1e8227306429d8c1082030614080410b9eaa14d47a84101872a3de207fc1531ec614d47b240c3892e0aec12581210d2e1a4c7e78fad2086030c0a884b90b9e0f9c10881fe81f725c47ba40f98a7e030434187fd055a3ea411c839b1f960c94246812281cb013c1db877c81c714dc23040c3892e078a054c1410ec6040a052c63901c502861b88652813311cc208409590b210da049c0751c2d0236103850e810f0294121408391221f2203fc3eb124101ce4a4863c80bf1214152403d811200f202bc43d01c900e600f807e806300c401c8c7500be015c03985bb18f101ce018848b006200e463a805f00e631ac02b8c6900560b7429b8157010d01ce0188c6900be00ac04182dc80af00c4046807300ae00c40468c6d00e60b646344073806231a402f802b05ba31ec63c853700e502360188c7b18d2017c01582dd18d614fc0468621006200e463a805f18e231dc6348c7d0fde08d45758111189e1174161408d806231a402f802b05ba04fc6354083803a31f202fc03100be31f40418c6b18d230d463682810536060202fc031007231d40418c6b00be0234639863f09150236018803918ea017c1b881150915020e0188c7f0a7a31a463682bb200e31f202fc031186a017c635808318e631fc04682df03010236030803118d231e429a8087818231b40678c7c810700c463f853b006231ec634807398da30d4434828118f9017e0188c7f006231ec29e8c6d05761b12023c7891f9e178c29e87391fce05442e682b707320f3c34340398062122c0188039008e015e2ae84a6808f00c46348c71008e00ac16e803918f214dc4b080c10dca31f422a814518ba01740a14047807200c4634804700ae31cc636897118f9015e0188c7f008e14ec1058c7c808f00c4638404188aa033c23b40398062122c0188c71186a00e463e8011008100e60188c6b18d200e4015813f05b900e60188c6918e231ac63f803918e631f4636845509da0a0426f82ef0b7d00e60188c6b18fe14f401c404193122e2a01cc0310dee31fa018c03d006200e474e403d807a00e472a403d807200c40208057007a39a46798e7b1d3e3a9402182810eaa248402387eb015100f60158e9b00be3a841c18755118e3a9473d8629050200f202fc01d1d49015e6798ea700ae017c74d838300222f7c81483ad09e1017e24b8e7b0706248475282810af20a6c7504057812a3a9a020c04100ae00e40804057807239ec7348217008200ac74d8ea319e61d54490803508621c946ff804b1b2205c47524041808200e4753853b0c8d0106268804100723a6c01c8e8b065e07546c887c5097616ca020c039008239a41c08ea6808300e474d80391d4e010429a86351d41010601c8ea31fe2098402081af1d41010601c850519e500e601880391cb2024c72c8e7f050e3af40208ea9112a0a5c33786810d2e015c7368ebb05020274061805d1c05015e10b84b880833aec0ae8e6d00c23aec1408655200201041a8834b0dea0f1c6ca861b17c6073480f805680831ad435e403980e6017c020803907a23984041903b01d60262039c03900be010472d80731ca63984217873480e7395c19e892880bf0104731805f1cc60234730405f8082398472b856d09da397429a8460808300e4018804100be01cc04383d11d0e0264041408787a203ac81d8e8680e70f440438099090601cc17084290bfe11541e8815880e70f44041807281330dc429f815501fe39d2043c3d10132021c1d74099813214dc1e880a101d640ec49740eb86e2123424c8223059203ec2f2409987a2120c7e9808786e2123424c822305921794365820f0c2201ce74b85231d91017e04383d1024e0234308805f042e39da02fc3d106e2072c140903b20021c1402e88b0808301040158e7d00563ac402f8e8d1d560a0424f814f0d221b8435f838b1fe5017e140802b1d56127c34886e11fe60ab40c189370e610106020807309a20bc402f80990dda170c24683c72076049202fc659022639d4478805f01d501ce26880731d663ac422a82810c9a0e5c02e80cf0dd21ccc20a85a30b8a17247f04073827a25c46ce8e97065e161c25d81bc80df406480082c5069d0106268804105e201bc34c831480df1964230865901f239d2020c0411cfa3a1c03085770dae0b6a020c0411d663ac422a82810c9a0e5c02e808480831adc4144039806200e4085804100de15b2020c06f077e052c1e8806f0082006403940419d2a010474b41598b963a5a0a5c0390056) (ReplayFast.packedGroup 6 0x185c36f823306563942053c0a7008e005c10b8d0a814f011c0298051017a029c108412785c2110c2f58441076a049c257826282bf20ac08140a78cae0ef42ae8351068a10a4053853f0e023b7a053c657077a0d1421483510fa210a41b884830c26074c6d780a7191d02f60288e55008e02f416983bd0aba3c041a28ed7085214fc18981d30c4a385402585a880a7014402380531e1a057c2278f0082bf011c1698053017b146472a4053808e014c16983ab0d660844018405380a2011c02980bd02e6057c0fe417388f6398205ec05300a2011c0b98f290a7602f40e9860d191e386c44b825282e70144029804702e6057c731417382be26240b7c0131801057e29d846080a701440238e571e2e0dac0098bf70cae0ef41a883450852184c3e883f51b523b64025805305cd03be0778ee4829f00445f7410b97de04060088d0281df08bc80c8f0b1b4e1894141835910b615342f385a507d23c2205ccf230a6e120c30681d3191e36bc05f8e1a81432b6c0088afa812b002c0ed406b80162d6a028c05100ab170472c4051808e0144169851500a200ac08c80311d763af4140804d0be639b2028c64502f60a040288e9d00623ad401d8cf7112a11d4008818517c5014600b8d6700660a0400b8d5b02e635ba023c56d014202540238e8f1efe00cc7c080511ee614ec02a4051808e02842b680951d1e00cc7c08f7f00a23df429a805582d60a047a640518142011c2b68e8f00663e040f58f330ace0142023c095014215b403580b9008e03ec077803303763ce408089071eaa14ac33787cb00aa1c3a080c175039903be2b680a1008e03ec04a806b017200c4077823d1cce14fc3f7849f0071011e2b680a1012a01ac05c85b702023a2c01880ef047a399c1e58995008d04062b6806b03d60aaa05cce971e6e00cc0f58f8a80d709f404a80a10ada01ac07d80b9006606ec7aa828112e205ac2bf8f7881f73a2c0198f70817303bc1248e9880d706dc2b680a1012a01ac08080ef0172042c7a48f6b00c203ea085c5b7021622ec7a5856512d1042e4b8810b0ace0c3a077c0a11d1608f474640b99fe21fbc05c80ef093e38c2080c53b1fe21b94080853b06e23a2c1348396820317a422a859a817338941348f4880d716dc04a80a10ada04c402e8101017214ec49d8ff1045e033c37290011cf23d244d681cb109601ac64c410180ba16dc04a80a10ada013401881bb01f63d24080856702de042c02588e11b890406050856d012a01740268031061e03ee140897102d6217429a8471040a3dba05cce8d1e9606ec140806910ba040410282f4812b02842b68f7b1f0a3db474880331f0e053c79a80951c6e01747a7804101f502567bd8269017214ec7c18f750ace0252050c0a104f1053e29e8187046900ee015803b1d51028619780a1003625dc0de8fbb00610286050801b065e080a05bc53f0a7a3a6c0158ea6814315b40db845511920a241aa814f08321afc2148fdf0176006c11180b7049e1244268815f05c2028205bc5910b4a168414080b709a1088e144814f0d7e1b9436188c908aa15b4018804d086a089402c822301ce081406784d10ec2214a111c03100b2179411180cf028a1342144c8c90ada0a241458033005600c4755867501d60ab48128e80851715b44648289003600c4762804d0a763aaa144c289003639ba144c2870a7a0aba143c033005639bc29f8eaa84bf119c0e64249806219d407582ad204a39e211ec56d00623a3c1b8802b009a06842688e990f7a399a11cce6900663d02118c3e10ac503ce00d8030817314d4134404d844a19d4079814107c2068405c801f009907be76080331f2d07ae1bc8234836f06dc00c87a7065e006c0f541b783de24141158231036e08e41c28017047908e611c8cf1047b350c6a381bb11fe34b211cc867117e1b8400b849f1cf108c624782311df63bf46838ef11dea3bdc30b8e530dbe097c43a423189260cbc1188f051e163c2468482390c4a08f436f876f082612341248ed70cb6003c5a742498a7214fc78386ed1e0108f6119832b1dc908c600c82311a1d08e62d3834704b63b9211ac53d03fd08c639a8d1481e701840a086b307c206841128435003e17542b880af0aaa03ca113c0131775087e1ea8d8883c312c421386af08fa11ac28381e0842f0b4c1084213801a2d2a108c01711dd081e2d8856c82a3005c0a8412b825630fa101c031001e005426e41ff8f4607320f5c03103c7201c7dd85d0839b078c02381cc83c7011c0eac90f0061073e1d6805509b5073608f8030838300cc18b41af802e00c2023c1af00721e5c48e87e6807306bc01c81c1008e3d220e0c1c1035e00cc30c41c1835e00e40bc41af807239e473d894b1cfd011e7a580331eaa2a0c5408f4d045e406437384970026405c2f48017098e113402383028327094c1bb8396830b1fbc0348fb11f3606d40d98353041e0d44406403983261e9401c80d58192036406d8003000a06841f086b3083612a41d180d48073036c06c80050c6605fc3198185054e00e40c841ad83421acc0c787170952128c194843b084613bc0e1419380d60f246778fbb0e3d0616437804f19de39f415185bd02fe00e20c1c60b0999060606c84ba81df0af4077416f821605ba0b8cdf1057636f2056c58d09f602b20b7cf4f1ea612545b2414b85aa)))) (q (q (q (ReplayFast.packedGroup 6 0x14e429e80b9003e034407180c31e4e04bc77d40e389fe3bfc25882e10bd6098c21d87650bfa0e92068cef91e4a256c06840c38af6030c068cef91e4a058409940c381862d6c1b48efe818715ec0978161048502e605c849300ca14e429e80c316b616b407940cf8032345a061c6af114a1a5423e80c2819b004468840c391360cd409484d509620e942fe8263089102e619a80650a7214f400280b91e0e3c3478186710766054a05cc13100ca02e45a98b5901b22d545a5835b03ca2c5205cc53d01e602e40d0813101e21cf444184b1017b0fe468b40b9803220d2032cb4900ca063476a4065809e3b6c0328ed90a6e3b741c98d03017216f44a6814e817306bc6814065809e3b6c1b48edd0a6a3b84000c5ed000218f409940378106029c17e80b90082120c032840d014e009c00b8c39006e061413f88388173246c04680a700820542053c08d008239dc0538e6d092e268c7f886e51cce1b1c67640a78556023473b804119da029c7398869050239d2053c7ef1f623fc40188371087e0e9c068848d0bc20af41e0408d806601040288047144e0c0401880891cea0a0480385e700d21fbc7cd81770365011e0238033006208942f28675058e00c433a82ad044a401c018892f011a014e4378688808f0dc40198031044a17941cb8675055a0ffc24c90250aa23b0c6ce804700862372028c04100a200cc0188675055a401c75240518b6e08e2020c53b0082014411c80330a6e14ec75080530aba2482029c033006210d407d8205113d014602080330a6e0dc4027805102aa3adc0228033006219d402c822519f6002c5a080111f722f9c06c830880a3013c02080330062014421a8059040a014c49383ff077209ac14e892f0a8e0ff40888281019e169c066873310e6168422e88ea80a700cc0188435040a08aa028c04f008200cc73684e9006639bc1dc826b19da39cc73a825b03320a042d3898107fa21ca027c40d003d011e019892e808314ec1b8804f0082005c023404f850214dc29d8371008e004c00b81211af20a6c5db4047806239dc07382250bf2060a01ec0170079010629d8d7c807b00cc2cb401f809e005c01e801f00a601440188041008e115414080a71d5600ac02681a11d8a02e473740a780a600f40238051003e021402740478082011c75882d3125d0106020853f202a014c028801f009e00f402080a7010a011c19a853f0062023449780c31f76010c76840a7808214fc1b8803d009e007c0298051008e0cd476184550502097c1b18ec51d82007475f8543024e0e5a020c053006200f400f8051014e3b0c737867500b20ab4020902501d63b12053c0530062014401e804f003e011c05382250cea0ab405d80bd059202fc76885f51b3902f61b88397093224bc2fc85791d9102ee24f812c814f39d4042c455093e1a443708559092100f60298047010a134401e8335014e399201ec053010a134402381190062013c00f80510cea3a1c3b08e89059203ac1cb80310022074401e8455207605141e3800b0dc6038c328871d02be262414e4085802e013e0238053010a00ac169804f023202ec11a8013176d02ee0428047009e0464169860100a60214023804f0232014400f82d3005602ec03086d711e216ac29a818281770b4c041404f808e021416980530056007c02880bb017a03a44b884fd009d03a6023808505a6180405d40bd817a07ac6be40bd809e06ec6ba80ef175d02ee02980850056007c028803119fe340402681a108aa0a0467680b9891a27fa042c01f008e014c0288085017202ec0188cf919ea33b467f8455009e26540df8d010086064a05dc0330176048c019837902ea35f205dcd2b1a52348c4ca8d1e81730cd405c8033017634ac69481210416347a05dc123039902e667a8ced0a7e07fa053c53f03990216028801f014e011c029808519de02140198d3b0172125c69840b988aa10543708fb107da0d441a08391038e34c2053c04700a2014c00f8d39010b021467f8d630066113c6be4085809e021427c805905a20e7c018404f850211542958ff90cde19b412790191fbe02ec45f84151fe616842d18429055a16942c085c901d216446bd401f80a6007c6ab8cf3006635640f58d1d009e336c02e8d2f0172068c6a6404f808e014c00f8051009e029c6a6404f99e600cc6ac83350a76057200fc0170172011c05e805100a600c47528e9f1d36007c734867502060ab40218ea7092e14ec73d8ff30d761a5c22988c2803f00c400f8e9b1d4a02dc0ff828100fe013c7dd827308b2230a077c1f10e0e08d205ec0170ea902e602380a785a601fa029c04700a6085c0534053814e014c07080a71226011c0288053014e02e405e853701c6120c64740bd9e0a3c2c7838f010c56385405e8da701de3b5c0eb851281df00740068f0d169e11140258bf4817b14dc07880ee8173014c028804701723c147838f010a6e18ac70a80bf01dd02e6053891300a6014402380b9014e014c05e853701c102f60288461008d029e0298051008e39547308e5d014e038c72b40a78062014c72e8e611caa014402681a11c9e123429c822c80a7011c05380310fa6014405e80a71cc211540188e5b00a6011c72b8ceb02e60b8422185eb0882049c21483b509e637dc45f82ad09321b843718fb10ca211948138b31129a2f5a0b9ce5b1cbe) (ReplayFast.packedGroup 6 0xfc20c3c03b0e59060601d822c807f00ec01f416b807605aa0bbc03b07a5047e01d811e82eb00ec0ee4173807606e20b7c03b031505a601d872e82c700ec14f4109807604220b0c03b0389057e01d816882bb00ec2f0415b807621a20aac03b0ee5051e01d814682a700ec2f3415180763fb20a7c03b202d051601d85c6828300ec21540ed807603b209ec03b1fe104ee01d8fa8827300ec7f2413780760df2099c03b1ffd04b601d8fe0825300ec0ef41278076401a091c3091f7104860908bff1a26002c0e78b5682430044689411b9222397a08cc36909fe04f2089c7b503e6046a083c03b0c19041601d870881ff00ec7f540c180760302070c43301c103ee01d8174812300ec0484069807601a207ac03b0fdd03ce01d846081df00ec11740e184b6162a065c0cb01ea00c40778031019603cc3af80e081df15040208cb10ebe006c05b8115194d032e03c80f5193a03bc07a8c9d01960e4407d40cb807600c407a8c9d03fe324403080410ede1fbc7cd800d15de1c5465280b70f1240042f189ab060a09bc2a581ed03f207ec24681e7171e0e3c1078181078e06cc8188c5306960a1406540fb807600c40ff8c9100c20034577893d0eae122a07ac1d5007603d415e849d006201e400990071f521e3c7e9829f002e1944821827b079e41240b1813a81eb010418b803081e702dc077c031091618ec47440eb80761e140ff40e180820c5a05bc031002e312203cc1af186d015e06c84b10d5e015c0838439070d016e01d86dc808300ec01e8041190203646288c85191e11741418c8b06be1b746468c83087e0f4a020c03d191e322c0208c8d08be00ec01e80f5186e10a4307825b19010106228845f007b00cc018403b8076003c020805b0076009c00581db0076003402d803d0aba394a020c0410a7e016c03c408d85720af47a1404f80122f02020c041011a016c05b804f026d034e15c879e816f00f405b812f003d02de01d805b01cd0236020805b0076002c0704041809e02dc020405b8076003401d8027006200f4046818f00b60f8432e8516811b034c04680410a76034c68040e99e1e00cc754408d806633d429f808d19dd039e013850c81c3342c29f8d02812b009c04a40d3801600ea01ec03b001a00f2042c1410e2e08041d680d30bb900f601e8085016f00ec0138141006102160428539007a00ec006800f0012038405b8ef881c300f40158658816f0b4c5fe4085807602140068658810b00f40158079878a00ea027c00d007500f6042803d0066189c05b80330083415401d403d8076002c074403b8076010401e80790062005c074404181c2039c02781d1008214ec03c80310076245a073c0e701c300f407040e781ce01e4018803d0321039e027803d00f200c400b809905360a046b1405380ea007a01ec03d009e159c07380530455039e03c804f00c200f42b3870b0a2d01ce1748264807b01e4018803b00e614d430580730a6a01e4018801b002e00ec0278d17007a352c6ac83ad0c3618f40e786fb078e00846b7848d0d0a333a039c0790062004c00b8bb100f200c400b801b009e1c5c5858d451aa601cc1d6861b039e008437d83c71ad21c4c664407980f2013c01d822501ce03fc2fc80eb0a760c7a075c04f044a00ec03c80e701fe17e40d58e7c81cf01e4077803b009e03ac11280e70bf21042075c04f00f2089401d8013002e03ac2fc80e881df013c112803b03a214ec29b80411cc63c942fc816e81d701e401d8113009e00ec0e889450a7601046004079809e016401d80eb00f219d411283e10d1a08c4167818904d903ae0a0804e81d304146af853b1af102ee00d8d4a8173006c611403b807600ac0278207009e00ec0158195009a00c42e08031007600ac027801704222bec684805f075a12ec30d86fb0f0e32e2029c63506d2067201dc04f03a2038401980b9006600c421a81d10076081404c8041095900ee0198031044a179433a82c7055a074405b84d11d363ac467a8eab017600ec008805317c1038e0088bf481c3013c042856d0aba250400888ee810b02140708537122502e659d8041166902de29b80411d05021672e85371cad013e02780b90066021407180b70199038e02780b9005600cc73e804f01c602e2042c04f0172021401984d101c714fc0198e64810b013c05c8033050e00ac0aa80cd0a7e2cec0718e8d19ea3ac40428ea902220ee416b82a91169038e066853f006604e2066c0330056023473540b9819a02e4436801b019b02e407180cd0241038e05c824501c6196400b862281c7228404140cd802e0f2a052c5290b7a029205cc0e9017214f4066801b0062063c42940cd81d2038c05c853d009e033429e83690475038e07180e9879614fc29e832681c702e429e80e301d23a640ce803081d314f407180e91142182a074c53d0a65038e29e88bc819b00f45a340b98cb2005c0ad406580363ce2027c0650a7e013c5a8801f0a7e14e478983f51e023c440668ef30772044478a8da91a163c5c22e80b881a313dc21140cd8a7e222a05cc5851dcd013e03285390a7a02e402780cd01c603445a98935164d034606880e91c260da470b40e9926a0e3477a40e39e3624d470c40d181a2385c25886ed0775034649a8865110503365ad8f211e4a38741b4817d1dfe0f8407940c3819a2ff205cc04f00ca)) (q (ReplayFast.packedGroup 6 0xc403d876301aa0aaa03dc07500c6016c03d8e69014e39aa03dc05b00ea00c433a82ad02be00e203ac05b007209fc0ae809b00f6014402d8033007201d405580ba80f701d402d8033007209fc082815f057a35ea03ac05b00c600e413f809b01b601d40a98161129d018e02d806300f600cc04e83791ab1027600b807b80c6016c04d8cf300f60e0a031c0ff0136036c02d809d018e33440318cfe818f016c01c827f018e032c12386910d263e6c7d681b1034a0552065c27f0352069c0aa8f9d0361031e02d8033013a026c06d803900ea0a4c3d4801b1866035466c409d802e016c04d807b006200e413f884f030a08da035c0511a4d016e06580390136031c04e8e5b1cc21174035805b0236014472940cb818e394204ece7b19e6006477880510236096c04e8f0a818f065c04d8039002e342468a80d708ba046c0288d0700b6343a055c2bd02bd026e04d85c102f200e413f816b007203c43cc80dc813705ec01c805501d2026a04ec1870071026e75e815f00620ab415d86751cd901ee03d825b001600c40288877007209fc23181850a8d022612b807b807209fc0a940479cd6029c73240398072036400f4039851e011c0db8089008e368401c808900f6036c028814100ea36243c2890a8073022401c8dac811301ec06d8051081a011c01c8141036e01d40448de9102a36fc3958df2811301ec0a080db00ea011c0db805101120ae404d8cb70272366a04dc1f301d6042412b8cca811301ec0a080db00ea011c0db8051081a36e441780cd1b161d246e1407b808e01ec0db8039011205a46fa408980f603740988047036e05040448521013636e46dd8dc3092e0604460409b808e01ec0db828101ba04c40a0809b1082367c6c98d9108aa17c204dc047036e005c2f98cce8113033401982d7003a367203dc141084200e46d680471b4201ec00e8dae80f700e40a0807b008e00e46d68db11b420aec0518d8880f737246e78dcb0ad63742023c07b1496026c01c8141008e36a46d681431b5620d46d180510236062c09c87ff0195011e002813d01ea3f7c7cd80470112367404e8d8c8113055c0b54047813601ec06e813d1fbe050403a8de7052237346cb804706320cda03dc13100f6204c00b884080f704c40a0807b1986050400b883a80f704c401c8003000a05dc04484350cea089446a82e3055a052447d80ab09960f8c11f820d00f6031c1a28429064605fc3b3888711d605920bfc0170262003409f4177813605fc01840f3831630c204dc0ad1b2100e601c809b007a087a04dc0390062087c04d86a701f6378a04dc039013601440bb818b18b603cc62b4177813601440a08ded01e6379204dc177007200c40388227007205dc0388031013623a40a0818b013105de0bb821f0137026c00f41b79b4606546d94177807200c40a0817702ff062c03c8c5918b616e40b5417782ee108201cc0391b2200e405641779bde07ac6dc409b881a01446f1821907ca364201cc21f02ee00e46ce89891b2a05fc06d894d039100e60a08335000a05dc04d803901f6147a01cc0391b65026e04d856e82ef05dc3f88bb882ef004c3f6416981f636620aec25702a5055e00b8642828305040ab8031196e24742c141578282017c0a7c01711ed05060a0825c828b0a040a941418282224a0a1cd8101b636aa0a0c57502821e6c6c64141805620b40a0802b01820b441ef82bd1fe6006c6ce4141907e20dc6ec80ff063104560268030821f10a40a740e980560ffc07440df9dd20cbc77140d785060412050c19d0841025604a80a0811b0a0c0ad406b88ba05a2028c10f0b6a0e44046806b00a210fc228834301b2036c1a8807501ae108422580df0d223ec47cd834d1bb63e343b68e9a81bf0af447c824c81af127406b408d80a216dc2cc406b80a216dc2cc843f068a251c267848d00a216dc3e6837f01b603640358157074e12fc27a8115084225a42db80df011a057433f814107f604a410780b505f105060af8db8822b1f3406d8051087e0d144a38391091a043c03a80d781ae0574369410f80d6038c0cb8e5081c7065444c40df832a3cba062c1950da901ae02885b702ae10fc2cc8115018a11e43e683450b26036c03540c5887e22040a180510b6e166408a815700d616d2056c017198101ae2f781e880a301440568d1700d60144056843f1dde031405e40ad80a2256c210805101be02b4020843f021e342477280c501c5043e21f834306a216d41c8814481bf0dcc17f4051821e037c14e80df00a200cc01e843f10de16d41a1840106a2164c1b6848908fe164420f824f0ba619d428781a30f6e072206fc03d015b055c21f83a701be16d41a1817f018e0edc1b380ad06650146019802b07723a947508e9b1cf60074028410f821e1814753410f821e005c69d80fb1af9043e21f84511d1203646cf8ed108ba05da06fc451087e07d41dc80de818b0d0c1b283670b6a0e4422880d902ae0e9c81484a5084205fc0628da71e1a163422581771e1503160d7858d0896031427d810f028201e20d7cd17002e398a0aec2bd02b906ae0ca8ee483470654732412f8f7e100c3be4119825e04620cec18b00f100ee15c8192807300ec01c40478076011a0cac03b03fd061601d8184832700ec7ed418f807614b20c6c03b0561062e01d8482822f00ec08b41898076) (ReplayFast.packedGroup 6 0x18c62a407380c2029c05a82f480e301840038db91b16255400381cf010501ae2108321035d0186030800706e20c2c022406186e201840358017001e366c6ce80e91b2d01ae03d8061997232dc02ec03306f2333a02cc00700d5003e007805900a2017400d80170ada018401983791a9501860ca8ee280bb00c402885bd046d016e0ca8e5080b3014400382aa805f001c0288468805b006c02a400f80a210341ba802f005a003c0188051009a006c08f8447194d00b6017840d06ea00c4028801b0059012600381ab1e5901160038044805f03fc01740459c9e011c734402f881a0dd40288007005e39e47298e670572049c74b402f80a210341ba802d0052065415c811700a2003400b80d4805b001c76a8f2b1b6a00cc0558f38801f06542b64007800e003c06f802c800f00bc00380b700a2016c00b8061187900be078804900b60164006805c800f016c00b840d000e003c1b8804506ea00bc02d802d006601c40778fcf1a760a8461d407181e200bc02d80490d4d017600b80cf15e9011602e802f00b6012435380cb123100be02d804500e2006c0178006808b016c0068017005a0124007804515ea0274079404580b604f47ef8007006601cc12c8013008a2c42039c00f06e210341ba81d7005a0124007818b027d00b602d800d009202b40388b03005a01fa038c01700b5018600d805a8093016c00d800700c2027403880691932012406f800e80e3001c030809d00b601c4034c27f02a6069c034407180b6005c0078c3b031634ba030c05b002e0034003823700a22c3409e8fdf0c6e0a9a02dc007006219d4156805b013a03c40af81c880b700c402c80cf054d015607f80308087029c02d400f801e0154021803080ab003c02a80710fce18e4030407180aa1e6a030c1cf010901560078061000e015403881cf019606340a74071801e015403e829c80ab003c00d822b000e00340c68017160200b465f400f801e006c007805500a2211a02ac055001e01cc20680070066005c6b08d651aba1d7c3d8800d06ea330c0eb8b0480ab0154317800e80ab003c02a80710036003a039c191001d01c6003800f0066211c0388098801f00c473e8675055a003c0288cf502723aba007ce8d000e00c433a82ad1cfa057c0078d93167600b404c405580a20c6a022c02d176d00be07d8d48805314340538086800f007c28e800701ce01ca003c073004e00bc210819d00aa00a40478089000e0f6c1f188e4800f023c21e8225086a016402880450bfa1a6c00340458bae15c42a9836e8053011411284350cea016424685d50956025422580af078e02a404d802900ee0202057c34f1f8604da04dc225086a19d402c857101520904102812e812b175404d80d1119603941ed80a880ab014408d81af01de400409d9043005e1084039819d086a19d4156822500b2009c04a835d001a063c2258089091a1ce40b180550bee1924054c5710c0602bc05880230299025668780171cb501ee00b8d8880e700bc210807301be01e2039c09d15f6027400b8b3080ab081472e404d80a215b2017c0dd005e02540a58061015206bc03d80e1009a015449e83070d5201cc0ec858e81c3046c09e8fdf04c203846888e1904ce3baa070c0e119a634143af8cea81c3040c070846d1ca1040e70982671dc5037601780610966037204ac095005e15b403ec639010901362888061015210ec026809b0cc6070a02ac06100fa0562017c02f00a9000e00181ac81a3000c06840ff8006078a07ec00303c103de001812a81e3000c24340eb80060432074c0030331037e001818881bb000c1ce40db8006153a01fc003007d0366001825281af000c2ab40d58006066a067c0031f71032e001901e818f000c46e40bd8006229205dc00301ed02d600185ac8153000c19640a780063eea04ec0030205026e0018422811f000c21240898006109a003c003000d01ee01780550232159c043404d800610ec2c88481084500be026802f0ad901362068114805f000c2068061009a003400b80070422186c10083ad07ba1bc4246810f067e0eb43788409005e134c1998afa8023000c0fe8f0d00f60044210407b9a2e0fe406782d31dfd01d6001861e80df180449740638702065202dc5a90ea901262cd8382808702a402640398f520652016c0030cb500460c580791f7602f2001c01100061472008c02d0072016c02480170006004420680431d4e00c413f85f3025a1ffc734404980b600b400180891d3d00b6016805b007209fc034402d800600b40dd8d50805b33cc001c02d00c6000a016c0630ad9001615d8117127d000e02d803904fe01bc0d981b101de06d410780390022115c02d827f065e000c0029001056a0d343a086f301fa0d441e3816d011e047401680b500922bc2037cf9b01e9017e0d0803080b7016c7ad805b00220cbc02f8f4e80c700e4083801080b7016c772805b0022103406f805f820e00e202dc011065e00e40ca805b00be041c795405f8072004402d8457081a010c197805f1eaa03bc80c806f0249017e01c8011020e016e008840d00860cbc02d8f611e92113c7ab405b80220cbc73d8f4900be1f9a008c07500c6026c06d803901e2001402d803119de089433a82a70022048c5ed405b80b6018c01c80f1002e190c0b58d3480eb016c0718063813600e4078806300ea))) (q (q (ReplayFast.packedGroup 5 0x92c3498fad0266005c07b807e800b006401280090a3a001408f8220801300e40128019000e00bc004800a8073009400c800700920314017c1190141009600c8007004a031410940258032000c06388d0803300641b48001000e00940d180310006031c0119087072e21fc093806e804b00641b484211ca2000c0108001002210340188045018e421c15d8bd706ea04f40c9849d02ce0944036401985fe001c0d18031005e000a000c01900020094018804500b6000c088802f818e0a72012c019006600940888003032d009601983728033190400c8033005a2fcc05e84211de200a406f8040803300b400380311ca62f740d180a70006008c06b400f81b6000a005c00b006601443938017001a192c588400b800e23d2004c11f05f9001600382ec8007000c0058005003200ac00380690012057c298800e803312cc034805e801f39dc004c27f015617cc6fc40058016003c0028119010d0016002803117ae002405a8b30800b00640038113000a06bc49a89a5028e046c0288086800b001400cc0070215003e00780a7001602f40d780310032005c2b680510232025c0904019800e1ac2007c00b00ea0094064850c8017002c00780031a120064778805102360234785400f801e002c001802f007e00cc006801701ee00e46ac403f805e002c0218030805f002c03f400f8016001c76b80071cd2000c13f815d1a39002e017800f007e001c0058b49014e01e4023c0df084100fe003800f005e2fbc0078007020200be007800b0006001c02380cd007e0144017804f00ca001c023827f02ba001c0758afd014e30e2027c003001e00fc028800709ce011a01fc00704fe011c0668090801f002c01f8003001e09fc027803100a62d0c053854680a709fc027803104fe056c09682b9072e16f457c404f820a013c0b581ee809f0aec0b780ec807f003c0058003023615b4210818b00f200fc02985bd063a2cc201fc13d1fbe04ec7d682b9088e0554094812d0496288450e822905f6087413a82548017000c0058027001a0bfa005c00d000e09fc01f8047001603d40af88ad0572112c2718396807f17cc0b980468007000c030805d013d000e001805d004a01d410d4003800e000c01f8d8a80070174001832107c205f42d783cd009e375c0a88d8e809f017448e829c807f001c185400380a2017419080070d66000c1c880630c62013c0288007007e36d46d2855b03d632da031cdbd178a05c408b8d96809f017458d804f00c2376c02e82d30ba2374a02ec06300a201c4030805d05ae1b343258dee80bb01c403180b5039e00c4113801700b9018e2ba807100e600c401e801b1bb2) (ReplayFast.packedGroup 4 0xaec2978be902722e7a008c00b032a014400480110afa05145f54011801e07dc0058195000600242068183005602fc01d8374801f0024000887b000200242d5400b8012000406180070e8600a4004800b001e00440d7801d1cc100465eb80510412046a007c00900162f5c0fb802900a2046c210808b00d5002e1088009814e002410a80c700050026003886f0006038a002c00705f900060008005120a22dc000c00b000600240028001001e00c402280230ae6015474c82bb01ae049c0538976801f003c018400b8012001c0d18e50801300240058195000a001c280400b8012001400080070006002c00d80110f16049c79b401181de40040608843000e1c3479a8f3102d6182406f8271041e04d4649400b801207ac002800105ed002600480050bb200040d7801b0166192a004c005000e1a72002c001000e006400283690012002c0088ed300a2046c2108007081a062c0a8807901a6036404940118002002c0088019000a0da42108009081a00840c580c100f21a0c05380d917e2019c1ba402180a2046c00086a30021002e00c800100160654001801702ea047c15d818310de3132005c009000a006400386d506d2001c01b84b68013006400382ed00a200640028049006a000c0108001000e002417582bb01761422004c0270a3a)) (q (ReplayFast.packedGroup 3 0x3b545f78b49033a004200dc00b002e0004688401980160054009800900f200640d780a3057e15b40c5842106e602940e78bca80330064026811a8033005400480790af6006404380bd008d006600a800100120674210805701f9005613b800a8023073c210400b8062002600380090016020a007c61d0329002e00c8015001e00440058033032a002430e80b880330054005801100660654007800900a215f42028606802b004c008c01500320044004805517b90056005800f001200545f6802b17c200745f540158016004400780151d3200ac07c8e8c8033002c0ca82bb0a5e003a008c00b032a003c00480510022) (q (ReplayFast.packedGroup 2 0x1c00180050022003c0068001001200f40058007002e0aac6958cd50ebe0162002c00f000a002a008c04b0105003e0068001001600240078011038100060048001001a00f40058007002632846598c97033e05d2009c00b0002001c34f8011801a047c005400d80160024003802d0026003400a801b0032) (ReplayFast.packedGroup 0 0x1f001e002c00386d5001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29019 : (runProg 6 (evenMask 217) (s29019,get4 s29019 0) p29019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 10] [15] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 10] [63] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h57 h74 h82 h89 h114 h115 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u119 (R u115 (R u113 Z2602 113) 115) 119)
  have u123 := (R u119 (R u115 (R u113 Z2612 113) 115) 119)
  have u99 := (R u119 (R u115 (R u113 Z2613 113) 115) 119)
  have u83 := (R u119 (R u115 (R u113 Z2614 113) 115) 119)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s29019 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z5393,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1124,Z6284,Z1124,Z1124⟩,⟨(R u112 Z2067 112),(R Z6970 u83 83),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3260 u123 123),(R Z7403 u82 82),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R Z295 u66 66),Z5658,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1375,(R Z6493 u89 89),Z1375,Z1375⟩,⟨(R u112 Z2274 112),(R (R Z7096 u83 83) u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3524,(R (R (R Z7516 u82 82) u89 89) u116 116),Z3524,Z3524⟩⟩,⟨⟨Z539,Z5780,Z539,Z539⟩,⟨(R u32 Z1580 32),(R Z6754 u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2437 112),(R (R Z7214 u74 74) u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3763,(R (R Z7597 u83 83) u99 99),Z3763,Z3763⟩⟩,⟨⟨Z748,(R Z6046 u82 82),Z748,Z748⟩,⟨Z1901,(R Z6861 u123 123),Z1901,Z1901⟩,⟨Z2962,(R Z7294 u83 83),Z2962,Z2962⟩,⟨Z5001,Z7753,Z5001,Z5001⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5426,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u119 Z1178 119),(R (R Z6351 u82 82) u83 83),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R Z2131 u97 97),(R Z6995 u116 116),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3331,Z7424,Z3331,Z3331⟩⟩,⟨⟨Z340,Z5693,Z340,Z340⟩,⟨(R u32 Z1431 32),(R Z6572 u99 99),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2319,(R Z7123 u89 89),Z2319,Z2319⟩,⟨Z3589,(R (R Z7534 u82 82) u99 99),Z3589,Z3589⟩⟩,⟨⟨Z588,Z5834,Z588,Z588⟩,⟨(R u96 Z1649 96),Z6774,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2487 112),(R Z7231 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3831,(R Z7617 u83 83),Z3831,Z3831⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6113 u82 82),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1950,(R (R Z6904 u74 74) u83 83),Z1950,Z1950⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7320 u83 83),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z5157⟩⟩,⟨⟨⟨Z187,Z5483,Z187,Z187⟩,⟨(R u96 Z1242 96),(R Z6384 u82 82),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2176,(R Z7045 u74 74),Z2176,Z2176⟩,⟨Z3428,(R Z7458 u99 99),Z3428,Z3428⟩⟩,⟨⟨Z366,Z5717,Z366,Z366⟩,⟨Z1489,(R Z6656 u116 116),Z1489,Z1489⟩,⟨(R u48 Z2349 48),(R (R Z7179 u74 74) u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3649,(R (R Z7554 u82 82) u116 116),Z3649,Z3649⟩⟩,⟨⟨Z647,Z5870,Z647,Z647⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z6801 u82 82),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨Z2734,(R Z7250 u74 74),Z2734,Z2734⟩,⟨Z3866,(R Z7659 u99 99),Z3866,Z3866⟩⟩,⟨⟨Z1008,(R Z6170 u74 74),Z1008,Z1008⟩,⟨Z1972,(R Z6923 u99 99),Z1972,Z1972⟩,⟨Z3114,Z7340,Z3114,Z3114⟩,Z5274⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5557,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1330,(R (R Z6427 u83 83) u116 116),Z1330,Z1330⟩,⟨Z2228,(R Z7071 u89 89),Z2228,Z2228⟩,⟨Z3462,(R (R (R Z7499 u82 82) u83 83) u123 123),Z3462,Z3462⟩⟩,⟨⟨Z471,Z5747,Z471,Z471⟩,⟨(R u96 Z1546 96),(R Z6722 u99 99),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2402 48),(R (R Z7196 u74 74) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3699,(R Z7577 u83 83),Z3699,Z3699⟩⟩,⟨⟨Z695,(R Z5996 u99 99),Z695,Z695⟩,⟨Z1840,(R Z6823 u116 116),Z1840,Z1840⟩,⟨(R Z2786 u114 114),(R Z7269 u74 74),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z4763,(R (R Z7704 u89 89) u99 99),Z4763,Z4763⟩⟩,⟨⟨Z1070,(R Z6202 u74 74),Z1070,Z1070⟩,⟨(R u119 Z2019 119),(R Z6951 u82 82),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3158,(R Z7367 u99 99),Z3158,Z3158⟩,Z5353⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z5405,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R Z1143 u82 82),(R Z6300 u83 83),(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨(R u112 Z2074 112),(R Z6976 u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7408 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z300,Z5662,Z300,Z300⟩,⟨Z1380,(R Z6504 u89 89),Z1380,Z1380⟩,⟨(R u112 Z2285 112),(R Z7100 u83 83),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3536,(R (R Z7521 u82 82) u89 89),Z3536,Z3536⟩⟩,⟨⟨Z545,Z5787,Z545,Z545⟩,⟨(R u96 Z1601 96),(R (R Z6758 u74 74) u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2473 112),(R (R (R Z7218 u74 74) u83 83) u99 99),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3769,(R (R Z7602 u83 83) u99 99),Z3769,Z3769⟩⟩,⟨⟨Z767,(R Z6068 u99 99),Z767,Z767⟩,⟨(R Z1919 u97 97),(R Z6884 u74 74),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7307 u82 82) u83 83),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z5093,Z7762,Z5093,Z5093⟩⟩⟩,⟨⟨⟨Z158,Z5438,Z158,Z158⟩,⟨(R u32 Z1203 32),(R Z6356 u82 82),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2136,(R (R Z7007 u99 99) u123 123),Z2136,Z2136⟩,⟨Z3339,(R Z7437 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z344,Z5697,Z344,Z344⟩,⟨(R u96 Z1452 96),(R (R Z6596 u99 99) u123 123),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2332,(R Z7131 u116 116),Z2332,Z2332⟩,⟨Z3614,(R Z7539 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R Z612 u74 74),Z5855,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1653 96),(R Z6782 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2647,(R (R Z7236 u74 74) u123 123),Z2647,Z2647⟩,⟨Z3848,(R (R Z7632 u83 83) u123 123),Z3848,Z3848⟩⟩,⟨⟨(R u2 Z900 2),Z6124,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨Z1955,(R (R Z6908 u74 74) u99 99),Z1955,Z1955⟩,⟨Z3060,(R Z7324 u83 83),Z3060,Z3060⟩,Z5189⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5505,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6398 u82 82),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2188 u74 74),(R Z7050 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3436,Z7471,Z3436,Z3436⟩⟩,⟨⟨Z383,Z5727,Z383,Z383⟩,⟨Z1512,(R Z6684 u123 123),Z1512,Z1512⟩,⟨(R u48 Z2362 48),(R Z7183 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3656,(R (R Z7559 u82 82) u123 123),Z3656,Z3656⟩⟩,⟨⟨Z656,(R Z5946 u123 123),Z656,Z656⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6806 u83 83),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2754,(R (R Z7255 u74 74) u123 123),Z2754,Z2754⟩,⟨Z3872,(R (R Z7688 u89 89) u99 99),Z3872,Z3872⟩⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R Z6178 u74 74) u82 82),(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨Z1978,(R Z6932 u82 82),Z1978,Z1978⟩,⟨Z3121,(R Z7345 u89 89),Z3121,Z3121⟩,Z5309⟩⟩,⟨⟨⟨Z262,Z5581,Z262,Z262⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z6444 u83 83) u123 123),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R Z2239 u99 99) u123 123),(R (R Z7082 u82 82) u83 83),(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨Z3500,(R (R Z7503 u82 82) u99 99),Z3500,Z3500⟩⟩,⟨⟨Z475,Z5751,Z475,Z475⟩,⟨(R u96 Z1556 96),(R Z6731 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2408 48),(R Z7201 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3706,(R (R Z7581 u83 83) u89 89),Z3706,Z3706⟩⟩,⟨⟨Z721,Z6004,Z721,Z721⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z6831 u89 89),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u119 (R u115 Z2830 115) 119),(R Z7273 u74 74),(R u119 (R u115 Z2830 115) 119),(R u119 (R u115 Z2830 115) 119)⟩,⟨Z4815,(R Z7726 u89 89),Z4815,Z4815⟩⟩,⟨⟨(R (R Z1093 u81 81) u117 117),(R Z6224 u74 74),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R u48 Z2035 48),(R Z6956 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3184,Z7372,Z3184,Z3184⟩,Z5362⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z5412,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1149,(R Z6316 u99 99),Z1149,Z1149⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6984 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7412 u83 83) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5671,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R (R (R Z1410 u83 83) u89 89) u123 123),(R Z6524 u89 89),(R (R (R Z1410 u83 83) u89 89) u123 123),(R (R (R Z1410 u83 83) u89 89) u123 123)⟩,⟨Z2301,(R Z7107 u89 89),Z2301,Z2301⟩,⟨Z3555,(R (R Z7525 u82 82) u116 116),Z3555,Z3555⟩⟩,⟨⟨Z556,Z5808,Z556,Z556⟩,⟨(R u32 Z1629 32),(R Z6763 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2477 112),(R (R Z7222 u74 74) u83 83),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3794,(R (R Z7606 u83 83) u116 116),Z3794,Z3794⟩⟩,⟨⟨Z774,Z6076,Z774,Z774⟩,⟨Z1924,Z6893,Z1924,Z1924⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z7311 u82 82) u99 99),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,⟨Z5115,(R (R (R Z7785 u99 99) u116 116) u123 123),Z5115,Z5115⟩⟩⟩,⟨⟨⟨Z173,Z5454,Z173,Z173⟩,⟨(R u32 Z1212 32),(R Z6362 u82 82),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2146,(R Z7037 u74 74),Z2146,Z2146⟩,⟨Z3392,(R Z7444 u99 99),Z3392,Z3392⟩⟩,⟨⟨Z350,Z5705,Z350,Z350⟩,⟨Z1472,Z6612,Z1472,Z1472⟩,⟨Z2338,Z7151,Z2338,Z2338⟩,⟨Z3618,(R (R Z7544 u82 82) u123 123),Z3618,Z3618⟩⟩,⟨⟨Z618,Z5860,Z618,Z618⟩,⟨(R u96 Z1657 96),(R (R Z6793 u82 82) u83 83),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7240 u74 74) u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3856,Z7644,Z3856,Z3856⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6136 u99 99),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1959,(R Z6912 u74 74),Z1959,Z1959⟩,⟨Z3078,(R Z7331 u83 83),Z3078,Z3078⟩,Z5208⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5529,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1309,(R (R Z6405 u83 83) u89 89),Z1309,Z1309⟩,⟨Z2197,(R Z7055 u83 83),Z2197,Z2197⟩,⟨Z3445,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3445,Z3445⟩⟩,⟨⟨Z403,Z5738,Z403,Z403⟩,⟨Z1516,(R Z6712 u123 123),Z1516,Z1516⟩,⟨(R u112 Z2377 112),(R (R Z7188 u74 74) u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3665,(R (R Z7566 u82 82) u123 123),Z3665,Z3665⟩⟩,⟨⟨Z665,Z5965,Z665,Z665⟩,⟨Z1818,(R Z6810 u83 83),Z1818,Z1818⟩,⟨(R Z2759 u50 50),(R (R (R Z7259 u74 74) u99 99) u116 116),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3878,(R Z7692 u89 89),Z3878,Z3878⟩⟩,⟨⟨Z1042,(R (R Z6184 u74 74) u83 83),Z1042,Z1042⟩,⟨Z1990,Z6939,Z1990,Z1990⟩,⟨(R Z3131 u57 57),(R Z7352 u89 89),(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z5330⟩⟩,⟨⟨⟨Z277,Z5592,Z277,Z277⟩,⟨Z1360,Z6456,Z1360,Z1360⟩,⟨(R u48 Z2248 48),(R (R Z7086 u82 82) u99 99),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3506,(R Z7507 u82 82),Z3506,Z3506⟩⟩,⟨⟨Z512,Z5757,Z512,Z512⟩,⟨(R u96 Z1561 96),Z6738,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2429 112),(R (R Z7205 u74 74) u82 82),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3713,(R (R Z7588 u83 83) u99 99),Z3713,Z3713⟩⟩,⟨⟨Z736,(R Z6024 u123 123),Z736,Z736⟩,⟨Z1871,(R (R Z6837 u89 89) u123 123),Z1871,Z1871⟩,⟨(R u119 (R Z2837 u117 117) 119),(R (R Z7278 u74 74) u116 116),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,⟨Z4850,(R Z7740 u99 99),Z4850,Z4850⟩⟩,⟨⟨Z1101,(R Z6240 u82 82),Z1101,Z1101⟩,⟨(R u48 Z2044 48),(R (R Z6960 u83 83) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3207,(R Z7387 u116 116),Z3207,Z3207⟩,Z5370⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z5416,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1165,(R Z6344 u123 123),Z1165,Z1165⟩,⟨Z2113,(R Z6991 u89 89),Z2113,Z2113⟩,⟨Z3324,(R Z7418 u83 83),Z3324,Z3324⟩⟩,⟨⟨Z330,Z5681,Z330,Z330⟩,⟨(R u32 Z1418 32),Z6540,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2313,(R Z7118 u89 89),Z2313,Z2313⟩,⟨Z3561,(R Z7530 u82 82),Z3561,Z3561⟩⟩,⟨⟨Z563,Z5816,Z563,Z563⟩,⟨(R u96 Z1645 96),(R Z6768 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2482 112),(R (R Z7227 u74 74) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3823,(R Z7611 u83 83),Z3823,Z3823⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6102 u74 74),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1932,(R Z6899 u123 123),Z1932,Z1932⟩,⟨Z3009,(R Z7315 u82 82),Z3009,Z3009⟩,Z5137⟩⟩,⟨⟨⟨Z177,Z5464,Z177,Z177⟩,⟨(R u32 Z1221 32),(R (R Z6377 u82 82) u116 116),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2164,(R Z7041 u74 74),Z2164,Z2164⟩,⟨Z3397,(R Z7451 u123 123),Z3397,Z3397⟩⟩,⟨⟨Z354,Z5712,Z354,Z354⟩,⟨Z1483,(R Z6632 u116 116),Z1483,Z1483⟩,⟨Z2342,(R (R Z7175 u74 74) u83 83),Z2342,Z2342⟩,⟨Z3639,(R Z7549 u82 82),Z3639,Z3639⟩⟩,⟨⟨Z634,Z5866,Z634,Z634⟩,⟨(R u2 Z1727 2),(R (R Z6797 u82 82) u99 99),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u49 Z2688 49),(R (R (R Z7246 u74 74) u89 89) u123 123),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3861,Z7651,Z3861,Z3861⟩⟩,⟨⟨Z992,Z6152,Z992,Z992⟩,⟨Z1967,(R Z6918 u82 82),Z1967,Z1967⟩,⟨Z3107,Z7335,Z3107,Z3107⟩,Z5252⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5540,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1316,(R (R Z6416 u83 83) u99 99),Z1316,Z1316⟩,⟨Z2205,(R Z7062 u116 116),Z2205,Z2205⟩,⟨Z3452,(R (R Z7494 u82 82) u83 83),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z447 65),Z5743,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1521 32),(R Z6717 u82 82),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2387 112),(R Z7192 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3675,(R Z7570 u83 83),Z3675,Z3675⟩⟩,⟨⟨Z671,(R Z5977 u83 83),Z671,Z671⟩,⟨Z1824,(R (R Z6816 u83 83) u123 123),Z1824,Z1824⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z7264 u74 74) u99 99),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3882,(R (R Z7698 u89 89) u99 99),Z3882,Z3882⟩⟩,⟨⟨(R Z1064 u17 17),(R Z6194 u74 74),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z2007,(R Z6947 u82 82),Z2007,Z2007⟩,⟨(R (R Z3153 u117 117) u121 121),Z7361,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,Z5338⟩⟩,⟨⟨⟨Z288,Z5649,Z288,Z288⟩,⟨Z1369,(R Z6472 u116 116),Z1369,Z1369⟩,⟨(R u48 Z2259 48),(R Z7090 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3515,(R (R Z7512 u82 82) u89 89),Z3515,Z3515⟩⟩,⟨⟨Z531,Z5766,Z531,Z531⟩,⟨(R u32 Z1576 32),(R (R Z6750 u74 74) u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2433 112),(R (R (R Z7209 u74 74) u82 82) u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3758,(R Z7592 u83 83),Z3758,Z3758⟩⟩,⟨⟨Z743,(R Z6034 u74 74),Z743,Z743⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6850 u99 99) u116 116),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2892 u116 116),(R Z7286 u74 74),(R Z2892 u116 116),(R Z2892 u116 116)⟩,⟨Z4900,Z7747,Z4900,Z4900⟩⟩,⟨⟨Z1113,(R Z6260 u99 99),Z1113,Z1113⟩,⟨(R u48 Z2050 48),(R Z6964 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3235 u55 55),(R Z7399 u82 82),(R Z3235 u55 55),(R Z3235 u55 55)⟩,Z5377⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5394,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,(R Z6288 u123 123),Z1129,Z1129⟩,⟨(R u112 Z2070 112),(R Z6971 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3264,(R Z7404 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R Z296 u66 66),Z5659,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1376,(R Z6495 u89 89),Z1376,Z1376⟩,⟨(R u112 Z2275 112),(R Z7097 u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3525,(R (R Z7517 u82 82) u89 89),Z3525,Z3525⟩⟩,⟨⟨Z541,Z5784,Z541,Z541⟩,⟨(R u32 Z1581 32),(R (R Z6755 u74 74) u99 99),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2457 48),(R (R Z7215 u74 74) u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3764,(R (R Z7598 u83 83) u99 99),Z3764,Z3764⟩⟩,⟨⟨Z749,(R Z6048 u82 82),Z749,Z749⟩,⟨Z1906,(R Z6867 u123 123),Z1906,Z1906⟩,⟨Z2965,(R Z7296 u89 89),Z2965,Z2965⟩,⟨Z5053,(R Z7754 u116 116),Z5053,Z5053⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5427,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1188,(R (R Z6352 u82 82) u83 83),Z1188,Z1188⟩,⟨(R (R Z2133 u97 97) u121 121),Z7000,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3333,(R Z7425 u99 99),Z3333,Z3333⟩⟩,⟨⟨Z341,Z5694,Z341,Z341⟩,⟨(R u32 Z1432 32),(R Z6576 u99 99),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2326,(R Z7125 u89 89),Z2326,Z2326⟩,⟨Z3591,(R (R Z7536 u82 82) u99 99),Z3591,Z3591⟩⟩,⟨⟨Z590,Z5837,Z590,Z590⟩,⟨(R u96 Z1650 96),Z6778,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7232 u74 74) u116 116),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3832,(R (R Z7625 u83 83) u123 123),Z3832,Z3832⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6114 u82 82),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1951,(R Z6905 u74 74),Z1951,Z1951⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7321 u83 83) u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z5160⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5485,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u96 Z1247 96),(R Z6392 u82 82),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2179,(R Z7046 u74 74),Z2179,Z2179⟩,⟨Z3430,(R (R Z7459 u99 99) u123 123),Z3430,Z3430⟩⟩,⟨⟨Z378,Z5720,Z378,Z378⟩,⟨Z1490,(R Z6664 u116 116),Z1490,Z1490⟩,⟨(R u48 Z2350 48),(R Z7180 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3651,(R (R (R Z7555 u82 82) u116 116) u123 123),Z3651,Z3651⟩⟩,⟨⟨Z650,Z5871,Z650,Z650⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z6803 u82 82),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨Z2748,(R (R Z7251 u74 74) u116 116),Z2748,Z2748⟩,⟨Z3868,Z7666,Z3868,Z3868⟩⟩,⟨⟨Z1014,(R Z6172 u74 74),Z1014,Z1014⟩,⟨Z1974,Z6925,Z1974,Z1974⟩,⟨Z3115,Z7342,Z3115,Z3115⟩,Z5277⟩⟩,⟨⟨⟨Z244,Z5573,Z244,Z244⟩,⟨Z1333,(R (R Z6428 u83 83) u116 116),Z1333,Z1333⟩,⟨(R (R Z2236 u99 99) u123 123),Z7072,(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨Z3465,(R (R Z7500 u82 82) u83 83),Z3465,Z3465⟩⟩,⟨⟨Z472,Z5748,Z472,Z472⟩,⟨(R u96 Z1547 96),Z6724,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2403 48),(R Z7197 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3701,(R (R Z7578 u83 83) u89 89),Z3701,Z3701⟩⟩,⟨⟨Z697,Z5997,Z697,Z697⟩,⟨Z1844,Z6826,Z1844,Z1844⟩,⟨(R u119 (R u115 Z2818 115) 119),(R (R Z7270 u74 74) u123 123),(R u119 (R u115 Z2818 115) 119),(R u119 (R u115 Z2818 115) 119)⟩,⟨Z4767,(R Z7707 u89 89),Z4767,Z4767⟩⟩,⟨⟨Z1071,(R Z6203 u74 74),Z1071,Z1071⟩,⟨(R u119 Z2023 119),(R Z6952 u82 82),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z3163,(R (R Z7368 u99 99) u123 123),Z3163,Z3163⟩,Z5357⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z5408,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1145,Z6304,Z1145,Z1145⟩,⟨(R u112 Z2076 112),(R Z6980 u123 123),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7409 u82 82) u123 123),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z308,Z5666,Z308,Z308⟩,⟨Z1385,(R Z6508 u89 89),Z1385,Z1385⟩,⟨(R u112 Z2286 112),(R (R Z7101 u83 83) u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3540,(R (R Z7522 u82 82) u99 99),Z3540,Z3540⟩⟩,⟨⟨Z548,Z5788,Z548,Z548⟩,⟨(R u96 Z1602 96),(R Z6759 u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2474 112),(R (R Z7219 u74 74) u83 83),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3771,(R (R (R Z7603 u83 83) u99 99) u123 123),Z3771,Z3771⟩⟩,⟨⟨Z768,Z6069,Z768,Z768⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6887 u82 82),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7308 u82 82),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z5097,(R Z7768 u123 123),Z5097,Z5097⟩⟩⟩,⟨⟨⟨Z159,Z5448,Z159,Z159⟩,⟨(R u32 Z1206 32),(R (R Z6357 u82 82) u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2140,(R Z7008 u99 99),Z2140,Z2140⟩,⟨Z3341,(R Z7439 u89 89),Z3341,Z3341⟩⟩,⟨⟨Z347,Z5700,Z347,Z347⟩,⟨(R u96 Z1456 96),(R Z6600 u99 99),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2333,(R (R Z7139 u99 99) u116 116),Z2333,Z2333⟩,⟨Z3615,(R (R Z7540 u82 82) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R Z614 u74 74),Z5856,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1654 96),Z6783,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2648,(R Z7237 u74 74),Z2648,Z2648⟩,⟨Z3852,(R Z7633 u89 89),Z3852,Z3852⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6125 u89 89),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1956,(R Z6909 u74 74),Z1956,Z1956⟩,⟨Z3061,(R Z7325 u83 83),Z3061,Z3061⟩,Z5192⟩⟩,⟨⟨⟨Z192,Z5508,Z192,Z192⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6400 u82 82),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2189,(R (R Z7051 u74 74) u123 123),Z2189,Z2189⟩,⟨Z3437,(R Z7472 u123 123),Z3437,Z3437⟩⟩,⟨⟨Z385,Z5729,Z385,Z385⟩,⟨(R Z1513 u89 89),Z6686,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u48 Z2364 48),(R Z7185 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3658,(R Z7560 u82 82),Z3658,Z3658⟩⟩,⟨⟨Z657,Z5956,Z657,Z657⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6807 u83 83) u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R Z2755 u50 50),(R Z7256 u74 74),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3874,(R Z7689 u89 89),Z3874,Z3874⟩⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R Z6180 u74 74) u82 82),(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨Z1981,(R Z6933 u83 83),Z1981,Z1981⟩,⟨Z3125,(R Z7346 u89 89),Z3125,Z3125⟩,Z5312⟩⟩,⟨⟨⟨Z263,Z5582,Z263,Z263⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R Z6448 u83 83),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R (R Z2240 u99 99) u123 123),(R Z7083 u82 82),(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,⟨Z3501,(R Z7504 u82 82),Z3501,Z3501⟩⟩,⟨⟨(R u2 Z477 2),Z5752,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u96 Z1558 96),(R Z6734 u82 82),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2409 48),(R (R (R Z7202 u74 74) u82 82) u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3707,(R (R Z7583 u83 83) u89 89),Z3707,Z3707⟩⟩,⟨⟨(R Z723 u74 74),(R Z6008 u116 116),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1866 u99 99),(R (R Z6833 u89 89) u116 116),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u119 (R u115 Z2831 115) 119),(R Z7275 u74 74),(R u119 (R u115 Z2831 115) 119),(R u119 (R u115 Z2831 115) 119)⟩,⟨Z4843,(R Z7733 u99 99),Z4843,Z4843⟩⟩,⟨⟨(R (R Z1094 u81 81) u117 117),(R (R Z6228 u74 74) u123 123),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R u48 Z2038 48),(R (R Z6957 u82 82) u123 123),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3189,Z7374,Z3189,Z3189⟩,Z5363⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z5413,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1151,Z6320,Z1151,Z1151⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6986 u89 89) u116 116),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7413 u83 83),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5674,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R Z1411 u83 83) u123 123),(R (R Z6528 u89 89) u123 123),(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨Z2304,Z7108,Z2304,Z2304⟩,⟨Z3557,(R Z7526 u82 82),Z3557,Z3557⟩⟩,⟨⟨Z559,Z5809,Z559,Z559⟩,⟨(R u32 Z1642 32),(R Z6765 u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2479 112),(R (R Z7224 u74 74) u83 83),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3800,(R Z7607 u83 83),Z3800,Z3800⟩⟩,⟨⟨Z775,(R Z6080 u116 116),Z775,Z775⟩,⟨Z1927,Z6894,Z1927,Z1927⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7312 u82 82),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,⟨Z5119,(R (R Z7794 u99 99) u123 123),Z5119,Z5119⟩⟩⟩,⟨⟨⟨Z174,Z5455,Z174,Z174⟩,⟨(R u32 Z1215 32),(R (R Z6366 u82 82) u99 99),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2156,(R Z7038 u74 74),Z2156,Z2156⟩,⟨Z3393,Z7445,Z3393,Z3393⟩⟩,⟨⟨Z351,Z5706,Z351,Z351⟩,⟨Z1473,Z6620,Z1473,Z1473⟩,⟨Z2339,Z7166,Z2339,Z2339⟩,⟨Z3619,(R Z7545 u82 82),Z3619,Z3619⟩⟩,⟨⟨Z621,Z5862,Z621,Z621⟩,⟨(R u96 Z1658 96),(R Z6794 u82 82),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7241 u74 74) u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3857,Z7645,Z3857,Z3857⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6140,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1960,(R Z6914 u74 74),Z1960,Z1960⟩,⟨(R (R Z3099 u116 116) u123 123),(R Z7332 u89 89),(R (R Z3099 u116 116) u123 123),(R (R Z3099 u116 116) u123 123)⟩,Z5213⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5533,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1312,(R (R Z6407 u83 83) u89 89),Z1312,Z1312⟩,⟨Z2201,(R Z7057 u89 89),Z2201,Z2201⟩,⟨Z3446,(R (R Z7491 u82 82) u83 83),Z3446,Z3446⟩⟩,⟨⟨Z404,Z5740,Z404,Z404⟩,⟨(R Z1517 u89 89),Z6713,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u112 Z2378 112),(R (R Z7189 u74 74) u83 83),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3666,(R (R Z7567 u83 83) u89 89),Z3666,Z3666⟩⟩,⟨⟨Z666,Z5967,Z666,Z666⟩,⟨Z1820,(R Z6811 u83 83),Z1820,Z1820⟩,⟨Z2775,(R (R Z7260 u74 74) u99 99),Z2775,Z2775⟩,⟨Z3879,(R (R Z7695 u89 89) u123 123),Z3879,Z3879⟩⟩,⟨⟨Z1044,(R Z6185 u74 74),Z1044,Z1044⟩,⟨Z1995,Z6943,Z1995,Z1995⟩,⟨Z3141,(R Z7353 u99 99),Z3141,Z3141⟩,Z5335⟩⟩,⟨⟨⟨Z281,Z5595,Z281,Z281⟩,⟨Z1362,(R Z6460 u99 99),Z1362,Z1362⟩,⟨(R u48 Z2253 48),(R Z7087 u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3509,(R Z7509 u82 82),Z3509,Z3509⟩⟩,⟨⟨Z518,Z5759,Z518,Z518⟩,⟨(R u32 Z1573 32),(R Z6742 u116 116),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2430 112),(R (R (R Z7206 u74 74) u82 82) u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3735,(R Z7589 u83 83),Z3735,Z3735⟩⟩,⟨⟨Z737,Z6029,Z737,Z737⟩,⟨Z1873,(R Z6842 u116 116),Z1873,Z1873⟩,⟨(R Z2864 u55 55),(R (R (R Z7281 u74 74) u116 116) u123 123),(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z4854,Z7741,Z4854,Z4854⟩⟩,⟨⟨Z1102,(R Z6244 u83 83),Z1102,Z1102⟩,⟨(R u48 Z2045 48),(R Z6961 u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3208,Z7389,Z3208,Z3208⟩,Z5372⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z5417,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R Z1172 u55 55),Z6348,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z2116,(R Z6992 u99 99),Z2116,Z2116⟩,⟨Z3326,(R (R Z7421 u83 83) u123 123),Z3326,Z3326⟩⟩,⟨⟨Z332,Z5684,Z332,Z332⟩,⟨(R u32 Z1420 32),(R Z6548 u116 116),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2314,(R (R Z7119 u89 89) u99 99),Z2314,Z2314⟩,⟨Z3563,(R (R Z7531 u82 82) u99 99),Z3563,Z3563⟩⟩,⟨⟨Z564,Z5828,Z564,Z564⟩,⟨(R u96 Z1646 96),(R Z6770 u99 99),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2483 112),(R Z7228 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3826,(R Z7613 u83 83),Z3826,Z3826⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6104 u74 74),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1934,(R Z6901 u74 74),Z1934,Z1934⟩,⟨Z3018,(R Z7317 u82 82),Z3018,Z3018⟩,Z5139⟩⟩,⟨⟨⟨Z184,Z5473,Z184,Z184⟩,⟨(R u96 Z1229 96),(R (R Z6379 u82 82) u116 116),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2165,(R (R Z7042 u74 74) u89 89),Z2165,Z2165⟩,⟨Z3399,Z7452,Z3399,Z3399⟩⟩,⟨⟨Z356,Z5713,Z356,Z356⟩,⟨Z1484,Z6636,Z1484,Z1484⟩,⟨Z2343,(R Z7176 u74 74),Z2343,Z2343⟩,⟨Z3644,(R (R Z7550 u82 82) u123 123),Z3644,Z3644⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5867,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6798 u82 82),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u49 Z2698 49),(R (R Z7247 u74 74) u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3862,(R Z7652 u99 99),Z3862,Z3862⟩⟩,⟨⟨Z993,Z6160,Z993,Z993⟩,⟨Z1968,(R Z6919 u83 83),Z1968,Z1968⟩,⟨Z3108,Z7336,Z3108,Z3108⟩,Z5255⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5541,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1317,(R Z6420 u83 83),Z1317,Z1317⟩,⟨Z2208,(R Z7066 u123 123),Z2208,Z2208⟩,⟨Z3454,(R (R (R Z7495 u82 82) u83 83) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z450 65),Z5744,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1532 32),(R Z6718 u83 83),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2388 112),(R (R Z7193 u74 74) u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3677,(R Z7571 u83 83),Z3677,Z3677⟩⟩,⟨⟨Z676,(R Z5980 u83 83),Z676,Z676⟩,⟨Z1826,(R Z6817 u83 83),Z1826,Z1826⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7265 u74 74),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3884,(R (R (R Z7699 u89 89) u99 99) u116 116),Z3884,Z3884⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R (R Z6198 u74 74) u99 99),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u119 Z2013 119),(R (R Z6948 u82 82) u89 89),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R Z3155 u117 117),(R Z7362 u99 99),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z5339⟩⟩,⟨⟨⟨Z289,Z5652,Z289,Z289⟩,⟨Z1371,Z6476,Z1371,Z1371⟩,⟨(R u48 Z2261 48),(R Z7092 u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3519,(R (R (R Z7513 u82 82) u89 89) u99 99),Z3519,Z3519⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5775,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),(R (R Z6751 u74 74) u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2434 112),(R (R Z7210 u74 74) u82 82),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3759,(R Z7594 u83 83),Z3759,Z3759⟩⟩,⟨⟨Z745,(R Z6036 u74 74),Z745,Z745⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6851 u99 99),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2946,(R Z7291 u74 74),Z2946,Z2946⟩,⟨Z4903,(R Z7748 u116 116),Z4903,Z4903⟩⟩,⟨⟨Z1114,Z6268,Z1114,Z1114⟩,⟨(R u112 Z2058 112),(R (R Z6965 u83 83) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3236 u55 55),(R (R Z7400 u82 82) u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩,Z5380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5395,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1131,(R Z6294 u82 82),Z1131,Z1131⟩,⟨(R u112 Z2071 112),Z6972,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7405 u82 82) u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z298 u66 66),Z5660,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1377,(R Z6496 u89 89),Z1377,Z1377⟩,⟨(R u112 Z2279 112),(R (R Z7098 u83 83) u99 99),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3528,(R (R Z7519 u82 82) u89 89),Z3528,Z3528⟩⟩,⟨⟨Z542,Z5785,Z542,Z542⟩,⟨(R u32 Z1582 32),(R Z6756 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2471 48),(R (R (R Z7216 u74 74) u83 83) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3765,(R (R (R Z7599 u83 83) u99 99) u116 116),Z3765,Z3765⟩⟩,⟨⟨Z761,(R Z6052 u83 83),Z761,Z761⟩,⟨Z1912,(R Z6869 u116 116),Z1912,Z1912⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7305 u123 123),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z5056,(R (R Z7757 u116 116) u123 123),Z5056,Z5056⟩⟩⟩,⟨⟨⟨(R (R Z139 u83 83) u99 99),Z5429,(R (R Z139 u83 83) u99 99),(R (R Z139 u83 83) u99 99)⟩,⟨(R u119 Z1190 119),(R Z6353 u82 82),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7001 u99 99),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3335,(R Z7434 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z342,Z5695,Z342,Z342⟩,⟨(R u96 Z1445 96),(R (R Z6580 u99 99) u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2327,(R Z7127 u89 89),Z2327,Z2327⟩,⟨Z3596,(R (R (R Z7537 u82 82) u99 99) u123 123),Z3596,Z3596⟩⟩,⟨⟨Z591,Z5849,Z591,Z591⟩,⟨(R u96 Z1651 96),(R Z6779 u82 82),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2645,(R Z7233 u74 74),Z2645,Z2645⟩,⟨Z3842,(R Z7626 u83 83),Z3842,Z3842⟩⟩,⟨⟨(R u2 Z895 2),(R Z6115 u82 82),(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1953,(R (R Z6906 u74 74) u89 89),Z1953,Z1953⟩,⟨Z3052,(R Z7322 u83 83),Z3052,Z3052⟩,Z5167⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5496,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1255,(R (R Z6395 u82 82) u123 123),Z1255,Z1255⟩,⟨(R Z2184 u74 74),(R (R Z7047 u74 74) u116 116),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3433,(R Z7460 u99 99),Z3433,Z3433⟩⟩,⟨⟨Z379,Z5721,Z379,Z379⟩,⟨Z1501,(R (R Z6668 u116 116) u123 123),Z1501,Z1501⟩,⟨(R u48 Z2351 48),(R Z7181 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3652,(R (R Z7556 u82 82) u116 116),Z3652,Z3652⟩⟩,⟨⟨Z651,Z5872,Z651,Z651⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z6804 u82 82) u123 123),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨Z2749,(R Z7252 u74 74),Z2749,Z2749⟩,⟨Z3869,Z7670,Z3869,Z3869⟩⟩,⟨⟨Z1015,(R Z6174 u74 74),Z1015,Z1015⟩,⟨Z1976,(R Z6926 u116 116),Z1976,Z1976⟩,⟨Z3119,(R Z7343 u89 89),Z3119,Z3119⟩,Z5280⟩⟩,⟨⟨⟨Z247,Z5574,Z247,Z247⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z6432 u83 83),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R Z2237 u99 99),Z7079,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3467,(R (R Z7501 u82 82) u89 89),Z3467,Z3467⟩⟩,⟨⟨(R u2 Z473 2),Z5749,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u96 Z1548 96),(R Z6725 u116 116),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2405 48),(R Z7199 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3703,(R (R (R Z7579 u83 83) u89 89) u99 99),Z3703,Z3703⟩⟩,⟨⟨(R Z719 u74 74),Z5999,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1857,(R Z6829 u89 89),Z1857,Z1857⟩,⟨(R u119 (R u115 Z2820 115) 119),(R Z7271 u74 74),(R u119 (R u115 Z2820 115) 119),(R u119 (R u115 Z2820 115) 119)⟩,⟨Z4808,(R Z7711 u89 89),Z4808,Z4808⟩⟩,⟨⟨Z1082,(R (R Z6212 u74 74) u116 116),Z1082,Z1082⟩,⟨(R Z2025 u99 99),(R (R Z6953 u82 82) u116 116),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z3180,Z7370,Z3180,Z3180⟩,Z5359⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z5409,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R Z1147 u82 82),(R Z6308 u89 89),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z2083,(R Z6982 u89 89),Z2083,Z2083⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7410 u82 82),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z309,Z5668,Z309,Z309⟩,⟨(R (R Z1407 u83 83) u89 89),(R (R Z6512 u89 89) u116 116),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2295,(R Z7104 u83 83),Z2295,Z2295⟩,⟨Z3542,(R Z7523 u82 82),Z3542,Z3542⟩⟩,⟨⟨Z550,Z5791,Z550,Z550⟩,⟨(R u96 Z1606 96),(R Z6761 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2475 112),(R (R Z7220 u74 74) u83 83),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3773,(R (R Z7604 u83 83) u99 99),Z3773,Z3773⟩⟩,⟨⟨Z772,Z6071,Z772,Z772⟩,⟨(R (R Z1922 u97 97) u117 117),Z6889,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7309 u82 82) u89 89),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,⟨Z5101,(R (R Z7770 u99 99) u116 116),Z5101,Z5101⟩⟩⟩,⟨⟨⟨Z161,Z5449,Z161,Z161⟩,⟨(R u32 Z1209 32),(R (R Z6358 u82 82) u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2144,(R Z7014 u123 123),Z2144,Z2144⟩,⟨Z3385,(R Z7441 u89 89),Z3385,Z3385⟩⟩,⟨⟨Z348,Z5702,Z348,Z348⟩,⟨Z1466,Z6604,Z1466,Z1466⟩,⟨Z2335,Z7147,Z2335,Z2335⟩,⟨Z3616,(R Z7541 u82 82),Z3616,Z3616⟩⟩,⟨⟨Z616,Z5857,Z616,Z616⟩,⟨(R u96 Z1655 96),Z6790,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7238 u74 74) u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3854,(R (R Z7634 u89 89) u99 99),Z3854,Z3854⟩⟩,⟨⟨Z941,(R Z6128 u89 89),Z941,Z941⟩,⟨Z1957,(R Z6910 u74 74),Z1957,Z1957⟩,⟨Z3075,(R Z7327 u83 83),Z3075,Z3075⟩,Z5194⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5521,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6402 u83 83),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2191,(R Z7052 u74 74),Z2191,Z2191⟩,⟨Z3439,(R Z7476 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z386,Z5730,Z386,Z386⟩,⟨(R Z1514 u89 89),Z6688,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2375 112),(R (R Z7186 u74 74) u123 123),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3660,(R (R Z7564 u82 82) u123 123),Z3660,Z3660⟩⟩,⟨⟨Z660,(R Z5962 u74 74),Z660,Z660⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6808 u83 83),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R Z2756 u50 50),(R (R Z7257 u74 74) u99 99),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3875,(R Z7690 u89 89),Z3875,Z3875⟩⟩,⟨⟨(R (R Z1040 u83 83) u116 116),(R (R Z6181 u74 74) u83 83),(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨Z1984,(R Z6935 u89 89),Z1984,Z1984⟩,⟨(R Z3126 u57 57),(R (R Z7347 u89 89) u116 116),(R Z3126 u57 57),(R Z3126 u57 57)⟩,Z5316⟩⟩,⟨⟨⟨Z267,Z5583,Z267,Z267⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z6450 u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R (R Z2241 u99 99) u123 123),(R (R Z7084 u82 82) u89 89),(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨Z3503,(R Z7505 u82 82),Z3503,Z3503⟩⟩,⟨⟨Z478,Z5753,Z478,Z478⟩,⟨(R u96 Z1559 96),(R Z6735 u83 83),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2411 48),(R (R Z7203 u74 74) u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3708,(R (R Z7585 u83 83) u89 89),Z3708,Z3708⟩⟩,⟨⟨Z724,Z6012,Z724,Z724⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z6834 u89 89),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u119 (R u115 Z2832 115) 119),(R (R Z7276 u74 74) u123 123),(R u119 (R u115 Z2832 115) 119),(R u119 (R u115 Z2832 115) 119)⟩,⟨Z4846,(R (R Z7735 u99 99) u116 116),Z4846,Z4846⟩⟩,⟨⟨Z1095,Z6236,Z1095,Z1095⟩,⟨(R u48 Z2039 48),(R Z6958 u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3190,(R Z7375 u123 123),Z3190,Z3190⟩,Z5365⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z5414,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1159,(R Z6328 u116 116),Z1159,Z1159⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6989 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3320,(R (R Z7414 u83 83) u99 99),Z3320,Z3320⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5677,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R (R Z1412 u83 83) u89 89) u123 123),(R Z6532 u89 89),(R (R (R Z1412 u83 83) u89 89) u123 123),(R (R (R Z1412 u83 83) u89 89) u123 123)⟩,⟨Z2306,Z7110,Z2306,Z2306⟩,⟨Z3559,(R Z7528 u82 82),Z3559,Z3559⟩⟩,⟨⟨Z560,Z5813,Z560,Z560⟩,⟨(R u96 Z1643 96),(R Z6766 u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2480 112),(R (R (R Z7225 u74 74) u83 83) u123 123),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3810,(R Z7609 u83 83),Z3810,Z3810⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6084,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1930,(R Z6895 u116 116),Z1930,Z1930⟩,⟨Z3005,(R Z7313 u82 82),Z3005,Z3005⟩,⟨Z5124,(R (R Z7821 u116 116) u123 123),Z5124,Z5124⟩⟩⟩,⟨⟨⟨Z175,Z5459,Z175,Z175⟩,⟨(R u32 Z1218 32),(R Z6370 u82 82),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2159,(R (R Z7039 u74 74) u82 82),Z2159,Z2159⟩,⟨Z3394,Z7446,Z3394,Z3394⟩⟩,⟨⟨Z352,Z5707,Z352,Z352⟩,⟨Z1477,(R Z6624 u123 123),Z1477,Z1477⟩,⟨Z2340,(R Z7173 u74 74),Z2340,Z2340⟩,⟨Z3620,(R (R Z7546 u82 82) u116 116),Z3620,Z3620⟩⟩,⟨⟨Z622,Z5863,Z622,Z622⟩,⟨Z1712,(R (R Z6795 u82 82) u89 89),Z1712,Z1712⟩,⟨(R u49 Z2686 49),(R (R (R Z7242 u74 74) u89 89) u116 116),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3859,(R Z7646 u116 116),Z3859,Z3859⟩⟩,⟨⟨Z989,Z6144,Z989,Z989⟩,⟨Z1962,(R (R Z6915 u74 74) u123 123),Z1962,Z1962⟩,⟨(R (R Z3103 u116 116) u123 123),Z7333,(R (R Z3103 u116 116) u123 123),(R (R Z3103 u116 116) u123 123)⟩,Z5217⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5537,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1314,(R (R Z6408 u83 83) u89 89),Z1314,Z1314⟩,⟨Z2203,Z7058,Z2203,Z2203⟩,⟨Z3447,(R (R (R Z7492 u82 82) u83 83) u99 99),Z3447,Z3447⟩⟩,⟨⟨Z405,Z5741,Z405,Z405⟩,⟨(R Z1518 u89 89),(R Z6714 u74 74),(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u112 Z2385 112),(R Z7190 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3668,(R Z7568 u83 83),Z3668,Z3668⟩⟩,⟨⟨Z669,Z5972,Z669,Z669⟩,⟨Z1821,(R (R Z6812 u83 83) u116 116),Z1821,Z1821⟩,⟨Z2776,(R (R Z7262 u74 74) u99 99),Z2776,Z2776⟩,⟨Z3880,(R Z7696 u89 89),Z3880,Z3880⟩⟩,⟨⟨Z1057,(R (R Z6190 u74 74) u89 89),Z1057,Z1057⟩,⟨(R Z2002 u55 55),(R Z6944 u123 123),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z3147,Z7357,Z3147,Z3147⟩,Z5336⟩⟩,⟨⟨⟨Z282,Z5597,Z282,Z282⟩,⟨Z1363,Z6464,Z1363,Z1363⟩,⟨(R u48 Z2254 48),(R Z7088 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3510,(R (R Z7510 u82 82) u123 123),Z3510,Z3510⟩⟩,⟨⟨Z519,Z5764,Z519,Z519⟩,⟨(R u32 Z1574 32),(R Z6748 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2431 112),(R (R Z7207 u74 74) u82 82),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3741,(R Z7590 u83 83),Z3741,Z3741⟩⟩,⟨⟨Z741,Z6031,Z741,Z741⟩,⟨Z1885,Z6843,Z1885,Z1885⟩,⟨(R Z2865 u55 55),(R (R Z7282 u74 74) u116 116),(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z4865,(R Z7742 u116 116),Z4865,Z4865⟩⟩,⟨⟨Z1104,Z6248,Z1104,Z1104⟩,⟨(R u48 Z2047 48),(R (R Z6962 u83 83) u99 99),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3210,(R Z7390 u123 123),Z3210,Z3210⟩,Z5374⟩⟩⟩,⟨⟨⟨⟨(R u2 Z61 2),Z5420,(R u2 Z61 2),(R u2 Z61 2)⟩,⟨(R Z1173 u55 55),(R (R Z6349 u82 82) u83 83),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2122,Z6993,Z2122,Z2122⟩,⟨Z3328,(R Z7422 u83 83),Z3328,Z3328⟩⟩,⟨⟨Z333,Z5687,Z333,Z333⟩,⟨(R u32 Z1424 32),(R Z6564 u123 123),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2315,(R Z7120 u89 89),Z2315,Z2315⟩,⟨Z3564,(R (R Z7532 u82 82) u99 99),Z3564,Z3564⟩⟩,⟨⟨Z565,Z5830,Z565,Z565⟩,⟨(R u96 Z1647 96),Z6771,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2484 112),(R (R Z7229 u74 74) u99 99),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3829,(R Z7615 u83 83),Z3829,Z3829⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6108,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1937,(R Z6902 u74 74),Z1937,Z1937⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7318 u82 82) u123 123),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z5143⟩⟩,⟨⟨⟨Z185,Z5476,Z185,Z185⟩,⟨(R u96 Z1235 96),(R (R Z6380 u82 82) u116 116),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2167,(R Z7043 u74 74),Z2167,Z2167⟩,⟨Z3424,(R (R Z7455 u99 99) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z357,Z5714,Z357,Z357⟩,⟨Z1485,(R Z6648 u123 123),Z1485,Z1485⟩,⟨Z2344,(R (R Z7177 u74 74) u89 89),Z2344,Z2344⟩,⟨Z3645,(R Z7551 u82 82),Z3645,Z3645⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5868,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1749,(R Z6799 u82 82),Z1749,Z1749⟩,⟨(R u49 Z2699 49),(R (R Z7248 u74 74) u99 99),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3863,(R Z7655 u99 99),Z3863,Z3863⟩⟩,⟨⟨Z999,(R Z6164 u123 123),Z999,Z999⟩,⟨Z1969,(R Z6921 u89 89),Z1969,Z1969⟩,⟨Z3109,(R Z7337 u116 116),Z3109,Z3109⟩,Z5257⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5547,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1322,(R Z6424 u83 83),Z1322,Z1322⟩,⟨Z2209,(R Z7068 u82 82),Z2209,Z2209⟩,⟨Z3456,(R (R Z7496 u82 82) u83 83),Z3456,Z3456⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5745,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1534 32),(R Z6720 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2389 112),(R Z7194 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3680,(R Z7573 u83 83),Z3680,Z3680⟩⟩,⟨⟨Z690,(R Z5988 u89 89),Z690,Z690⟩,⟨Z1828,(R Z6818 u89 89),Z1828,Z1828⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z7266 u74 74) u116 116),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3885,(R (R Z7702 u89 89) u99 99),Z3885,Z3885⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R (R Z6200 u74 74) u99 99),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u119 Z2017 119),(R Z6949 u82 82),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7364 u99 99) u116 116),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,Z5344⟩⟩,⟨⟨⟨Z293,Z5653,Z293,Z293⟩,⟨Z1373,(R Z6488 u123 123),Z1373,Z1373⟩,⟨(R u112 Z2269 112),(R (R Z7093 u82 82) u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3521,(R (R Z7514 u82 82) u89 89),Z3521,Z3521⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5776,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1578 32),(R Z6752 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2435 112),(R (R Z7212 u74 74) u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3761,(R (R Z7595 u83 83) u123 123),Z3761,Z3761⟩⟩,⟨⟨Z746,Z6040,Z746,Z746⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6853 u99 99),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2958,(R (R Z7292 u74 74) u123 123),Z2958,Z2958⟩,⟨Z4994,Z7749,Z4994,Z4994⟩⟩,⟨⟨Z1119,(R Z6272 u116 116),Z1119,Z1119⟩,⟨(R u112 Z2061 112),(R Z6966 u83 83),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 Z3251 119),(R Z7401 u82 82),(R u119 Z3251 119),(R u119 Z3251 119)⟩,Z5381⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z5404,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z1142 u82 82),(R Z6296 u82 82),(R Z1142 u82 82),(R Z1142 u82 82)⟩,⟨(R u112 Z2073 112),Z6975,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7406 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z299 u66 66),Z5661,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1378,(R (R Z6500 u89 89) u99 99),Z1378,Z1378⟩,⟨(R u112 Z2281 112),(R Z7099 u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3533,(R (R (R Z7520 u82 82) u89 89) u123 123),Z3533,Z3533⟩⟩,⟨⟨Z544,Z5786,Z544,Z544⟩,⟨(R u96 Z1600 96),(R Z6757 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2472 112),(R (R Z7217 u74 74) u83 83),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3767,(R (R Z7600 u83 83) u99 99),Z3767,Z3767⟩⟩,⟨⟨Z765,Z6056,Z765,Z765⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6876 u123 123),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7306,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z5072,(R Z7758 u116 116),Z5072,Z5072⟩⟩⟩,⟨⟨⟨Z141,Z5435,Z141,Z141⟩,⟨(R Z1195 u83 83),(R Z6355 u82 82),(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z7006 u99 99),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3337,(R (R Z7435 u89 89) u99 99),Z3337,Z3337⟩⟩,⟨⟨Z343,Z5696,Z343,Z343⟩,⟨(R u96 Z1451 96),(R Z6584 u99 99),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2329,Z7129,Z2329,Z2329⟩,⟨Z3613,(R (R Z7538 u82 82) u99 99),Z3613,Z3613⟩⟩,⟨⟨Z600,Z5852,Z600,Z600⟩,⟨(R u96 Z1652 96),(R Z6780 u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2646,(R Z7235 u74 74),Z2646,Z2646⟩,⟨Z3847,(R Z7631 u83 83),Z3847,Z3847⟩⟩,⟨⟨(R u2 Z897 2),(R Z6120 u83 83),(R u2 Z897 2),(R u2 Z897 2)⟩,⟨Z1954,(R Z6907 u74 74),Z1954,Z1954⟩,⟨Z3054,(R (R Z7323 u83 83) u99 99),Z3054,Z3054⟩,Z5186⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5501,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R (R Z1275 u9 9) u17 17),(R (R Z6396 u82 82) u123 123),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R Z2185 u74 74),(R Z7048 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3434,Z7469,Z3434,Z3434⟩⟩,⟨⟨Z380,Z5723,Z380,Z380⟩,⟨Z1507,(R Z6672 u116 116),Z1507,Z1507⟩,⟨(R u48 Z2359 48),(R (R Z7182 u74 74) u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3653,(R Z7558 u82 82),Z3653,Z3653⟩⟩,⟨⟨Z652,(R Z5930 u116 116),Z652,Z652⟩,⟨Z1770,(R Z6805 u82 82),Z1770,Z1770⟩,⟨Z2750,(R Z7254 u74 74),Z2750,Z2750⟩,⟨Z3870,(R (R Z7676 u116 116) u123 123),Z3870,Z3870⟩⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),(R Z6176 u74 74),(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨Z1977,(R Z6930 u123 123),Z1977,Z1977⟩,⟨Z3120,(R (R Z7344 u89 89) u99 99),Z3120,Z3120⟩,Z5306⟩⟩,⟨⟨⟨Z261,Z5576,Z261,Z261⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z6440 u83 83),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R Z2238 u123 123),(R Z7080 u123 123),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3488,(R Z7502 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u2 Z474 2),Z5750,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R u96 Z1549 96),(R Z6729 u123 123),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2407 48),(R (R Z7200 u74 74) u123 123),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3704,(R (R Z7580 u83 83) u89 89),Z3704,Z3704⟩⟩,⟨⟨(R Z720 u74 74),Z6000,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1859,(R (R Z6830 u89 89) u99 99),Z1859,Z1859⟩,⟨(R u119 Z2823 119),(R (R Z7272 u74 74) u116 116),(R u119 Z2823 119),(R u119 Z2823 119)⟩,⟨Z4812,(R (R Z7716 u89 89) u123 123),Z4812,Z4812⟩⟩,⟨⟨(R (R Z1091 u81 81) u117 117),(R Z6216 u74 74),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R u48 Z2032 48),(R Z6954 u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3181,(R Z7371 u116 116),Z3181,Z3181⟩,Z5360⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z5411,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1148,Z6312,Z1148,Z1148⟩,⟨Z2084,(R (R Z6983 u89 89) u99 99),Z2084,Z2084⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7411 u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z320,Z5669,Z320,Z320⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),(R Z6516 u89 89),(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,⟨Z2300,(R (R Z7105 u83 83) u123 123),Z2300,Z2300⟩,⟨Z3553,(R Z7524 u82 82),Z3553,Z3553⟩⟩,⟨⟨Z551,Z5807,Z551,Z551⟩,⟨(R u96 Z1608 96),(R (R Z6762 u74 74) u123 123),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2476 112),(R (R (R Z7221 u74 74) u83 83) u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3774,(R Z7605 u83 83),Z3774,Z3774⟩⟩,⟨⟨Z773,Z6072,Z773,Z773⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6890 u89 89),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7310 u82 82),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,⟨Z5104,(R (R Z7774 u99 99) u123 123),Z5104,Z5104⟩⟩⟩,⟨⟨⟨Z172,Z5453,Z172,Z172⟩,⟨(R u32 Z1210 32),(R (R Z6359 u82 82) u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2145,Z7017,Z2145,Z2145⟩,⟨Z3388,(R (R Z7442 u89 89) u123 123),Z3388,Z3388⟩⟩,⟨⟨Z349,Z5704,Z349,Z349⟩,⟨Z1471,(R Z6608 u116 116),Z1471,Z1471⟩,⟨Z2337,(R Z7150 u123 123),Z2337,Z2337⟩,⟨Z3617,(R Z7543 u82 82),Z3617,Z3617⟩⟩,⟨⟨(R Z617 u74 74),Z5859,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1656 96),(R Z6791 u123 123),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z7239 u74 74) u89 89) u99 99),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3855,(R Z7635 u89 89),Z3855,Z3855⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6132,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1958,(R (R Z6911 u74 74) u116 116),Z1958,Z1958⟩,⟨Z3077,(R (R Z7330 u83 83) u123 123),Z3077,Z3077⟩,Z5198⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5526,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,(R Z6404 u83 83),Z1307,Z1307⟩,⟨Z2192,(R Z7054 u82 82),Z2192,Z2192⟩,⟨Z3443,(R (R Z7489 u82 82) u83 83),Z3443,Z3443⟩⟩,⟨⟨Z392,Z5731,Z392,Z392⟩,⟨(R Z1515 u89 89),(R Z6704 u123 123),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2376 112),(R Z7187 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3663,(R Z7565 u82 82),Z3663,Z3663⟩⟩,⟨⟨Z663,(R Z5964 u74 74),Z663,Z663⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6809 u83 83) u99 99),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R Z2757 u50 50),(R (R Z7258 u74 74) u99 99),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3876,(R (R Z7691 u89 89) u116 116),Z3876,Z3876⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R (R Z6182 u74 74) u83 83),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1988,Z6936,Z1988,Z1988⟩,⟨(R Z3130 u57 57),(R Z7348 u89 89),(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z5325⟩⟩,⟨⟨⟨Z276,Z5585,Z276,Z276⟩,⟨(R (R Z1359 u74 74) u82 82),(R Z6452 u89 89),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u48 Z2247 48),(R Z7085 u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3505,(R (R Z7506 u82 82) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u2 Z479 2),Z5756,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u96 Z1560 96),(R Z6737 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2428 112),(R (R (R Z7204 u74 74) u82 82) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3710,(R (R Z7587 u83 83) u89 89),Z3710,Z3710⟩⟩,⟨⟨Z735,Z6020,Z735,Z735⟩,⟨(R Z1870 u116 116),(R Z6836 u89 89),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u119 Z2833 119),(R Z7277 u74 74),(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z4848,(R Z7736 u99 99),Z4848,Z4848⟩⟩,⟨⟨Z1099,(R Z6238 u82 82),Z1099,Z1099⟩,⟨(R u48 Z2041 48),(R Z6959 u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3202,Z7376,Z3202,Z3202⟩,Z5369⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z5415,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1160,Z6332,Z1160,Z1160⟩,⟨Z2110,(R (R Z6990 u89 89) u123 123),Z2110,Z2110⟩,⟨Z3322,(R Z7416 u83 83),Z3322,Z3322⟩⟩,⟨⟨Z329,Z5679,Z329,Z329⟩,⟨(R u32 Z1414 32),(R Z6536 u99 99),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2312,Z7113,Z2312,Z2312⟩,⟨Z3560,(R (R Z7529 u82 82) u123 123),Z3560,Z3560⟩⟩,⟨⟨Z561,Z5815,Z561,Z561⟩,⟨(R u96 Z1644 96),Z6767,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2481 112),(R (R Z7226 u74 74) u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3813,(R (R Z7610 u83 83) u123 123),Z3813,Z3813⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6100,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1931,Z6896,Z1931,Z1931⟩,⟨Z3006,(R (R Z7314 u82 82) u116 116),Z3006,Z3006⟩,⟨Z5126,(R Z7841 u116 116),Z5126,Z5126⟩⟩⟩,⟨⟨⟨Z176,Z5462,Z176,Z176⟩,⟨(R u32 Z1219 32),(R Z6372 u82 82),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2162,(R (R Z7040 u74 74) u83 83),Z2162,Z2162⟩,⟨Z3395,(R Z7447 u116 116),Z3395,Z3395⟩⟩,⟨⟨Z353,Z5708,Z353,Z353⟩,⟨Z1481,Z6628,Z1481,Z1481⟩,⟨Z2341,(R (R Z7174 u74 74) u82 82),Z2341,Z2341⟩,⟨Z3632,(R Z7547 u82 82),Z3632,Z3632⟩⟩,⟨⟨Z628,Z5865,Z628,Z628⟩,⟨Z1723,(R Z6796 u82 82),Z1723,Z1723⟩,⟨(R u49 Z2687 49),(R (R Z7243 u74 74) u89 89),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3860,(R Z7650 u123 123),Z3860,Z3860⟩⟩,⟨⟨Z990,(R Z6148 u116 116),Z990,Z990⟩,⟨Z1963,(R Z6916 u74 74),Z1963,Z1963⟩,⟨Z3105,(R Z7334 u99 99),Z3105,Z3105⟩,Z5250⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5538,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1315,(R (R Z6413 u83 83) u99 99),Z1315,Z1315⟩,⟨Z2204,Z7061,Z2204,Z2204⟩,⟨Z3451,(R (R Z7493 u82 82) u83 83),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z443 65),Z5742,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1520 32),Z6715,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2386 112),(R (R Z7191 u74 74) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3670,(R (R Z7569 u83 83) u99 99),Z3670,Z3670⟩⟩,⟨⟨Z670,(R Z5974 u82 82),Z670,Z670⟩,⟨Z1822,(R Z6815 u83 83),Z1822,Z1822⟩,⟨Z2780,(R (R (R Z7263 u74 74) u99 99) u123 123),Z2780,Z2780⟩,⟨Z3881,(R (R Z7697 u89 89) u99 99),Z3881,Z3881⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R (R Z6192 u74 74) u89 89),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u119 Z2006 119),(R (R Z6946 u82 82) u83 83),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7359,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,Z5337⟩⟩,⟨⟨⟨Z287,Z5624,Z287,Z287⟩,⟨Z1364,Z6468,Z1364,Z1364⟩,⟨(R u48 Z2255 48),(R (R Z7089 u82 82) u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3514,(R Z7511 u82 82),Z3514,Z3514⟩⟩,⟨⟨Z522,Z5765,Z522,Z522⟩,⟨(R u32 Z1575 32),(R Z6749 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2432 112),(R (R Z7208 u74 74) u82 82),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3756,(R (R Z7591 u83 83) u116 116),Z3756,Z3756⟩⟩,⟨⟨Z742,Z6032,Z742,Z742⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6848 u99 99),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u119 Z2869 119),(R (R Z7285 u74 74) u123 123),(R u119 Z2869 119),(R u119 Z2869 119)⟩,⟨Z4871,Z7743,Z4871,Z4871⟩⟩,⟨⟨Z1105,(R Z6252 u89 89),Z1105,Z1105⟩,⟨(R u48 Z2048 48),(R Z6963 u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3211,(R (R Z7398 u82 82) u83 83),Z3211,Z3211⟩,Z5376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5422,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1177,(R (R Z6350 u82 82) u83 83),Z1177,Z1177⟩,⟨(R (R Z2130 u97 97) u121 121),Z6994,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3329,(R Z7423 u89 89),Z3329,Z3329⟩⟩,⟨⟨Z335,Z5692,Z335,Z335⟩,⟨(R u32 Z1426 32),Z6568,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2318,(R (R Z7122 u89 89) u116 116),Z2318,Z2318⟩,⟨Z3579,(R (R (R Z7533 u82 82) u99 99) u116 116),Z3579,Z3579⟩⟩,⟨⟨Z567,Z5832,Z567,Z567⟩,⟨(R u96 Z1648 96),(R Z6773 u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2485 112),(R Z7230 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3830,(R (R Z7616 u83 83) u123 123),Z3830,Z3830⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6112,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1943,(R (R Z6903 u74 74) u82 82),Z1943,Z1943⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7319 u82 82),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z5147⟩⟩,⟨⟨⟨Z186,Z5480,Z186,Z186⟩,⟨(R u96 Z1241 96),(R Z6382 u82 82),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2170,(R (R Z7044 u74 74) u99 99),Z2170,Z2170⟩,⟨Z3427,(R Z7456 u99 99),Z3427,Z3427⟩⟩,⟨⟨Z359,Z5715,Z359,Z359⟩,⟨Z1486,Z6652,Z1486,Z1486⟩,⟨Z2345,(R Z7178 u74 74),Z2345,Z2345⟩,⟨Z3647,(R (R Z7552 u82 82) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z645,Z5869,Z645,Z645⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z6800 u82 82) u116 116),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u49 Z2700 49),(R Z7249 u74 74),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3864,(R Z7657 u99 99),Z3864,Z3864⟩⟩,⟨⟨Z1005,Z6168,Z1005,Z1005⟩,⟨Z1971,Z6922,Z1971,Z1971⟩,⟨Z3113,Z7338,Z3113,Z3113⟩,Z5267⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5548,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1327,(R (R Z6425 u83 83) u116 116),Z1327,Z1327⟩,⟨Z2219,(R Z7069 u83 83),Z2219,Z2219⟩,⟨Z3460,(R (R Z7498 u82 82) u83 83),Z3460,Z3460⟩⟩,⟨⟨(R u2 Z470 2),Z5746,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u32 Z1535 32),Z6721,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2390 112),(R Z7195 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3697,(R (R Z7576 u83 83) u123 123),Z3697,Z3697⟩⟩,⟨⟨Z694,Z5992,Z694,Z694⟩,⟨Z1834,Z6819,Z1834,Z1834⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7267 u74 74),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3886,(R (R (R Z7703 u89 89) u99 99) u123 123),Z3886,Z3886⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z6201 u74 74),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z2018,(R (R Z6950 u82 82) u99 99),Z2018,Z2018⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7365 u99 99),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,Z5352⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5657,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1374,Z6492,Z1374,Z1374⟩,⟨(R u112 Z2273 112),(R Z7094 u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3522,(R (R Z7515 u82 82) u89 89),Z3522,Z3522⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5779,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1579 32),(R (R Z6753 u74 74) u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2436 112),(R (R (R Z7213 u74 74) u82 82) u123 123),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3762,(R Z7596 u83 83),Z3762,Z3762⟩⟩,⟨⟨Z747,Z6044,Z747,Z747⟩,⟨Z1899,(R (R Z6854 u99 99) u123 123),Z1899,Z1899⟩,⟨Z2959,(R Z7293 u82 82),Z2959,Z2959⟩,⟨Z4996,(R Z7752 u123 123),Z4996,Z4996⟩⟩,⟨⟨Z1121,Z6276,Z1121,Z1121⟩,⟨(R u112 Z2065 112),(R Z6968 u83 83),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 Z3252 119),(R (R Z7402 u82 82) u99 99),(R u119 Z3252 119),(R u119 Z3252 119)⟩,Z5389⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29019 ok29019)
