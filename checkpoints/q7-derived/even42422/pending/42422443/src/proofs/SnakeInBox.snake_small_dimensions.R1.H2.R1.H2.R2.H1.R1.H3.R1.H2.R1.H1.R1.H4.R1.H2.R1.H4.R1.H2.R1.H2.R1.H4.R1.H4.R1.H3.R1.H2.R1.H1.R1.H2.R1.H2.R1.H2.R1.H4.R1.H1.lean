import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s32280 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506545) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 116559910174766) (lf 1368103) (lf 1368103)) (node (lf 120410953392339) (lf 8707529810309797806088) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990771) (lf 8560172046994641551398) (lf 1990771) (lf 1990771))) (node (node (lf 84122371432581) (lf 14227767331) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026184060971) (lf 9150593980134220103758) (lf 61026184060971) (lf 61026184060971)) (node (lf 120410684874907) (lf 9003001974662858768392) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905641238713) (lf 1062957271447273520) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 87970662170764) (lf 9150512881256066826256) (lf 87970662170764) (lf 87970662170764)) (node (lf 16711622839) (lf 945837291984273428) (lf 16711622839) (lf 16711622839)) (node (lf 1925351) (lf 9932406804) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 8707755023276515573828) (lf 3326211) (lf 3326211))) (node (node (lf 101715631349909) (lf 15033171996) (lf 101715631349909) (lf 101715631349909)) (node (lf 1053962173398212802) (lf 990899676537126980) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16712016041) (lf 107756703318052) (lf 16712016041) (lf 16712016041)) (node (lf 3178821) (lf 134156257230956) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 131953610063926) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132995625029) (lf 91268592222216) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306159701) (lf 129753513033766) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11476770955) (lf 954876381639639118) (lf 11476770955) (lf 11476770955)) (node (lf 62125695639569) (lf 1117010363654537302) (lf 62125695639569) (lf 62125695639569)) (node (lf 6510321749) (lf 7231871351402665394188) (lf 6510321749) (lf 6510321749)) (node (lf 70926889558125) (lf 14093533232) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14161240211) (lf 9150666003643397701648) (lf 14161240211) (lf 14161240211)) (node (lf 1564855) (lf 120959097602084) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 9932505108) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 134153572876356) (lf 3424537) (lf 3424537))) (node (node (lf 15944730714125) (lf 1008926169741606940) (lf 15944730714125) (lf 15944730714125)) (node (lf 7315529797) (lf 13556768842) (lf 7315529797) (lf 7315529797)) (node (lf 9224444023324234301610) (lf 891820483057057828) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490125))) (node (node (node (lf 13221601413) (lf 1080953530431176720) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128485) (lf 123159127523406) (lf 57727649128485) (lf 57727649128485)) (node (lf 134704470319301) (lf 97865662087176) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147507) (lf 8707746001783609655338) (lf 8121147507) (lf 8121147507))) (node (node (lf 3154255887) (lf 7895891089861657165840) (lf 3154255887) (lf 3154255887)) (node (lf 2007219) (lf 882780300131205128) (lf 2007219) (lf 2007219)) (node (lf 15034196180) (lf 7453313345080875483148) (lf 15034196180) (lf 15034196180)) (node (lf 115457138689183988937637950) (lf 945853783786258482) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 954846693886673028) (lf 95667712540696) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12027736550504854511682) (lf 12819185706) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449927719) (lf 8707745989688981749780) (lf 7449927719) (lf 7449927719)) (node (lf 3227941) (lf 990902974870585418) (lf 3227941) (lf 3227941))) (node (node (lf 1319055) (lf 927833887450021928) (lf 1319055) (lf 1319055)) (node (lf 100949364644900102929465358) (lf 14764728412) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 127550328799268) (lf 7449731119) (lf 7449731119)) (lf 3424599))) (node (node (node (lf 13356032135) (lf 1008898686447255592) (lf 13356032135) (lf 13356032135)) (node (lf 127555698237576) (lf 136354072559706) (lf 127555698237576) (lf 127555698237576)) (node (lf 135804116164807) (lf 891787498379329544) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 1044932977064558640) (lf 2039929) (lf 2039929))) (node (node (lf 26939175854093) (lf 7895990169053459496976) (lf 26939175854093) (lf 26939175854093)) (node (lf 135802102669479) (lf 882810539720867852) (lf 135802102669479) (lf 135802102669479)) (node (lf 141302345474209) (lf 1044912086343876620) (lf 141302345474209) (lf 141302345474209)) (node (lf 8658067553) (lf 945857082321141816) (lf 8658067553) (lf 8658067553))) (node (node (lf 14429905047) (lf 783718697226534940) (lf 14429905047) (lf 14429905047)) (node (lf 15570878660) (lf 882810542271004722) (lf 15570878660) (lf 15570878660)) (node (lf 108807751488355205487820840) (lf 8560280123490093989908) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3244337) (lf 1062970465587003472) (lf 3244337) (lf 3244337))) (node (node (lf 10805780625) (lf 8265096200508301541416) (lf 10805780625) (lf 10805780625)) (node (lf 62127843434513) (lf 630578717038575624) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695729) (lf 91264834207782) (lf 62129722695729) (lf 62129722695729)) (lf 3195235)))) (node (node (node (node (lf 1106053) (lf 3309941) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 136351119769646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410819158163) (lf 828737101985251336) (lf 120410819158163) (lf 120410819158163)) (node (lf 7718199347) (lf 891803991053746214) (lf 7718199347) (lf 7718199347))) (node (node (lf 11342520453) (lf 14631067738) (lf 11342520453) (lf 11342520453)) (node (lf 91277957943850287122137102) (lf 8265105231896812109908) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9224371956933029609626) (lf 7231790286609372577804) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410315284664) (lf 13288128560) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1543675923) (lf 8265096187314162008080) (lf 1543675923) (lf 1543675923)) (node (lf 12416524441) (lf 1062954525352886292) (lf 12416524441) (lf 12416524441)) (node (lf 1925315) (lf 7231871355800711905300) (lf 1925315) (lf 1925315)) (node (lf 3227913) (lf 8707773037675025088580) (lf 3227913) (lf 3227913))) (node (node (lf 720660063086346376) (lf 954876376337989660) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8634058124478159274122) (lf 1062957271447494724) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 127550328537124) (lf 7315742795) (lf 7315742795)) (lf 3342661))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 9150666024534118629430) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734814781461) (lf 801715503818473480) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172250681444) (lf 11408900138) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11476885643) (lf 963886879429279828) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 1080987064193646688) (lf 1466419) (lf 1466419)) (node (lf 6510321693) (lf 93467883945996) (lf 6510321693) (lf 6510321693)) (node (lf 14020102025499227553884) (lf 15570108464) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 15944596496403) (lf 10200776728) (lf 15944596496403) (lf 15944596496403)) (node (lf 614467) (lf 129749620613156) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 1098959680723877908) (lf 15906709733) (lf 15906709733)) (node (lf 3391773) (lf 8707908145663846449220) (lf 3391773) (lf 3391773))) (node (node (lf 10478164982626875818004) (lf 123153624596508) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 7315529741) (lf 1062960575552520266) (lf 7315529741) (lf 7315529741)) (node (lf 68727060930661) (lf 990899676335603748) (lf 68727060930661) (lf 68727060930661)) (lf 3490127))) (node (node (node (lf 1006706695) (lf 927831143637172248) (lf 1006706695) (lf 1006706695)) (node (lf 31339370061833) (lf 117661971955796) (lf 31339370061833) (lf 31339370061833)) (node (lf 121510330671253) (lf 8117396129536604045320) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798647) (lf 11409162282) (lf 7986798647) (lf 7986798647))) (node (node (lf 5301985295) (lf 963849490866077712) (lf 5301985295) (lf 5301985295)) (node (lf 16443187349) (lf 945860934235734024) (lf 16443187349) (lf 16443187349)) (node (lf 778327) (lf 7453367388276404027404) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 7453367412465659838520) (lf 2105535) (lf 2105535))) (node (node (lf 3691192343) (lf 116558433779736) (lf 3691192343) (lf 3691192343)) (node (lf 14430101703) (lf 107764957872176) (lf 14430101703) (lf 14430101703)) (node (lf 15638257863) (lf 111060607123476) (lf 15638257863) (lf 15638257863)) (node (lf 3162407) (lf 127556905664586) (lf 3162407) (lf 3162407))) (node (node (lf 1564827) (lf 116559507521576) (lf 1564827) (lf 1564827)) (node (lf 131405532717199) (lf 15571083368) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194319) (lf 14764703780) (lf 16175194319) (lf 16175194319)) (lf 3391835))) (node (node (node (lf 22541129293829) (lf 11678277678) (lf 22541129293829) (lf 22541129293829)) (node (lf 15772016811) (lf 15033401440) (lf 15772016811) (lf 15772016811)) (node (lf 1108007568553951382) (lf 9127460872) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528306077753) (lf 101160438923312) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 44533509398541) (lf 113259361976336) (lf 44533509398541) (lf 44533509398541)) (node (lf 9076653869361651925158) (lf 909804096918732812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564941984) (lf 127552744914956) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018097) (lf 1062950674377605176) (lf 17249018097) (lf 17249018097))) (node (node (lf 31337759301641) (lf 1008898681950502940) (lf 31337759301641) (lf 31337759301641)) (node (lf 15570878600) (lf 1044940128856637490) (lf 15570878600) (lf 15570878600)) (node (lf 13282196226605860028456) (lf 91262686642212) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3424567) (lf 120960372670546) (lf 3424567) (lf 3424567))) (node (node (lf 303139) (lf 9150548923247225389096) (lf 303139) (lf 303139)) (node (lf 62128917192721) (lf 76974940848136) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225344864161882050265136) (lf 1062940778772693030) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3178857)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 8265105211006091182126) (lf 127005338443943) (lf 127005338443943)) (node (lf 133605092909203) (lf 9127100424) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662515) (lf 111061815083046) (lf 16443662515) (lf 16443662515))) (node (node (lf 6198790635083801870468) (lf 15033983072) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 855780147877691534) (lf 8855446078252865290324) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510321755) (lf 76969035464716) (lf 6510321755) (lf 6510321755)) (node (lf 2056315) (lf 990902974870536240) (lf 2056315) (lf 2056315))) (node (node (lf 5570453523) (lf 8855401004873196158992) (lf 5570453523) (lf 5570453523)) (node (lf 32439015923739) (lf 105015306240036) (lf 32439015923739) (lf 32439015923739)) (node (lf 8929278100447367282850) (lf 9002758786880050085908) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440913) (lf 1062957271447371844) (lf 3440913) (lf 3440913))) (node (node (lf 828750302635262088) (lf 981901273039798300) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 5436432397) (lf 13289119814) (lf 5436432397) (lf 5436432397)) (node (lf 16846266603) (lf 882806686598234148) (lf 16846266603) (lf 16846266603)) (lf 3260743))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (node (lf 31339370061863) (lf 15033172026) (lf 31339370061863) (lf 31339370061863)) (node (lf 64327672045589) (lf 74772159791112) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712114419) (lf 7453313361573549899818) (lf 16712114419) (lf 16712114419))) (node (node (lf 1155085) (lf 1080981569252753494) (lf 1155085) (lf 1155085)) (node (lf 16308953267) (lf 115461539487826) (lf 16308953267) (lf 16308953267)) (node (lf 68725718556701) (lf 9395634188) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056887) (lf 1062970465587003440) (lf 1056887) (lf 1056887))) (node (node (lf 10182981046450943836164) (lf 756688304174596120) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1663171) (lf 122606687223846) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 9002839851673342902292) (lf 15906676933) (lf 15906676933)) (node (lf 3522845) (lf 8707773038774536716358) (lf 3522845) (lf 3522845))) (node (node (lf 778273) (lf 95668786282536) (lf 778273) (lf 778273)) (node (lf 7315628045) (lf 778320) (lf 7315628045) (lf 7315628045)) (node (lf 16175177963) (lf 909835981346619428) (lf 16175177963) (lf 16175177963)) (lf 3195219))) (node (node (node (lf 9597689991) (lf 1597468) (lf 9597689991) (lf 9597689991)) (node (lf 101716168335497) (lf 136353669906516) (lf 101716168335497) (lf 101716168335497)) (node (lf 1098999269653364884) (lf 7453367386077380771848) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130775) (lf 127554758180906) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892722831) (lf 92368640737296) (lf 13892722831) (lf 13892722831)) (node (lf 31339772796967) (lf 1044940126038065160) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827031) (lf 8560172032700990390284) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 8117450199120411656248) (lf 2023663) (lf 2023663))) (node (node (lf 10268893331) (lf 10201563160) (lf 10268893331) (lf 10268893331)) (node (lf 14430036103) (lf 115461539381296) (lf 14430036103) (lf 14430036103)) (node (lf 16577781959) (lf 1062930883168305172) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 8707908148962381332554) (lf 3162411) (lf 3162411))) (node (node (lf 8191210140627507527822) (lf 131952670539816) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1071978770998050958) (lf 16376127604) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911055) (lf 1062970465587003428) (lf 16040911055) (lf 16040911055)) (lf 3375457))) (node (node (node (lf 9740061028098481635332) (lf 12215148598) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1400973) (lf 7896161339924160348238) (lf 1400973) (lf 1400973)) (node (lf 104576584825608357357961290) (lf 1098953083654373384) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 13872496543863466164280) (lf 1044936275599491120) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 82209907429028706310520840) (lf 123154966773776) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1515577) (lf 1044940126306500620) (lf 1515577) (lf 1515577)) (node (lf 876647) (lf 8707854071681992327180) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 120958627840056) (lf 3162371) (lf 3162371))) (node (node (lf 84626873552489231146975240) (lf 11677319196) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 7181295691) (lf 12819300408) (lf 7181295691) (lf 7181295691)) (node (lf 136905372803301) (lf 990883183660941348) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359035) (lf 8707854110164899299410) (lf 3359035) (lf 3359035))) (node (node (lf 1368227) (lf 8855446054063609479208) (lf 1368227) (lf 1368227)) (node (lf 63227757764691) (lf 666607514057605128) (lf 63227757764691) (lf 63227757764691)) (node (lf 132507192107241) (lf 101166210285606) (lf 132507192107241) (lf 132507192107241)) (lf 3244397)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 113261912113206) (lf 127005875364007) (lf 127005875364007)) (node (lf 8929188018558074372242) (lf 1098953083654012936) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315699) (lf 1062940778772955174) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885804043) (lf 16644333688) (lf 2885804043) (lf 2885804043)) (node (lf 8781505959233624260750) (lf 8855446079352376918102) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725718605909) (lf 76971182948364) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315739) (lf 120952453726256) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161191059) (lf 981863891926204432) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 115461539381284) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 8707628896098669903892) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 9002956971651933814852) (lf 3277077) (lf 3277077))) (node (node (lf 6107389979) (lf 1008923970718318620) (lf 6107389979) (lf 6107389979)) (node (lf 7315628107) (lf 1098987173548294214) (lf 7315628107) (lf 7315628107)) (node (lf 16040943787) (lf 990893079265738788) (lf 16040943787) (lf 16040943787)) (lf 3293515))) (node (node (node (lf 9463472261) (lf 13087408144) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999399) (lf 1008923970718318650) (lf 57728185999399) (lf 57728185999399)) (node (lf 12544308438262509764628) (lf 1062924286098276360) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712114389) (lf 7453367404769078444074) (lf 16712114389) (lf 16712114389))) (node (node (lf 79174300680324) (lf 1080987066810892384) (lf 79174300680324) (lf 79174300680324)) (node (lf 1515699) (lf 860280996443275272) (lf 1515699) (lf 1515699)) (node (lf 123160135155924) (lf 1098955282677366796) (lf 123160135155924) (lf 123160135155924)) (node (lf 1007727) (lf 1099008059235991600) (lf 1007727) (lf 1007727))) (node (node (lf 10268876933) (lf 8264898033328603856920) (lf 10268876933) (lf 10268876933)) (node (lf 15369674949) (lf 1062940778773078054) (lf 15369674949) (lf 15369674949)) (node (lf 7449944167) (lf 7748515297854340235284) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 129755660517446) (lf 3490079) (lf 3490079))) (node (node (lf 778263) (lf 783718702461075496) (lf 778263) (lf 778263)) (node (lf 1695823) (lf 1044950575089516626) (lf 1695823) (lf 1695823)) (node (lf 7584211051) (lf 1062960569982205988) (lf 7584211051) (lf 7584211051)) (lf 3375445))) (node (node (node (lf 11208351879) (lf 783718705078321192) (lf 11208351879) (lf 11208351879)) (node (lf 101166412513416) (lf 131955757547606) (lf 101166412513416) (lf 101166412513416)) (node (lf 12618104422856248672326) (lf 8117450172732132589576) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577781975) (lf 882803388063301680) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706439) (lf 8855193839290336739344) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957927) (lf 105012755988492) (lf 101717107957927) (lf 101717107957927)) (node (lf 12986944728738600452128) (lf 8117477196528920117260) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 9445859000902036996286) (lf 108863999754296) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12282159251) (lf 9150548914451132366872) (lf 12282159251) (lf 12282159251)) (node (lf 15637995717) (lf 120959097602096) (lf 15637995717) (lf 15637995717)) (node (lf 1908841) (lf 120956211920916) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 14764703824) (lf 3359023) (lf 3359023))) (node (node (lf 6509830173) (lf 8265069178910537269288) (lf 6509830173) (lf 6509830173)) (node (lf 7583965263) (lf 1062977062656868447) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 7231889380094826070054) (lf 1974385) (lf 1974385)) (lf 3490145))) (node (node (node (lf 9731907719) (lf 1597498) (lf 9731907719) (lf 9731907719)) (node (lf 15839084684) (lf 9150548944137946316878) (lf 15839084684) (lf 15839084684)) (node (lf 138003542139091) (lf 127552476479496) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554745) (lf 107757508788272) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 79724190736521) (lf 7822347307946563190800) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524279021593) (lf 882810540257738772) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925349) (lf 81367081975828) (lf 1925349) (lf 1925349)) (node (lf 3252619) (lf 8707854095871248138296) (lf 3252619) (lf 3252619))) (node (node (lf 84122774184073) (lf 13825064988) (lf 84122774184073) (lf 84122774184073)) (node (lf 129207314800843) (lf 909834889686761540) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638241449) (lf 11408850980) (lf 15638241449) (lf 15638241449)) (node (lf 3506491) (lf 129757136912476) (lf 3506491) (lf 3506491))) (node (node (lf 1315106069458231330) (lf 1080956277868068904) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 63228026183699) (lf 7748299118475156291592) (lf 63228026183699) (lf 63228026183699)) (node (lf 132507124990184) (lf 7453367402570055188518) (lf 132507124990184) (lf 132507124990184)) (lf 3408241))))) (node (node (node (node (node (lf 90119) (lf 3539313) (lf 90119) (lf 90119)) (node (lf 30239724216359) (lf 117659421818926) (lf 30239724216359) (lf 30239724216359)) (node (lf 133605092925651) (lf 9002677715489687502856) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679251) (lf 8707745999584586399782) (lf 7852679251) (lf 7852679251))) (node (node (lf 92918464454789) (lf 14227767363) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941189316623) (lf 1008919574550937678) (lf 26941189316623) (lf 26941189316623)) (node (lf 9224371956933029675210) (lf 8707908112678497615880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956185273) (lf 1098986069003108400) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 87970662170760) (lf 927820696397660176) (lf 87970662170760) (lf 87970662170760)) (node (lf 101717107875993) (lf 12819005460) (lf 101717107875993) (lf 101717107875993)) (node (lf 1990887) (lf 1044916484390027284) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 909834882237677636) (lf 3350935) (lf 3350935))) (node (node (lf 101715094446217) (lf 16107044892) (lf 101715094446217) (lf 101715094446217)) (node (lf 981897982089117834) (lf 1044942878508122180) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9150666052579048063144) (lf 5369102372) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195205) (lf 8707908158857985982556) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (node (lf 8486322021408760414342) (lf 136351656640566) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 64327672045651) (lf 8117315064743311228936) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329415253) (lf 134151559610406) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13624254603) (lf 963883580894396494) (lf 13624254603) (lf 13624254603)) (node (lf 1369155862660497448) (lf 8855446081551400173658) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 68725987057749) (lf 747674509326467084) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366109) (lf 990907372917112880) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161436819) (lf 1080943083728535568) (lf 14161436819) (lf 14161436819)) (node (lf 1564847) (lf 120952655151140) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 990873288056373268) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 8560280149878373056580) (lf 3490073) (lf 3490073))) (node (node (lf 51129237020685) (lf 119855089664028) (lf 51129237020685) (lf 51129237020685)) (node (lf 5436383245) (lf 14966931530) (lf 5436383245) (lf 5436383245)) (node (lf 1941613) (lf 909834881834975268) (lf 1941613) (lf 1941613)) (lf 3359055))) (node (node (node (lf 13221666949) (lf 756694357796782104) (lf 13221666949) (lf 13221666949)) (node (lf 31338833158153) (lf 131955220676686) (lf 31338833158153) (lf 31338833158153)) (node (lf 117112149942421) (lf 9002812823478508863496) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147495) (lf 108863060230186) (lf 8121147495) (lf 8121147495))) (node (node (lf 5301739535) (lf 756683904920027152) (lf 5301739535) (lf 5301739535)) (node (lf 16443138197) (lf 891817738707189768) (lf 16443138197) (lf 16443138197)) (node (lf 1826911) (lf 828739302619283468) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 11946033202) (lf 2105595) (lf 2105595))) (node (node (lf 1237015) (lf 100065759117336) (lf 1237015) (lf 1237015)) (node (lf 12027664488512300269574) (lf 11409285162) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6912794663) (lf 9002893894868871446548) (lf 6912794663) (lf 6912794663)) (node (lf 3260709) (lf 1044946171204337738) (lf 3260709) (lf 3260709))) (node (node (lf 1564833) (lf 954855485616898088) (lf 1564833) (lf 1564833)) (node (lf 100949364644900102929432590) (lf 14967079004) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110620845065368920025317422) (lf 129749620490276) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3473751))) (node (node (node (lf 7305658333200028598407) (lf 1080956280485314600) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 14630748250) (lf 1400875) (lf 1400875)) (node (lf 118211661586583) (lf 909801896888844296) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440393785) (lf 882806686598234160) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 26939175854089) (lf 100065222246416) (lf 26939175854089) (lf 26939175854089)) (node (lf 100617327796375) (lf 882782499154460684) (lf 100617327796375) (lf 100617327796375)) (node (lf 140752589668572) (lf 1062926485121794060) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658034801) (lf 12348686392) (lf 8658034801) (lf 8658034801))) (node (node (lf 7896026202252887867526) (lf 11274616860) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 13289160840) (lf 891817741525762098) (lf 13289160840) (lf 13289160840)) (node (lf 13282160193960349040680) (lf 9003001981259928535060) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162419) (lf 1098999263142838352) (lf 3162419) (lf 3162419))) (node (node (lf 15100813465) (lf 8855392010868080934952) (lf 15100813465) (lf 15100813465)) (node (lf 7584096337) (lf 6789032397843495747592) (lf 7584096337) (lf 7584096337)) (node (lf 62129722499121) (lf 11140464678) (lf 62129722499121) (lf 62129722499121)) (lf 3260771)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 11677958190) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 133604958691475) (lf 882780298319003656) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577896691) (lf 108862791794726) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268844169) (lf 14631329882) (lf 10268844169) (lf 10268844169)) (node (lf 91277957943849737030778894) (lf 8855401042256591503444) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9224371956382669815962) (lf 81373255860236) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1121531563521933496) (lf 1062958370958917680) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1812111379) (lf 8855391997673941401616) (lf 1812111379) (lf 1812111379)) (node (lf 16711622825) (lf 105014769303588) (lf 16711622825) (lf 16711622825)) (node (lf 1925283) (lf 7748380189865518874644) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 13153992772) (lf 3293449) (lf 3293449))) (node (node (lf 828750302635278484) (lf 963883575726948380) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 5436432453) (lf 1098986074036666436) (lf 5436432453) (lf 5436432453)) (node (lf 7315742763) (lf 129749620228132) (lf 7315742763) (lf 7315742763)) (lf 3162439))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174565) (lf 13825065018) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327135158293) (lf 828737101985349640) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724918087124272316500) (lf 1062942977795948586) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13624369291) (lf 1008922875703066708) (lf 13624369291) (lf 13624369291)) (node (lf 11289920813158002606098) (lf 1117015861212676192) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725987057693) (lf 828739301008605196) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020088513050675347548) (lf 15838576688) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15944596496389) (lf 963853888912588824) (lf 15944596496389) (lf 15944596496389)) (node (lf 680003) (lf 134153237332004) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 7231952420594004721684) (lf 16443580645) (lf 16443580645)) (node (lf 3440925) (lf 9003056050843736145988) (lf 3440925) (lf 3440925))) (node (node (lf 10478164982626875817996) (lf 136347764326428) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 7315628101) (lf 1062960569982378058) (lf 7315628101) (lf 7315628101)) (node (lf 7584194661) (lf 1044942872669356068) (lf 7584194661) (lf 7584194661)) (lf 3211601))) (node (node (node (lf 2617319431) (lf 1008895936929988632) (lf 2617319431) (lf 2617319431)) (node (lf 57728186064937) (lf 119860995244116) (lf 57728186064937) (lf 57728186064937)) (node (lf 134704470204565) (lf 8560117987306438590472) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986667575) (lf 990885382684540970) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956875) (lf 1080943082922541072) (lf 9731956875) (lf 9731956875)) (node (lf 2007189) (lf 12818907144) (lf 2007189) (lf 2007189)) (node (lf 778319) (lf 882782498147827724) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 882806687403638840) (lf 2056439) (lf 2056439))) (node (node (lf 5838675991) (lf 123155503644696) (lf 5838675991) (lf 5838675991)) (node (lf 15503843527) (lf 111063492804656) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 8707773011286746021908) (lf 15638257831) (lf 15638257831)) (node (lf 3211559) (lf 129755928952906) (lf 3211559) (lf 3211559))) (node (node (lf 1237135) (lf 117659019165736) (lf 1237135) (lf 1237135)) (node (lf 131405532684431) (lf 15839256684) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194287) (lf 15570108452) (lf 16175194287) (lf 16175194287)) (lf 3490139))) (node (node (node (lf 22541666230281) (lf 13087653934) (lf 22541666230281) (lf 22541666230281)) (node (lf 15771984011) (lf 136355548954736) (lf 15771984011) (lf 15771984011)) (node (lf 1108007568553853078) (lf 990866690986868744) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926621024313) (lf 945857082320945200) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 44533509398537) (lf 116557896908816) (lf 44533509398537) (lf 44533509398537)) (node (lf 9076653869361651925142) (lf 12818939916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140752589668512) (lf 129751768203276) (lf 140752589668512) (lf 140752589668512)) (node (lf 17249018081) (lf 1098979471933440056) (lf 17249018081) (lf 17249018081))) (node (node (lf 31338296188949) (lf 1080956277062172700) (lf 31338296188949) (lf 31338296188949)) (node (lf 15570862216) (lf 1062954527366152242) (lf 15570862216) (lf 15570862216)) (node (lf 16175145191) (lf 882796790993436708) (lf 16175145191) (lf 16175145191)) (node (lf 3506487) (lf 127557442535506) (lf 3506487) (lf 3506487))) (node (node (lf 319523) (lf 963862687556223016) (lf 319523) (lf 319523)) (node (lf 12396716473473078771728) (lf 8117197971152999383048) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 111225898279995991998988336) (lf 1098969576328527910) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3211625)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 100616656707719) (lf 8265123225404600696878) (lf 100616656707719) (lf 100616656707719)) (node (lf 133605361344659) (lf 990866690986508296) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880275) (lf 8707773021182350671910) (lf 16577880275) (lf 16577880275))) (node (node (lf 1138699) (lf 16107462768) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260774) (lf 1008922873085821012) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725987057755) (lf 828739301008506892) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615707) (lf 1062960569982206000) (lf 8389615707) (lf 8389615707))) (node (node (lf 10134659219) (lf 9150548910053085855760) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909034) (lf 107764957872164) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1876069) (lf 7231889370199221420052) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 1098986069003206724) (lf 3457297) (lf 3457297))) (node (node (lf 1269787) (lf 1008922871206674460) (lf 1269787) (lf 1269787)) (node (lf 6241738821) (lf 13288333382) (lf 6241738821) (lf 6241738821)) (node (lf 15906726091) (lf 909828284765110308) (lf 15906726091) (lf 15906726091)) (lf 3293511))) (node (node (node (lf 2483200005) (lf 89619861569552) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663433) (lf 16107044922) (lf 26940786663433) (lf 26940786663433)) (node (lf 64327135043605) (lf 9127198728) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662549) (lf 828755795293700138) (lf 16443662549) (lf 16443662549))) (node (node (lf 1946296333) (lf 117658683932758) (lf 1946296333) (lf 1946296333)) (node (lf 16308920467) (lf 1564767) (lf 16308920467) (lf 16308920467)) (node (lf 8389369885) (lf 990868890009862156) (lf 8389369885) (lf 8389369885)) (node (lf 1056879) (lf 1098999263142838320) (lf 1056879) (lf 1056879))) (node (node (lf 10268876947) (lf 92369177608216) (lf 10268876947) (lf 10268876947)) (node (lf 1728707) (lf 12819152934) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 7305793440084505690132) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 13288210502) (lf 3359007) (lf 3359007))) (node (node (lf 221199) (lf 7895990182247599030312) (lf 221199) (lf 221199)) (node (lf 12249124504285802479684) (lf 1826896) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16175177957) (lf 111056043720740) (lf 16175177957) (lf 16175177957)) (lf 3277139))) (node (node (node (lf 10134560903) (lf 113260637044764) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160359) (lf 14228095060) (lf 128105521160359) (lf 128105521160359)) (node (lf 1098995421161226388) (lf 882780299124572168) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130743) (lf 129753781469226) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222795) (lf 7600815242275805528080) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796951) (lf 1062954524547579912) (lf 31339772796951) (lf 31339772796951)) (node (lf 1827023) (lf 8707745985290935238668) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 8707746009480191049784) (lf 2023615) (lf 2023615))) (node (node (lf 10268893319) (lf 7896134288639582126104) (lf 10268893319) (lf 10268893319)) (node (lf 15503777927) (lf 115455096930352) (lf 15503777927) (lf 15503777927)) (node (lf 16577781927) (lf 115458653700116) (lf 16577781927) (lf 16577781927)) (node (lf 3195179) (lf 14093533264) (lf 3195179) (lf 3195179))) (node (node (lf 1318945) (lf 136350717116456) (lf 1318945) (lf 1318945)) (node (lf 1071978770998018190) (lf 16375513183) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911023) (lf 1062977062656868388) (lf 16040911023) (lf 16040911023)) (lf 3408225))) (node (node (node (lf 9740061028098951421958) (lf 13087719478) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1941675) (lf 8265096221399022469198) (lf 1941675) (lf 1941675)) (node (lf 104576584825608357357961242) (lf 115457848393736) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710259417144) (lf 1062950674377408560) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 82209907429036952849072140) (lf 131951059927056) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339772715033) (lf 1062926485121916940) (lf 31339772715033) (lf 31339772715033)) (node (lf 942183) (lf 9003001976861882023948) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 127555697705016) (lf 3187075) (lf 3187075))) (node (node (lf 10330320810210796666888) (lf 1008901980485435420) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 5302214667) (lf 14966784056) (lf 5302214667) (lf 5302214667)) (node (lf 16175145189) (lf 1044926379994693668) (lf 16175145189) (lf 16175145189)) (node (lf 3391803) (lf 9003002015344788996178) (lf 3391803) (lf 3391803))) (node (node (lf 1400995) (lf 9150593959243499175976) (lf 1400995) (lf 1400995)) (node (lf 63228026200147) (lf 666607514862911496) (lf 63228026200147) (lf 63228026200147)) (node (lf 141303419347177) (lf 8117396146029278461990) (lf 141303419347177) (lf 141303419347177)) (lf 3211631)))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 127005875298439) (lf 116560447045686) (lf 127005875298439) (lf 127005875298439)) (node (lf 8929206032956583854226) (lf 7231871349203642138632) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16309182643) (lf 9002956955159259398182) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033517067) (lf 16644595832) (lf 5033517067) (lf 5033517067)) (node (lf 26941189333009) (lf 1008923972597448790) (lf 26941189333009) (lf 26941189333009)) (node (lf 8389369947) (lf 9395535884) (lf 8389369947) (lf 8389369947)) (node (lf 16846250203) (lf 127550328799280) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013723795) (lf 8855446040869469945872) (lf 12013723795) (lf 12013723795)) (node (lf 516155) (lf 115455096930340) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 828743699055116308) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 120959433146436) (lf 3293461) (lf 3293461))) (node (node (lf 14698111123) (lf 1080981565829988380) (lf 14698111123) (lf 14698111123)) (node (lf 6241738765) (lf 111063492853834) (lf 6241738765) (lf 6241738765)) (node (lf 16846250187) (lf 1044936275599491108) (lf 16846250187) (lf 16846250187)) (lf 3342667))) (node (node (node (lf 10000343173) (lf 954852740864573456) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 116562057658446) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510330785989) (lf 1098953083654111240) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443547861) (lf 882798990822244394) (lf 16443547861) (lf 16443547861))) (node (node (lf 1171471) (lf 6198790635077291409424) (lf 1171471) (lf 1171471)) (node (lf 12416606357) (lf 860285394489851912) (lf 12416606357) (lf 12416606357)) (node (lf 123160135155924) (lf 97865930522636) (lf 123160135155924) (lf 123160135155924)) (node (lf 1007711) (lf 828760193340211250) (lf 1007711) (lf 1007711))) (node (node (lf 117108257235077) (lf 8855193843688383250456) (lf 117108257235077) (lf 117108257235077)) (node (lf 14295801989) (lf 105014769352746) (lf 14295801989) (lf 14295801989)) (node (lf 7986815079) (lf 107762072190996) (lf 7986815079) (lf 7986815079)) (node (lf 3522847) (lf 134153707094086) (lf 3522847) (lf 3522847))) (node (node (lf 86441664369572614215221262) (lf 100066832859176) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 44535523139655) (lf 1062964973599031378) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211047) (lf 115454224498724) (lf 7584211047) (lf 7584211047)) (lf 3391829))) (node (node (node (lf 13355835527) (lf 11275624488) (lf 13355835527) (lf 13355835527)) (node (lf 127555698237606) (lf 136353804124246) (lf 127555698237606) (lf 127555698237606)) (node (lf 12618104422856248672278) (lf 8560172030501967134728) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781943) (lf 97861903990832) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892968591) (lf 9150341744470226436112) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957911) (lf 860280996711710732) (lf 101717107957911) (lf 101717107957911)) (node (lf 12987084341976450695200) (lf 8707773006888699510796) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105473) (lf 8707755016679445807160) (lf 2105473) (lf 2105473))) (node (node (lf 14429642899) (lf 8265123213309972791320) (lf 14429642899) (lf 14429642899)) (node (lf 13356277897) (lf 127556167467056) (lf 13356277897) (lf 13356277897)) (node (lf 66528037642341) (lf 127553281785876) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457327) (lf 15570108496) (lf 3457327) (lf 3457327))) (node (node (lf 2214797329) (lf 8855364989270316662824) (lf 2214797329) (lf 2214797329)) (node (lf 5436465169) (lf 1099005865245966440) (lf 5436465169) (lf 5436465169)) (node (lf 62129856946281) (lf 828753594659766310) (lf 62129856946281) (lf 62129856946281)) (lf 3514795))) (node (node (node (lf 92919001325703) (lf 123156241842234) (lf 92919001325703) (lf 92919001325703)) (node (lf 1433647) (lf 963883578277150798) (lf 1433647) (lf 1433647)) (node (lf 121510733439131) (lf 129751499767816) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775456441) (lf 13153894448) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88520417976457) (lf 7896134284241535614992) (lf 88520417976457) (lf 88520417976457)) (node (lf 11511308765289750265880) (lf 891817739512496148) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1990885) (lf 882786895388770324) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 8707908139066776682552) (lf 3285391) (lf 3285391))) (node (node (lf 101715094462613) (lf 14227767324) (lf 101715094462613) (lf 101715094462613)) (node (lf 120410416439435) (lf 909834883244310596) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712081641) (lf 1062942977795899428) (lf 16712081641) (lf 16712081641)) (node (lf 3522875) (lf 134155183489116) (lf 3522875) (lf 3522875))) (node (node (lf 10773348921001831055364) (lf 1116985074887098408) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 102158438020456222141603906) (lf 81372987424776) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140753663541484) (lf 882796791798988838) (lf 140753663541484) (lf 140753663541484)) (lf 3441009))))) (node (node (node (node (node (lf 155655) (lf 3178869) (lf 155655) (lf 155655)) (node (lf 30239724199943) (lf 123156980039726) (lf 30239724199943) (lf 30239724199943)) (node (lf 118211795902611) (lf 747672307484622856) (lf 118211795902611) (lf 118211795902611)) (node (lf 7852679219) (lf 9002893904764476096550) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731907717) (lf 14362632278) (lf 9731907717) (lf 9731907717)) (node (lf 61026184060967) (lf 9150666037728258162766) (lf 61026184060967) (lf 61026184060967)) (node (lf 8191345281055680184474) (lf 9003056017858387312648) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410315284712) (lf 108857020432432) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 87970662154376) (lf 7896161305839299887120) (lf 87970662154376) (lf 87970662154376)) (node (lf 136901614297257) (lf 9932890132) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892515) (lf 1062930883167944724) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 111063828348996) (lf 3178761) (lf 3178761))) (node (node (lf 101715631349897) (lf 16643981340) (lf 101715631349897) (lf 101715631349897)) (node (lf 1053955576127045770) (lf 1044942872669577284) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1925227) (lf 393252) (lf 1925227) (lf 1925227)) (node (lf 3260741) (lf 9003056064037875679324) (lf 3260741) (lf 3260741)))) (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 12214829110) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132995624981) (lf 8560036922513145774088) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867109) (lf 8707908129171172032550) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11476787339) (lf 1117005968225271886) (lf 11476787339) (lf 11476787339)) (node (lf 11216124826914795094032) (lf 9150593986731289870426) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332555767837) (lf 8117315066942334484492) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419804) (lf 1044950569250865200) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7748434236364146507923) (lf 1116971880747565072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 565315) (lf 127556167467044) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 1044916484390125588) (lf 7852564517) (lf 7852564517)) (node (lf 3522841) (lf 8707854102468317904964) (lf 3522841) (lf 3522841))) (node (node (lf 10477894764999764770828) (lf 1080987063388209180) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 7315628113) (lf 990902975072010314) (lf 7315628113) (lf 7315628113)) (node (lf 7584194667) (lf 107757508788260) (lf 7584194667) (lf 7584194667)) (lf 3408207))) (node (node (node (lf 882786900221427845) (lf 10939990040) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 57728185999397) (lf 136353267253326) (lf 57728185999397) (lf 57728185999397)) (node (lf 134704470319253) (lf 828737103596027912) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147479) (lf 111062083518506) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301723147) (lf 9663905808) (lf 5301723147) (lf 5301723147)) (node (lf 1515669) (lf 909832137216704520) (lf 1515669) (lf 1515669)) (node (lf 794719) (lf 101164465455116) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 115460666966066) (lf 2105591) (lf 2105591))) (node (node (lf 1677910035) (lf 10201022488) (lf 1677910035) (lf 1677910035)) (node (lf 12027736546106338197510) (lf 105015306240048) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040927463) (lf 8707754996888236507156) (lf 16040927463) (lf 16040927463)) (node (lf 3309861) (lf 1062960569982255178) (lf 3309861) (lf 3309861))) (node (node (lf 1269911) (lf 1080956277062320168) (lf 1269911) (lf 1269911)) (node (lf 131405532717255) (lf 15570821224) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194347) (lf 134148203872292) (lf 16175194347) (lf 16175194347)) (lf 3490135))) (node (node (node (lf 1122313) (lf 1116985077504344104) (lf 1122313) (lf 1122313)) (node (lf 10994736874783047434250) (lf 131956428636256) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1108007568553951430) (lf 111059801817096) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440295481) (lf 891813885987192880) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 26939175837705) (lf 9664151568) (lf 26939175837705) (lf 26939175837705)) (node (lf 135801968418983) (lf 891817738975625228) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709958095008) (lf 115458116829196) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658034785) (lf 990893079265935416) (lf 8658034785) (lf 8658034785))) (node (node (lf 1253401) (lf 954855485616750620) (lf 1253401) (lf 1253401)) (node (lf 127556637982856) (lf 909832140035276850) (lf 127556637982856) (lf 127556637982856)) (node (lf 13282196222757368004648) (lf 8707908119275567382548) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326259) (lf 1062977062656868432) (lf 3326259) (lf 3326259))) (node (node (lf 15100813457) (lf 954855488301465640) (lf 15100813457) (lf 15100813457)) (node (lf 6510223377) (lf 7231754255613330292744) (lf 6510223377) (lf 6510223377)) (node (lf 62129454063665) (lf 990883183661023270) (lf 62129454063665) (lf 62129454063665)) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 8265069182209072152622) (lf 100617059377319) (lf 100617059377319)) (node (lf 133605361377491) (lf 909801896485879816) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846332147) (lf 8707755006783841157158) (lf 16846332147) (lf 16846332147))) (node (node (lf 11342585993) (lf 15033172003) (lf 11342585993) (lf 11342585993)) (node (lf 96218744414351) (lf 9150548947436481200212) (lf 96218744414351) (lf 96218744414351)) (node (lf 1810525) (lf 8117234002149041668108) (lf 1810525) (lf 1810525)) (node (lf 1153058410315186360) (lf 111056043720752) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3422724115) (lf 954842294161932304) (lf 3422724115) (lf 3422724115)) (node (lf 16711622809) (lf 12818186276) (lf 16711622809) (lf 16711622809)) (node (lf 1990851) (lf 91269397528596) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 990899676335702084) (lf 3326217) (lf 3326217))) (node (node (lf 828746454143238280) (lf 1008919572671741980) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 6241787979) (lf 909835989198389318) (lf 6241787979) (lf 6241787979)) (node (lf 7181262891) (lf 134148203610148) (lf 7181262891) (lf 7181262891)) (lf 3211591))) (node (node (node (lf 1409392645) (lf 3441023) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 14227767354) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327672045637) (lf 882780298319101960) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936101522781798484) (lf 801734197529428010) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13624500363) (lf 1008923975214694486) (lf 13624500363) (lf 13624500363)) (node (lf 11289920815357025861650) (lf 105015306608690) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8389369941) (lf 882782497342357516) (lf 8389369941) (lf 8389369941)) (node (lf 14020102025498824900700) (lf 16375513136) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 46731190542357) (lf 1080947480969052184) (lf 46731190542357) (lf 46731190542357)) (node (lf 1614019) (lf 828753597277077542) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 7748461254658811691028) (lf 15638241477) (lf 15638241477)) (node (lf 3473693) (lf 9003074065242245660740) (lf 3473693) (lf 3473693))) (node (node (lf 270359) (lf 6715398561528040243240) (lf 270359) (lf 270359)) (node (lf 6241689613) (lf 655423) (lf 6241689613) (lf 6241689613)) (node (lf 8389533805) (lf 1062957271447273508) (lf 8389533805) (lf 8389533805)) (lf 3244369))) (node (node (node (lf 4764803079) (lf 286748) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128457) (lf 123159530176596) (lf 57727649128457) (lf 57727649128457)) (node (lf 1098999269653364932) (lf 8707691939896383438856) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712130803) (lf 1062942977796210730) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956871) (lf 1116971880478375952) (lf 9731956871) (lf 9731956871)) (node (lf 134152768077972) (lf 9127583752) (lf 134152768077972) (lf 134152768077972)) (node (lf 1843423) (lf 107761535320076) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 7748515317645549535288) (lf 2056431) (lf 2056431))) (node (node (lf 5838659603) (lf 131951596797976) (lf 5838659603) (lf 5838659603)) (node (lf 13893165191) (lf 12818448432) (lf 13893165191) (lf 13893165191)) (node (lf 16040911047) (lf 9932767252) (lf 16040911047) (lf 16040911047)) (node (lf 3227943) (lf 134153975529546) (lf 3227943) (lf 3227943))) (node (node (lf 1564823) (lf 119858042454056) (lf 1564823) (lf 1564823)) (node (lf 1071978770998051014) (lf 15838576735) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943823) (lf 15838576676) (lf 16040943823) (lf 16040943823)) (lf 3539291))) (node (node (node (lf 79790579942186610048679940) (lf 1008901984982138926) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129204361715851) (lf 16107143280) (lf 129204361715851) (lf 129204361715851)) (node (lf 9076798001593970114710) (lf 1044909887320621064) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515496) (lf 12348489776) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 82208726765350394861289480) (lf 117657408552976) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 9076653869361651826838) (lf 9396019212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843877) (lf 134149814779916) (lf 843877) (lf 843877)) (node (lf 17248952545) (lf 115461069619256) (lf 17248952545) (lf 17248952545))) (node (node (lf 31337759285257) (lf 1116985074618007580) (lf 31337759285257) (lf 31337759285257)) (node (lf 1663051) (lf 882810542673657912) (lf 1663051) (lf 1663051)) (node (lf 16712016103) (lf 91264834125860) (lf 16712016103) (lf 16712016103)) (node (lf 3522871) (lf 129756465823826) (lf 3522871) (lf 3522871))) (node (node (lf 352291) (lf 8265123222106065813544) (lf 352291) (lf 352291)) (node (lf 1728595) (lf 8707493781512778776584) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991730552880) (lf 7231952430489609371686) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3309929)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 1008901982364893230) (lf 127005875314855) (lf 127005875314855)) (node (lf 8929206034056162730178) (lf 1044909887320260616) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880243) (lf 11140726822) (lf 16577880243) (lf 16577880243))) (node (node (lf 2885787659) (lf 16107044931) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260750) (lf 1080980467123880020) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332555816989) (lf 882782497342259212) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615675) (lf 115454224498736) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403094675) (lf 963849493416689680) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 108864469516324) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7315726437) (lf 7453250299084138692628) (lf 7315726437) (lf 7315726437)) (node (lf 3490065) (lf 115461874925636) (lf 3490065) (lf 3490065))) (node (node (lf 3959660571) (lf 1080980466318344220) (lf 3959660571) (lf 3959660571)) (node (lf 7315480645) (lf 14966898758) (lf 7315480645) (lf 7315480645)) (node (lf 15906726059) (lf 101160438923300) (lf 15906726059) (lf 15906726059)) (lf 3162443))) (node (node (node (lf 4630683653) (lf 10939924496) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128487) (lf 16643981370) (lf 57727649128487) (lf 57727649128487)) (node (lf 12544200348022960848916) (lf 990866690986606600) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 136905641205973) (lf 101166478721066) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9731940491) (lf 1008926174237950042) (lf 9731940491) (lf 9731940491)) (node (lf 133602945163411) (lf 860264503768612872) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709890978005) (lf 1044912086343614476) (lf 123709890978005) (lf 123709890978005)) (node (lf 1056863) (lf 1062977062656868400) (lf 1056863) (lf 1056863))) (node (node (lf 117108257235091) (lf 7600815246673852039192) (lf 117108257235091) (lf 117108257235091)) (node (lf 1613893) (lf 11140849702) (lf 1613893) (lf 1613893)) (node (lf 1099008067021611204) (lf 7453367392674450538516) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3408159) (lf 1062958370958999622) (lf 3408159) (lf 3408159))) (node (node (lf 778267) (lf 8264925063722461151272) (lf 778267) (lf 778267)) (node (lf 12249124504285802479628) (lf 14094426194) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 131957302051044) (lf 13556596772) (lf 131957302051044) (lf 131957302051044)) (lf 3293523))) (node (node (node (lf 11208302727) (lf 117658683621404) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402121) (lf 119861129461846) (lf 128104447402121) (lf 128104447402121)) (node (lf 9003002017000365523092) (lf 7748515291257270468616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880279) (lf 8707908131370195288106) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706443) (lf 7822176171160722800656) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 1098983321566609416) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843297) (lf 909804095912099852) (lf 1843297) (lf 1843297)) (node (lf 1958111) (lf 9002893914660080746552) (lf 1958111) (lf 1958111))) (node (node (lf 12282175639) (lf 8265105198911463276568) (lf 12282175639) (lf 12282175639)) (node (lf 127008023109831) (lf 1564720) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 8117513229723985657876) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 990907372917112912) (lf 3309867) (lf 3309867))) (node (node (lf 2214830105) (lf 11275305000) (lf 2214830105) (lf 2214830105)) (node (lf 8781650092016033906830) (lf 1062970471157170268) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 1099005860212703268) (lf 16040714415) (lf 16040714415)) (lf 3440993))) (node (node (node (lf 9740061028098951421956) (lf 1008906383028650038) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 15906201741) (lf 8855392031758801862734) (lf 15906201741) (lf 15906201741)) (node (lf 104576584825608357357895706) (lf 9002956938666584981512) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872528070710125199416) (lf 1098979471933243440) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 82209907429036952849072136) (lf 136349106503696) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 66524279136297) (lf 105013292859412) (lf 66524279136297) (lf 66524279136297)) (node (lf 106994141370981130044981282) (lf 8707908114877520871436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 129754720993336) (lf 3195139) (lf 3195139))) (node (node (lf 10330428900450345598996) (lf 12214255644) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 58829979639883) (lf 1062954527768805432) (lf 58829979639883) (lf 58829979639883)) (node (lf 132506789388457) (lf 882798990016725028) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440955) (lf 9003056058540317540434) (lf 3440955) (lf 3440955))) (node (node (lf 1466531) (lf 1008898683830009896) (lf 1466531) (lf 1466531)) (node (lf 50033483997203) (lf 7231790284410349322248) (lf 50033483997203) (lf 50033483997203)) (node (lf 1153054011731837160) (lf 8560118003799113007142) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3285391)))) (node (node (node (node (lf 1597579) (lf 3375485) (lf 1597579) (lf 1597579)) (node (lf 6715398561535624495238) (lf 117659958689846) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8929206034056095482002) (lf 7453232278088559411208) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 120957419880486) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9597722763) (lf 1335420) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688745) (lf 9150666042126304673878) (lf 62125695688745) (lf 62125695688745)) (node (lf 6241869853) (lf 1062926485121433612) (lf 6241869853) (lf 6241869853)) (node (lf 138004951548122) (lf 129749620490288) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 14161207443) (lf 9150593946049359642640) (lf 14161207443) (lf 14161207443)) (node (lf 516151) (lf 1564708) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 882786895388868628) (lf 7852630117) (lf 7852630117)) (node (lf 3326229) (lf 127556503011396) (lf 3326229) (lf 3326229))) (node (node (lf 14698111115) (lf 1117010363385823260) (lf 14698111115) (lf 14698111115)) (node (lf 7315480589) (lf 945866978798223434) (lf 7315480589) (lf 7315480589)) (node (lf 16846250155) (lf 1062950674377408548) (lf 16846250155) (lf 16846250155)) (lf 3391821))) (node (node (node (lf 13221568645) (lf 954870333050617872) (lf 13221568645) (lf 13221568645)) (node (lf 31339370061861) (lf 117661569302606) (lf 31339370061861) (lf 31339370061861)) (node (lf 134705007206611) (lf 801715505831755784) (lf 134705007206611) (lf 134705007206611)) (node (lf 1117027414004498644) (lf 107763548586026) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1140973579) (lf 83572547584016) (lf 1140973579) (lf 1140973579)) (node (lf 16443187379) (lf 860288693024784392) (lf 16443187379) (lf 16443187379)) (node (lf 15034196186) (lf 7231952416195958210572) (lf 15034196186) (lf 15034196186)) (node (lf 974959) (lf 101167015591986) (lf 974959) (lf 974959))) (node (node (lf 14295441557) (lf 9150341748868272947224) (lf 14295441557) (lf 14295441557)) (node (lf 1026937276495052932) (lf 882810541734133802) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274567) (lf 8117450179329202356244) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 8707908146763358076998) (lf 3178789) (lf 3178789))) (node (node (lf 1319067) (lf 7896026211044618059816) (lf 1319067) (lf 1319067)) (node (lf 100949364644900102929465414) (lf 1062964968028889170) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584211023) (lf 655396) (lf 7584211023) (lf 7584211023)) (lf 3539285))) (node (node (node (lf 11208417415) (lf 13087604776) (lf 11208417415) (lf 11208417415)) (node (lf 127554691580040) (lf 14362312790) (lf 127554691580040) (lf 127554691580040)) (node (lf 12618104422856248573974) (lf 8707745983091911983112) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577650871) (lf 11945787440) (lf 16577650871) (lf 16577650871))) (node (node (lf 7600842263877932630150) (lf 756683910557270032) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669491) (lf 105012756086796) (lf 135802102669491) (lf 135802102669491)) (node (lf 106390194929471084095471648) (lf 9395896332) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067577) (lf 111063023042616) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282159239) (lf 8855446045267516456984) (lf 12282159239) (lf 12282159239)) (node (lf 15637995657) (lf 129749620613168) (lf 15637995657) (lf 15637995657)) (node (lf 62129454227497) (lf 129752305074196) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178801) (lf 15838576720) (lf 3178801) (lf 3178801))) (node (node (lf 6509830169) (lf 9150512894450206359592) (lf 6509830169) (lf 6509830169)) (node (lf 62128917192783) (lf 1099008064269221996) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926084186217) (lf 882796790993518630) (lf 70926084186217) (lf 70926084186217)) (lf 3539297))) (node (node (node (lf 10268778631) (lf 13825761358) (lf 10268778631) (lf 10268778631)) (node (lf 26941189349415) (lf 8265123242996786741326) (lf 26941189349415) (lf 26941189349415)) (node (lf 138003542139083) (lf 134149546344456) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956283625) (lf 990899676335603760) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 720655664502898824) (lf 8265069165716397735952) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12416639145) (lf 909832138022010900) (lf 12416639145) (lf 12416639145)) (node (lf 1876163) (lf 909808493555646484) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 891820483728162884) (lf 3293443) (lf 3293443))) (node (node (lf 101715094462601) (lf 14362001436) (lf 101715094462601) (lf 101715094462601)) (node (lf 129206509461643) (lf 13154902084) (lf 129206509461643) (lf 129206509461643)) (node (lf 136905372803241) (lf 97859890708516) (lf 136905372803241) (lf 136905372803241)) (node (lf 3350935) (lf 129757942218856) (lf 3350935) (lf 3350935))) (node (node (lf 10773348921001831055364) (lf 100067235512366) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 102158438020455122562727954) (lf 8117233999950018412552) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753663541480) (lf 7748515307749944885286) (lf 140753663541480) (lf 140753663541480)) (lf 3457393))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3277173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540137479) (lf 131953073193006) (lf 56628540137479) (lf 56628540137479)) (node (lf 133605361361107) (lf 74770012209160) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255332403) (lf 7453376409769309945894) (lf 8255332403) (lf 8255332403))) (node (node (lf 10268778629) (lf 14362894422) (lf 10268778629) (lf 10268778629)) (node (lf 61026049777679) (lf 1080977168588996686) (lf 61026049777679) (lf 61026049777679)) (node (lf 9224371956933029675162) (lf 666609713080860684) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854497302812360888) (lf 945864778902454320) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1204243) (lf 8043735258429244735504) (lf 1204243) (lf 1204243)) (node (lf 136901614297241) (lf 1044940126843371540) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990891) (lf 747678905225494548) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 8560199085085080240196) (lf 3211529) (lf 3211529))) (node (node (lf 6789122479188201341064) (lf 1015836) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1053962173196812426) (lf 1062957277017636932) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449976939) (lf 120952453464100) (lf 7449976939) (lf 7449976939)) (node (lf 3293509) (lf 9003074085033454960744) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 8265123229802647207990) (lf 1384489) (lf 1384489)) (node (lf 64327135158341) (lf 93467615510536) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867093) (lf 93463857463338) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624270987) (lf 113260637421646) (lf 13624270987) (lf 13624270987)) (node (lf 1369155862660448272) (lf 1008926171620704346) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 8389402717) (lf 8707610877302113878028) (lf 8389402717) (lf 8389402717)) (node (lf 14020102025499227619420) (lf 14764703792) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1220629) (lf 756688302966538264) (lf 1220629) (lf 1220629)) (node (lf 581699) (lf 129755190755364) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 1062930883168043028) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 9003002007648207601732) (lf 3375389) (lf 3375389))) (node (node (lf 85837127537679366701088780) (lf 1117015860944044060) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 6241787917) (lf 1044946171204460618) (lf 6241787917) (lf 6241787917)) (node (lf 8389501035) (lf 13153894436) (lf 8389501035) (lf 8389501035)) (lf 3457359))) (node (node (node (lf 1105927) (lf 13087473688) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 13825441870) (lf 57727112224777) (lf 57727112224777)) (node (lf 134705007206597) (lf 101164197019656) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147447) (lf 8707773023381373927466) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301723143) (lf 927820693310242832) (lf 5301723143) (lf 5301723143)) (node (lf 2007225) (lf 909801897895477256) (lf 2007225) (lf 2007225)) (node (lf 778331) (lf 8117396131735627300876) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 129754318340146) (lf 2105583) (lf 2105583))) (node (node (lf 1677910023) (lf 113259898847256) (lf 1677910023) (lf 1677910023)) (node (lf 12027736550504384708614) (lf 105015708942384) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 909808493958610964) (lf 16577798375) (lf 16577798375)) (node (lf 3326245) (lf 120959835799626) (lf 3326245) (lf 3326245))) (node (node (lf 1269903) (lf 113260972589096) (lf 1269903) (lf 1269903)) (node (lf 113813078204559) (lf 15570108511) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 14093533220) (lf 16175194343) (lf 16175194343)) (lf 3359067))) (node (node (node (lf 22541129293831) (lf 92369916493864) (lf 22541129293831) (lf 22541129293831)) (node (lf 11745452171) (lf 136354475212896) (lf 11745452171) (lf 11745452171)) (node (lf 999917328870719638) (lf 8707773004689676255240) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 70926621122617) (lf 909828284765110320) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 44531361882121) (lf 1116971880478621712) (lf 44531361882121) (lf 44531361882121)) (node (lf 7010591510958326464662) (lf 909832137485139980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1153045214564941984) (lf 120955675049996) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969249) (lf 1044936275599687736) (lf 8657969249) (lf 8657969249))) (node (node (lf 31337759301653) (lf 981877083783626780) (lf 31337759301653) (lf 31337759301653)) (node (lf 127556637982856) (lf 12819251250) (lf 127556637982856) (lf 127556637982856)) (node (lf 13282196226605860044840) (lf 9003056024455457079316) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3359031) (lf 1099008059235991632) (lf 3359031) (lf 3359031))) (node (node (lf 123156108083344) (lf 8265105207707556298792) (lf 123156108083344) (lf 123156108083344)) (node (lf 7583965201) (lf 630578719991365640) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991999184976) (lf 1044926379994775590) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3342691)))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (node (lf 96218610196615) (lf 9150512897748741242926) (lf 96218610196615) (lf 96218610196615)) (node (lf 120410953375891) (lf 74772159692808) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662547) (lf 909818389563260966) (lf 16443662547) (lf 16443662547))) (node (node (lf 11342651529) (lf 15033720928) (lf 11342651529) (lf 11342651529)) (node (lf 131403384971431) (lf 8265123246295321624660) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332555817045) (lf 747674506507878412) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058410180968632) (lf 13556596784) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5570207763) (lf 8265105194513416765456) (lf 5570207763) (lf 5570207763)) (node (lf 1116994424628641944) (lf 6375735332) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1990819) (lf 8707610881700160389140) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 1044942872669454404) (lf 3375377) (lf 3375377))) (node (node (lf 828750302635278472) (lf 1080977167783411740) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 7315529803) (lf 945864786217418822) (lf 7315529803) (lf 7315529803)) (node (lf 16040960235) (lf 97861903990820) (lf 16040960235) (lf 16040960235)) (lf 3227975))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 14630469690) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132995510293) (lf 909801896485978120) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641320661) (lf 7231952432688632627242) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7453250302387237781643) (lf 1008923977362178134) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 105015709261880) (lf 12282388627) (lf 12282388627)) (node (lf 6241820701) (lf 76971183046668) (lf 6241820701) (lf 6241820701)) (node (lf 1056891) (lf 1044956066809086000) (lf 1056891) (lf 1056891))) (node (node (lf 10182981044251920580612) (lf 83571205439512) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1630403) (lf 882796792805621798) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 101165002326036) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 111063962566726) (lf 3490077) (lf 3490077))) (node (node (lf 270351) (lf 783718698031890472) (lf 270351) (lf 270351)) (node (lf 7315431437) (lf 1564752) (lf 7315431437) (lf 7315431437)) (node (lf 13429788193594314408036) (lf 1098986069003108388) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162451))) (node (node (node (lf 4765048839) (lf 1335324) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999369) (lf 131955623329876) (lf 57728185999369) (lf 57728185999369)) (node (lf 990909030104334484) (lf 9002839845076273135624) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130791) (lf 120957688315946) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745239183) (lf 756683906128085008) (lf 11745239183) (lf 11745239183)) (node (lf 1499191) (lf 990896930509520904) (lf 1499191) (lf 1499191)) (node (lf 1827035) (lf 8117450174931155845132) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 107764488110136) (lf 2056383) (lf 2056383))) (node (node (lf 5838921751) (lf 136349643374616) (lf 5838921751) (lf 5838921751)) (node (lf 15503909063) (lf 6375997488) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 990873288056635412) (lf 16040911015) (lf 16040911015)) (node (lf 3309863) (lf 8707854105766852788298) (lf 3309863) (lf 3309863))) (node (node (lf 1564815) (lf 123156577386536) (lf 1564815) (lf 1564815)) (node (lf 999912930287337614) (lf 15839518828) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943791) (lf 16375513124) (lf 16040943791) (lf 16040943791)) (lf 3318163))) (node (node (node (lf 9740061023700435124228) (lf 1080959579020197934) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1053937981793255562) (lf 16644014200) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1794139) (lf 1062924286098538504) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515448) (lf 990893079265738800) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 82209907356971112272592904) (lf 119856431841296) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9076653868811560468630) (lf 14966423564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876645) (lf 8560280119092047478796) (lf 876645) (lf 876645)) (node (lf 141303889133792) (lf 9002956965054864048184) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 31338296188937) (lf 92367298560028) (lf 31338296188937) (lf 31338296188937)) (node (lf 6107553867) (lf 891817741928415288) (lf 6107553867) (lf 6107553867)) (node (lf 15638257833) (lf 11140382756) (lf 15638257833) (lf 15638257833)) (node (lf 3277113) (lf 134154512400466) (lf 3277113) (lf 3277113))) (node (node (lf 417827) (lf 981877086065737768) (lf 417827) (lf 417827)) (node (lf 50033618231379) (lf 9002641686692668473352) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279994892218925104) (lf 828753596270444582) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3342697)))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (node (lf 100617059360903) (lf 12214288438) (lf 100617059360903) (lf 100617059360903)) (node (lf 8043744303020015894674) (lf 1062924286098178056) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315731) (lf 1044926379995037734) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033271307) (lf 16107724912) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664227982) (lf 8265123247394833252438) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241869909) (lf 909804095509135372) (lf 6241869909) (lf 6241869909)) (node (lf 8255135803) (lf 655408) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013707411) (lf 8265123208911926280208) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957843482) (lf 111063492804644) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7852597349) (lf 93468420816916) (lf 7852597349) (lf 7852597349)) (node (lf 3522833) (lf 8117513256112264724548) (lf 3522833) (lf 3522833))) (node (node (lf 6107144219) (lf 116556554731548) (lf 6107144219) (lf 6107144219)) (node (lf 5033730061) (lf 1062958376529264710) (lf 5033730061) (lf 5033730061)) (node (lf 16040943819) (lf 12348489764) (lf 16040943819) (lf 16040943819)) (lf 3244363))) (node (node (node (lf 4630814725) (lf 9664225296) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174537) (lf 1015866) (lf 31338833174537) (lf 31338833174537)) (node (lf 12544308438262509879316) (lf 1044909887320358920) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712114405) (lf 7305793452179133595690) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731940485) (lf 1008926176385433690) (lf 9731940485) (lf 9731940485)) (node (lf 1089971177395601554) (lf 105012487553032) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123160135155924) (lf 1062926485121531916) (lf 123160135155924) (lf 123160135155924)) (node (lf 1056831) (lf 1099005860212703280) (lf 1056831) (lf 1056831))) (node (node (lf 14295408787) (lf 7895963151853741735960) (lf 14295408787) (lf 14295408787)) (node (lf 11953940565910645915652) (lf 14966636582) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 882786896194338836) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 120959567364166) (lf 3440927) (lf 3440927))) (node (node (lf 188431) (lf 9150368779262130241576) (lf 188431) (lf 188431)) (node (lf 12249124504285802430476) (lf 14093639762) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1957999) (lf 990902974870536228) (lf 1957999) (lf 1957999)) (lf 3342675))) (node (node (node (lf 13355786375) (lf 123156241842204) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160329) (lf 123159664394326) (lf 128105521160329) (lf 128105521160329)) (node (lf 1098999269653250196) (lf 107761266884616) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880247) (lf 828760191729549360) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222791) (lf 8264898028930557345808) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 860268902083624972) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12987084341976450695248) (lf 111060070252556) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1958079) (lf 891813886658396216) (lf 1958079) (lf 1958079))) (node (node (lf 14429659287) (lf 8855401009271242670104) (lf 14429659287) (lf 14429659287)) (node (lf 8486466157489704943750) (lf 778288) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 9002956945263654748180) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326251) (lf 1062964968028782672) (lf 3326251) (lf 3326251))) (node (node (lf 2214830097) (lf 7896134297435675148328) (lf 2214830097) (lf 2214830097)) (node (lf 6510223439) (lf 1062970465587028060) (lf 6510223439) (lf 6510223439)) (node (lf 8855513644349823500462) (lf 1099008059235991588) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473761))) (node (node (node (lf 84122371432583) (lf 1335354) (lf 84122371432583) (lf 84122371432583)) (node (lf 1941645) (lf 8855401038958056620110) (lf 1941645) (lf 1941645)) (node (lf 121510733439179) (lf 120955406614536) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775554793) (lf 909834881834975280) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 82209907429036952849055752) (lf 9664692240) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 66524279136281) (lf 81370236092436) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892581) (lf 747678904554389524) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 134152767569976) (lf 3219847) (lf 3219847))) (node (node (lf 10330428900450345598984) (lf 475164) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 99740291233317385788735498) (lf 891820491177246788) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712016101) (lf 909820588183601188) (lf 16712016101) (lf 16712016101)) (node (lf 3473723) (lf 127558113624156) (lf 3473723) (lf 3473723))) (node (node (lf 1315073083908046852) (lf 9150666016837537234984) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 63227623530515) (lf 666607517010395144) (lf 63227623530515) (lf 63227623530515)) (node (lf 1153054011731837160) (lf 8707691956389057855526) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3375473)))) (node (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (node (lf 8486322024707362447522) (lf 123157516910646) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1744981) (lf 747672310303211528) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 127554489745446) (lf 2007157) (lf 2007157))) (node (node (lf 10403029131) (lf 1597564) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688721) (lf 1080981566635507798) (lf 62125695688721) (lf 62125695688721)) (node (lf 68725718605853) (lf 747674507178983436) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084845) (lf 134148203872304) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013756563) (lf 1008885489690476560) (lf 12013756563) (lf 12013756563)) (node (lf 516143) (lf 778276) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 81369229557780) (lf 7315693637) (lf 7315693637)) (node (lf 3375385) (lf 129755526299716) (lf 3375385) (lf 3375385))) (node (node (lf 119857170497674) (lf 117656066375708) (lf 119857170497674) (lf 119857170497674)) (node (lf 6241787973) (lf 13557555274) (lf 6241787973) (lf 6241787973)) (node (lf 15772246187) (lf 1098979471933243428) (lf 15772246187) (lf 15772246187)) (lf 3457357))) (node (node (node (lf 10000375941) (lf 1008895936393117712) (lf 10000375941) (lf 10000375941)) (node (lf 26940786647049) (lf 119860592590926) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510330785941) (lf 7748434226463977652232) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023543) (lf 8560172049193664806954) (lf 2023543) (lf 2023543))) (node (node (lf 1140973575) (lf 7600743184681767469072) (lf 1140973575) (lf 1140973575)) (node (lf 1466517) (lf 882810539452432392) (lf 1466517) (lf 1466517)) (node (lf 14832845012) (lf 7305739392490930634764) (lf 14832845012) (lf 14832845012)) (node (lf 974943) (lf 107764085456946) (lf 974943) (lf 974943))) (node (node (lf 14295408773) (lf 756688308603781144) (lf 14295408773) (lf 14295408773)) (node (lf 1630279) (lf 909832139498405930) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 8560172037099036901396) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 13556645962) (lf 3195173) (lf 3195173))) (node (node (lf 1319063) (lf 11274764328) (lf 1319063) (lf 1319063)) (node (lf 100948774286038799349235726) (lf 14765514844) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584210991) (lf 120952453726244) (lf 7584210991) (lf 7584210991)) (lf 3359063))) (node (node (node (lf 13355901063) (lf 927833893154439208) (lf 13355901063) (lf 13355901063)) (node (lf 1044936279962468488) (lf 131956025983066) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 103367511432038389123694614) (lf 9002893888271801679880) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9150697582724241866934) (lf 990889780730806320) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1187857) (lf 95667175669776) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 860285394758287372) (lf 101717107859607) (lf 101717107859607)) (node (lf 12987084341976450596896) (lf 990868890010124300) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658067569) (lf 8707773031077955321912) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429642887) (lf 9150666008041444212760) (lf 14429642887) (lf 14429642887)) (node (lf 15637979273) (lf 134153237332016) (lf 15637979273) (lf 15637979273)) (node (lf 66528037642281) (lf 134150351650836) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211569) (lf 16375513168) (lf 3211569) (lf 3211569))) (node (node (lf 6509830161) (lf 927833890537193512) (lf 6509830161) (lf 6509830161)) (node (lf 53331750412305) (lf 5460866824533992112136) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695761) (lf 891803990382477350) (lf 62129722695761) (lf 62129722695761)) (lf 3162467))) (node (node (node (lf 11342520455) (lf 13826023502) (lf 11342520455) (lf 11342520455)) (node (lf 26941189349391) (lf 8855446074954330406990) (lf 26941189349391) (lf 26941189349391)) (node (lf 138003407855819) (lf 8707854069482969071624) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956283577) (lf 1044942872669356080) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 79724123619464) (lf 8855364976076177129488) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416639129) (lf 909808494965243924) (lf 12416639129) (lf 12416639129)) (node (lf 1876131) (lf 81369229459476) (lf 1876131) (lf 1876131)) (node (lf 3318163) (lf 108864805060676) (lf 3318163) (lf 3318163))) (node (node (lf 88520954912905) (lf 14630469660) (lf 88520954912905) (lf 88520954912905)) (node (lf 129207314768011) (lf 13154115652) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175145129) (lf 101158828245028) (lf 16175145129) (lf 16175145129)) (node (lf 3547567) (lf 134155988795496) (lf 3547567) (lf 3547567))) (node (node (lf 1315106069256880132) (lf 11677417518) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 102158438020456222074355730) (lf 8559955857719852957704) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753663525096) (lf 107763280150566) (lf 140753663525096) (lf 140753663525096)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p32280 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf447f8c06106ad3fbe34c8407090d2f9e6298c6f075e2f9a7f5cfeb1e220eb46714feb87560ec46654fe799be3d841d78f0c9fbb033c07f47d98fb61f6275ec56d0d091fc6219810d02611fae28d81fc8e93150c02783468e0f07840c74703845a1bfe0fd86f380de1a3e39f85af90361c1a0ffc5cb0bf5009628980251de614b46cb8ecf03d200dc0ff80251de614b476785291dea1d1437f8787072a3b747f780251de614b476783251b2e00dc2958fdd1ded00963798c470b5e1a3c2988ef5004a1be675e8edc8d1f1bcc6238d97048e07a42d7851303fa1be43798c471d9e3fac2d780251dba0ca477b85130e8a1bfc3c38337072e0e4c20f8433084e1a3c6628ef11a5e3bb401f8ff508c605040c781e309811be63798c471d9e3fac2d780251dba0ca477b851309fa13ec37c87450dfe1e1c19b841f0866109c6978eed1fea106237cc6f3188e365c12381e90b5e144c0fe46f783d21cf40fe468f8de615641b3468b8d1e1b1434545af8052365a012c02509fa13e42d7832506563b3c77685311dea0e1c23b8ef1074a3b8a2d7c6f3188e144c7f38ecf0a62365c77a82470e92331402081fb0e8e1c0c3db8ee30bbe13f427c8025070e11bc7f58ef70a2613fc39f87410dee1be43f587f10ac615a427884f30a7a14fc76c8df100c2008408383a51de211dc77683fd0c4e16ba7f6c7bf10521c7a7f3c6f3066a15641b54fdd8a2613f427c8337085a109c7f38386804b1bcc6238feb1dee144c00c80a3198a00947f88ecf064a3fcc19b8fed1fba3bc27f9c6f3188e028c66280250a261e1c37f87451b2e091c0fd4ff1814633142988fd98e923bd23c5ccc507463b8a379c6f30f163bd42988ecf1fda3f647784fed875a0e4c7f64fd98a261e2c77a8fd91b2e39b47e687450dfe1e1c2988ecf064a1bcc00c8feb1dee3fc476e8fdd066d3fc63c58ef50a623b3c7f2c38b1dc53f7627e84fb083e109c7ee4fcd848207ea3c5c78b1d7b0e3c771478b8de63b740518cc50e930ea477146f39fd63bdc3c584ff09fa365c7e68ecf007a00843a48ff10de51d2630186051dda048c75e46fb8d4610c431646f39b2e1d2469780331fd63bdc0f4851303fa1cf437987df0e861bec7e68ecf0a623bd47f98e350b163f9476e83291ff53f9628984fd09f23f941c34ff384e2365c7e68ecf0a623bd466287491a5e00cc0f4851303fa1cfc37b875f09fe13e473685e11ffe0a9413d826e8e931e2c27f84fd1b2e3f34767803d004214c477a851309f22dc45b98ff303f21cfc37b875f1ffa38d413787491be20a348008113198a03ec05c474989f2365c27f8fcd1d9e07a42898ff303f21cf43798ffd1c6a09bc13d87490a7e08240278ff8a00309ec73685e1054a3ffe0748ee29ffb365c0f48feb1dee1e2c27f84fd1f9a3b3c01e8021022e3af430285130a623bd47f981f90e7a1bcc08c8eed0fbe0cac2c58ffb89ea14f47fcc35b1db107e60f481f89fe73fc46cb4fdb83d23f6a7e6cfeb1dee13f427c8ff30e7a1bcc3d78ff9007200ec6628d2f072e0eb42198edd1de23f341c34ff99fe61d1437f87871b2e00dc192878b1fd63bdc28984ff09fa00847fa8d2f08660cda7fbc3971db93fd63a286ff0f0e0c947f58ef70a2604647768427066d3fce7f98d969fb314c46cb80371d9d1e2e3c580551be207ac2898d97045e00dc76785311dea3f640fc478b8f16365c02a8df103d6144c11781fc8f17365c02380571db21cf4379874900aa37c40f5853d045e08243c58e3504fa39b23c5c0571db214f439e86f3008e1e2c1938fd91dea14c413a8ecf198a0d141dc83971f723b727ecc0551be208bc289873f0dee1fac02b8ed90a7a3f642b14feb8a5e3fac77a4ff3806e144c0fd8ff1848239b27f7c395075e3fb676e80a319893fae2998ecf07423b8a7f4c3951db93f967f2843108563f9e77884771dd93f963d988071f9a18b43518ef09fc71bec403862c9fc319740b082ea9fbf07a40ff4fdd9dda11dc20d4fdb805e07fa7ecc5e11cd93f5e0bf817903a13f562f985f10db13f4e29281fe9fa319740b084689f9f07640dd84db0e6620a43e84fcd88de11dc776832b0c06043c1fe4fcb82621c663a187f50e313f260dd87c910421cd27e3c6770cfa1b627e2c14b0c8a05dc3398fc38e461f6c40a4fc18b9217ea7dfc5cb052d3ef618e81490c8e0b5c3398767105220327ddc4cd09d53ee61988fb88bff152c12982df00ba088a2fcc5f90d8e17fa7dcc59f015a0e1208ac4f30ac9044e08a811303a13ede3b1881910093ed62ea83d09f670c8c2ea82969f630c8c14a4faf89a617541ea4fad89a60f423c9c7cf0f251fde41487f68f2b20643ca4fab8de61e2a3cfc7ff0f3d112e196844a9aef162c2c48d768ea320643a84fa982ae074271cc58b0b1238e27d3c6fb0f653e9629e83449f471bdc3f5478d8dee1e323a5c81b0e95112e299844b06790a4619182908f331bfc3cc4fa18e96206c3a94f9f90321d227cec0f71f371f5c389c7ff0e253e660ad815f00413e5e0ae81590041054e0a9815100413e5603082229f271dc4414881c9f2317942f18efa83f707a40fd4f8f912e20e414f886a9f1b016402e81d0990f010419e402d805a3e340128029190d3e360168bf1005e2f7a016c027005a00cc5f04f899f123e2e67583ad1ef13e261d783ab19cd) (ReplayFast.packedGroup 6 0x131c23a43c189960f02238c4c708e11cde3bf87368ef71dfc3bd476d8efe1db2392c77f0e491c5e3bf871683771f6c0dd472f8fb61cba3d0c7db0f411ea63ed87a88efb1f6c3e547158fb61c52391c7db0e45001e3be80068e8f1df43a3470d8efa1c323b2c77d0ec91bf63e786fc8f6b1f3c3da47fd8ffe1ff23d3c7ff0f4d1d6e3ff875a8f83204c3e048079042207a3e4c8210f911eee41087ba8f3b20843ce477390421dca3f1c8290fc51c0641487008f8f20a43e347bf90521efa3d1c8290f451dc641487708ecf20a43b347f58fea201a3b7c7f50edd1eb640587ac8f2f202c3cb476190161d822e1c81b0b851eae40d87aa8ebf206c3af47df90321f7a378c8190de11ebe40c87ae8d8320c436047f390561b023f3c82f0d811f9641686c08fc7209c36045c38fe6170a27ac7e309e91f863f084f48fbf1f7c27a473b8fce13d239cc7e509e906ee39c81ba8e6f1cec0dd47338e6e06ea380c7330375001e38080068dfb1bf400346f58dea001a378c6f1000d4236021844906790c5618d8314862f0c6c18b4473898e11ca22cc4c908b1116e264845a88bf132422f445d899211721dfc4cb077d0ef626583bc8787132c1e143fd86560ff2845c4c509b5135e26284d689b3131426c507b865a41ea275c4cd09d5139e26684e6a0a307c48284c87865a321a81bc4d1206d41660f99058a0ab0ccc82a50198aaa4062817c1df205d40461989010a03b186c80e4ff586623fd2800c33120011d2619387489fdf133c7f74fbf86463efa149c32305250a66191829887ab134c1ea50758662321a241c4cf09050cf6196833c87130cc41c4438386620e0a1c0c33107010f3e26983ce879b134c1e643d389a60f4a174c32105d10bb619082ec85df0c84177441586661052111c1f10445087e0f8821e844b07c4112441d8666107220bc333082d08760f8821c88db1344236446b89a211aa234c4d108d10b9e19082e685d70c8417542b783ea0ada137c1f304dd0d5e1978356870b0cc41c2438786620e1a20dc33308351196268846488cf1344233448b899e122a243c4cf090d121626784848913133c24444e5899a1392271c4cd09c513a626684e8a0e30cbc83a4307860e41c27e8c4d11fa13f861908fe08bff07c42ff444b8086112a844c10300b20882843c175210b1f54390c8130e410a5610e82230a9e0a5239ac7350375420e01a83368f8b1f6c3e2476990261da2840c5cb0bed41fe0f08102901318ac19b87871011344608690569a17342c688507d80b241cc110507b8a620cf283cc1e3031d41de02a806106cd41d6030855506ad41ce06b80d300410cde1928336a0e30c84329815505d537f620f84191aa7354c21584271a75354e6a984331e29106619984189a1b37fc2198d0c9a1741c468584331bf941c621584271a1141be19180cf1f7d41b60ab8e04a0d706540d44f1788563c5a398c77f0e61137e26284dea0d33c746ad842f1eed419e2e385c50a214196190815505cd418e26286e509b619b4830c7d51023204c408505fa0be24cc17b89baa0bf0be417a8942a0bb152c2c14f7380aa00ec0484f279ac63c9c2148f72a0af0c9401a812f0e3a0cda20cc61b0831386e82b894e9c0b134432c834f08d534466888e1b0852381282dc1e3031510660918418a0b30cc42cf851089cf078c27347578b16025427a82650fce1df43ab505793a60bcc51150558232106a829c0150121414602a8222a09f154c2a786d8855707bc155504d853e2822825c33302321062824c33308311fb63f6870b8f9e1c2a3fbc1f10a96087a3acc7f70eb10a260608288852f0c8c14b50478a321592822c58b0b1a3c22821c293207f174c2e7851089d71bb42754cf1998a05b46454cd999b240fc667839519e140fe66c903f0726334a820c519066d40fe1cc8cd999b633641d58cc8a07b40f461580e7195540f607480eb17c540ee36586c30d1940e636f86a6a06f055c234503587360e5c7925033837a07140c447878f9e1e1a402c1bd038a063a3d9c10f006610ac7e98719025d1c6e3e7871a83fb14940f487b30f5e1fd440c8743100a07f417c862a8e3b1e243be871ca0630eac1d68bec9f2b15547ca43d1899a03441e8502f898a1b9c1f484dca05b1d4439e502b865e134c2688356a053079480350278cf61a0c36c5025813609923b1c26704d20e1a082c8190ec503fe08281c101fd408e14e88dea0430784796c0d101f936be6d785250a423cb26d7cdad0a3a36ba789c23f046635aa6eecd81045a37720c8c1911e22148c7b341918a3a147c789418d831a06fc0c8501f827a115a80ec12308390b5618e82d4a03716bc3c14ff1865e016c06d83569c5b07b40f78e2c96630cbc2698ff11661406616c8f94a02f3c2c1d58f58a02b00847cb82b505d5404e78583af19b940460518382a01f20a43ac4d0799f208b4683500d898a13740d3900b8fa61ca64108728a013055c0c75007819e040a802cd831bc208b461850038b2e175a110c1f10441400605183849f2b07c47ca4cd59d3a0e547464ccb99aa3c446658f0299ab33541cb839519c533567a283af19a93ffe2cd83850702006c34c85109ffb08b46e14c6398a631bc1ca8c628d0314ac34085829ff7065c23a4ccb873a0e546654ff98b7e0a742f64fb589a6036c7da4ff581460e1a7f9c32f052e)) (q (ReplayFast.packedGroup 6 0x45f28eac31b0d2a1f8a8e9c1f303e20a4a8e8c41108d9447630c911ca39f1a5435451cd8566049430782cca2bf0084839915ea39700cc0fb51c98166075c0d551c79f620a5c13482110a214716362846aa3873eec0e08faca3830714245511f8192447a8dfc157031146f636291bb8da217da8dcc645029611728dbc02904861494038868f8d1e07ea849c6e1212546d63758688a367032c06680208103020403b8020862b065434a8314a363196c17751af895606aa8d6c14b0c8a116a8d5c7690ee946a625990e29b371d1c39d4c839d6a320c11f8dd29897090c6c44c099812312c6cd823f1ce1312e12682471afd30266158c4b048230228d3cfa521151f7626f8cd90eda1f728d2cf9700420abc175519b9f3211aa85ad0b521153e2617b919a99b30bdc0a4864705ad209e66c88271f123c12831c1d9094a189c83151a382c20742854c55f215146860b0846ca33f07740bb519d8c8a19ba8cdc14921090476090811d03a1466620484bc9347129c25484911345465e2008464925f129c254892ea32b10042295193826e00828c8d0e902aa0afc0c54997894e12a42508996a10b1b94540c1dd21092476540891d07ae2402540c3e507b62a0289ac0d90b9244d28c7c8f507be29128c6c5d501b60f4a8c5c35b06b209728b7c14f22dd46261ad835904c1436e34b90daa30f15fc2fc4fcd896616b436f81d907c6443c7e690caa30b075c36f80b3225d460e05981d707ca443c7cd80f28277035c10b8296826b04d409d8020a20f077c88380f4a08710042344171898a052c82184de81c7065418d81d701c6069407080e50e661c840b840e38e561c9c390870101c605c28c0c04b041545c62ea9170a2ff1a4c354517d853e17aa8bdd1630351269e25384b3134d45e60ac82e6a2ef1e9c3eb517582c211aa849d08b21261a9a507c0c30182283a865c6e1219545ce8398296a2e3036c14b516f8c960b528b6c19b03a145ae36186c7091245a60e38faca2cf1b143639154a2cb20940d551638e5e1de2871c1950d2a438c0d54fcd8fae1ae47e65161904a1a9a8afc2671f6145760ab8ffaa2b70c6c3b88701062a050c15482eaa2b3071c2445157841a0a4c14886d122a54556106829722a7072c176515188023f42851c0db2145453e03282010ab2097a8a6c27503fd452e03c8020a293010483d5147807641040105145a08202428a1d093211545060e38102a27f0794275513d8e5206aa89dc0cb0201335666a8e78a2731f043ea51378e1e0f0289ac34d07a544ce1a48360a263030c0795109a2120cda897c5ad222944b60e08fbaa2571efc3e884dea253098c886512782ae11aa3d2c7c90f49449636282eca247195436c512186de447e2e083c0a23b185436c511b8aca44667d1873ea22f1bc439e8fdea22b03042df9022a22706540d5470f8e1e03ca888c1d721d6443e25586e109b944360ca8695062d3ea62688fa8a15742ac2f5508589be42140bb510b80ca080412e51098e8e1e22883cf9b09bd441634b836f08e9440e13485a08107020c05b80fea2033e5c17650ff811a03fa87ec0c9078543ee2bf85fca1f304b40ba50f784ee03fa87ac5b30a2143ce05b80b5004143c6245848908021302877c64b21db053c22e50eb832a12ac0ec87d30e5202cc0d550e982aa0baa873c03f017143960668102a18316b436f84b3032e1a4c1b786a9218211d2871c6a9104b1cc441250e181a2040a86fc1990d2e0c5a86ec22d01d9436e0cc8474a1b309bc13c50d784c609e286ac1c103960622869c15505d943461a58510a19f015411050cd86ba040a865d09509b943262a58220a18f052c0bb50c58b7a0f02861c69308e943063be8822a043022c81050bf836e05c285ec349079d42ee09681a8a1730d241e986b38da211aa2f7c31704c63ec22f4c5ef0d6617a285bc0cf1f6142d680581aaa167033c85250b1874232b2857c1ab20161372856c1e51f7542ae85384dea15316f42f650a78fb22002387c7a30e1d42962e58fb0a14717547d850a181de42740d5509f81ea200c2f6509d8e261cb284dcfa70f0942661cb8da4a12f072c0c750958d52424e40387d2a12340bc7cd80f4a11f1e1c39c507d8fc61f42821c7010fa14106028805303a140d637e87389f3b0fa47ce902ea04b06ec3f3502381e617ac401c717100540562e483d2a01b004c04848098a46202227ac7f509e93ffe2e485f49ff70d242354ff38d26202a7f5c6e11fcf12ac8454fd3852e3efc2e985829f9f034c1484fcd8ffa17aa7dec5cb05253e963bd87dc9e271a9c28e86a89d7b0c8c7f946f78a461bda3abc1ed0ead386e19090149bbb13147e7429583e20a52598c323208520c60ec900c8e0700a4381482f83e241f2416cf131bb9136e37284da8df7147437d482b85ee3ef2414cfeb1fcd209e1ce9034904300ac8204289863e0a2240fd05f1c35206e15090228f6707a43d9481989a22cc2409c58d20491d8e19887629017131c7fd47ff864e3e923f8c0331fa51fae0f487ea8fb70cc47ff47cf806a1fc23e5c64f1d791dfe28d8fcc83ef07a40fb426583da09921bbc32906ed137626284dc86830c9c1a04347864e0d1a16bc31d05ad082e0f5820a841307ac104431386360c4a145c31f05150ab60f782ac86870c9c1a14345864e0d121fdc32b07f50ffe19583fe88eb) (ReplayFast.packedGroup 6 0x19a40fc91190ac10d0616187e115e22f141a08b27006e1cec56991d904a2089c5ba81fb0cd22ad639f8fa323cd1cee01b853d0c0a07bc192804d048e48947d38fab0fbe0cdc1a2842d084e0ee41b88bd517762ea423b921a86832f1458e860506420c8c1a08227048e087410f91d90e76004c280858b04de2ae23f0c2c30fc22c945b4803723fa1bdc5dc822715691f8619292290fc22c545b18b9703d200dc8fe86f7171e089c301842703f61cf43a287430f0e1fd4410862d1642169c3ef47e1959247f437b82270fc22c9c5dd8037156b109c3f5d10903f51f8637b822723fa14f4192832106460d0458c8603084e1f8411285010a060adc00c811704de2bd4585803503da162c84783368fc30c941908323008e004c00a8055056e2adc283882104de1e0458581ed15ad1bde1908323043a087c00a8b64868300dc0f4853d064a07ec37b87450e7e1e1c7d1833723ce158c31085a50fbd0b0e914832106461f841618ac90682005402a82b70a06184410f8b8b17322b545958bdd044e00ac915434195920c84191821d044a089c29b834116262e1c0fc878d8e7e3e8c2b185e116910d061908323044a140c15b8117043a089c8fe92290fd60d0458a8b8f0f1a2bea3f5cb2717762c243c6c0370fd610a4884434186420c8c1128503056e045c00c85370a02087411391fd06822c6457a8429006a0cdc3c18fa30ac617845864341864a07a401b87eb0e7a1d1439f91371f561e1c7d18395066e158c55a85a5070a1e343ef83b907e20d02564d22906420c8c5b08b6316222dac01b8ac9043a089c3f582270a7a1cfc7d185630bc22d12564c03700aa2aec123922a85872e0c5928bdb16d200dc8fe82c317722c1c214920e8fc32f149178b1716fa2f2c01b8b21072a2ad491087e10b162ae48ec8b3b0bc2089c562d11b1fbd1f861ca8ab50e76180430487e0956b00dc5908ac523b2089c5a547e186420c8c3c68227043a087c8ec80130a022b241c3847707562b3a3c6c03706420c8c3c68ac903f61d143c3833707560ebc20f8acf24622ad23c6c03716420c841918055044a14040fd873f1f46158c2f08b5107560ebc5ac920b15b91cee1ca8037064a2c840f787e10e761e343a39233044e1faa919d22906420c8c10e821f23b2011c009850115862b141c283b90ffd2c869148321064614dc29e822500aa2b0a58bd22f24520c841918b13156e2c545958b2723b2015429e8227161a08942f085030ac61fa45908395162d2c8619281ef24422c2c2c58b210fbd48be0f7922906420c8c9178227048e087410f8b13162a2cac5938047002614042818537064a09bc585858b072a2c5c1c283b90ffe1e343f08b218c122c8458c522f95e248bc58e4b2186420c8c1d583af16422b6421e923188ee028c20d8387002a1404112513780560e841d78395226d48be9178b7c9f4f00a47d3522f80522f2c915c3a1075e0e543f591378a7a013439e87450e7e3eac3858fa30ffe01c4037856303b6030c2f085db226d4896014873d0fd5488619192178b3e02b41374b4b83f61cfc5a58fa30bc2158a7d3cfa70f112b5e29e832724412b46599922915ae144c29685330a620c8c19084f7043e089c112805509f2004c13784fb002a0adc5688047178a2e44191826f16822c740148bd103da14f419392170fd61cf4910cfab0fbe1ffc2c6858b07720e145d452178c0a2d9a568cad515a62b0c5688ab715722aec2c583270a7a07a430287df23db1cf40fc511ba232158a57ec51b048a2bf27d3c7470fd52e36006833c96cb140c15b4ad795ae2cca3c8cfa70f212cfe28d8afda2361faa578d22917212b9e01487ea95af2b5c5d74adf8d920c843698ade95cb132c06481ba95bf0c3c31c868495b704348f647b58f6a1d1256bd2290dae073c190832307a6485c19e8009001600340118043007a010410e8225044e1404281856f04de0e1415b8ad707222bf45c68b3f158a2c5c5b2832703da0254026810d2432472a56bcaf115ae2b9456f8ae7156a2b6456d832703de0434026809b0fd6486637e8744a42f48a419083232432485c912921b245648843fb854b04a608940098015070a141c916c2b7059948ae36781c90882111c2435225a44a2efc1c68b9ea4530c8419192278aaa01841125225a42e48640e683210da60c8c223843b08d241c491087f706be152c1298225008e2f445658b0316e22c74911c16d236d488636481c31f764864369868506d247640468251123a487e5b88bd10cd22f1290bd2190d9e07248468443090e486c90b8bbea43b15ec3425217874e0e3490e921715cd48761d2838d1751486e190832307020e0c28080130449486636b81cf06420c8c1e9834b069a089290bc38d03921b3c2438b9f242b164c7fa5213802602e2908c52d2119483e8848fdea41b14f41a0520b88ee3fd28ffc53323fd48263b5872302e9481e3a187f50c5148161908323240727f417b8940a403183c31e51ff888e321a8fec32123f7048c30d82b6a3f3164c2da51f78a5a321a8fac0b121ad47ce23b84bea3e329ac17b8a20a3df14c48f04131834604c28f6c12f0e321faa8f5c033025e1c640fd51e98d921b4c34651e78a7a411a8f2cfdf0c56478e3fa8742a3c300f419e51df8c0a18aa8eec60f20a9476e36486d30d094766190832323af015410e517d8b7e))) (q (q (ReplayFast.packedGroup 6 0x2c1c1b94bd5821a0aaa5ddc035066e1e04082810d0556336482b4bb9a3c607ea5d4c033025d2e6612281fa972f094482843738a3609041b94b9583be3e72381c04b0e051dfe017877e971f04441564b6b87762daa5c6ca33053e27fa5c5c4cd099e111c25b43f98de20fe43ef4b878e3e05da5c1c71f0f7e117259bc4d109a62cdc8388b9496f3010c83d4b77a14e17aa5bac51b1fb52dbe26784d320212db640887e496d7013c2a1834496d30774372908b16cb41843394b6385f23f125b0c4fb17191e167f1878496bf14c48464b598a0e1072063c4cd099e12f2062c0c5018e1bc25a5c2eb05da0ac410a851096931b9c1f4902f167b429c2f6468f8d1e01d259dc33320392cce26784d31657164c1c04b278dc21ab2303c6070d2a0ab2592c1f104b52c86374868c96330c0c1764b17809e082257ac54b15e92c568dd86849627164c1c24b1183d21fc2586c50104412c2e2cf8386960f44640fd4afb849a3632573c24715cd2be629e804d06892bd616c822295e314fc8c04ae58a7a15923a5c74b0de92b8615c826095b307a43db87470fe12b4632e91a095870d5c02b836a8e9b082415287610e992afe3a5873e957b11dc82a47a7963a2df43d38527006e107c90747a78f4e2df255dc5250c0a07ec55cc2ab020a1cf23d3cb1d15d62adc3d3842f16051e9e55b8b03177e10cc55c8527006e2aec0fd873d0ea201b40f58b5504fa204c3d391f3173d2aee036822904562d7c1638b46957309c45a04ab78a4e2b52410c527006e3f7a3f6cae50fcd0c66036831905060a1481247eb9f3e08223e1c00d003202e23d3c42917691e3613e82a28e7716b481146f78cd218aa310c53d0bbe158a2b0c06f0fda158a1b9c5e50ac50d1e29e856285870a7c4a0414d8c1e4122036cb3306420c8c568814d0fee095403682c316fa0d1c01b802b156d0d1e1a382cb16550d1e293832106461fdc11381fb0e8a1e1c38583210646152c11280470fee089c1a3807106420c8c3fb825515950d1e19081650646152c112801500120cdc20f814085870b0c5be832106461fdc12a854b044a011c1138b1d16060d1c0b68aca868f00dc293837280db0b0c19083230a960894009804700121fdc113825524520d1c03685230ac22c5455b8af5005605b4219873b20360cda2b0c561159605b458145618a4600dc1b9c1fb0e8a1c2c0388aca80db2c4c55f8b4915f21494014816d03f61d14385806d01be039405c8ae0868f2df429183210646152c11280150026011c00487f7044e094c12a834706e602e406f8acb005615821b9c52306e62c3455b8ad9005603942b0c337203601ba1b9c52306e300dc3f54347883e07340e1818f02810b0e19083230fee094c5b842898f261ce20a6cad1029a0a2428d851916250a265c18527164905365e28b3315a22c7416186c90da6053433083710d0e14bc1b9828906e60c84191803703f61e3439f8fa30ac201941a3853704c2087a2b0d22906420c8c5908ac30ac201542ec8b0704490dce1138245048e476455e437196661984190832306820c2c10f853706e20d1c1238aca868f00dc1a3437186462ccc190830b043e13dc1a08ad1157e091c144434783f61cfc7d19046829b2ccc5688b1d03d205341b98325006e1bdc0fd873d0e8a1cfc7d5870b0f0e3e8c55c8821083e10cc2138abb15e2411c2b186210fbe16e457d804d0e760d141a3806f07b20dc406191ad07821e9c3e14afb966648a41628afa95e348a419083230a6e14f410f822515f60c24567c009002a050255dd22906420c8c55d85370a7a08945b78afb0012011c00a91b702ca050255dc61f243e411a55cc2c3163a00dc37b81fb0e7e3e8c190832316422b2c02a822509ee14042b185d90b691bde01b832503d20c841918227048e087410f91d90dee2c840098501157609bc3028ab91fbe1cf47d587df0b1a48ca0a6cb3315a22c74161814d083e2b3c56ac037241d2b3e5688b33171614bc1448227048e476455f4289966648a45688b770a7a07a42d18321064607e439e87450e7e1d447d5870b1f4615942b185d90dc616d428085930b2a08945bc8b3d008e01544098345157e16fc1dd8029051201ba0a6cb33163a2b3c0a68ad38fde1d1c0fc4acf86420c8c1138247043e476456a84f70a0618f20a6c14d06e51bf6297863d0a0e16d21b9cad116f905365998ad1163a0b0c914803703f61d143c38337029a2e641b982cb15f50dce297842924022e3a0a6cb3315a22c7401b82c303f61d143c383370e7a3eac19281e906420c8c29e878d0ac617645698429159e0bc40a68047161505363718345068e16f41ec8645233a20543e287a908b606dc0a683c106e61bf2567c5d916662b44161832106462c245674ad396662b441618b1d0f1a14f401b81fb0e8a1c2c39e8fab0b462bc458185d906420c8c569805516170894584c4f7160f14042da4ad395a62b52578c6e3009a1cec0378345068e05940ed83e10b7a0a249028add829646743accfc302e90a2614f917d0eb20a2256bc29f14012b4e297832106460b2431e8503159f087c112805504c12b26297863c956b11dc20a47e1886634423c6c037156a07ea39dc04d00e10d0612891d885870b0c914834116ee2e0c5898b870a7a1cec55f824700521e340fd473ba4522ddc29e91d904a2089c5a48b6d0bc2) (ReplayFast.packedGroup 6 0x453e0ee92d520c21b948a75337880611a2972c4b125c94cd61849314a66719148ea533186921192997c1f103ea0ba2996d0610ce14cae8ea8695103a1a9a994c7c90fe54c9e2a28582a64b0c540ca917aa6470d2497d50478ba2411a990c6c70da21604342531f9aba17846ad531d811a40a298dcef51d9e0ebc66253198d9a1b4420186330c394c5e203861ca62b04f40c6531385620ba2988c333065e1192987c16105de3f44986c1f50666186c288530b837e1aca984c6c70da21604346514f8fba3e248a78db6a60f0bfc874516f85620baa0a7c64b029e1b3436887c10ed245ba982c2b121d14c0e77982411b2d4c0636386d10c620c04344524ba4961e0297fc52103f549860f981f1247d387e93082411c3d33f667e83951a0945be22d916f07da4b5e154861c9c3f08a470f4675a5ae3dfa338c6750d6219c297ec6450ce54bee2018464a5f314442018fd0a46348c41248c08a5c74b8c50552f783c613aa97ac00904494bb637092eca5e70c2413052f18c4e1a9a977c1d911894bb625384d6a5d7022c07f52c1a582136295cc46b25721192974d10522431e9489052e78916071423652e58d4e209641281a8a5c728243138a00a5c30f5c90252df8a5e1a128a1d143239d1e4e32387931b6d309612082291849385e3348f5a9adb35b470b52dd8ae617e296dc23f1b95385e6e082291c2d42268679088a5b3129c0ee8b26a5af09046e74d6d848208d46b64d73849a08cc11f8d72a54b1b7431392a48cdf1d6433752d58dca137a969c019002a0372968c16105dd340e11f8d02a59f14fc88d8820964f450c59352cd895202cc66f52cb825a189c56e510ba2163e22964c06504b94b1e0a489bd829626f2962c20d04b54b0e805908aa583402c5d152bf82921b8c7c4919f0bca1c8c40a8db6a57b06f424352bb9fda05da920c6e324814ae60ad841aa56f083495ac2fd04b5316e6d5823f18b531b6636824d0482303a16ac14905a91bd603785af0de931b66e0823f18d94ace37287dca56314bc92252af900e203a3eec1dd0fb94ab637384dea5571b9c26b44f589ea18b2954c64705ee19ca953c6e7247a137a952c4ad0d594a8e19c863b0a694a8663c85e118f51a3e014868ea53f0d242eb529d823e074294dc69f0fc52fb694d8c67072e2fb294dc39518c93e8613e8b171f4207b294cc7031c414a5e0148ae7009a1bca7e1c1771f8619ba94ac16105d92afe55f8b16a52700dc0fd47eb8fd61cf2948d24b0e7947b63a891eca51f3e6c0774b178a862c5a946c1bf1f754a2e3af873f03f54a260cb916522fd4a1e3b482d4a50b41c47f88290a50711a4838528185ea288293fc24b046235ca93cc6c70da249e293ec8d911a649ee1ee88d69f233e4477485e11dcd49e631b8686a4ef276c1eb89f0a4eb0be44a6527380ba088a938d2391b5a0e8c64e526f94ca0f5c5214dd19b5236e46d683931ba130560308220980b301411a8c14a4ab017492a491b982208cc6b748ff91fe0f5c48d526d8e0a01ba935cf5b0bc23d72934cd3f1ac2359a933c6c70da21a32932c0e91935498e3238149204949866e582351add497e02a805305dd49761638684a4b732640728c0ea4b31b940ee84dea4af05245404793a3aa20323a7cfa104111d263a787930e91495616f8222a4a70e546064db183c63eea6d0cda1072a36c2928c0271815493e6e585e11b9949360328176a10f421c26f524b8ea207b2924c6691f01491e34b907ca48b1b1c36886849b6f191c3394da99b6e36a41cc8da29b6f0e541d58db6a487418426f4b6d96da19ca920c5e70ce620443fd523f819e0a4291ec7d70ffa179a91dc28f0bad48e61d083a9192948de6d283af19310ab6302810d055948860868b8a9d7b3fc475e515fa3a6457a8e3d03f238d05c60ee8170a22b0a7c88a4e1b8a1a386a8f1c65524411bde28b86f695b700cc56d51af83b246ba8c8c2ff232146161f39184a3bb15148f1510983b244228e8c03303f5188628a8620a243032489051058332441226dc4c509b5312e0ae8c4a95e308ec5784b1982aa2c62887c65523a1204e0ec910e83db07b44094445888a477291ac0d1202948ce0de81c70201382629e853f1c1148c6604922f847a092c60a522b8b160992912c477070d4886287850d1f3200841a8846aa43f03541e74b998a3200dc5cc51758cba45d290dc5450a8e1b6216ac64705a9483e050809d1f61481626e91770785479e36886cd0c3a419a8f1c58f0a52144202dc05b03a1312e10982ec849f09241278c4aa377030c1ef83bea34345f48c0d18101ce03ac658518197d203a4619517d9d2e45b663480e519b9358621684331ac144de180830b043d44ae29f8208a213125484544a5894a356282ad055092a423e4c183dd12f1415651f83dd14bd411e2e68510a05b1b347d6502381860f842de83c2a03b184431e501b899e45b27f1c1e502013f6e31c868a969316f45a445ef8326071c2f74fcb861a062a5d1c1d903552d865b08416971718141554b6f8dca077489591ac966f2cdc5b78aef17162f0c1cd8ba316660ec45e74b6f966e47fc5e18b6f17672e8c1c68bb2966f2cdc19f855906c13e9e0198fcb03f51efe3df880c9f3b29d454883df12151fc60f487f1205a204a688c3d913b12ea63c987448e331c645d44bdd885618aa5edc51b0482)) (q (ReplayFast.packedGroup 6 0x181c5198a07032a12cc06090a082eb0ad40ba53bd9dc6385e70b8f5ea217163c2da51098d2628ba625c0250a212336466806f04ee17e2466c8cd00de2492466c8cd00de0ad48858c4b05860774058826100ca0f9496a87d30fae1ca438980ef03664eec25491c89897442c15a82c3119a135403781e70da24afc6258b251f1e1b9436685b727121f0c01c80210146027c9b98161276e191446288df231e239418f8b6f22120fb424588eea57f098412d805526d94a3e40386a4a2170bf488582b500de2334161812907ca1f72885c2fd2215463e1f188f2a2170ad403788cd05e20b0c4719213271223cc03292be8fbb1b9488587dc919b01bc4668925811e4bca466c94f119a0ad48268a6f0dc2172450781dd09aa01bc0589213134e4e24032918f11cf4a3c26e48cd83ba0ad482685c909aa02c449288e7123a129c96088cca76b054c0c74b658dca2d92971c34922e94906091841a82534904510406f825201bc0478259056a151436892e3277a43a2971d2130449418e82686e520c6077c9da93bb0c8a4ecc255908b0faa204433692e30c4e0a7c527506391da191447b88eb20c623129dec2bf031901be09480b1056a1b442bf904d058601bc0ba81db27661b749dd8607140e28cc0608695032a12cc0d587270ee2456c18a84c905523f849da53bb93064e1e14f89708c0f0a7c9de91a913fd05d6161904d01622ca447988f7118a23940ea938680df0ad42bf82c3209a01bc9dd93b30dba15640ba829f1442181c4c153b394da0a7c505406f8afe09dc1618559044e4ecc03753c1a51a45ba926c72324994efe25991c8a77b0a7c09553bb85ee49048f853b991ea22f49d9c2f711c5490614f89fc96531b8c479420584fa1fc2094c57f04ee04a415a904d05e2156418482fd0586081414f89831442181c382c6dd14d9181e2ac8db71056203413e877114da44345194205856a41340baca0703b616dc37189fd0c8e05246db88150e4605dc0759241025716b45054129856a4ecc15a904d0ab20bc411382fd00df237c479831f0b6e1b8c46288e303aa191c0a48db71056205440682050e461d9c0ba817705aa049c095812900de1c142d781050e7e23dc30381f70b5a2ca43f153b7a76a23b29d8d3b111e14ed6501829f14b14ec69d88a64a09b23d48268a6aa7670c24161c94d058622f29d8c29f14094c8e3689323208d4ebe08e8468a75b3c2c7ae83951e7d4eae05080b8a717003c00d80b8a30331a49c58ee2a2db46048b652138012484a5c7c605171d4b9e36686d125cd4ea6064828a8aeb15d42d985f8a583065496053a78dba29a215ac08d05691d36027874ca28712ac8a153a58a5e16d29d1c0a92721435e86b828a856b43dc15a53a1823205029bcc54d06ad4a0e941848aa6ef16b486552a581a20f3a4c6c3d913194a664bd92a5130d4a0e244840909810b260668062856b0b2415a928300c24e22941c25d056b0b2419786d10af203fc99d929903e2094c030936d21e60bac15a812325050ad62a6832f0b9a0d3415a529981be0b2412c82f127420d6494c85e301fe020c2bc86c7215a461c93780b50a9a0cbc36390ad0b9a0d3416382b9112614449bb84c1074a4e3294ccdcd1e3e149c94c406f80de00a40138d0085930b241b446ff80521bfa164c363065a03fc05a8083230e4de406f82270da20b24178825903e24e649b6804726c24e8c2f18c7b0de637329d1cc690de636f29b0d1f112990b2636390ad230e037c9d0926f01be4e8407f857901060d8c19e832d26761b442e680d1079e3fd49d182c903e2094c9b6916f208d0b269b0918701be096416482c7274a178c44953a59b9a3e0429292988593411c879840705660b229d1c227008e018c1298d97188e1bce01486f303ed4e866348f5d1b7a3b8c290870304a638529cfc05d26d9382e037804d0096382a9cec40508d149ae93585e50bc63df294ccc7b253237329cdc1d903ba24a29cccc4b23494e5e2d68a68a72b388413e8e52a727393c13e8e1ca667132499953918b3209ba9c7c0af00414e367bc83a11e354e2e0b68d4ca713097413082fd26d94e1e2d691a8a70b04b45274d479a8e35441ca8d36a3374c448cd42b583ea144415a90f2a67706fc99d5383929607544c053698c224da29c0c97121fa25e29bfc1f304f14df609a8188a6f73cfc78583931eb14de61848706a4df49bc1f183d9148148160649204a6ef1b34368850d0c3a102c010536d8dae1b3436a86c726d94dd62cb8384a6e71b5c36a9371813e02740e8536f87ca0f5c469536da09e0892383d07f03961c1a8a0c1bd22814dae199832d08994da69868452a6cf22441eb887ea6cb00640a0536385ee4d12964c55925914ce60df9338a48f3e4c8e75109898a491c884536181a20234081535f837e0baa961c4ab258646ba9aec64502961d663ac8672a68b1b740ea812d0c4e4d129adc14b14b10b260df81bd0d9a1b4430e82c902494d662548830a29f0bdc8a74b65a5aa19145b24ac395860d829abc2b126794d5636386d124394d4e2539204a6a3023c99a534f83e209629a6c2ff26094d2e206861ca693077c1ef84dea68f08fc61053298996441434b9328a68b0524323866ea687100c9a0c1bf08d14cfe17e916e9fdb3fb48d6533d85d60ba40ae8220a50f4a1c399533b8396040a99cc1cb0201) (q (ReplayFast.packedGroup 6 0x239434a93b125de129c479918f26ed0c4649280e2835333b41ce8f4c82e302cc25490ae81c705c407181a90b921b444a8894f128e132c061892903ae461c2d189450d2a06542ba82fd22b60c422bac9510d2a24a436e85b70622475432389428623254436e881d09661aa20b8c0e3056a22f2071c0e302e206a42e385c50d8e1b442ba8607130a1adc2f8884f10a2144418882f1141d0c462e4897907b6132c4b880c1063e15d442785c70b8a214428889870dba17c42d181db0b6e1b4413989770d2a1ac417e82b122de38cc7f08ebb028625f418893be8d63261c34a85c912f2132c4b8831f109e171c2e288510a221b742db92bf12ea0b1c15c864724c6479c8ea8199103a25fc20392988c0f0ad407188c4829f330c0728c4481c71ac430381d502e206a403780e30dba1ccc0a7801d10f24e4413c85a30fb91cce2e481f126fe21f42d185f1164a4ad41788732829f06a40b886070d6215d407185c70b8a1b1c3688511029e1d7417886b70be2283e9e092be8ebb01bc36386d10d6e168c3ae87338dba075439987dd816646a2399c6dd03aa285c9a280b309660f6c5168cdf251212d451746b7a30e06a20a7c1a90dba07542e491870b4602cc2598a7e81c715d42e385c50d8e1b4444e889f0a2228dc3ee80e305e20bdc9e08a2481c7172452380c3099606540ea8a0b063e1ccc3e0889f0b8e171444e85110da2038c0968a530c661adc52e91ad029e0fb451282b123cd1f760a18149267e289235bd34309d51ac630381d5035217242e385c5056a16dc36885750d6e1b7441a88df11d220e418f80c90996144447281950d2a498c47182fd0d611d7617e93c08d6f0ad447b46b1a2de050c0b081bb11da19143f3460782e229bc964860705e206a42e48a0f1132226c36386d10aea419c51a93c1032a282418f85c9148a132c0ea806f14464afc0a485f10e6a09e43b991288c0f06a42e48a4525920f6c53781a90b92283c44c8a450996226c0ea806f0aea419c3ae86070d621adc5048a35144606540a481bb0ed61de49e482d68ebb0bf40598cc28c0f07542db8a09063e28d451181950d2a05240dd80e30ef21f9c09683150c962944154931914b50f0e027820a82e305c44a5875d02e229a40d485c9141a4f349d385b70da2076c518898114820c6c0ca86950996498c50f82fd22b61c9c85091c882e306a43ae85c902e225444a38929128a0f7c8884171a7364f3437284c500de06a43ae85c90b8e17142db8171078603043ee82f105ee181c62592b507ca098410080651bba4b544bb87d123aa403c3d1864505164e044be8263067e3f8413c8ad10b664c32625c57f0351181e4ba86070c751f760d4939b078617242e385c50b6e1b443ee82fd265e15fc1f2826100ca42140a1916f1bba21446254ddd81821b9425580b311cd1f7618f86e5098a1f744bb897512f21a54323907d26911f76372863b0faa1f444088607279636dc515855907be1f72303d0eb142d0f0e4b8860713fd05c626285c90b8e17142db86d1148e28dc4c38a0b01860f7c9a4831b032a05c43e88a5d201e1e8c38083c30286052419f8a2508da0bf47f09295261a08042d990d68ebb0ad447893cd0352172415a939b117a1b942ec822711ee231446f82a711d2239431d84ab063e1d7406481950d2a1f446ee810521261dc49e5814517160c529e6ca67259226145379333a6660f944095333a1d628d2964c2b511e93f9e2ac8db68c0f43ac31d41a9856a0b0c964860705fa06a49d993bb1fce28ca85dc4b121753f9e15a904d03b61b7450393d127992b5e25993ce8c771b747f341a985fa076c15a904d0b6e1b8c14f93b3277627fc31d8ad7096204b40d4463b856a413437181db05fa0a7c4ff85b70c7612cc0d4c195264a06a415487271fc24ccc9db463b93fe0ad47c7806f024e18ec9e8c77909661cbc9e7c19523914b2615a82c30c0e23dc15a88f3056a231415a82fd11ca4f0c8268b29032a237c96493cd0ef21cbc46681a8a79b065434a831b0b6e1b4418a910d055209fc7f082eb276e050c26493bf8c8a4092964c2b500de413459488e51f1e049c09688eb0c761dc440e92c904f2168c46691cea5930ad48268b2904c64b2231dc6d105fa4cbc18a910d0552098c17482cd04f2085431d86330b1e1442926c5ad239d181e92682b5209a0b0c094860727664eec5198a07032a4f2c39393be8c0f076c37193bb276602cc30353cb8ece1dc466c93c984fa4432964c5ad118a23944669247a48e4432926c2b50b6e23dc16193c3209a2ca4094864705ee0c7403788f3118a239434a92c904f2168c466910b239e14a440e924d0fc617945d852c982920bdc131859904de4434009877526da1c844088177259236da094c12911c54cae332932aa78f227444f8f96941b030c0608a0ca71300e405c50a1896629a253fca4721c628aa466c4b3118901be0378277230d01be46682b50d8e01bc6d893b082eb0f6c53f406f856a41340ba806f21420b0c0ed80b124264e2401c93b3277602e436e80a3013a181c51983db0966290c87183cf07420e3c1ad8f04a49b05244158db704022054926825ca14301bc85082b51f1e23349d881e30da20c249798b25257e00e40aa937327314f1656b8a4ea787075446250a1856a413403781750586076c0589213271201949d993bb0dba) (ReplayFast.packedGroup 6 0x45ec886540581ae088aa01cfb927fa0e12309c6170c261b62a00c6550db2185c23653ff96263ee49fec0d31f614a2e94582a2a7f7152c11153f98dba4f8e34a910d1f261a9a9bec60d0c161b625b9c8af115a0194035937d12a92dc65b98b7103a1453685986ed229a4f8a9fbc64f0c9a14429fac581061609822f5c5bd07c217aa9f9ceed1dee109c76753f18cba449c60a82ff225d4fbe3288684a7db19449f5c3491ff6072c1e953e98dda17f29f2c6e727c94f9e1a4918ca7cb077c1f484de80eb1944235407380ea000403953e3819e3f8a9e2c6eb09c539c69ee89d09b134f144754d699ce2362412282391ad14f862c98388a7bf154436c53dd93620a7c46853db8dd613a29ecd1d3004241cc02a82969beb08a411e8df4a77f17048ea450d8a1a143c8e680209a5334a473e8eb30866348a738ce71277e35fa752cea51cfe10a46924ea39cfa3a8c2148d22985f30d41cc8c2ea7af1b3436185f697931b3436185fa966f2cdc5e453d583c64f4e3758fba8afb15f437485fca7a3149c214810f23d54f3e29485010b22409c2c15219a43207da2f3c9d5137e1b7c8e7447586de16f436f85ad09361a4c2f388010efa1ea423a93cd83660f0266dc32f19b54f2e147933ea7931b9c3708a6ca5334a644e753c388662ada8c2c29f2309153e2cc854e9ba7149c6e950a78b46429a9d3c6e5274d4f060ed93c2a66f195499b516f8cae45ba16ac2f705a94bee32a92faa1fb170487e534d8dd642b294ac657269944be32e9294982b155460a510f82b6443a1fcc32b07f1379e1f3912e9b13379c1158d88a77f08bc6ed4cdb8a9a1442665cccb1993336c1d083a9071e33229c1c5d506624e0c9ba53a3871e3b229cdcf1b19ce0e5c7a35391875a0e7c661538588f6067a784c5970701336e66d839107463c2266dccd30716336a9c1c01b207d4e067859377875a33729a4cdbd1c2a08bc7ad534599ba3cfc1cb8f0aa687360c55b8e7894973614754822f1bc51256526897b092a292a714cd851c523ab469087f11d1d4cfe02a8c5ea66b1b34368846d1eeb07142434c9799320e2c64b4d679eea10a46b35277874e0eb473c4d11a4ee0f8c6884d29a66a34a42168d1ca66b10c42178e829e5b079479653339de608d46f85319943e0bcc4a552ab94420bcc4a64a5b8dce296a602cc05255548f64b184af139148ee09f80449c471b9c91e84dc8a9f153c91d4d0d9a1a388a982cc39048e362a7fece191ffa31ba6b9c3a9071e335a698ca6705ea287a5f0cbe118253096292870297c3302c1d68be0980b35cc6128c049a5b08fc3794d2b9a5634c42138d2ca5ab07840c45057903e39b27c3c10f0852415a777c51b1f0d319e631838b0742319a6e9c51f0a32374a76ac51b0a42149c7944ecd8716384a62fc54f044131566e183951b6530fe1178b3e9807300c21984291ddd300e76a842b1d992fe63018605187d2fd662a8bf517f2109c6014c5598aa10cc2148c7498ab317c2158c54a59339ec75684331a414b0601f843f274130de61b8245180d18b6301862ca57f30cc6f1822d1b094aae6198ea90476378a941c2b925054a7e14e8940a533299414e8a04a5070bbc1875241986636141238ea8a447311c6cb822d1be147766348dbd045a38528d6c30f05724b428d3c5cd1fea4a928bbcd0102da365a801c3c5200544a669d816d1d9d435e7c084271ed9202601a84331011377e026804b1bbd186e30d9240a15f00cc5fa50ab8a3e415a853c51f1b5d42867558e9721270e3c747507d98663a247568d851cda34840269222a0c70c6c9944e77871e0e8473b4fa583b24b027c7d177223d286617b8a1895bb04b456e4ebba7364e0a6aac5210e0534f66aa84271a7937764a693851305312e6588e7b072e3a3a55dc10d15752e8e7538e7b07263a3a5c6d2ab16ef429c2f44b4b9cda3aa43348eac9633045c0a04a7f8dce42aa252c12d0949296e5bb84d8946f4e8430e4a2385fa4cbc5a540fd837e072c07e44598c8a1162507c32f065a0d9a506c267016a09e2412c695032a1f62239c693032e127c23947d9904a1aa23bbc08d04b11d7614782588eb71e743e9474d90263e948864733a08612f2189c19b25050c462a1874c81c70acc166406f81c601bc0f183038d8e3eea15ac407098101be03782b50be20c4215ac2b501c601bc18986d106064cbc7c7930523ba2492189c2b506264ec22bac54d253d0c4e15a80e30da20c241898559011e4cd412c936d00c2449c831431386124afa145c1c5039602bc0a9426f8dae1b542cc826f274602940e8406f81c601bc36b86d5061209e42cc826f2746029414581e303a205549cf808f04b10a2e03782792746485c13180e306120ad42db86d10aea1ccc3ec85c90eba1b74507831b0d2a0c4c4c08a0d140a290488684cb0eee1dcc3ad87f30516191c1008b19143d0c4e36e86cd098a0c4c3e88a23091a12ac249848912fd288e0ef83e509b90c4e34a86dd0b6e1b443b891d5221a0c4c32382a921d225d2507c6dd0b9216dc5158977146227fc06183df03ae12ac26e87d1201e0a2c100857f04b51f669d893bb09562e3488681950ef21f64397881301d22e8a3aeca6726662612399ca6f14d21b944c38a37032a05c61f281df02e11ade0ec910d0d6312ac37091a68aeb461c2ba4607873a473a2bac2b511ee))))) (q (q (q (ReplayFast.packedGroup 6 0x130c26484c5066622141b18acd115a2a242048407208e0f341e9837b090211dc0e081cf228e115a442c333068645a453e809b0a2613242628349069a0d2c4568a89080e411c28883791f6a3eb450881c10396034406a9323153626648c28b1b15320d742bf89e716e62b1c1c58ac0868745a453e851309921314196888506862bdc1a4834d115a2a24204840706760084823837b01aa3eb257bc32d0992131456688ad15121024203833b0876411c5a183d306f62bda566c40d080222ac8164343910a026c5e984cb09922c7c5e38359159a2edc1a18b92963f0d7c5e34885963e2f4c2898a7d22d22d4c196809b178e0d641e692a5079e1b4499181cb1ff645a42e484c9098a2212991c4c9098a20fc4878349081a40b258fcbd30a2629f48b48b53160a423458f4b53883e0cf40218b53178211dc582cb0508562eda973c04306794a1e1ac8bc6a42b066c010520d96fe109c2168bb708ee2f028e0c30d031945a626584c514810dfe20092fb232e119c3658659038a3e64288837f091540b682383cd07a60de40e594090a213cb60e281cb205a122a55ed1c108d12a8ea0f8b7e952f071c1e3848a94fb132c26384c9098a2a8c7968a9714fa2af48acc46708ca072c36883d29e5b3cb459c5021a7a619449a04f2d8996131c51f8f2d15464cc2796caa30d8a3eec0df84670692132c5d3c4c7147d2a8e26484c71546295259cc4c9098e2952551caa30996131c59c8349147d2ce626584c716723eec36286c7174e11aa59cc4cb098e06fc0e0846b0da22ce25d3c1cb16730f4c51f4b2f869617441e94aa3898a131c45a84cb14fa132454b83330a262af48ba918d144e284c5d38a8f080a4c8c1e683d30396034405380d928123fec48b83870042089436283e70b260cec55185f50afe27b41018b2f07422ce25d3c4c5098e132c53e8abd231a284c2648a9722ea289c5e98ba715460f9c48b80d107a61b448d3846b01fa4e7c04689ed04062cd25d3c4cb098e131453e84c9152e17249f68aa50c4e2a9a5d2c3cd079e1b445d0c1cb08d92e7626484c51532132426292a507ce243a5a1c3cd079e1b348ac4b1f89061214366916887f7132c26483fa96372e9c1c58b84961f24141f38a8a95ff0e3c5c44ae9873e109c1d1838b08662e945748aff25822e72580d2e707992b5634c869b0a2128762e48fac92ab13242628a56910b0f9c54c47598662131c264875905e20be417b888514aa28744e5837922de288c32d85108eb31afc0d881b90d6a1d623c8c0d107a50fee5388a790c4e29ea1a1c04d07f61e441a147b5922a189c48947b181560e1a3d6c6d1078a11b23d5c00f003e050228bc00b26c90fae2a386550a21026e04d83a116fe0fac1d28bc087d7145c04d85df0a262f4c26584c5071e2edc5d0908d160a10ac1fd87b10f560fac1d480df15da1e5e02094308f1f13cc315451781360e842898b7f074a0ea45e08aed0876321a04dc517179a1ed404d914915d9026e5e9809b0876107c4aa8bb707f60d6c3db8b011599026e56a803d06b62bb45c9920d0f1e1eb43cb82751686026c5d080a3284e507257bc0d900412b56196855917a613242628bc115da2b34020836915aa0e345d0921501462c4c2048401069a008445684e503ca02e256ac41f161e2eda3dac5170f6a144c5e9803d067a0d6c20f83a7178210ec4aacb9315aa2eda3dac5170a261ed484683a717811ed628b8bd3074e255420f8acd17822c7c21d8ae70f6a2eda4aac517179a2c6c1d380b10a262f4c19e800b0722255457b80e715992bde26484c515ee0d245448f2d120925561c8800b159a039c4aa8af796262e824aacacd016213242628349250e243c8108955133204b457b8083048e279a943cf2d0992232448a86bb036a06c435a84c90c4e244c9ea88c1025a1f625a9c43116092c8e2c98510963715641b44b0f87f61edc580d287163d1ed63da83fa95ab48343c883fa8a2f2dfc5e68bd30a2e0e2c5d083a3073e2bb40518b0f15aa10cc28b838b1742028c58785931782482c5808b1b16a600fc05c80df28512b56a088ad5164550462c9920b15aa2c6a587c51709961314213942507f6008c01b87b1161e1eac2f2941a8137132c263809b0b1a0dda55ec4cb098e13242628a97069229f2289cabd0a2650aa9f7c6e927dd2d5e37593ee8a27144ca09942f16ae177c0208b1f0482504426584c507d60e3c06f8ba12863028c05c542f8a622f325aec5e516b950b61d48aeca8272c7c576853128260ea45ae542b957a14b45e35413899613142f2877f01d2504aa14c4cb098a179412083eb282350440fc4abd96fe2af41cf8bc0a84f17945ab4abd963e2f4c1d1838b0a2600dca1284fb09f22b542198aed157a2c0657f920b16012af620f842d17822edc55e8ba0a84b109c19b909b07f7131c264860307f5508e0518020a8430284010541f87422f32a0ec4cb098a506e1f580df0171506604e80a31f59483626584c92419505e08c8020a82b1bb4271541387d650463d68740a81f182415552878e8e2b9a89cd2ad22721172273c6eb09cd042e37384dc8213042c084810d250d503619086530db143d62d890f496c7076c0358b62961702b4585540b83c613927c6cf8d0449292e70f8a4aa81319642355407866610148395163832a44348b191c8a3cb14948f2517b832a) (ReplayFast.packedGroup 6 0x1d6626186d90c03070c7dd45f58136107c1a186610a2618f4305860f0c1a180480e84c7098613242fa86d900da2ac4556811107fe1edc3b282ab05a20b1c55745f58d7e22cc04d841f06861984289863d0c1e18340dc84c90b923eec85681bd037e078c24583c50cde15642fa812d0eb117d64ab83e71181144e04d852f0a563ffc0dc84c90a26267c4cd85ad16ba2f62289c6bf1b6222cc452809b0a5e14ac7ff8533037213242fa8a9f0a262f322fac09b0a5e14cc30f86bb036a06c435a87b508ee21d435d81b503621ad426489570b5a17d497248b383722ce2452c09b0a5e2292458c41f098121562d68bcc86870d0c35fc1b912a917d65de842917110d0e0dc809b0c3e1aec0da81b10d6a13246d88fbb09c642b40e081c3068612346d881b90136187c35d81b50d6a132445885f5125623048b091c88beb06e404d86bb036a06c435a84c90d7e215446483e71336172480a857b0c6217d2458c09b09861324459891507ce2a7c2e490150af64df42facfad069620f42fa46bf8c3e21d21a1c959133a21d455041b9868607040e588b103723eec26384c5154a11163288ffa83731314263809b068622c451c834901b6284c0688917039e07040e384c3037241b48ac91751f1a289c2228b35237e080c04789ec8cdf0d848f083688373107c04d861f0d7e131c0d881b90d6a13144ad8a7d144e0bdc337812d134129f630f8ad10c363f8417882fd1f8601ac4f64a798a5e14ac2fa4a39a25a0d0a4ccc3a315e522c61a188b1121e266448883cd08ee28e253bc5330a560d8251cc41f13cd2846198809b115e40b24f3c09b17820e7c1d38b7f15da14cc83a499991620d0c487915912231b2c2308a96921f073c0e584c30db20d24236847f079922c61a181cb0da20f2c23548af907a2296299886d90da2292456c8d707ce27c2452cb8107422f5a43ac4b122c242ea436c39f074a2e2241fc52b0c790d562e8835507a50d0e04d8343107620fc307884b8692456241fc6d1083e0d2495c483d866214bc5914343868620ee1a483d28687026c1a185330a561ed41e283608a270e842ef8b848687026c289860f0da24c442e685d1068614423dac09b0a5e14cc340c90f17560e2c5c445138da2456423483c51e590d0e2e485cd0ba21b4420f800f03e24c3c19e8343215a3eec9c581bf221611ac1e28cca868707c42ea85c90ba21b4404d84c5117221b443a83e7069245741b0883f06c6212c046868110c20bcc1018b2c81372f4c2898a7d0686026c3da8fbb0382229441d88b1217920ee45283430f6a3eec0e181c1037e29f427184b5215a026c28984c3115a20f441d83d1115e1b4482388fb881a11a2457cad50db23eb432a83790a2122b645283430f6a3eec0e08a7d09c612d404d83e7149e0d2480a48a5868629f43da84e3096a132c51d83430f6a3eec0df809b17a6132c452807511f6291a452c8af17a6144c53e83430f6a138c4cc8fbb038606fc0de809b0996130c19788ad1c0a229456a848b081a118448848a5914a189c45348ad86861ed47dd81c314fa138c04d84c30ca240849f7847906b23f544564911a0ce1b62457c3430f6a3eec0e181bf14fa138c856809b0a262f4c26584c3115e194403a8685204211e436c910b06b222b65e9851314fa0d0c3da84e313323eec0f188ac915f22bc1f38910933311dc906908d1609244e1f388f88f6b29f41a1809b0d8a1f643da84cb1476132c3da8a4717a60d0c37587b511f5244654386271509243e1c783a116f523ee2658627148922be481862712011f6625a9043037e13923dac09b07f71b1c36293ea87a3140c28283552059026e1a18513099613241e8809b0d8e1bac3768a7915422a741f385ad121e244a04dc34314fa2f4c35d84cb036a06c435a84c909c642b47dd848d096a078c04d8a7107f629ec47d898b12a60f9c0968a770fb215ec2d18b1481370d0c53e84e3096a42b41e884c901362a3448283e7151617242bd85fc81370d0c7dd81e3038229f404d851317a61ed49068fad0b9a17242da88ad95d22bfc5bd47b596a62f1c1ac83ce87a30d0c53e851317a6132c26488ad115e189c1e88fbb038229ec4588fac87a32f4c4578627115a0d0c53e8513099613243768a7b0f6a0f44458cb53241922be1a18a7d099613244578a71096a138c27286ed03ca29dc1f388fa915f22b41a18a7d0a2622bc25a936b09c613948b586ed037a07040f2837923f23fbc1e984c912220f9c45890d09223132448a8911119216b42598bd6921f0f448fc8bcc915f132452448ad8cc20d0c53e8bd309921b1c27190ad096a0fec2e48b0f0f6b198431387b5110b0f9c54f4343a2d20d0c1a48954868745a45e98a7d0686221490683cd079e1b442e481cb1ff62e72442c34322d229f428984c9098a2214457832f06920d341a588ad15122b542268453152e12340938a9b1332243c1bd813f2325243e26484c5115a06c47d68a390da2411c96b9324915f22148b48a7d099213148ac8a89115e0dec90f48af94fa144c8b4834306c20d8c26284c922b222bc456845313ce1a644cc8a9b007646345088ac107a640543688a990c3a0f9c08b914b121d2b0601d84c9098a22b445780d101b2243c09a9185012215fc54c49e78076411c1e683d306f20dec06880d90a2204d42b78090910b0d0c8b48a7d0a26)) (q (ReplayFast.packedGroup 6 0xcc51c8b7d00da28f41398b4116aa0254114827d09de013c0258b9106b62b2a51eca55179628f413c4a55963a2c0c0198a3916fa01b40e781c304e201045a0827716aa2f2c114827d25fe162c39e87511f3e09940018093225602e45e2835f020528e651c83a3175d28e651c8bcb04ee2baa51ec27115d60c8c90b839d173d081e08281eb0c0a04343ef86f1040e2e2a51cc3a1175d289e26891229427447415b4a11a21a3e4c4c5473b8dbe1cea4f3c4fb0b69267e22b922508a526760cd84090909266e22387378a660cf20d7d1f112bd03de01d941681e303c40d780f68d4b0c740a487368c4b37242188dce8b5318942d486a48873422c21c87bb0fa5266632b82b105dd263e11b823b0ce5262e36f924c92b70fa45bb902e92b3194c34649558dce4f941f48b3c92a7300c695492b9d0632e41d18e9e922b0e9c1d28cd292230444a07490f8a3607e2482c905213236ca482c3910746368a464c8c907460ebc7b248c99e520ea478748c78da24cfc17648c18b260e1a45bc3a3072e2e6a45ac8b5197a330c1c58cc0916b3fdc76583911d9122ce17b8a1b0c4e2892457c3a11f151426284937e9157118c0e848a987460ebc6e148a79eb60e8c67448a58a52228e42485b4914314642918f7e910b3b3c77684291a5d21b680983a90742333242ac84b10a735cc79f839d19b9212e7ae8ceb07223d2a424c50109f2160a41dcf5f084e3d4a3f5c50509fe160a284c50b09fe16d227ec50909fa16d23eccfd11f291ede8ba8c15225d1ed619186ed0b961b623d6c32102b24a743b2c65305d51d6615782e68e97023c0c642098e9608223a7c53f0ac51afe6ae8f1f08523db211cc53f05a208e42b287e91f3e04141058005055518b62928bb90c59042e1f1810a8d771b8459346b5804a3bdc776842708563b3c8468d2e8d03043c215860307f918f629891f889e3010405c44ef89e213bc276860b8e9e0992278c1fb098a1cf4278875104c9138628d824715ce446457244c58fd607ea261c515048212062f0928a887b194423243d18c6a18bc28841b9a0ce17f20dac1d9216906c61608fe08137131404d81b1036a06e429984e509c606f437587590c1e110431e41b98372132c2648a3d013606c429984c5036a12d419e800b03720f447dd86bf0d8a1b0c283860f070a2af21e8c1b1013614cc26281b5096a0cf4007800b23fe0cb40dc84c3037a06fc0e184e11c0a120456a8b130916183c56485110ca2163c36c41b1836206d626581b9174d06c60d8809b0a5e13e40dc87b520020f420d8c4c5013606c428186bf037e38140dc84cb099228f20d8c1b9099613240d88a3d0136182c26287d90136182c307860d0a0e13140dc902108d207140df84eb0916400437e83d0836313140dc809b0c3e1aec26581b503621ad426486bf03c61d9421e88a3114e214c424840110ea228221ec4c90d6a06c40da84cb0d76026c0dc84c50eca0ccc35f81bd15aa144434084b5087a21b2340c4c90d6a06c40da84cb0d76026c0dc84c50eca1afc0f181c30c3e130c31e86eb09c611dc3d686810b1e1b643288a7114f621d44a947ad898a1bac0f281c30372132c26184c91316231c32883e70db217144c747658d7e078c0de861f0eb212d431e902114e229ec4a9887513151d6624386c309c51afe27293d3096a18f2353c36b007233222fac4c1090d0f461e88999171106760ce92148a2700e4a1144c5837245a21e8c3a907a11206a168bcc887b2b5441e848887a30e845714343a2ca1a9a0dcc1b907f60d0a1e4c6e90c790d0e4aa83c903721bb4361809b068612d48b584e506f206f49d28487088221b21a1c1b90dda1bac1a1809b0c7a14cc04d86fd15450f2659c83fb03710d560f284e486870d5426384c9068629521aac09b0c1e06e436386c307920d544f3863301350d5604d863306aa13021e4c3cd152e3eb21aac343037213ec28386c709921bb42da835507a603441e4885514b10f26442891486ab06e437683430a0e13ec2da84c9179a29642ef928707422dfa1a1c1b90136183c36386c506922e841e941b9813617d40dc860f06860d245d241b98bea026c0dc85330a5644ca1a1c3c906aa0d0c2fa41b98bea0f2421e85130372130c26283d111561004425443d86660cc41978b0087a3411c1e8902d15aa14441bc8fad039e244436c43c986aa17d428981b90136131c262843d151d0d562fa83490bea026c1aa860f22b10d562638513098a0d5445b88b50bea06e45478481208e0f4c0e583c901364564a048441107a21b2240ca7701350f2628984c5098e0d5445a88b70bea026c3da83c9174a0f34307904687930d242fa43558bea0d541a48b4286ab17d428981b90136130c2628355038e073c1e483c726fa243c3658659090e10044558a1086ab17d41aa86cd10750d562fa83550662144c0dc809b0986131435f834907a64cd42008481115622bc30046bf8c1e121c0e281c90f5a4df2300cad50a220de424445f592aa144e27185130bea12d459c45f58a2606e426485f515160f9c85689048beb026c2e484c90372144c45484c30bea18049be45f58b9229e431e84eb0af607047ff866f1f5a0d2c41e45139f7606fc0e090b8887b10f4425434388ee212a0dcc09b083e0d0c33085130c7a182c30686bf037213242fa87590b92266c1f390ad1191) (q (ReplayFast.packedGroup 6 0x2e445580db244e194c9cc48aba0e21944234840f0706332a2fac25b11560354838419b8d16096c1008b3703ce2c9481d8a9916ba48a419780210f5a04749138667033617d254cc25b24ce3eb483888ab0172332a455c1e704b62a644554b5d81462dca455c68b04b613041008b37245240ec1a4930916ba332c1c080ab014e22ac2434a998d16080459b81e715321a34363837d20e22d746658b73815a09e21bec0d506f92a662aa86d10ca619449138ff115312dc631886370a212d9e76a8dd31b5a14546d54b5da452483c9b88b5582c2489a5a9cebd1f6218dc82c4b439b9619a46e74b41a4923df2558cee315623b3a59ec6c508d12ce64e98a6b054223d259ac1c103152cb68b88fb8964f0a5c7d986d1206e4de23b1c7631f692c8e15089c8963f0c8c06980ab03a122e608e88b902012c761788301269a26ec94c814903ba192e3258b8302ed2c6e2028452962b35742198f80961b33942138cec90df0aac4fb44ff89fe21bc28c8aff06ba49ac5868dbd161f2a8401b8b06961b0d7493584ff10de146457f83a11b9a4b3c7104b058aa219441ab48c987163d2a3bfc37322321dfa437c86f06b63c7a45cc1f300ae0cbc01c942090df21bc1ad88b903e636944648b01871e368a45ccaff09fe178445c85150a7e158c3f487511f3e000c1ad8e3c800709f42c5912b00060992464c35b1b4a015c1978513247122e61ad8dfe90df13fc2f0851515fe0d6c0fc873f1f46158c29f8dfe90830ea465044ff86b60d74464835b06ba015c1978039160a00840f985f910de0a4c14892610d8e07047dd84ff1e1e3ca42f1884107ca22e227fc50f09fe4e0c580486f90de3df41d08f5a90df07cc2fc8f0f1c023ca471f85e304fa21ba582c0a316072c047878af795ee3ca2580cb0115ee0e2c7a84b019eca0e547a148c9919233d44648b0119c12bde1d08af695372a6c7ad4b0191920e846684aff86ba292a57bc38f1e0d2bce23b84bc95db0cbc14990a30522232c3689379114e41ca575ca01053a293a574c6e903712b96500829b11d52b8e37493550bf92b3626084bd08ee114a565d19909812b1e18984bc95830f6c52047e18a461f82465c50711952af6197834f25f11e2e40d8a07053623ca3a7c3db13b10aae3a782ab0f163b8c558c3a11de91e2e3a782ab04ee1e2a54fc0d101960e12545cb2b015d229e197834f02b611a4208851090c709046fa474f85560d6c1ae8a9f151e107c3a788630cc2229c436866915620e8c5454ab199da1bf46754a8b8cc2385c37e8f5c90c71d3c1558a9f047a2a2c55e808f0116218c5584abd953e08f415580370a4e07ec3a0876115162af406f82a6957b00e4155835d00ae02445928ab180ae0cbc3e1851304ee2a7479f83a11e952a761c583951eb91d3e54f823d055600dc29381fb0e7e3e8c5478a8b06ba198402b832f0bf21d3c0448b2504b6155455185fd0d861bb413b8a8f083e2af425b8ab1072f0e5c54e4abd95663d641d18ce695670e7c9bb4ab1883e06742fa8477114e19a45578f7b073e385a557c60f10792a8e2e5806e8e9f0d742fc8527047a0d6c02b832f15461d3c0f88555155e3f8415890f4955f3054556d071154b09cc851474fa25e29e42fe86c505d2107c20c82c1057e37f4685874f1acd2a8e1ae8f950cc2207c04592f7139e2a841f288d095433d6c3a78e14953f0aac6de8a9f0742373254fcdbd074609dc64d439787160e5c66e4a9d9e7e0e8c66b4a9b81d233a254cc26d1f612a5e36286d10bf90aae1ad835d1e3a0d6c767835b0556369a1bec37d1f590aae545835b0cd23c8478582c11d7e146c3348f21049607e439e87410e7e04143b08fa306e613cc29f8dff152e0aac08682cb1a752a5e167922704f60a8a547c23d06e3149c1b84a8d982a3e548518fe120e12a2e1ad835d151e49ac2ec8a8d15122a2c54b85e51e3a149c01b839f071607ec7bb8f490e8a164c90587871ed60cdc21393a51efd2a5e546926b0bb219847ad8f0b1c2e156c5cc80370e8a1e1c54b833695172a3493585d90cc22a2c7858e17156e2a5e20f86fc951f3b8c2f28ef2951b36f42f28dca9517179467483a31e392a26125823d1b9529f60a592bb237129ee27586ed037e06e42fe933714f317249bc4a778dd619443464a71819e0a5a52ac0d1143928f6328846888eb0f6423a4a3982aa49ca4fec65d25a1186e23b861a919709a459847d98fb241c2459c3870cce2c32367c59b08fa0e1a333cb0b21460e0a331c2230fee01647d8462d88ee106a277c1d70166445224fc49f25110c66123929683fb07f44ea420b9eee17847bc41fd854223da0e4d3bb119505ae0e4820b16ce47f4367816b090e2efc0e186c909d22ed403681cd039e0c8436982c1057e0ae458e8bd1160611445b886890a4a00cc211810f045618b48f58fa7093e12ac4598aa482d7082c5b391fd176a2acc03681cd039e070c0e48321064613bc5e88603057e0ae458e8b0316e21494019842b021e08ac0fd862d23d63e9c3a1816702d607f43fa83fd0c561a4c0cb86670cc60bdc4fe831916a913be1058b6714722df41908611056e00344cd420b963a01b40e181c9039a073c27782c516e208ac16882cb17a2149451c8b7d008607e439e8f9f020a2e2c002811104162ed429f844327422f141af818e89df29545758b1d1606) (ReplayFast.packedGroup 6 0x469454b8b388977015c2aa8f95182a12940f8819b06ba0cbc00580d301224a5417f83c9055614bc34581f1252a43d459c43c9a07e14442ca8fb0878f015c25280910046002c7b98c1503360d6c1ae8819154a30542e585fd0fb20f24838827b0aaa0cbc4f1840d27c212ec1e38d4d19160e9c6ac43c789760f1c31290691192146c94549e383e243d21e4c52f0c1e0f2240cc4a51ee613464798ddd1a9a03a464544a580ae15540f8819b06b60d74197808b010a023460a80cf103248cc99c810103ca2a64010915f04ce1b442e585d5015e1f648388aaf154205042688af7094a232452744a593e2278c49d84a512d52bde3ec84d115ee3d642f28cef07463c8a57bc7d909a24e042f29069158b0f6451d4aa1a0862caa54cc19b011a305454c8273216d2a6600c808d182a033c40c810103ca0cbc02b81f10336130c13d86d10b960a3c2ea87d920e203dc20788a727c214bc9378a299ebe353479f8dbd0fe2392240cc08d1f2a30540f88057065e43cc0ac8818919341a412088b98c4a3402268c4770975130e2c78595216d0f1e24a939a83931b8425592468337015c19783c70392130c04288b90392130c067808d0116066c1e3835b06ba015c2689171247e0a5c9bc82690da2048c453830f10df18dc29a44d1833615545cb830100ae40ac261808d24aa40640e484d1019e0c8c1e3835d0bf20d6c1978819246604043538279024a079413482c70a6a1bbc30985109033015c2aa902b0032033c046832301f6406c08e88b30fdf3ed43ec46a7851e09e2268c2c50335130e1ae926b03360b1402b84d115fe15540cd8b97044e130c1ad835d0fde1a9c17f80908fdf2bfc11383c700ae0cbc3f790710fb23ee413c8513081e40423f7c1c906ba17e4851826311e628cc536898309ff12cc8b144d183360d742fc84d104a22742268c4c303920d741ad8b6709fe006426881af0fd317d46d6838b1b7117d61d08b0089a300640d784d10bea0e841c78df91a6a14fc0198bda8beb232470185f51a8113462688af6835f45c49ba81ae89a30e847be44c3839209ec0cd835d0986089c12884ff24d61342325cf5b161e37ec69b85f58a7e00cc56244d186b60d745b384d11b861f0c91b44d195421fa43f78f9f0e8e07ec00080371bf644ac78744c386ba17d40cd805709860034048817d030a006426881c9064608042aa881904f209a414693cb203604743ec83871f59130e26881c904f60d7402b864b0122008c7ae8dbd09863d6a325c1c9078e015c19780870042099c13c44d18336015c01c809110de155417f8b96860b276c1ef89f083930d74935819b15322bfc1ae85f90392023c0458e708393066c54c8aff06ba17e44e8835d0bf20234161835d0bf202345a9864b060a066c54c84ff00320bc402b806502524edc0a4834901ba07240f393b102b613440b58177203604743908a3d0faa413426d905524b1072602b808d03362a6427f801906ba17e432593b7069203740ad8305025205245a982f106b601940b581770e3e1d9c514904d05aa0aa459b81bd03922cf46c48405026e049259ec12d058a35746a683a11a752cde0ad84d1023a2cf47dd4a298616066a325c19b06160234182819b05e20d742fc833f00ca0b0c0a58b5314fa192c514430583362a6427f82f106ba17e419f806502462cdc0468305276e41341618a7d16a7076c4794b3783362a6457f835d0bf22742091c9fd02463f4254cc2511829283627284e303821b1c7d848b9941a0082437c35d0be906be7dc8292833722e40cd835d0bf20d6c0d7926b15622a2443748ab85562ce20d7c08f115608340cd835d0bf20d6c93581ae915702340cd835d0bf20aac82641af855606bc558426d9b4e371c2148d0083370d74345826d1172080459b85552452499c81d819b27a61bac0e0868d26fa50343288b53244d09b61ae868b1172080459b926720760f1c60a8f95281a1bac455803904f20a3413648ab917230541ae926700ae2a6404880cf0d16080459b903b1f2a503437588aa95330d7434588b904022cdc933903b1f2a50343758c150aaa0f1c02b832f010e28e4183915f022e062c0e0826c91730d7412d85f491570f1c136444f880a113a1e3c1f1003e13fa136c19b04da22ac2aa83c691570d740cd85f595fe17e493589d0889f056c51e43c786ba499c345832f182a3ec42cf8b7084db0d7481d92670336015c7d6844f20560d5c13686510b421a3436483c704d230521e3c35d0bf20d6c57f84ff052e39c40ad8469078e0472227cfad06ba17e41ad855515fe34449d6426d86ba499c7d685f900ae40ac1ab86510d1a1b241368fb1182a2bfc27f82791ce2056c07d93ae84db0d7402b92671f5a0d5c328868d0d9240ac2fc835b04da2bfc27f829702b639c423488b9078f03ec665426d80ae0d5c1ae868b1f2a1f647f086372619066e1ae926720761a2c197808f011a2c9412d81e7040248a42aa8b3703360f441e3837d20e2113c1368fb10b42489c05591a284db48a4054826d16aa0742227c0a5014e16821e3c35d04b615543458b25065e066c1e8808f011a02241ad805700421a2c1008b372452079c933903b01720f1c08987ad023a489c2278fb10b3e2b1a1e3c1cb078e41c4328939c878f0f1c665419b86ba096c592808d0112023c1ad8057065e066c0e585f50042)))) (q (q (ReplayFast.packedGroup 6 0x226a439c33310a2453444890b304c6227c439874d10f121ce199914d07aa4d9a432c6e310c9219e38987d709b9219606183e10b7a0a842af909e90bf0b8411148598162444a423c1df14fd202e1ca8f408f4b1b8c2af8b628bdf33cc64080e51d650cce19985cb10b111b686287a510150cce43c885f11222164a0a885f112220e442c889f0666076c4234333891a0c6c1ea887f0186132c197833106661a54428819510c61c9c3b887c70e0244140a1888b0bde122c365846d110e052c423d2f7108d217e41c83d510fe0f6c0ef885f091a21e444f86e109ba1f4c394885110c702cc8894861865e0ccc323864510e62b44443485f87aa21fc41c83db003a004442880b92599216641c8859112e227c36f85ad1072214425980b321c621e242cc1d710a1210e0598b9487ab1754197833101b60f5240ccf691e36109c7bd473382ae119a36ac5c907991aee06d8fae8c970f8c2d68a5a8c4b3e548b845e7a1360ff223fc5e30e9911c636c847f08e1134639984c0894314bc1e4449f8c6e1a2a238c613083511567858f5f086635321dfc0a904f10d3e24884a909422642183c4ab03b2432a155c6eb0d19066e431927f2665048623f845481a70d7406981210dd217f4368925d24cd04861838aff01a60aac42d819b06ba015c1df8933010e04848b88b0505260d3c5764121860e034c57f82ab077e24cc043805706ba0cbc0f9826702a60084090813308e104861918057164e0a5c09086d524ce06140e8447183823f2a1dfc05701a60c1c15583bf03360d740b28091001e127c36886c70b1e1a14297863119b50efe0cd835d019e130c14b92b10c490d3e36392de8557034c1838aff1ce24d3494c89d50dc2022c49981dd0336168c1ae8065067e258c25589d1136216fc1558b1d13960d244e383dd24090aae738934d2532258c4ea84ab03ba1a2c30f86ba8247163c2c886d881a70c1c57f80d313a2066c15585b302450aae1a7913f060e41bc0458aff0336168c1ad833f03e62194430884310b2219c37281dd094e4e4c26892d910be187c52a8acd058a0aaa091c34f227e0c1c57f89cf069e0c1c0458aff12660efc372834f060e41bc2388aff06b60cfc0ee8123137212ec26d84d10faa277c3e08349237227aa25dcab327020e9c6664123894e0c1c57f834f08e248cc19f81dd09b61f543e091b90bce1b9483780850116066c1ad8057065e192c4558819065e12ec09185930b2a4e3a455c0cb23662c4c0918397103e0c3c767464b936613444eb45e78692272a1dfc34f227e0c1c837808501162bfc1ae833f13e624f44fd89b703ba1b8425384d113ba0d2452a83bf015a0dec25e939289a303242e092e0877f27cc370893d03ba015c032832f13d229e40a5908b0bfa1f543628721233e0bc48d2881e869f015c1ae834f001e0d6c0cd830715fe034c238803b13a216cc26888d1077e273a268c32f14f613ac37681bf0bfa138c0dc86d114f223ec25f43bf89a20f9454d851b0c950d3e069830715fe066c02b8091069e0efc4f881e31ce23eec363849f84e60a4a1dfc30715fe034c1a788d908e20efc66e80b312d50efe1838aff01a60d3c46c83df13b645c4738434f88e20c1c57f89d311a2066c02b8091060e2bfc24f834f04e63ef21a7c6e503be066c1838aff06b6019419f832f069e216c4ea83e5094e0efc26e89c70faa0d2c3e090f50bce26cc32290ed252a26b22f3c6e503be0f9406088e70166258a1dfc1df01861b9425384dd0fa21e8c1df836d26890d3e37281df067e0d249b7834f10be216443380c30b824d4a1a7c349069e0cbc87a8655206e10345959344893f4bdc4e7447184ee066a069c19b060e179c57f88c910b611c4069827504ce0d6c8b881af0cea4d12069c057093e45c419782910526034c36893790246008404391ac88e323242f388ab061e05f40c28183010e0c1c57f819b00ae216c0fe9171067e0cbc13982b905220a4c0e380d320e61b1c3669379035e04947dd90f107da11c2455c5d91156232618385e7033609cc91f45e78bb20c1c57f8065067e39c44e9808b1266232415582f10bce29f44e582b913f923262ec830715fe39c404589d310330c3c155467587ce0f644694625a2e2015c197808524c248fc0678267052e008436888a726f1179e0ea896289770d3c252c65d261d127e8b8912f26f20d5c14b855122a511c623888d111de23a41b783d908ea09046d944718542271c4e690230d26126c1b787a508e10f1e49982a111790c1e25d8f9503e2015c19783c7010e0bfc18382e523490f1e7ca85e71fa2118c24f8c150b960d742fe86ed0bb2015c2528091007215540f8819b065e0f1c99b90f48bcf3054556819a89a349946de449f833609cc2528057012200e47b98f95182a066c1ad835d214641c424f82ab1fc22ce4160868a893f305485187d920e2118c7ca8301058e2ce424f848d08ae134440c81fc893f19742d185e70cea410c382849e8bcf168c19f81fd0c4a179c41187a911a2408c4e346258dc619742d182a1118a22f447281d5104a04b447590430c49206691e82a1119919d652789d10cea189c536449f893e07f431285e710461df44e689bf220a271a312c2a10abe23a423a88ee893f25349e088f314da260c52f80b3093d0c1e25d8f95094a07c41ae8057065e021c17f83070556) (ReplayFast.packedGroup 6 0x18dc31885108e7730548ba401f90ee213c9c5889d106a1cec00f8869053603040f880b315ae427464890dd193d1cee0eb884e803f227441a885b003e1cec2e481f10afe17f412e85f90db61bb404785a315da1e7c438888e8f3f0f9441987dd10f51cee4498869230a213a396c5c921f51aae0ef80f28ad31bac8e1401f906a007c1ed887c8a171004233401f906a21a400f829f0e75081e0a4814b0ad1007e43b801f109e223c41a91111139007e4498835155a089c103887d10ee215c2658869109e075c44e80c1063e143c00f81f127164dfc25980b32392168c974916321c61c9c396872f111209f436e87a30e021e7c4118ca5191e226487e8143076e1aac25a833f06e2187c03a90491619081e556801b0a160e149c58bbd044e07d40f881f3195e37847138e5b1b063a3404a802f03ee0ca42c6873d1f3e081c7348b2505a20d741978e84840f095c16282c71d36347c74f851b040d2ef611381f503e207cc12c82c5195e37847138e5b1b0630c4746802d1a3e012c04a8329021a203a556c1f1155a2ef4802885a977b21a414d885a977344844314bb782a6062202dc05f00b52ed62bb856d0a212ec606c8020868b0fa40ef9090825f0f8493d400180020014097428985120d121fec10f07f9018e282854b0a92018c0104baf8b824ea243cc49b0b7a21e2574c43f2095203e0f492188e9312d427481bf2085192e253864a8ad31d2419745678a9607c4295867d1f8e4df42ce851089db15a427685668f7715349ef46718ce210dc3dd880e8023004457443c980220f22250c01109412eae00891729197004446540f7802203da1e8c01107a1144e00885128c0300443004ad580222b521bfc01106fd0fae00883ea833b00440ce41b9802206e25d3c01127b12e9600893f6974300448804b9f802243d25cec01127690a2e008828a944700445114b9b80224e625ccc011208d2e5600891e6972700448af4b91802246ca5c5c011238d2e2600891a4826b004409a4b85802240fa5c1c01121e520be008882e970300448334b3180222cc25bfc0111f2d054e008815296f700447cc402180220082288c0110a21199e7dc86671e124ff25bbd233015d2dce0f88a4a96e300cc30291e4957304343028ab88d5f1ba43574b6783ea07c4180879a96bb07d40f882ff20c92cde36685fc964f076459b4b2389f62c9a1e1c1d907852c1636f8b2290c7126c4314aff95fe216a40dc81b27b91ed62878b04899b13343da475982b21d621bec5cd06f92d3e04d8b4e96ab026c5d84b53802209ec4349072967b0c749314b378dc2450a593c50326d12c8e14f8de6963b0cd46334b0fa34e1e42582c6571c3518ee0ea863a9603428c9424ab381a23eb2438cb2505fa2acc4384aff90d20a74449485790ee0654427483390ae0f9441941998c8e052418f84c7033206ec931876b050a0b5a57bc57f04b92bb644781dd10892b6e27584bc955b005c0078aac846f08dc6b74ad18abe17b2559c1f105e20c24185884511323e2492c80650faa09744088fe68e77213c05981d710fa16f4061873b11392abe1f3873a90d321a4284d26103e207cc7de938b0a1111b61b7846c912319144484aada5ee0242357c57b1ffd1ab616a91ab0629020609e82cc80ef00440f086ad00ee0204879913a8d5b004407f907f019a43ca355c6ad0d5e1aaa358c1d50d620c52550c5d526e92a6e2a5825520a103b60ed90bf01d91efe97e87bf23712a6605190e694ff111c83d4a7b8b96231a52ac53f0a3608bc2b24a0f845e2b6a4f5ce951d3e347c3d98d8293d3193c2ab49e38172439c01c91be93bf2fe4621860918e9275e0ec81d711e1273625586a893671e2c73849ad949e2c8c475499182da30ca1e3c3c7129922fe1f383d9117d262e29485b49237160418588fb811a0982473c523066d2336374908091931ba490e48ab832a21d244fc6d1216d226e32982ec834b1c0439381a491230c6c3718890912f132c3f648918b7a4ca2445c1dd210d221e03783cc90ff2a8c2fb48798f521df41ec836f279a430a3f6c5c10fd921ce94787d290d70f742de8e2289df0f9c277486386de3fca430cb0d1999217642e823d046235ba42ecd850456378a428c52725251e6e32982e8800f001c3cd8376812f07a40178097222d20e60f485210b12366c7ef4607872e4d14782839119990f569cd83d51e0a0e6c66644fd8a8613121eac393075a335a1e1c6e125850cce48d8229268d0cc636586c30d110cbe2a183c2865b354c7908d5f08523dba077c20d04b100760cd8d688023227c428801109fa0074077913f107103be00884fd10c221fc43c833310d6032425981d701660f6c431872d0e2603cc077829b00ca21742bf8a0e803b004427e832f06621b541ea4011865e004419683d5003a48d444b43d59122076437084b3066621ac43f936709ba1f443e987a30e52201c88f88790c0e444a196c0111122076437084b310720f9426e87d30e52218c43c401d866621ac1978331230a4a9441c4011803a0cb4008833107aa225c665913f0171218619783310da90f56199886b065e0cc48c2883907aa4a9443f43d5866621ac8c288390b7e1b7c25984cb10f2262c40e886123a90cce1ea833310fe214444f84cb10e6225c2de86df10f21a5425985ad13160f6440e830723aa2244430c861269a)) (q (ReplayFast.packedGroup 6 0x17de37485f6a123129c2548986a1171674843c16b16653086370909525d917de61085f690e71b8443984dca10715ec54b82c711914206106906e862309f4188507f85622e0232cc6590db141ee100806d00aa450461b4d5384a609446a9438381560e0a82ad0551cd941de2b9851082034ce408082ef019607d415780209ae331dc6e4823f1d4d2c7658e8c56984735c46118229182541ce19992bea0db09341208c10a0cf034c8334cd589763a9a42ec85d19a941a696490679b0a2adc73d5055988e08fc6cb4d398af634e2571c57b15c5413e0b58b0c9fe7075487c47ed832a1fb2796c6cb1e593a1e09c8133004130862e285c71d0d2dd67798d97198a37c428d8b750a7e08bc88d422b848608ac61048b78f4e22dc5be483980da2eca238c3291071048636c84710c2604847f95047982a3a3239dc73b13f9017e1b4805f0311410629286fe999308840098cc8a07f07140578b7ea05b129c816502f86422dfc01081d1023e0bba64bca7f06c132560ce87b0920b241464b8c9485e727541798a249ad30d2c91a4c09938e0f5c4e74bbd977a35a2127c24f181140b6259896897a32f44a0485109f4f056c7d34c97920a325a663d3911dca0e8c663502b8b964cfa1c6ce971d1e0e347535027905a30b202fc05f02ae0d5a80ec113023a114a11dcb7f02a60c3a025c23b00954066045881ea0273864766cecd1c05401658e8c5c9fff0b1496a4ff79bf60e547074ff38b361a727f3c3210a22389c5df933c9faf18146e24fd58ca60c043464fcb98f63df46e683191e713f262a3865e9f8f389c8744fb78292482466c4b3583962cd27d9c1cb0bfe0a5a7d7c5a10a212f2e5e582589f4f10142334d71847e08cc6b848a7a3c6229c88742b5856a12f27ccc07921c93e5e0b586d89f271b8c3394f8f8a46149c8538dd69797152c5e54f8d979a184c2294f8b82da4f427b9c3931e953da615c82c502493d9636886c70d113d0e2a494089e5b16841f54f29826e008237dcfb70df53c1e3658f069e1f2e943424f078b42389a327c64f04493bde5d288c89d9305ac7644df5802637d259bd077044928563618b3692e7268c4b984b314293bb661b821c9dab2ecc5e5482797b2209a764ce270db13afe19182931f6201646f04ebd80b2088a513c013144d3ade09a81889d1b0bb415c82ee9d0f1e7c9224e8584f621a419186d9052e389c2a982229cef034c1b04de19766088a6d9c42f1805366e60184331e4d289e0048d9a8cb3289c32c8510946f10cc6764a2f859628da486d1cf22fe28ba438cdb314dd124e50f8de114cd123e438848f09262432738c61d023a100c0b14e5b91f20f7448441b5832a06d2678ccf117d138fe56a934a9c6704748244e318cd23dda717c43308623c6a713c65b0cae1442711cad51c3706742444dfd87c637f2700c59b0db137f61f288fe962b0b2c345467f962a3c7a33cc6790cfe1b626fac01902c5379e8fd84529bc30bdc4a541878382072c647818681bb029406e4ddd82d607426e9ce311c5e0e2c7194dab9b563bd26e3cfb9199536ce51282f712a1217e2a9885e9b5705b46ae4da3a44e0d9a6cdc015174d35ce36586c30d0d35be129905c9ad3058c0e84d67a31a34426b1c999061d355e12890ce9aa715841b44d43830a05f45e74d3d830a05f40e8456185fa489a025c04b0a7e158269cc6e924ce17f2590cb210d1614bc5d24d37822e0082695c1c703960492664cad519911c6638c91ca9a1733cc1764cf5833a121a679c6c50da217ea677c6cd0c3a2e125b8cead1b0a2dc472e4ce58a4a4742670cb7b08cd0cae193832b1d0d2ab61e88aac99b702ac0538bc299ab39b46cb82291be1334e14e8a0a99a32e542fd4cc98b360e22661cad50911280e14d8a0298eb05e40bf8c74998314a48fc4cb989ca138c0df91c4994b335473b8e9307163a02650cf8f102505660ac8124993f0c840aa81d0991f04cc09c8b52990b14c41e44bdb97b608fc1208c8498eb2f3c8734aef89622bba633d28113a1310e0f18157031530fe5a98298986f017402c81d08f9f148c841471d88661f3c38e88e69807300c61b8d57085a34e261bc4210846350a601cd3d1ac5128631984a097f3036c80a40a9815207425edcd8d1d6e091c61d4b9b85fa2e6a5ecc3850706166c2434bd7a2ee3042063c52103f1016e063805a97a7031c8a24833818e20ca2b3c0c70acd1eee06387ba963f031c58f4123818e048a238c0c708e1284e0638a128f5b031c3d64bd1818e50025e7c0c726e1184e0638612979b031c9be4bcb818e3e325e3c0c7279d2f16063940c9787031c7eb4bc1818e486a5dfc0c722390476063811c977b031c8204bb3818e413a599c0c7204d2c360638fc695eb031c7ea4113818e044a36cc0c70db1074606381d0849f0bc41279231186d2bbe36e92f08687065434a834295db0a6c4764aad974a1a224ecc05504aa432248cc3e913b1241e39f8fa3068d22761b185490b05222e27d8582899f00a459f40c7899e031c5e1488984a62bd243ec0eb277121ee2a48356906b20d45394877806630fa389c7d70e261aaa438c90709462462269c14b1115133e5d98b33099e134c8088bcf07622bba23ec0d1219a0f4a090c47d0241131e0cb84c701863f2443141b1858e06c241ac3df07c22a42419c0392289208e09e91c08f3f) (q (ReplayFast.packedGroup 6 0xc40318b2504ee09c42fc8cf321660bbc83d90c8813700c413b8353006202c40318b25062209c485985f9267633cc17790c9226a270404d863e828b0eac74c409b836a2c940188271216617e41888cf300c60d4c99d82ef219244d404d873b14d2299c36e8144836b2c9401880b104e242cc2fc831119e6018c1a9933b05de432489a82eb03e227041638c1525ba02dc1b1833d036a18fe6de8e970beb08fc63441b5a12235c40da843b0db633422b8ce9918d608fc6df44dd85d64cbc5bf44259842273a1a9c03101f609dc2fc8063062233cc92f80f9016a02dc13890b313b240bc17780b1111e213c9e341b587ae06d210dd2db18f100c601880fe80ef122c244843b098100c601880770b6616c4188806316ba389c983407780620c4403b8063237a4c1a018c06500ee018c59283110642086c2fc8079010a4ce454b8a150b660bac1778d5703e230546b48bb30db619bc20f873b00622d542d1827307660d4c0a243b380422e445bb4353958e26741a98f5880631cec17885a306da2c4c90b8093058e00c20a3c3b30eb61372018cb55028a42441a98e2d0061051675d842480633aec21284d916ea1f4c3ce880707660ed484c8325114200c40a281470de2137e3c08336884b252c52b8a0514ce28c4520898114d219140a5831f0fd90d4e1eb8a2b148e2c9c4bc421b80ee42cc13985f880ef03fc975807706ba48d42d985b126720d7c2ac80630622086c4ec8ef905de18fc713801b058e2c4c0f982f1058a223c7ff8457091a2264422421b80ee17cc59285f106ba48d42d985b106be0c4409d91d327fe41bc06782191d0a2b5425e83d480ef2c94188933900c633cc17782eb0a9648cc86790b304ce43449bf835f058a01dc0ac835d0ae6463428884130712332a03bc06326720c446798b2505de152c81590cf2166099c0428ba680c7018c374821b03ea0c442fc85fb0ae241fa031c31100ee018a16dc4251b663c6215ec2bd0bea3b341199004857b318c7fe82331fed018e0318b25246a0c442e4821b0bf233cc15e82db182a428c133806103ea0d4c0319235043617e41ae80fe88fb11f465b90b1195d11f623e8e79075e3a7223ec3a907463a021a9c0b717110b6e17681bf08f90af616c82db1d19047e11e8c3280c72c940fa821b057a02c405b80b506222dfc15c8bc919e60bb410082af1706085c1a9811f1722018c1588573170227042fd86db056207d428882a920aa3aec610906707ae137c3e8900f0f462ebc4ff897114161ac44a041b592f206d4515497392e639a24e0c9c113a92ebe5d7911f04c60db42d049c1a05a273c60489bf1f4a258a463cc45047e365208fc0b503ea02dc5bf8321023e342a2fac5f5071e08fc1148c1c86a7086c2fc42bd8572086c188933901fe33cc2fc82ed06be27646e390b284370af418881f50b6616c471382af05622e0c5cf8b81043615ac1a98556823f07d407d80f900aa047c0e842bd857a48d418881f505620d2c5cf42bd86220af403bc1f5055e01da15ec31103ea16c415e89c11642231a4e0c5b303ea16c471383210be217cc5df9339173e152c17648c781fe09cc85982bd0b660c440fa85b11c4e168c1548b25064201e40429339142a0bb446386d9219e1b6c29b8b8901962ddc75d836d0efe2704610906707ae137c1eb87d10fa61e8c403911f141642448e789fea0cf291c4bc8a2b0d62251a610c94b05f2299a4e0c9d5139e40b460484d718421f4434a87a31382447c4d74ee784823b9a3bfcee31de63314736877f1b2d3c9e63b8ea7049a3dda15ec31103ea0c8415e85f10be62efc2b58b9e857b0c4416c82db0b6607d42d88e27164a266415e82bb173e2e042ab80ff01a60d6c9649066964b0c4417e8b2491332da444c4ae989162ba46614b25a30e09dc8c38311210203fc77c8b251e4e08545cf933922dd3c9e84080ff256a3be62d985b113b24ce417382ed03ea389a768d32f1741047e08f8b829bef3a9c658839b1d1d32f6245843b198525ce73983a11cc50c46188857f12e50e9e66390a7074e32f26e9c61308d12dd626c87d50fa21c843d1919f1282447c4a3497386223c9c47d43118622430c13890b286230c4479390cb103e022c383485d9ba625cc76843119bee430c42e827116ea1fdc5ba8f270bb2037c55883591be239b471a83111db13b4677c8ed107423b926fbc277218537be08f81d090bb3c9c5ba87f710b937b67fb8e189ba7374c652827d1bde37dc1d08deca187430c07f50d184d242ca866cfb904f1432e2bd8b74a18b371c13c50c396ea0d7c793857b2032331477183a31d9d42fe03c8b828d0f1ba434350bd930a0bd44ba4b758bf209dc5ba85f8a1770d8406990b59cd2398c1d18caa96eb2dd407f50a7998e3b425bacb7504e642ca5bad0a723ae3c9c2ec901916e90bce1798950a14f3c9c69c4a93895e12cc54947ed8d2a1fb284fc4bb19ce3d6484ec3a31e35426e26083d4a1072b5430e4f279e4e461c84d8f2704ea42cc841857f06d2489c12e485796f611a2427c84f10ae0f0a7d7cb811f5d426e84180fea13325444a286e1239d420e0468f269fff135426089971e8e3dec70e8dc91d4e393c1028d58933b12344d1899d132d3c9e841808b1e2f4cec7ff4de5984630d46f2822d1b0d366e7938d9b1e2e300a841d083061d4256260847908a5) (ReplayFast.packedGroup 6 0x27e601b8c88925727e445bca4f0b5a294a458d2691ac210bc7c2489f8982465425e412f995e49dc74c4085810a04bc0698f22876721b413c412f88fa0216042801115fe22dc097859313ce16d41d98bb5093d21b66e88fb8825f04bc042801101a622dc48292a5116a08f41d9934d1a224d121d9c011010a034c452836081972c2413983b301961d64592889f044102160978011116e312c2c98a9f010a48cc7f188b113163f6c2c993a5098221b46b985172742121c46048b1825e004445b8c4b0b262a7c7f190b51c5a10941f18caf1cf249dc78c88b11d311f762c9801f1612279c13985b5107a428c24f8b4b219e00744e9412f90ba004449580d3136646345898905116e217406980111366463458988b5047a168c58489e70fba0d842bb83c903824f4c09793448fbb0f1c9e08b391c5a1b8c0fe88d1137e1f744b1492b954a312c2c988b7216a007c0088b0913ce16d441e90cf0a5224ac00e8b750cd2127c4e94b759cfe32d41d18e9a954b21746258aa5162522de79588b70602332c13c8dc70c4a485a45bc2c500223cac77c8aff01a6279c1b08bb516ea164c45b47db8fb61b627b7c2c720d11896312918c853b0a744c14f2b9df2034c0088361114a3c8e13c8ccb1ba2371a78ccab719220e8c6c144ef8dc613ba59dc4bf1676114a77cc2c7058a41a260ec26918393b363298b249d0b196c8674e2d93a249d45354e239e3a356c2198f7e9bcf0a844784aeb95d627226e8d18d242d32260178033191108be2ef822f13a136ce54d8f9506c128be36886cd0c3a2e62080c6c50201222e281888a884310847b74519963228ba11cc5190c1208e26b4cead1cf610b47534ba793662e14544c85d17a62e9c4d949f994a629344bd8b27145926f65409257137927165ba898a92332a24981430592d627e44f88b27138904be93e830524fa04bc48c4d3997320f4a685cb85052d130e26185b499a304ec5c9429d92c60a744b84c859e5610c47914c639cda3aa46c28e971d1e3a2412283bb138d30867798ed90a7a1dfa14ad1d900aa475c0678294983b086428849e78a0e279a5e9c00d20a52f1e22b8453096a10725d9cbb304823dfc7bb84231ed52ece5278a510abe12547bb4baf982a155458045f78062007c2fb4bab9b962adc78e4ba18a3609049454b778a123212267c247099d032e0658b76879314241e4471d806a1c72465d1d3175513e627c88ca9647141c5914b8b8a122e2a598c50916612e460ec8fea907311dc21d84f9070e006427d841a8d2f022403f808d003e0082104c2011071066634b8198800f0ca400341eb83d6082243ac1d510e9025e1948096912f0c7c44b4109863a04225c4c6e32151273637089cc8b531b8c2d44b758b1e2f1a592d32f17112a4e7da8c1490ef14fc43b401180620044518c0391193217405c41219d9e3f9476e409b8b6600c400f8b9f1702155a008c09b0b6616c4018801f024215ec0088ba50c6223224ceccb11d2e0e4474741519cf632c41d18e968243026c2d88031003e16cc0a8830f1c4e09cc4ce812093830d840699068933b13ac0df81c11d1a429481589d927d104860188151061e026c2d8801f0b66389c15c925f012200f400682c7058a09cc19081e70242312c06983610ad62bd456a8adb07a9048604d85b100622174589899f0b92428c436831101a60cb41b085f30241264e54984ad135121b6260886d1a5222664cb8a931325054604d803110ba054401e835f012244d402a8898914312f47ac48999a722a5c018801f1742207c2d88385039f3b8c66283911db905460188d39013616c442e8151070a22d40e7836101a6312a0e7c5b10062007c2d9881f1c4e0c842f985f10ad62bd47f38a27173e1834048861900760b320a8c0311a72026c00f8151152e0d8485d834b103e2e7c1588aa5267905460189135012200ec2e485b30b62007c2f9856b06ba2e7c80a8bf9039e3f9c7c68613103e0542442c2f911e921b64958d231cfa4f0c6c3485d80164032427c86d1e3e33ac1d18f5c8eb73fa476f838b1dd11b26010826b056a14421c4cf1b1e4210c469d41519cda2214188409b8bf20d7c04d8087071205440c1818502fa00c405887a708272f3c05c4151871217e40a889d9013601f4043835f06ba00c400f841302fe05e4099802126e62f3c36485fa8827104c67990d3224e4bdc2fc85730ad62f24018801f166a40543ad80190146223c42784c11c46105c2608ca5062221746e8823d0d7e273c9b79016909f18cc427488f8062007c7d7484f9bce0b32422ca1b05ea2942209c03127550e2613c85f902a207861af81b482a317e41ae8cf3013601f4043835f0ae615ac018801f0b962fe45c9801902a207840c1884511963ef47df8511038e0acc0928413071209c46654845813617e467981e105fe2a6a3f6cf1f1e160e9478d475b806202e20f0c5cb00fa021c5c98031003e078454d86e99f7e18fe6478b3483c300645c4409b8bf20d7c04d857b061e207c558409b8bf2026c4ec835f0ae633cc018801f03c21bb427585fb037e26645c041e183c20d4e13881b486232b944e441e1864209e40f38e8d007207145e941b5a42e332a04dc5f906be0d7401885cb17f2289c048803904f209a4a018cca80c70af46524031a27e018c18880310dd23f52031c57b0063026c0f0831102aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe9c6638eca87bf2e641e643c3821a043c7624339905222bc19c417587ce05d21c1c38307ca0f5c4744383958223c219cc9151e4a0ea4667427587b2244a11dc2691c4d048e091898a84730f7c11c891f07c22a0a11cc3dd07d2240a0cdc19d0705047634286131769044e7eb8d8e81f736ec2138dc481f349c4454408593f23f7a03cc5d526f1014e3778122805f3ed4838401182d601e4029802f002209dc1af8aff152101e6017805306ba28c407c80850a5600441af80790ada19f433b879f0c7218c49a68c63098234e4937937a80f300bc01c805306ba0f0c07c80fb00f214ac008835f1092222c2c1905d1a72151c817838520320c3c0904085805e00e411d808500a600bc1af819b146242fc089811d203a0cb49e98011125502160178039047600bc1e180390336021408990bf24260082042c02f0336014c008888b10920f0c1ae8039047209d40428fbb09ca1b1436186c723360f4c5448e33200201e419c84be810b08e4017819b00a600441af8085217e0474196892a810b00bc5e982750472066c029801111160d741af80851c660cb44d643c3816a217219cc19d091509d6029835f20d108e611c802f007208ee07d88c8847300bc01c805306be066c80e90bf119102168ba80848337071c07c883280a7014c518802f01f203ec03c823b00ca066c069934d00622bfc5c182750d1649148ed82f1060229c43c8811d25322a7c937843d26924f244de419b84720d6c0298a31269a08ec13a92450f22066a11cc02f146203e407d80530cc200e419c8fdb047228c402983391fb64d341e14339858a28c4029934d00f200bc07c80fb06720f0e2608c02867318e456f8453023a2e0c5b9885a8473050458c93a102262d440368b7d16b62d1411c8b46852b05ac08942758c6e09d211dc02f0072015404880fb01f207c45c1805304761eb414a423b805e00e402a809104760a56138829484eb18e4337423b8602014a117c7ef1829066e01887dc82b33a5c5e28ea880a700bc51880f901f601e4018897306b600e40298aff02b22e0c117823b103e09dc0cd8f9113a108ee190899522f108be0188aff170602d4187823b064240bc80d86c50da22c3c8568a7125320a74254926f11410566518805300f205641178b3323ad08be01780fb01f247640188aff1706265405a803909ba1b4432d90cf032709c485b4159805e28c407d80f923b200c40298aff00f22e0c4ca811d022625cc1ad803900ca0c3c16f827722ea406c935803115fe2e0c187815903260bc405a80b1045e0d54246899b097e0ce41388a95153e0a740ea81ab0e561c849ad8176845f0c3c4e88159032602c41638aa90786166c5d988b880a700bc51880f912e60d6c01c822f04ea415c05a80311da21b1436890ad07a600740294275845e32240178a3101f203ec03c81f11706044c08e89950f6a207c8eb829520a2346c7358e570c4a09d47dc85370c1235fc7398e67006611c23dac02f146203ec07c81f100f22e0c4ca80b512e600e43da8b7f09ba406c32d88b3219e2ddc850422f805e28c40188c9904ee3a5c6f18ea91d5608bc6c24c99805e28c401c807903e203e4187832101f60b7c0e8819d179e22cc13b90a095530b1c2cd8450950f1b4478343df92462aa41ef8a8692e728c403c8c991cee25ca64cc2c51cee3262599c02f04e22cca54fc933253e253254aca9f216e217c6774a919d5639ec1d08e96932b046c6f743c3952a26541e18a90993328c403c8f6f12e700bc05a80f9007209c413b8973103e2c94368865b1f62433c3ac801d10b62e0a644c321103e2d1a518ca31005d300e6908e7b1d4e36142178ab685b7366c601843105b525663758958990b318c1c04b59a44a141c3164b33852a48fa4cfc45308ae267c23b8b588b370c845bf901b097910764cf84530a0e0de420e45978b2e166c5998848915336944548c98916349a44588c8498c7165c7004c21881e28f23edd3750fb52f4601e899a978b177c75548ad915a0f941f188d88497092c11e8dc0960f146c5834ba79cf2360c74f93c31a3d2dd65e28de0954b3b9c6ca47dd9d2e292c688426f879e0f348c681c1039609ba1d9c2b508a5032e190865302450216187922c805f032c017808506b60eca359c6b317a10e6e7558e8f073a32c2103ce9702033aac1d48cb0819700bc42a405199ba3cfc1cd8f58805f004465a8051005e02142988aff06b601e41af866f1fb600f48fc80cb103e3082029cd111d2d01460088085007a0144298910b15110146008808506b60d7c017803d0122014442e80530fba0f3a029cb1318c500be042835b06be14c4337801100ca0bc401783010c7249140299339269a1e4403a810114e232bc94c926f279235b44de893282030c0426191d680a70214017835b06be14c43378639248a00f4008885d01222a240288aa4805f02141ad8053002214c4885879100f232d4178803d06be01941878b7514e200bc0f28101215900be94c926f1c3e3d6c6de8e1519ba3ccc4998e09005e081c8428b3e96eb004402980850a620d6c187910b246601e41af866f007a32245d38b9316e92e9e16c813702b2102c5848b771aad014e65a80850a6200f4008809100aa014c00f830f13322e9a65ac085002232be29891f9133932260678b759612355a552c3d31626267254fcd631a15) (ReplayFast.packedGroup 6 0x9dc53a469781121a5c60cc26712c129d6008825114e92f4e5e98aa094eb426c7dd84e3037e070425f84690522103c53a4c1394fa163c9d29245072e00442a6805700f201bc2eb8277189529f61cb808d14f92cae28b93a110ad29f61638a7d072e023c069818320d129f61cb8011061629f24b4c9691b7929f61638277058a0e5c008825100ca0bc41398293182641a4229833f058641349e08a7d276e0d242008b2b0c0d304e8348d89065a181c8f9909e95f70b0c82681292782191c0a48fc316521b749d94513936a144c1e74a7584ce1a5a485c01f0f86144a046c08d0ecf022c0084705a76623da1cbc2c706d60e5c2c08afa872f09dc1cb42d5858604a416a86470ece20346db8f930e090e5e1b588a504a614a48fc91a1072d24166c68deb045a30ea13ac27512160f6c53a43eb87d6449a46bc1c109d10e5e482839711ad2f6e78d8c531b912a9e24e8aa6965b41cc467426fa42e09ba091c9e71f92048a57dc36b02d627122ebc3c50bad296e5969216935f2f6c6ea8afb1831219603588648d731ae452d496196a60a4248fc28f1725126624c8908922f30dc6914499923e126448b495b849a090460948298542256a389c9af09de20a44b044d78e26135a635ce9919be03946354c8983c63ada62cc24d0482302a629cd5927863dea61bcbfd01ca3232601c6eb1e1d2f869858fba805f00bc1b24bd39f723f3a5e2c02b006a2fc247ec8fd244d15866c08e7f048e30b224bce7b06e2361224ac56118290d3e1a78497092903661e783cd01b2317a5d9c241049a2f820bacdfd02e92ec6648837119592df6260889907592dee6368d831d36091c6184b7396a63ec25adcd871d5e091c61a4a83814e2c4a47fc33f204523f655e907082eb05d447e83d911fd27c654182ee8413082436c49b581aa2ec24b4c3711e15235e62b8f21184a37fa1d6c3ad1e3513be4b488d713e226d427789f2841308242eb4b519b4a37ec1168c52903302bc5bd44c58a7e131225dc4bb213a339a359cf591ebe10b478544af96fe0bba211c4af095a25ba210c819084210b4211442188423c82235c2011f2a01b423586c50d652abe2af85e893cb157c7fc4497892e12bc4d048478b7e211a078c0b301e127862de8aae8da70c3400846598d961b4436986588f63164c3d849c385fe0042211c4231e290eb655b8c9b075a37224b2d03118ba0ec45f248d58062259446a89e113ca44444e1448b95aa122a5a3d0bd12c5211642289c8968b077c4624b33829e234258cc8f70956231256fc3791c4d2b0637292430dca19b2554ce731cc60ebc65544b986f212e254ece2721a5073612c822b039a00c4054d1a111a1029605280a8952b0bdc50b4a938dba4b2a0e6c2770399116622c88d095130bdc50d493581ca316245dc8bb07b624d2541c1cb247640fa538c3af18b128de5fd843318f928c651b8c8a937b315c0728ccc919f235c46188dd164e233a0e6c259039926e64ba892905ee26123f6c7ed073e0e847bc4995839640fa4c8c0a703a120a659389b8839b07342fc446388a6118c414493d83ce104a49bd011111d07362bd81cd0dda00c400f89370a5a13ac97b893d037e17ec40f916f170124f649b852d039a1bb4018801f09d606fc0ff85fb170224f48b787f6927b1bb47e085fb09c624f46438994927b12d478486f98df23bd249bc1cd0dda07fc55881cd09d64bdc0df8cf3103e1c3c17648859e8614441f58dd2904f27244a482f914a1196e5e6883e88b3221445e41cd88b2063409c813d12e607322d0c0eb1a5907362b981cc88c3172c66841cd88b2063409c85a10a960734230813d125620140188937252a412c32d8c150442405400980b90982209a49bcf9506c5196e018801f183a42922d0c22b08b20634093803112c6273c4ea89d709562e443e9872920d626fa22cc57b0062196c08f88d1103e10942b58573003e33cc5e491a108b201044de933d05622e0428884d98172028c13585a088b323440ef8363067e0f947858f5d153a147c1d58f3f09b22a643ea87d11a9a46043e087a3127a3e1c8dd8459126a0d2449b465b988e047c73680311dc603ac46844618062007c0af84270b96196c36284611321196e0af865b1f2a26f62e5813b137927e611e8249181d26464c8917502be09a4331465ba2ea196a4decb2500322e4a4cdc40308a526566238ef51dc637c46628d9701ce35523a7d36f0e9e235a4c8c51107d6184c232475b8eb63b4c9d18eca833f00540cf49738a5a0cf22cec59d0d3907360e181cd031d24ae0e09096922b4fec1154913a1d62e4211bce6d1322348208fd055023e41541248236920731a46de8f5d1aaa3852464c3d301b2432245ccd831862090c734414fa07a053c73448b38b5a21aa115c22b244522be296905c9153389c17648338baa20ca42dc3951e8d20ce06d82989053114c22b846109a1198e2a586628f771b643dd865e80b7004c00a938500b5067e009819f186d1fbe71382e88fbb4cf43fb47b58a56160a3d6cbb50b321674586443da2ea10f2387cc1506c51a1603581db10c9196e939846a8c132a4c838413f827e3ca22cdd02301861c3a11bcc3304863612115c22b046d11c661b90c8887b3e549398074884f3f447ca846508ce154c939411f823e30420afc7b7043a305410f815f281108de11b8c10874f)) (q (ReplayFast.packedGroup 6 0x16cc2d8857b174a1a1a5e9c87b06c52f064d98e96975314c45bc833d010e0632569c6e30dbe26aa556cba50d1a15b45564ac9869634e240cc81908cd28662238ac88acb146c569856492171604345423594322912001c23500051aee909890a853312a414c42df8d760b7a5d3c57b06d52e4e1808ecc96ff14246854b6b82b6308227cc50909f1270e17e89c2969b07d469b4893803e00c44494afb839639c20ccc2f703312ba656a8ae8914f13ec4534289864e0a2255dc6d11e592a9e56a8cbc950b07c46644a7d886238c2250c5090941131e0eb84c694c734c44e74a238b7216ec3ef48359f3a20d472d49db8ade1442448ce2711210dfe1bf887a938b1b1c5b94995869a10a240cc1c50396206249ac935199d20d61f4883481d303ac0748bea932326541754833936a3eb23b1c763106524f61f2918e91831ec46fa88c08f631ec44c888c092430834897491f8a06195c99e490196a622765c28fb091232654511484789260f949dc48438276085c3688ed08e270a7c4724659810e01f401044ef8d8a1962182c4ef119e0c144238712905f108c44c480da0ba222c59847c78952210a3aac62716711c7e127905d0455179644e836a8b2b077c97743198632455c96291670d961b442ca85791d91175e7138a228b6b4ee405989b88b0b25dc4bf897912fa22444c144c985ea238a145d05b031a021c1454319a2ae0834133825905da02245bf429989662a9a10fcff120e20a6204ac0950632261a0e1c8c511e623bc86088e880bf087c029830b00ae017c29889c503860d649e986d31699017e10f80530aea0c04185801f00ae14c4922863d1612017c89b8c051d2e22b49e981c11f5a0f3633a89db07b6236210fc0570a62014c00f830b060226cc02fc5b51612279c27c94050791014e02b805f079a09dc029801f0a620bfc2da8b090c7a414427c89b31339017e13983cd00a60b1402b853105fe2c2488588a50c7a43547d889b3043e30147d68e97115a078c02f4387803204942048386891f071c64a83ce879b0c2402940d99f6a305406c437f936a2e647d642df879a0f3c02c936c820f4684247841a80a7014c452805304a6089c02b82c506b218f40838e971a423a246f18d851d1e472c13acba916d505de0bb83e707b62a120bbc92107b22402091c8bf1299041e13b805700a618f429885b504a6007c27c82c30e0a413408380570a6216d419d8253003e13e482687050dba279c1ac863d07be0d7c2ac82f105fa04a4323812312464edc26492fd22da203447488df277e2392091c01f0b6a13e482681290c8e156409193b106fe268c5b44107a29236243138f4d123e3d7a03cc16b1279014e03c8057058a09d4187805313660b3c008810680a70cec29885b50b2a2c24885832105263ec416c82e105be071c0e0882f00a6049421d84e4820f09dc15c802d1b0a3aa461982470b09025624e84b314c501e617e827700ae14c42da8595003e041c12e835b13ce18f41ef8b0900fe00f4032809504ea0b1417880791246267400f8705209a0b0c09486dd278205249db8fc50bae05dc3aa83ed0e3e179424587c71486297c43189829247248c21d8cb89247119423386c525191d5670a8d4d1e7e2bec6de82051c9101e636980791d2d16167568d211b0a2aec72e4319893625fa083c2fd020d014e02985b4820f094404a922706d1025602b8531003e025427c85b4812b025402b853104f60b1413990a322164ffc7144095841e0844128822704ee09d4162801f00ae14c413989e70b6a442c31e83c90b0a072c0e3827b083e0cec5c981071ed210eca038b01124600b418c80950eaa1d4438d873d03ee34040988c9a812b09940f6809519ad0c666138e51195235e472180e50631248e13d841b9ef637246ac8e4f0fe23d1a13ac92305fe09d20c4c1e3031109d6491827500ae14c419e803d001a0024162801f0c7a16d458489e70b22088c27c89b302ca40cc53e841b209201dc578c1e3237d29f653e8d84924709d402b8531067a00f401180091612248c1108c0513660c3c1678d8503ee1cf47cf8de31d522bc4619492384ea015c1628922968b07f453649238a6216d42ca827b0c7a38a429885b50b2a09ec31e833d007a452459c89ad1452468453a862703fa248a13ac30904e92c5e7a08dbf1c963d8c3f88d4e94fb348475687b31d41228e61a80e7196509d602b8531067a00f412e820100120b1417882fd1612089429885b50b2a18f419e803d2292428c13d8a29234209d44518a750c4e23d253acf4d123f0e4467648a394de25449e08987144a04b47db41238ab2007c4c586ef0da613e40918b4d209a4ec49db8b6513ae2d12251c20f123d10e625184388933083c5c9448f891e126236bcb9304491b4e00f89e723f20f7c0ba439782d62f0202bc0570a520e5c12b85751145175e161904d276e4f047f690c68b1f1d447cf81ed1c6e2c5c6ec457586161b4a214c9b507a5015e02b83608797347c74a84291cf101e69d8904d05863e240944057872e02341cb8a7d0d8e15d40c18db1011e034c02b83490b1e4e940ba8ba680af0e5c2ba808f01a6021c53e86c71b6206140be801f0a9a163c36b805700f24de42eb83cb03a2067425e8ba2891706742454575872e00440448251003e29f42c786c70da2304c2ba834917a61a5c00c8857080a) (ReplayFast.packedGroup 6 0x22b4294910b23f209dc13985a316660c8c29482010cc601b4586828b0012432413d83c903961d9415f8a288517198c26e82bf055e2dcc86489b3008e360c6188e9f046e46da125c01d012e15ec294805f045606f48fc80d902e906f645c812f93f2231a04dc1bf22dd025e00e805f04e6007c29488a50b6215ac2f881cd0a22025c32b8662812f025c3318fb1039645ba04bd3570fed007600e809b025e025c00893d5115a017c7ed8ba90609007602f812f012e0044933903b23d201f404d8273003a2dd437581bd161205d485190ce837b06f41258aa4837b3a6c6c182451cd104be04b8011025e36c436281e323221b1c04d805f04ee09cc00f89e71612414400e829305b60b2c41e828a825f025c04d805f04e6168c4f3812f003a22b41828531166206f2182c36101a63a5a097c09b1612279c04b801100fa017c13b827314720884851863f16ee05d47d8836115861b4406984d1025d0b6e4d98b4b13f6236c4fb896d230a26da04bc09700be06341b5813d1751025e02f8096856712cc41241bd93660c12074c29b1411026e2d885b300be09cc00f81bd05820b2c07492f71f8e28540c6807d010e23848eb801d013618cc30784c1175219bc67a80d305323a8c4e4409b80be007454b801f173e026c1a580d30e9e3a5a0dec5b10b66017c139801f01d24bdc0de82bf027a3f1c5bc84c1056636cc337801d01a635a44e442b38bde0d920dec0e925ee007c02f86870b6216cc13b82730b460b3454b818d00fa021c47083410566055454e9191055e2c9453d8c15037a0704057842906da1d3c9de89dd12da27cc4db8ca113f50ace2d1827304ee017c2d9801f0d0e03a416692f7031a0d04470808700fa2a5c8fd91d705b60d6c19e809b08a20acc25e80210822140c245837b0e9d10469de89d285b7114c16d434191c24bdc166818d010e01f454b8165003e00748158c15043a17f41b0866f23220abc59286db037a070421480af06da0d0420884ef1696269a208c33508222d2c48e89eb08763a62208c29b0706051c502434191ea0e0c9de40e980be004404bc24f04ee0044054405f81d20b1c00f805f0ad62e7c2f885f3012e09dc13985a3058a4bdc17f86631f7a0d04191835f05b605ac30942db89820b6a1a0d2f706820d7c1d9901e86834bdc191d1a11659017e163805e820f01f45db405f80be0b1c13980970b62285497b82c50682041c13d85cb214a428ca0181c70912074614c841a820f0d0404b8107010e01f40be818505720bfc162827725ee05948eb8a970b6216cc00f8a4b213e0d6c19e809b083e1144205832303a2123c3a74341812e041c043807d02fa061415c82ff058a09cc2d8801f142a4bdc25e84c1033a0e1c208902b06822dcc776441185720b1450a8a9713820d6c21d890883a3007c0b581d116a626d48eb8a4b0e9e0c8a1c3c4c1070e2b1a191cdbd1a9a3d6c7618a0f1c29041e04b82ff04ee0da47ca8322812f025c074c2c700bd025e00f8097058e304a04bc5b101d214c4008827704e6168c00f830f0642389c083856b0be617c457a8359173e2b548ba860d177e184c208941509d612345af81bf03823a34852901504422a1402380a90022468447a86171a423ab46c28e8f19620f0c29280968c2f060432288f711de231447288df11d21b74923828120c5104600884bd0532228c6b888ce820f1044a0a801104ee02a430b8277002203a41878411058a0ae4163853104e616c4337801f1c4e30145d784950aaa4b8c13d85cb28062e7c71f81068c2f1044a0a8411002209dc30b89d5205a228c468461781d20c3c2d88531002209cc00f8c0506d22af45d7441181d2007c29885b1061e389c208833d098200240dc93e90a06172c1108011235a2352208c30f01d210ec7e8801104ee09cc1b48baf0647301405440e980ae004413b8273003e0b1415c82c7008a03a42e590a516e6071c0e58125182609cc02b8fbd214a035c42f90a306460c3c10c8b9f0c2e104457a8ac281d3015c0088ba7126a0b1c1628057002209dc2d1830f06421a6444c80e90be617c430982db85b60c4466a40e980225054074489984ee168c00f8b9f037215ac074c899116234a45d980e8913322641888b5b13911a6600f85b30b62389c19084c1097e06e434c899283731bb42d98b9f0ad606e249ac2c700ae007c60982c7058a115c00f80570b6616c41878e2706420b1c15c82c5002224d42818c210dda0dac2f88f8c926b007c02b85b30b620c3c71382b9002209dc1398b9f170215ac9f489a315e624d44f849a3858e0b1422949a1a5ea0cf24c8c6531321265e2b7821104b5264e57a836a926b15ac2aa836687970f2c9a14917a05a309c4b742998532268c4d4849b1341242630e809a91c318fc85243b38766130246ad3e914f20da20c0caed11c105ee0c0803f02f6104a453c9bd1cf517be54681cc89df0a6c8488a04884716cc2d884ef037a06fc0e08e051ff62e7c71f8a8b114d0b8e17181d081d313044678423113203a446a4423884634a42f78917086624d247cc899132e264a1ebc3d712120f6c53943d787ae0f9447c49a7934e26ac2548aaa828f077c0a347bb897a11e43dd4c27895227d2610c4bd056a420a451cc6b01d303a44514c138b6616c477b4bf1848209345f844dd8ca64cf426e801916e5037614680dc8d0f))) (q (q (ReplayFast.packedGroup 6 0x1b20bbc299097a3792028cf8d00a102b6875863a80b70b140bb827100b60bfc97b8177003e00742fc85730ad62f24229845702fa01f404380ad158e1b220bec01d0bf215fc86a83631f2a3efc0da40ada0b202b40e1405b803a17e42bf8ae3061e05dc13883210bf215fc00883630ae62f246798457008a05f4566805a82fb13ac26681bf208d016e2298457003e079c15a8acb08c6016c1bf4177803a09e405887a7038a05dc0c2817d0072104a0bbc01d02ee09e20e7d027105a302c1148c1a838b17e42bf801102ef05dc1b141c3881600820bbc5f90ae615ac5e484530f86484c0bb899b08020d2449b41778bf2115c43d8a791f82506420e86ed0ad615cc0a8c3b3097a425444740af98b2316a04dcc5d18a20e745f240818032101442b4077a592125a036c6d113fa0bbc0ae8a7880af060c008405399860a646f2405188c6115c3dd8452803b007402b80772312014c2c092670afa18f43458261011229fc9e2853104ee1b4c0284057803a014c2c0827704e601b4297808100ae2c2488591f904c202241b0809b16022dcc53b8b6b089e12dc1ea409b80da014c040852f003a160402b825b04c202248fc8b0904ee09cc00f8b3705822642040c01d00a6007c2d88581164201de00e830b00a501b600e805300da015c485406d80a6007c609405380ee0204036863d00a609dc4f38a191bed014e03b82c1059600740298081231201b431e852f04ee09cc00f89e716124e9437e81c51432164419d84410906206404d904d0e0a02542c281c30166339a04dc52f094234ac480408180ee14bc03691f904ee181a03bc05300da007403b863d2312020474b809b011e06344958b5f079e502c0ba409b803a014c03b918901023a5c036863d0a62007c0e2812302ee2d2c1af823716be0e32040c05300ee020400e93511751025e11c86271069020600e805300ee4624036863d0a6209dc00f8b09038a0204057817701360c6438280971b1229d419d866902a20d7c7a4839119d1054600f825922da084c0e1819d154d02be040806d00ee014c31e80ae8273013437940af803a09dc00f8cdd00a216d45af8319209a0b0c9de835f23010206036807700a618f413b81ce80ef01dc13b815080ef014c036801d04ee09cc00f8077011e0634402892b25e609641b18133027214a4030802123f202ba03bc27703a201dc67683a31e4101de0e8806d13ce014c00e827704e6007c108841f00ee428c18c809b074e4fcc45a8081097e103c316421180a601b400e8277003e084404d8319209a19a43038cc11755084645a802523f107467af805300da007413b801f03a201dc18c8ee30b6a33720e8c01d044e25a20e2c9e723f20f7a0dcc0771b11026e9b083e72771025e03b81c507b20f6c4794081874e22d455a8b130a2e254a03bc7050c4e4132029c06d058e014a036c01d0afe09cc00f808104c2023c0448a97142a01b42e590a5132e2dcc0e381cb173e473409b851880db00742bf8a15152e020412d82610112023c03f85b3044e09dc00f806d067a01dc9f486ed037216dc2e48aa326da0ac48b78519037e0b34274861f0c1e12341e58b4f216a025c1ed809b038b291c4bc8a451456251c34a86dd03aa22aa0a3c19525c9026e5d880b31311025e4758ea511ea239447b86dd265501de00e857f0102098404485b300da0cf413b84c1213d01b600e857f0102098403f825b003e01b49f481b909d6026c9b6406d883e00742bf8a15152e02041308089011e01fc12d85b10b6609dc139801f03ce01dc04b85c90e5a0fec0368b2503a2006414c842906b60eb2036c20100da489c16f848f08520844460409780ee00742bf808104c2022412d85b10b6609dc139801f038a00742bf808104b616c42d9801f11fa01dc130808f03ce285454b820100da022403f8277044a051c64a8381232e025a0a3c537003e386c14c8f59108e1dfa03bc01d0afe0204130808f03ce285454b825b011201fc2d885b304ee09cc2d1801f091a2b6c0ce80770e5a1b6c0e89227044a0b7c1b0853706da0cd43bf8493108e051c9dc41d1964a0dec448407791fa0d8464b919716be01dc0e882cc8423102424341c58bae085444881c5173e3fbc1c041d1840201b454182e3012f2a0c1c280191779020600e857f0b6609cc00f82c505720b1c54b8a15010209ec2e58fbd214a428c26693ff0422071c5cf8c2119860742040c2c7057200742bf85b304ee09cc00f8d5304ba022404093e909d650542e485c7172a108c561843b23dd020600e857f1aa6097404482c7058a16cc04b833d0101025e00e8d53058e0ae418482fd058a079c00e857f04ba01fc50a8a970b6609dc139801f02d6025c5cf8c210c3a2bec20387b1053226749c9841a812f15fc54b85c70aae462c22b8acd0c0d020626088f917b5017e4d08b36803b007402f8277012e00441af80810af615b429491f913ce312c4d9863f0791020600e80970022020497b88a48103007404b801106be14a402f8277003e22942d8856b0be617c42888081019705ac5e640818102130425d86b316f9020609e8b230101025e02f824b003a025c2bd827327a6070437593c501960a444d9822b0a5247e49ea8277221615a46258b5f1d2e08dc45f893a819715ec294898b2216032c331424b8496007404b856d0af6017c4c5859113ce) (ReplayFast.packedGroup 6 0x106c7ac456783ca1bba147c16b051e159a0f9c16b03e61eb2217c4ab03b2204c8059112885b10bc2164825970a42da40cccd313a915360b5854d2711205e005801908d112660058498898b146c26247758fa61ca43e887710eea444a404c6391ec9126600c8c1888d3126446544099d0e0632040c081081211a23f0c14b112d1f7604690f68f6300748c347838afe24923bad1f522191da62e486d28e57340c5ff471d8bf205d2227c13d20b50e4e2278f4507263d82378c5c9231a2322352c27b03d9000e3a88f9f000510b62168d5e88db127423646499686365a2a1c20f12c107be6158e691ce6395c6ed8e751cca399c6ef81ef0c0a150c28e87b08be3294454489488bb719a46af45c38e861fd42f84235846a251a2c3c6b3278224a2192c54b0fb90b5e4da83ce856b32dc0738e9c850f03940758ce283ab109c5d740c58062022c49d40498a3a181401382b50b662024350869f0f0201243c140998c921cac39387690fc6150416b40498e3a1f840ea8105055a06549108605021a07bc2198035064a031418b858b0fbe012435285391679012602480990de10316323831d029204340f78035064a1dd43bc87730ed220440dd87f317764aa406285390bb6161c14385c28d4b1a9440b92a89017282c4ea829b11ed1f3e1c48e2f085e3dea209c16b082502460468090856b0ad447347bb9a2a0e5468947b18776162414447ab982a43241b246558caa33fc0138c0e8f4f49643ea88110dca4acc323898f1f111e163718ad08eff0c0444d47558a064a54111433d935a1d545a2400d907210ec19e800b001a2d62365cf49071e3d6a233d2fb08ca3f4467084671f4e1b14365809f014206fc37e8ed48e1f055c5e7870e8e0f2b6434046f389764222315cb670de5113e1d0844e810300340404017802e1c1a287c50f0c5503763768fc080b3016406e4749866a329210ec2230a0607c427b889d0439165626a8ebb0116165238fc2270e3d1cb63d58b2a8a2700e4289446b83e211aa387c08b13c51c1e00489948dfb1424480462b8a0618aa37ac1f318391bce3298b9a8c9f1bac34689590c9d05c60d981708db312ac183c813060e1d343e985a304c61ca442c82788da7171c2fd4305a11e0c121c5c3a1073e0e2c7a746c98af2276a359c1d503ae22f234cc0cf16fd1a1e5cc8ab28cb7033c5c546578c6a15dc3454655805200cc5fb46019fde180231ec08d003918ee1ce8d488c5b1bb443f448b8016028c245462b8caa38fa30bc1cb05d63af2309d07105d1097e851808f201241c443d825e8c1b05ac63a460b93064e1c46244bb819e12ea248c491093627d22dbc42507c638b2028c05104c110166de85b70809181e04685fd82d601422f9c2b1123d17c63018bdc8bdf40ec9338b748bd70a6445045c7806200722dbc5251ebd16ce21987ce8b630944008459d847e1bfa2c8c2431f15011e06f8b83008e1bfa2c2c5250052090c0fd457d93862e5a1b9cb0706e515a628d8247120e2b9a2b0c51b120e47422abc63f052d15366a1885c860f1a54183453190b63de2297d32d24b114a61348ebe89d3364c1ca8d9c87fb096c00843c18a4a481c0fd4375821e009c29e8fab0f5e288c3ef8af907fa0dd406283c087a713a41e9405b8062016a24fc2ab093e2e92291c5ad1d5514660db910689df01ac0088c3287f71b7c2d685ea87a70d241fd912d07a513a61a484dd8d8e2f82261c08b21fe004407f44bb8116004408144a197a60daa247cdfb1082380a244cb0d0cb5120e29281f90e861fd431591df0c063b021d6c5430759118e7888f0307323c32227c3ab1015108e80b8f5c80af094402b441da54230ca20cc4b508021d2427486cb25790e367308c29048e35f20e8c1c703a1069e0eb80b3034d0b2654382ee80a30b1402841939d5a36146198c251bc5014607f830b05fa064c129803101be09dc138923f0592106420886ef071a037c037879115660144566890311f24e3220cc2770326094c06f838d04ee064c129803101be106493789028833064c13b825304e20b2499d80df03ca3e641b1890306aa42b443d84190d8a2e0c2348b1b0813103c25f42c984a609c491f8277016e15e418580df06b20cf48a0933b071a240c164806f0f2210645c18f69081210ec80883550532106e7a3838f1ef1106643493950bc6224a208c1e521c1102e1cc8f0483270ae40c944059c2a36f43818c6887bb1534801419384ba064c6a94387871e3a42189c43b0679064e07f8271016a09740f8933b2282020c13d9029041e064c85b90a30042173c9ba838706260a6458b902907ab00c493743cb8062130a1bfcf7d06fe33a20c9c6cd03250a962f082a487932efc2ce86d887670c9c02686f4875b09f4027860a874f2b7c543438d986636146f18d551d550b9e1738e8521d1022e045838c872312fca05438d9e2e1c1a1c0c9fd23620d5a1bfc39d1e910dee62a8da481372fb404d40af815e15821b6d0611f250d2e20c82cc86832f2c130431986322932191cf8f1b5d0c860f8806100410c6651d83dd149d0c164c689a485c71cec1ab42df87563dca16dd253182d0ad6291878485172a1c983421ba48241b410d424b853a12a494c42158bb64a6a108c8d90b5a23720e8c1cb024a26d20e2c9d90e1d070e6799126830b3ff41d58b5082fb0e7c740406d98be)) (q (ReplayFast.packedGroup 6 0x7bc3628abb09c601e20f7c46500f246d4a0a881f136607ba158ca8705d108de9fd90c919a2118437e9301264d014e3e1879704e209dc0fa835f008214b44b080530572063411582b1046e22ec74b42b1845606344d9881b126615ec2b58bc917ae223c158881f1a5e38d48e587410ec21e346f840538f8601044b080b9013e1e5c00f835f0a5a0b3420381bf059215144d9857b0ad60c3c5538189053212f40298f588a8b14b400f81bf05923a5c2a28053097a05d42b58aa68a8b107c0f1830f0cc2224a203c7c30082258405c809f24261e5c00f835f0a5a101c189854513663a5c83983cc8a8b15ac2458ada880f007c29684e500a63a5c4d9856b19860a647ac4053803e0d7c29681750e9e15ac02941f583ea007c1ac80410f2e1f0c16b426fa31a09ba0fac3590f221514296803106be4a9458781f50b061e448c6806f0bfa4a9483a8b0f22824d3c300908d20f907d63639075083e1b44018866126421a2420381f515fe0b144494407a0ea1b343688b99080e0ae430e457d86ba0eec2e38bf90ad60d7c2be8fbd04e2371a1ddc3bb0dd20eec31f85cb113a289c1dd88b90d8a42941338a9b010e2c9244ec3bb0afe00c449590a504e2468408f88d0877722e437685c70afe22740188011118e02c41dd8041007e047c5588459084a0f948c089d5124e10bc49843bb8b96231c907857f11721b142e3889d117e2ac445c85cb113a15fc36288c7241e22fc771801100620d648c68ed9077623263cb8edc8777311c73680eb0afe00c41dd811f11a5231e2bf80110b8e227401891a108b223067ec8cc4917f207c09d8b249173171c0ff4317832a06ec3bc8316863b0c7418d8a16916b24fc2d6893a81971ed433e80ca8e5712640d7458d8b1a0eb2380c7730ee9184e3808b868beb17d46de40cb8cee2164065455197e21caa1abcfe106ae154430948b1952a2512455cf531ebe10ac6a648a5a632273a451d20314112276018801d0af6233244dc4b528291cd689e87348f6300c43d8459d8b3a23c244cc0b31251225e11e91ca91272dc46904891843a292a441c6a700dd129e2fe825882c7129c4f6407982c601e22fbc5c70af617da10bc2171725220678281ed1c7921ae1b88cfc907b34042198dce8dcb344c69983ad1a1113a62748d908b230eac1d08dbe856b00a48574287850e0ad2231c39308c514660f18c9e85cb0a841f486e500d60be428c908481d303a44e94233847e08cc67b42dd85ba0b9412c45539eae370c7748d511e221644637422385ca154c1118015107921a67cd93e4904f09ec4348b8482d32d540b4409996aa02623f9cb5516d901265aa8048842b2d5410a47e796aa4092084cb5502111f965aa8b3c8fc72d548ea47cf96aa456a3c9cb550fc91cd65aa873483772d540dd470196aa1c02360cb550d811dd65aa87f28a632d543f3417d96aa1f8a0a2c1451d3a05f47584145828a39e41d28e7c828b0e840a24511a146199a216c3e9155d0e261c487cf085a356216fc2df0a61032e29580cb0a211c3e0f193a08d6f022c3064419a582022c873440188321b1436184008ce7130c00e45a58c1a310a2cec9cf05362812205c23f03f50b7e16f840b1e3d14c62988f1a82e704b40b9455b8d2a4422247c3a3091d1476113808b00220bc40de414f811600c49554139829e04e47398c2b1afe2aa429083590dfe01347324139a6360d6428e8139189a31141d48be28a3b365464983a91b3904e628e81391db51476290859d009a3b5c1d48cbe89eb36441d78d9c882b2d8420a44d58d9a1b3c7d641078012004c08344d38116007c5a9826702a63772067caeb135a09ec06744cb90be03da24ac021081e33d21bac5a30ee9077636f91a8819f033c528934d149a28044bd81dd2146098c51686b714a507760678a51147600c452785bd14a602340458949149a077447c88b70c9621ac48d89c90982256a18cc4cb0b7a1e4a067c0cf140105864e1830e819f1984045808d019e29240b0882713920c648148a4c8633022c4a48031149e1b8c2af87bf067e13548c6831882c302340188a4f11062204330808b1292037c113931d149a0dd41f181dd0296191437192ad22722a043ea87d1009a20443d1816086eb0bc407785f082c3052c32281dd22722dbc371919d16ca134c54086030ab6009c1ba926c819f0234067866101164f9c24a870f02c211ee16385fc82c3198404589c9061e058418c81e509ca37747e8847b097d0c660188a4f0abe28ec2de86e3110622040458949063229340ee92a7255a14bc28e87d5102219cc32086430b5a169427a470f811600c452793e7147616f44a4870f1392157c4428319149a077445b92a6910b0234814470fa7ce022c4a48031263a248418c8a4d229e286a24ac2f1104e24842f841a584ba1254130416982d205b40d243a38e1e0e8c1d78e188e1f329c1d08ca282d705ac387487f82d634f2233c16b08cd01460b5805090bf05ac66d40a582d602922f7c16b0bdd12260b5848882f705ac0bd43c982d60f221a0c16b068108260b5820890b705ac442447182d611c20cfc16b033d165e0b585968fb705ac3ed485982d6318a42bc16b1909211e0b58b74823b05ac08e484182d63e3233cc16b0cf120f60b58a12907305ac5e7483582d63ea23d6c16b17851bbe0b58bbe8803410c2008f748837) (q (ReplayFast.packedGroup 6 0x27c3d686bb1aba35241c78d4c82cb1d9c9c4801d10ba027404f87ad0a9a1aec3e181ef02ca2adc20f867f0d7e05342d284c105bd05963b386bb0a9a4e2404f885d013a1eb40f78165003a028404992131da639046a090451d02034c11e88971e021cf43a183ad0ea21dbc7018265043a09ec167815505ce432417d82c11681108e13d90c883df1d9c2a684230ece1aec9c4801d0142024c9098ca50a4200e404887670c1a034c11e844303f21cf43a881ef08a21b2c23285e3021e4bdc4e844659c7238ec77e8265075a09ec4ec8ff688a308f42f085611dfd07be71c80d30f7607bc132827b13b217e44d9444387424eb2211c76704964e2220dc5bf07ce030458280f30e2a20042f686e314dd100615b81cc87bf1664845405d807e19cc01f800f008611f2007c03b008600fc007800b00123a1c09f82c505960174113825904c21604339813901fe0b2613c83390802332c86c9225041a17c42da886080bb00fc16582c50012003c005813f1d0e00ec09383df01fe007413c8263080e07342fc93fb0ae6017416490c887bf0b1401d9231001208ac86483df001e002c09f8e87008600fc07f801d04f209a420d83c300ba45ba20dc3c70836194c8da831288372ce419e82f91b3e08fc62744078b0e033c5a289bf12c61016258917a843313dc28082190fdd0f7e11383de8803167c66543df922a48c21e5c21d05210f0e2b5907685af4a9400f82d68767217c74340ab936a00840558fac873f49142e685d107a10dd63f68422815702ac6ee432b8c5e2e6482743278afa2762189c4c106710bce2bf862c85671b7c2d682b285bb0dd45c842d5875630e20e8c3df079e183c30881d0850b499c4f441d58b86339209ac85f026904865178832809717a440180f0805f0d940179226804f16544eb8980804b0094623808d004a311c0258ecf06be3b8c01381d51de9012e025801d1de9012e19a8025188e168c98d83950d763b72012c02515623b8c2e380251d9e365c032811f00960dc41cf81211de2164c9d2920b0d69009673680251de601941ac8284809719cc460402580963bd4771855900ca0dac01281d5875233141c788c880971564013c01d004b23ec261808d1de60da41b5802504ee3bd2012cee30bbe145404680b7188e009406f933b074a3bc484683131a5e009c0258df1182a3e540ea82c9a2de1bd2158c77f02ba1d6407ecb8301f9017602e82b0856f0eec86442b18afe43242ff83ba850b311c6cb8ed91dc601342d0424b814600743ad4237844e007409c4213904e3ec2052c839014a09e2104c6cb1ac907d601b8bc4806b00d4019925083df34d46a085890dc907ae25a840083270ea46744187890e121436680a30f222f620b1c49102c627ba0bbc6cb1f05043e3a786d5115903ae3ee801c818b061c14b407991a2132447a40058a5a321c002803101be0d7c03c81f1094e2bfc0c94079800a0d7c03c85fd018a0d7c99d808b006214b49a690ad061e41743628e8c818b00141af80790bfa02d48a0803103ea14b40628d1101d6043c82e9072821f0d7c296856d0cf61a0c89b87db154e05da075c1f5000a0d7c03c85fd016a450429683cb021e15b433d86830fb62a9c25e80ea818b00141af80790bfa02d48a081f50a5a0314087856d0cf61a0c3ed8aa70bd5043e018888b20ba1a62062c00506be01e42fe803101be14b4062905d08090316002835f00f217f405a9141006207d4296856d0cf61a0c3ed8e97154e092c4504079800a02d41af933b006207d402080790b024d3408787651726210c062926f1dc503161ea851d018a0afc8c040c5811600c4062893f124e2a7c7e68938821f00140458079269a3aec2c0803103ea156408783d50a3a22944e389d105e64244459410f80f220241988005269a16041af9141006207d4296810f211a110c24382991dca36647378c49047e3442087c005006207d41af8d2f059a09c48fd866308a208ac25e8d1108de3b846ca87071dd501e6002835f2676022c01881f50a5a01e4424905d200222a440f82770df101e603c8005016a0d7c020852d0ade09640f5810f1736084c16e813f059907ae1af82590ade001405a933b228200c40fa80410a5a1b240f581ef0a1a0b347cc820f0c2a18642b3820883df45048008aa7211a0d5407541eb8062279a087c259228200c4283865f0cb60d04112827703ca00542b3922d10b2423457480eb8532106a03cc005016a0d7c99d803106b2010429692fb1f4e45d46708e0500ea110c2c182b70bfa0b32029c8b11469001600f81f506be0d64020852d04ee1e5c029856f0b0247dc20f93510172027c5538079211a0c4c25e89230126161c2bf82270ab20a140f58499041a094c002823718d1001615880051a5e21f46a6400583de00140878d2d01d63d4a0f7c02703d21c640f79180856336f443e8d96850b41f47448c331b0a348419582b9009a00a41e1880e83d70b0c9db8705209a156c0f59181046e03ac47483d911e508de632838f18f507be075816d07663b620f5c7050dba1914161822705e20bf49ae87bf1f8a0c7409482d5021a009c193804d0fe620ac2a0828503d501e629680530ade007c8fb8797008202e404f8aa704ee025420d40538a5a321c3cb827104ee007c1af8359008214b43e19213046e2584029908d058a0afc09e84430562) (ReplayFast.packedGroup 6 0x472124c249245d08562538c8280af0b1402acf0b0a760b442ad805506b60b2c7ad8f330a7a36f402b856480ab03ac785844b1e1614ec168855b1eb63d7428a836918d200945d681271ebe4ef46de80290b0a2bf402a873d0e861cfc29c82bf0ea204143d787f51f463b0c27683c109e6123c31482150d461ee421a43c1867e180c1e086a30d3e1a843c98775171e24443e087730f92044416790ef07fe489c86d86a521bd156e6de82cb06be31a41ac8f33009a3d7c820800523410ade2a582b70b05015e1b480572779153613089d2865f112c34542d18a763c2c22582d1058a1a2c9de825b13a50b4616282cb057e0d7c70a802518d23d7c7618dbd0b0a0b4439e8f9f065e15161ac8f328a874f14a0a88ae8a8319dc318828f0c2e084a29dce970bea3c2c6de8e9706be09047ad45139d2e08fc1138b7b037a47745fb82c70fee31c416782d916222ae461e44fb802213ec6478011166a13ee1488213252a2a6a0b7d141200e0d020b4c16f02d113d61ed913082731c7c09c44e589c61394362935e84ab076412a44cf93fe1c4c519448f8a361e3c267447d806e3f7a222ce9723020b0a20dc4f519250f7655083dc882725744af89570c8a2b02159c57f058e07341dd8324830f061c1594035806a33ea1c6c9630536231217bc7050966182a0c2c4fb030a126a16ec3d907ce23a2159cb0f20210a760189213080109de32987f682d7078c0b5427582ae111212bc195062e47d439a425585ba2c9a125c0eb04f1091e14e89bf056620620a8c0110d6e091c008808d000a09dc138801b0d7615ac2b992f702a1091e008808d000a09dc123824b203e0e24188814484971adc00842478afa006a122ccf9048e3492118d221071905d6046847a829b03ac2fc40f982ea118a02ac2450cca14ec59f401d853e290c52f83db1771006e046835f003e007431e835d01f2015411882570b0201fc04793890f861aec289824b0036139423184e3037e44940c5401b811a0d7c07c801d00aa08c412b863d0b0215e42b793890d76092c05087c30d2e023c2c380b1003e156412a82750036228c9dc9361053e106a00dd12f05d20afc1608bc71676053400d427595762a1c7e44255803e095454388a327724d8414f8ca484ab3294161904d05ee4c4c09442318022007407c8055007218f41af808d1b624e243e186bb0d8e028461f89b31949015601c808d0a96015412a809103c628e4209401d8c7a03e400e808d06be1aec9d640f98c7a08c200ec08d003a03e4118c35f109d03e607c808d02ea0d7400f801100fe09d207cc08d02ea0d748c689d906be023c45680eb0462123c07c822908f908c6118808f079d08c6046807d06ba05d400f8275004a023404788ad02ea0d748c689d906be0074247823108f914fe33084908a3b173c7b285d307a114664bd884505e217c43c18a4f011623ac0eb874b024e294c1598a2c8a1f193430e450d921e20848e58d3e8a134634443423ba2aa08ec8ab45078eba455a1f0c57f182a11921a5c41f274210820c5d3b926c20f8411a40f7810e01f4045801f02a603dc0c5414d829a0d2a282c1950d2a1f9a281c5211ddd140643380f089f736fc55b8f0c8993075c24ec0b302c9126e246891706aa48f448b849d12de126c27d8966893b48f4259849d13de245c264896f09f7230c27d889b12d513ee2d683e701d63d72264c4b313a904d60c7818b00fa04d2262c805125614620b8c6e102e2460a22dc227112106b63e2871508b606dc0d680f2894f4c141268241182d124640f830f0049121e4b2848689170d8c0028368890f2fac5388c7e820f022c00f81068407234410188de890b2d0401242238d8a088a232c57f0de10e4e37189e487170e2c1c944518012150a205c50910490f3e3b3854c8037006c1e743ad89ee0eb210cc50504310ad6014840a806f00dc15a4017802a005a221c4fb0a1d0a2e5ae828a842b177410a43cf8026122a119c2331a0d0f3632b8aac875b140c5644181940606020bdc08b02f50dce36186d2869346347ca8762865718c431b8b8a85f747fc31a832b06d509f61a481dc84eb1f0c28941ef904e317a0eecb990f2105962d681dc8007000c027c08d0d75000e087800304ae0092001c277021e000c0468b03271200741ad835f0142024c113816504a2013a0b2c6cb1df5013e02786cb1e7a3d4472a858d1c49013e3658eb48007013c0468003003a4eb2027c08d2712000c08781650496089c128801d058a013c01b83a106e614fc809404f83de0e3c701804f1a8107be69a804f1bf105960468003003a3292001c08d000605942c4810f044e4e2404980a106b60e3c0128f331c92094474b83ad1c2905961ad808d000600949c480a10126007428d810f044e094416281651a4e3a746f48e8b04ea47420b2c1651e6a38346a2804f8a7e013a0b2c53d02ca1634726804f1a31059670c8d0f009f00cc1b94003821e089c001835b011a4e2400e80a11e623b7c72382511d26384c162804f04fa352c01984c480070d6c01c80030142023405c4003821e0094722822704a23a3c487873d0e7e000c7d18e0f0c42381a087c76727121aec2a6809d10ba00740b2835f03de0d6c3b38025021e3d6c7ae8f33048a15842f08e96821f043c12282e78d963df2087c3cf021e4bdc1e641ef8ece4e2400e885d013a))))) (q (q (q (ReplayFast.packedGroup 6 0x3f6046836281a3020c015830114963e5410f402b816e273c01889d107c600aa066c62710e902de1aa8083269a0b1c26180b70116023423d830f05720794856848b0d8a1524046933b0de60bba05bc08301164d34046847b061e0ae40f280eb00620da406692a30bca10ec7e880b6819b02340668368816f02dc08140cd8986020c045934d011a11ec18782b903ca0dac643888509ee10447cc82e2816f072c06880cd20e20e0205ace631b02090c6164083804a0234041891b029e057405a8b6701fe0ac40b780d9078a30547ee920f016e085a05ac91b01fa02d20b7c1dd24f21e420aec0fd03e5053e48d80fd00560f5405a8b67123603fc2bb856d011a0ac406c905904fa2ebc0ee40ff8be645bc0df84ba816b00ac0458031114a0f8c0a789d0810703f404681f302ba23ec041934f0af203fc05a816f190e00148c4863303b905be046933b01fa05742b78579269e07cc3ee802b011607c41f1816f092507c607e815d0ade15e40f987dd011600c49b0816fa2de2e6c3439059074e12f41ba415d8056022c01885b682371fac424905d115103f6261811b01fa07c40f2808d215a1b1404180b5173605ba08dc0fd03ca02348a084bb182a11c410f40fd804a1ddc9a6808b103e42b4362932f011a0ba4176815d023603f2095c12b140d091e5f483a918f508be33c8479097d08a6114854b0a8108a613b832483ff47fc002406d8572171c2fd81ff00d9087e046836883e70f5401541c9813e0efa0c8d2f70f620042097c35f029902a605485c7025e0cd41ba412f8b8e461c29d80a909363d62054c12f032202a40978d4d066a171c0188a99275902a6054812f0392064602b8d4c815304bc2e38cff00ae0cd40c880a9036a07562e38278832304bc67f805700622a6419a85c706f504be2e39187025e0644087814d0322171c1af80310d760dea097c5c71eba049c2e381d51d2e2f246798dbd025e0b1c0f9853b0a2608fc19a84cd159a2c720f9c127025e0b1c0f98f0b08aa0dc20f9c14d037b0b1c002412f9d2e171c8c3812f0379078621d91f683ab36f40ea814c83b310cc02441d5832231a40e48f0b0a760d6429081911e6601348d086fe8393053429383350322171c66e8be7075e07241d182870e0507262e380a907c243120c8c14d06be171c42740a9806205342bf8191066a0d7c29d80a8832305340c885c7179233cc19c84cd0776016c260419183220b042e38cf3056506f68c0818d126506462e38279058e0eec0f04187816613d20c2c69515dd05d62dd8756827f1b341b94119861a045e08b818d007a0d7c3458fdb0e6d045e021832f06be208c4b941139a9e3d8c6df8f550a4a0752088c5250a0503ee18680fb06be48440c640fb8d16111c29992e70d162f440c640df81c2068c12b40cb88fe072200ac01500f611a43ae845080a301440238061047e4b22030ca3718ad0146028804700c2388c12092c880c33434193801a80a3011c11492c8808f20f46d3402b811a31a4028804700560444785808d0fba037c1b1806106f608bc29387031bd9018607d808d00a20d8c2a480470056130c74b811101963c2c05a80310d9e0f7408980610fd621241c2834d027e20ec0674061806203ec023808d00a20d8c2a4802b09863a5c08880cb016a1b3c1ee81272676018405b808b269a28f484381bd1d76045c7dc821f048d045e9a6808b011a4cec75d803107ba421c093834d169a1d9431282468227413c3da40cb811a450474b84c3016a02dc3ee803108c62f640688aff075a061c1ee80cb011600c41a5844d019d044626180b5016e02343ee808b27420464960841f06c60c840c2402b808e03ec2618e9700a23c2c01580b50fba00c40888113058e064422a83370f121d1c15a8dc306f616442cb92248227044402380fb00a23c2c04687dd037a045c0c88112822f3a5c046808b006214ac30791810bca07cc2058a9e8223011c04680510fba022c0188111037a154c8c088b4822746040894111808e3a5c0288031058e0cb41ef404782220b2c6de87dd00a20644046847b269e089c78584c306e2011c08c883a8227037c039868f0e1a33fc6e287890b650446046847b044e014478580df230201cc2d7873f10a236f207dc051054d0186046803100c227440de80fb006201844e880511e16130c04687dd1d2e08fc6368cff06f6370c2cb82c70b223fd46e2920b08de16cc6dd87810f5e1a0207dc03100c227440288f0b0056130c05a808d0fba045c74b823f1e1600c4636837b1b86165c163851f0b223fd420c846f057636ec07d81131b1e04442f38336822f00c403089d1011a06f2030c051098602d405b808d0fba022c0188e97267607640ba934f054e16042bc836304b20c840308137022e00949b080ef0bae0d5c03783751566104425c42a7811a0daa0ecc1751d2e089c04680df230201cc3848761054d014626180b7011a022c018848f00a210d4253861f0a6647fc39b844106aa05d48c0825904c246244ae8559269e119c2c0841303b224b2253c48f00a210d4261808d011600c4303890b2302257c00293bc80a3130c046844b000a0142247c3350a7600c44e884359d2e36f43ee8f5d066a14ec06f85210bc21bfc02685451eb50ffe35c887287bf114c06743c18712033a16acc3505aa30b2022c05d00890b46341867b07be) (ReplayFast.packedGroup 6 0x94c04190a30e56227c045406da146368a017c0b9014600cc01880b101d60c2c036830905fa37d441c81e705e6026424c825104a600ba04cc31d08c60ac40f682f7089a106424a82a70296281c0a786950182095a036c0b900da0b1c178800300660b1401b81e90062089c075832303f61cf439f8fa301d600cc19180310616028c04f809d04e20acc05882f105720c2417e8463063a05dc0de848d03c2113420c8495054e04a413b81ed0dba1a54871911306861ab40a485a70132181444a87de83c3205c0f086d10d9a18742218403097d07b6226841902ca12520f0c0eb09322e2c1298534837b028c07582de82ef089c2ec90a50afe4f5c1798af721e2089425e82990a6e158c0bb406d8172028c0758215006706f4247809305de00c411382c504e203ac036827b093209440f082e701d600cc6e6851b23a21cf43a8820503da3d2a102c0eb1ca500ce0198d77040a09946bc42058bc21d4c3af82a2806717840198ba083c30bbc075820903c214546808d170b1647b413241e1980234146a58d1925222b9a036c031061601b4226803101620784246841906120bf424a82a708c604a418e8165032a052439a8a070182053a0f0c06d04ee00c413880b108320bdc36e844d06120bf424a846302520c740b291130d2a191c3978531140e0a04727406d81d6461c018c1e1058e001401840499bae36b46bd8db9249616ca018c031079e0d8a018c1e1058e00c41598359009215ec02d84c125ee1bb4036830e80930784162803100920d642a4827105c6428c58082c7079e03ac223889f040a033c25a8667163a082c11f82158fd20dea105c9d1065e16b47858d4706f64f0c7b3420581d619fc02885ad13a107860f083cf04350786024814d039f2744075926a8093012403bc2c500ee0bbc07590a0815f3a3c1c78eaa80ef0b1c03b40499b0a00c41e782c504e2087c15982c71df2123c0e7804917e608cc0578244839f26bc48280af83c202ba024c09d16221cf4082804903c241cc057c52d0082432444493fb241e118437e86cd0a1e22ba024ca4b08b60b3c16c823080630f3c162827105660124102803105de361416380eb039e08b410580af1a4d082e74b83a5070d073e6178c38815f3ae471582151d2637a421187f0806303ac10580af039e0b1c444803084173a9c07583ab1d55081624d8ea700930f3c1628271043e0acc0758049058e0934177848f013a0b541cc8177041627448528f471c9e31dc6ac8dc91ef608142b48e1d182a3cda1ccc04106b20b5c7ac832f181250544e842d580823c9c611835921920b5c2b88543214a49ba126c2c700920f3c1628d7108ae0e244e44049858e126c1e7827101d60b1402482ef000a08543658399049a090460640498936014422b80cf11f20c9c85286ed11ad00c616a80311d723a0469393c31b1500c669480490062348c1d58d1c80933a0c1d58eb2806300c473e80491cbd00c624d83ab105a02bc72c93fb059e00c200fc01f0cb10b4600f82d0805700ac5e0438d80560e3224ac02b099d11160158444891f00ac2784409803e102217bc02b05ed122e00f851c85bb00ac16e418b8056062a0dcc02b0371080e0158202826b007c09a423b803e08ea17dc01f05f50ece00f83b2859300ac16444078056101a0e8c01f03a10f0e00f83c28157007c055439f803e0e7a013c02b004d11fe01592d28243007c090447b803e132a11bc02b046d11e6015859c88e3007c24a446780561c72091c02b0245020600f808088c700ac2c344598056202a228c02b0d650cf6015833c889b00ac305444780562d12220c01f1d0d10d600f84ae8867007c24f40978056025a1ebc02b07ad08460158210879b007c1e64059805601620c0c02b030110a6015893c883300ac3824413805616d21f5c01f07d5104600f8428881700ac9c443e3803e300a1f0c01f19110f7e00f885a87bb00ac26c4079805601e21eac02b16310f4600f8a9c878f00ac48e43c58056116211cc02b0471066e00f819a877f00ac6f3411d803e04721d6c01f15750e0e0158382862300ac18843a7803e2a1a1d1c02b15d90e1600f879e8703007c5da437380562a621b4c02b21cd0d5601589d6869b00ac59c434b80561e2a197c02b0ce90c9e0158ae4864b00ac1e341fd805607f2190c01f07a10bbe015879685db007c56a419d803e0672174c01f17490b8e01589b285c3007c5ce4129805604a2161c02b1b110aee0158b28856b00ac9dc42b38056484a158c02b276d0a9e01582c2850f00ac9d8427d803e466a13bc02b2099087e01587c282a7007c0a940b9805602e20f3c02b03cd07ce01588368043007c01041f1805623420f2c02b11c9077601588de82df00ac474415d805623aa0a7c02b11e5051601588e2820700ac46240ff805622f207ec02b11d903e601588f081a300ac47a40b7805623da046c02b11dd022e01580f8810700ac30582f70e0a4ec412a84ce803f007c015c083011a11ec01540318c0a1bec910402b81060b1c162802b011602dc075803108ae01440678144816f00ac261808d000a086a045c08d0056086c04684c32676020c04580d1058e0b1418780b7000a03f41708acd09a2182424540fd8106023426182c7000a00ac0e782c5016e03ac56682bd0e91034601584c30106023418080d1058e001407e8f9520e5)) (q (ReplayFast.packedGroup 6 0x20c2468077003203ac180830d0aea09e429a846306ce09a41f18f9522e2292c4b189bf1a220c1c4e7409980ee00d4019801901d617dc04e841f061a09e4028832504c6026204ec5f7006600d404180cf08a600643418077006a00cc07585f71996165c23b809d0baa421c420869c813b03ac866408388ae0f0203bc01d003100d616280188067006418083350bee00cc8c68077013a01dc2fb8035003200cc6b382c701d600144df8279088e258c131874d139d01de01a852d00ee209c2fb86cd003204641af867b058e03ac9e28325000a0ae413c86a70c3a098c21d80cf0666026203bc0330bee006401a918d023214b419a90871f6601d403b854b0cc60bb413180830a860c94223831d091a027c29d808b029602ac52f8983029e131c52140ab85420f640b7409f93a226fc5088962810717dc019918d066a020c9378056810700d429680190cf601dc2a586830cc6421c17683c90bee0b1c1688033231a0cd43308083013b49bc29d40839ace36f47af88ab090501de2fb8019006a00cc7d99087231a14b433d82c70d060cd433084f9052e071c0e08fbb0ada0e0408e82ed0dde49bc29d805702c6049408988cb067612da01ac019061a0044019821b0bee111c33089d1002203ac950924f0b5a3ce42708f7c80673e541ac85f71496073a00cc019006a00cc3188637058206c43cd82190dea2c02019c09d006a18c431b86390066006430f85f71f2a02ac5258b310db61bac13180828033027c03b801100660d9c19a80188157499c3468ebf04d20ba200cc0eb0066499c04e80190dd625642948432803301dc75d80350c7217dc0678033088e0c9493380110c3e009412489d10dbe10740b6931f0872003c00c88a4813f00d401984f9050a0e1204ec03320750266203812d12c5020e22389bf105e4f8c4b14077806601dc069811906d501de019811706c100d6019868a8033085c00c8cd0806700cc15f807704e200cc16085f7006601dc851808323820c942bb8f650526088c331813b006a4602041c4fb0a56054203bc0770bee006c8e040778bee01dc223803305520c9404c80eb04f21a9c1318223010602745198983236a1ac4011409d8bee0a8408181e5019646d4011408388c6020a04cc463002217dc223822b0107258c0f885f7137e12744e84077858200ce2fb8077059a14ac33e8631045218e44138b7f166213e43cd85570912072c06b826304e209cc18e801108c60c9434883df006633c44df8407258e07c406f896280ef0b2c03b8271043e003c7b28b7280ef03ac2fb801b059609e4131800f024e17dc03b822b0106101c09b8f651195020e7b280c480ef0b2c13c826704c6003c2fb854b042e49cc03b8823031e049c0e981e3023e020a045c0fd05422962041c447137e20bc8bd896280ef4fec13c8269159e01dc0f386eb079901de9fd819f06620e04326931680db03fc14d894080c327444b189d503e2271c4e780c309560d1202ec5db1a5d016e2bf83bb02be07342bf80110ae615fc2e383bb02be016c0e6807d06ba05fc399912707d603dc23d826b0759016e2e3818d06ba070a024c0610092016c02e815721aa42e202ec06d029a15cc02d805d0b8e461c03085c9002e1eac23293fb175e1d5437a406d80b601740e685c7003a213a02dc05d00c201240a6835d202a2cd4163805b0b92021c20885c725ee087c189405d825e018402490d500ba4052030c14d0b8e037403685c700c20b1c02d84c106e901b62bf85c70d5e018418782c701520d64002901508ca1b540e081cb133213ac1e1837900ee12dc1a7806c80ef15fc2e386af06b20184187901508ca03542e4833b08220abc679843480db3de41d48ce680c315cc2bf85c70d5e172400b80110afe0adc0e640398072024202ec3590299012602e80490b92005c22080d5143a171c2e480170ed201248c38061088200644e28411182a0b1442f81cc80c3171c2e48017230e0b142fc840106ba21b436a4049858a172400b85c7230e012403087690d8a1abc2fc857306b20adc80a81cb1d1a1242030c5c7230e172400b81cd0f560eec2fc404d852a02aa024c03b012100de7be8dcd1aba21dc710403587760adc8da926e8067089c163822b04f20a3c15b4031851a2e2a017c1f5006e00d2011c3bf14c9007600e8031044e01da00ec06d003a00bc01c8023001600cc01882c504e20acc05882c706d603ac185830905fa0bcc04c90a304f6089c129887b035e013433f8f1f06e20124435404d81d60c8c0268f050b1e1cf40fc8da11aea3e846b5404d81d60e54030804d1e5d018616d8061156d01360758323009a384427e8db480db00740178039006600c413882b300da15fc04190a317a501b612e87b10106428c8388364803b00c4184802f007200cc01882c504e202c407582f108c60b1c18582fd01160bcc00e825d040201b41b3833f013a260c5698929130a0c744bb898712ea25e434a864719b216f43b686c0813b027c04e894d128a05944a8409f94de29ac0b28a34813b02745128a1702ca288204ec14919b21dac39787230f523fcc04e819503561234259845714a502760f28a33204628aa036c06d04b9007607582f304a60f4c231809d054e0bdc226841904ee04a424a81ed0dba4d8c87182c303d604ac00e814e813b0a4414981c10605022e075836b0afe) (q (ReplayFast.packedGroup 6 0x1a5418a91cf0fc61d342d490390c0a05d2050c067014108a632382f50abe3e4a003c32904520ddc00387950f321e0439c83f7066d08a61fc8781066e0fd41f99034843b1a5418d86c103f21dec169831483f3075c282419f803204aa0cdc28908b9064e068815f146a26142648a6e82ef228c15a8871039a46144dc408381d60564047802508c60ff407581cd02c608340cc81e7029e05f418f80c102a21a54041835b124608440cd814b04ad020e075808f07fa08340f392a308c60d4c13c804f0d2a06541d387cf0105045604783fd004a045405680eb02b102b60e6820d02ee079c0cc819102c60544056814e822b107c113812b092d04467ad8dbd10a21cfc7d1815909d9017602e810120d10176075805d249e0174324868b004a24644e9808f02ed01760758159022a009411e868b0412023c0bb80eb0222009411e81f90e7e3e8c242805d0326388c334821d074211520c9c0eb022208f419a8e17071e064c334821c83273dfc7a48a7d085600347b54115833e03ac2428025047a04440fc87430fea1cfc7d18a8f022a385c1c78f49009e064a0cfc025047a03ac34589d3011e49ac0bbc177033e4b140c74115843a19a408a86f6843b03ac7c085e1068e3cec1ad8f20830f00647e9805a82a70cd420d837309d1050610f8140828f0b740bd83db029d049609283d6812f025c1e3408b88de022a03dc009002601ec170412583a612c40f0407985e208ac1148b4705e2063409393150456082411489d50a3201e44e989bf0dbe1a5431381d7028d01de074805b0c7e0064043807d043a0f2c0a9844104c6049482d822d22e2009403c818714c60e0c1508076845b01f49fd802501d203ac9358186843b1264133821c8453275400c8209044703ac2914159a4d60562045cb0b0a210126024808a80c30124030411b8092046a10cc0491add085e0248494842b0124222421180920bda105c049149d082602489d0831701240c541b9809206e209cc0490271048e0248122840b012445b40c980920322101c0490899080602484468047012401140978092025a0ffc049042107ee024871e83eb012440641ed809210a20f4c0490bc9079e024841883c3012411c41d5809238b20e9c0490609073e024888a819f012406741cd80924d82074c04901d1071e0248324838b012442441c380924f220dec0490a9d04a60248128835f012416141ab80920aea0cfc04923e1066e02482b083330124153419180920a1a0c7c04904ed061e0248c66830b012482e41818092160a0bec049140d05ee0248a4282ef01244af414f8092053a0b1c0491305057e0248a6a82b701245324151809228ca0a6c04914bd04fe024894c827b012452c413b809229b2095c12b025f03ac755412b825e04ec0958cb107523a5a095d1ff025504ee0978e97075207fc658412f9d2e0e94753412b803a0406080812b0c7a3aac74b838f05de3a3a080c12b1d2e18f4080412b8d162d2c127854c81570124055895080bb01746ad412592c603de02489830542040a07ac049158a293a05fc5750d15006e024801a80ef27543a689be8093012403b85c710a9012602480770249029e043807d033621fc23f80a7003d02a62548500814302fc07a407780ee02a40c88049070501de00e85f70f620a741b58077029a123c05082ef0ad614b409f80f70c66001203bc7b1025604bc02091f70e6e01da097c1cd029a1ec41dd81c482571ec402d83bb0f62016c2e5920f017201041b541259f72075208fcc8b0c76357208ec0a3017103560bd80eb10a901363618db0802f36c4363801703c60f840c4800b01aa0132022c46906760112053c0a710fd04664aa92ad0d7a0db2065c0c30195045e06189e08227040c1f28980813b027404640f78b8e223a077c1d7030d00ae054802a81d300641a6406f80de016a06fc23704c1037618d83168103056c04040d785fa03ba066c2a10859032e1ec846c8193006419e40c581d6119a055c5ad1299027e1f488690d5502761f780fc813320c40d984d680ef2d2c12789d280db194413e405b80b626c403b809900da116204cc05b12c501de02d89be80db01b403b891308f101de02d806d053e274497b81950d2a01b40eb801900b6274c36e829f13a2171c0608933015a11e406e89c70b821f944dd807701071c9c56b40778032274c36e8771006a0c5432282a90e76272a036c1f100b700641a585c700ee020c074897108b227fc36e891308f217e402d855925ee06045b1806c80b71bb42e380190bf22f2497b85fb072e171426e857300b63054252830e8107077403bc019053611641c681e501a21b7434a819500ee0e8c32280350fa2020c1aa847907aa136a041c29b0696171c06e816f25ee11443f0806c80ef0e3414d81e5032a116434a801901a21b741a585c700ee11440368083064e026423c80dd03d605bc04680c9033205143db82b90e7502660f283d504a9020e36e80cc80ef006414d80d108b21b740f2838d00ee020c1888185103a00d432393f10289020e0ab8019089e04f423c87b702be06341ea8079028a034c101850b097a37ca03bc38d053607940ca84590d2a006406886dd06960bfc0a28647006a1c9c40e92f706aa11e436c91af0752273201ac695063e1dc40be80338502443200cc5f705c6006416385f7088e02642fb8033006a) (ReplayFast.packedGroup 6 0xdbc1de405181f2252c3428a40809b00440058017001207c402680f9084a252c3d2802514ae4b8c187404d802200240058ebb002e004c0f880390abe0be417287a716ca051497180fc8073004400b81f10abe002c07f804b007220a2025c00b125d00e600580aa80230024005801703e203a4068894f00d6299c06887c71309002e0c9803900ca005c0f8855f002600240088981004603e40058a68802300240138065002e07c42af80132122042c3e887d30fae1ca440387fd0726012c1508010809717a42d680b70f8e261a01cc0090072012653480170b5a00240f88023025d00e600b81f10abe00e40818987212216b4414403980124e9c00b81f100260d5401c81fd016e157c25480b30132049c0c682f1023100e60048355002e07c400988130fa21f4c3eb8729100e1ff41c985ad019a0042010c1df0151005e0b180130012056c0a78151222204ea009c009002607b40ad401383da00241f380f880230794081814f0dce07cc05b83d502e9002e2d6804a8013002c00481f1012a00440098017009a00845378a6101a2032c5224021828e157c0b085ad155e20043fc872f0e2a1df43d08807004202cc07781d7009603cc1db8a3f00d606cc3498473034e16a47c3402182de218c046401783e203a410082a10abe05bc23a808c802702540a78163027605ec0a68863032e1f3439891c88023002c00480eb07a6004c0108011002e016c103401783c60d247da8155002e270c09a4011812a07c40088039078a034405b80fd035602342af85ad0d264bf495786a880730f9c66e80b312fa26143d28928802307c40a7813f02c601ac059801117d1008600983d30012025400580eb03e212fc1c88339066a105429d802107ce04f40af402180920572009c009012a002c07581f10042123c2058013097e00e47fa81c51e4d00e606c82bd17450086a0c80a30baa016c8504013843e0f4c1b4848f08160dac0f481cf0a562f1a005c00901d607c4375801300a2087c15980211b62138c9e98039097e0704036800b06d2123c1b58363133e1824031400b80165064051839f05ae0364031406d965e0bec190837d09a9008600c812b0042014415986eb03e20b1c036801b0bde292a036c01300a20acc250402180a20acc37581f10f9600841108a4b0036007411540218026014437580090032087c0cf8021202203ac00e83cd09160cc48814021897e105c27384210041014600c80eb040d01360818163130e25e40ed897e8093053c05b809d0b5a3dc2010c15d12f602cc105815d14a628ec08b89488027194400486eb07a6215c07580192141002602483d303d60084026801316ae18dc02483d303d60084026801316ae194415586eb00120144213840d03de211c11783010d364f6c0df846a80a3004c52581f0802701241e981eb0042013432886eb0026002c00480eb03e215dc2b682ed0fb63e5c02884dd00c7006c1ac806280a315b42bb843d0fb210340f7404d88c607c40c9853f22ea3f441f68051009a0be4036404d809a03fa036c07500fa08c4096806c80fb04ec05b8685148d01d6081816310ca25e2036c4ad0c4e19c421b855f0f7a053c0b187170e4a01ac05980ec80a307c407b82010192071c06780d309620be4096906d0ce1004e0048021009207ac0f8809100da064c29f865d1fa21cb4206840f0026016c07b80c9038e033c668812d104e15442958d5e8027002402483d303d6008403681930a7e3f44206865d0e5a004c048846301d607c410d833f03e220fc1ac8051109e03d4058807c80db01240f5806d003201d203ec20b02ba166c51d407581d64f148108477194901b64b9873716ad004e010804922ea14fc0c986eb251a01d2004c02100920024009835100da45d4248404d827e24a409180ef128d008602481570042013406a402183e201249ea819300fa02040b583d30036060c01086cb0abe053c0b1817b01660f6c66e407d82d6078c07590091886021c03e819d106a18fc1d9805b0735020602480f1009b013423b940a809b40dc3628db08043055c02681e307a62bc408380a7010e2c7c010847101021b147dd40f180924f540c9816b02ae03ac0f880d500360dfc2af814f02c602cc64e82411d55012602480f127aa064a06ac18901aa41e2078c14b01e203ac0f8817307ce0a8474b417383e2157c33080b702ba16b43138f7d1f02073c41f414b829601220b0c0b701de291a078c04901e2052e25a940a81e304ec0b184b3029e02cc0eb804904164f540c986dd0c4e0d0c0a8404983e2012400c80f1029e13bc09f40f18092006423181f102c2088c05b898714ba01ac1f380f10e221c84116814b040a12d49e2414b829605ca116c019025d088e02481d58032088a0b0c01901d602ac755404981d608cc25a819301d607c4024814f03aa04fc0b1813b00d612cc012816118ed01260f8822d0a4601240e385ad0f4a040c2598f788467064c0f8813d045a16b475580c9019e1b8c23182a101ee01240e383c515b904f6231820b03aa04fc0b1813b152604f2118c20b02ba1a1451d422d92a202dc3d28a5c81971a4c06541f1841227540f889bf0992258a0edc22d07f5068e64081a317dd045e0ed8116845b21e440040ef81de200c5c4421384261bd45bf41758d2a05d488991cf0e9a3c4c32186410ead05d63b886e72226)))) (q (q (ReplayFast.packedGroup 6 0xafc160801f003a03ac191800308fa1d143c3803b156e107c1c4832d0cfe0e5430d8d490b663d3201dc003031a007c01d800904e200f48ab81991cf500f68fd8453065a252201dd12918ad007e15c803b01d6007c009403b807a03ac01d403d800602d411e802480770c8c04287450e16000c62b9129114e01ca00fc003156e007c1218024803f107c243809b0c362fd2009c37114620ebc33f40038006004c0bf813302f203ac052801e8027000c0048013058a006c22580bf06b618f419a810100ae051c137850906e609e2009c003058a000c075801b0012096c16585350d160afc012807f00760d8401e802d06ae1394009868b01d600ec09b843f010604841b98206807b006c075825b05961a2c012803b022a004e0a085170591000e00982f10006004c004825101d609e452d885480730664094818f0406079c9b181ae806f03ac8624013803601740098037007a1cdc7ed8009010604aa01bc0370e96002201bc02500360174009800900fe02241fe802b01d60d8401b907102b206c40e640378036004c004807f01120ff401580eb004a05644278a91039a4b140379419081500ae075843324ce40ec327826907ba09e2009c065003601740158037010e023c59a801300720d6c2998737231a18cc030821300ed00e601b808f021e03ac4274037803601740048089006e1cdc7ed8114806f006c01b800907fa03ac0128159015a2a4201bc01b01d621bc7ed866100560024044805d006e01040628038808319bc2aa838506fa18ac02f80db065500de00d80eb00561984286873f1f4600dc01cc1111e1500de33080eb00720e8401b40399e3a29546ff402d88c6104c43889b900a605940e6402b844e0022009c05b01d63aac0ff80130411008e0ee817d141625c426489fe80270f9c01540118b020022005c507047500160088581001603ac1ac852d06be0014165818d0026463406b80230272062c8be82b480470d7c008801301ae002c1ac918d000a0b2c0c68581016209c48ff8a0d00460e0c0298871137210bc249402380160092009c00b06be0014165818d058200442c080eb06b214b410a801304f2010417791ff03a200941c184e50315004e00282cb00160d7c0c68215002209642c080eb06b214b4131827104de485c09c83830072008c057400580160d7c00882590b0203ac1ac852d066a001413c813904c609bc0de8013005a1d2c98a81330086015c04b8469078e074c0f0812527f2085c756402d802603ac13c825904de06f419a838319ba015410a823b0825004e075827904b209bc0de8059005a004c01c8045171604dc071403982ee00e40a3821480730afc22484e4805b1d2c402813303c6131402184d30681004e137826301d60cd4009802300aa46048b680fe8047118c0c580f5041a06640f38203042e00860968404802709bc74b8eab0316083490b9092802314b4008819f03ea016c0954011833e09c400580eb0a5a0d7c0e28185027200441e88078802314b41af800b03f6274c13880eb0272061482f811b0396061c095400b81d60d64008801d0015004600980211d2e004417880eb0ab200b400e8cdd04f2098c18482fd0406079c10b8463033204a434a814901ba0384011402d804214b40088219002603ac1ac835f066a007413d80570caa3a5c29d827904c60bf418e802d01a205bc0f2814f020602dc0a281ab0b7a443434a86470e0100b666e925b01ca07dc60f8abf18c1008e068816f03ca053c05b814503560c62010c52d00220864009835f066a00ac0c0854700ae00840e590d52505008610c8fd2802714b40088219058e03ac1ac835f058a0014009401784f6485a009c02d2342004c6e683a91935004e83981f70e8a1c2c7058246802316040cf400b84de09e2004c00b000f00640758039000e148c0a74007802607c403580171252004c0f8806700d200440ef8039002e008c00580190012058c089884d27ca027c3ea87d3036e02f406187c10f3a25e413a909112fa16b43258b8d07fe0ed41db86bd0b7216ec2ae8021000e117a01cc987002f008c00980650022070c005801903e2005c09d80b707d2027c03581b312a24d6409391c0802f002c00c801102e2005a011c01300ca0044005801901d6008c00b80e7212202cc0b189870b5a2e347bc855901f60daa011c01303e2005c03588988027002400980eb02c6044c4c385ad1eb900863ff82891f56188c26f40138026005e05b814f03aa002a009c01103da00440e1800b00320082008c0090091002e004801101f2002c0eb89808017002400889810022002400b81f114ce002c526888d01f2008c009803914ae191402583b900a21e1455785b90b76013440a87c50e2a02842d580b3035a03cc1f881b703350136004801103e2005c533800b149a00e452b8645274e157c02640518c8a4e9c2af87fb10220136336862714d1012e07c802301de290201cc0110012299c07c801703e200e43fd880110221ea41148a1f25c645d447f8a40807300440048a6703e2008c00b8013272e2aba008c00b002e004c0f880390326157c17c82e50a5e057431380b68017005c00481f1001600442af804d00a2018c07f81c7128e012c5a4406383e2002400b800b00220134028855f1d76004c17c82e524b21e9c5b2816f0fa2051407e85bd0f4645d48a8833f011a) (ReplayFast.packedGroup 5 0x9ec094406984f606ba033c27b0331019613d819080c709ec0c74061800236a202fcb8b004501760008d6a80b700046c840598002360202bc0011a0101560008d8480a300046d3404d80023672025c00119f101260008d7c808b0004603404380023632020c001182100fe0008d78807b00046da403b8002373a017c0db004500a61068022803f00046e5400d80023732001cc9b00030024075800d00060984002801f000200a41b98b1c8053003400182610022001412c8001004a1d2c016820d042a31ec1d08c56803f03ac0174013826613140f1807b0dad00060758001059600f4009802900020034113801f000600ec017803f04e202e408e82b3039215e478f83710716107c86b92c109821c3c145825f068100f6009800306c500a60098029044e4bfc39e8751000200bc01f8271007a09ec05c811d012648ac44083951c8900f60068003005e0964130854b04e2000401f80b1002600a411392ff0e8a1e1c2908127003e008c18f811d056615e4112828b074e050423182eb083e050c19b8e7b03ce080c10b8211032a1cd413f917a805f0034001826104b209e4017820d041e099c2048011005a037a017c279002606d2000c029001a089c00f8003059a07dc3a2871b0e1600bc6d5801300e200f4000841f0d7e183c13093f5107d00f66ae802f805e0034001818d015605b4012403b801a000c130402f805e0e846a6402f9a76004e0068003000a0982006c2c5058e089c0178013001a03ac33f8370805f004c075800d1e3d004e162801d058e089c017800d01d6004a017c02f001a03ac78e8ccd04a60e7413c8a5b1e0900be16382270006003401792ff0e821d8417e80eb0ab209740098559114e39ec152827b1b450036162800d01d60104006803b0006001463c403b803a089c063873d020a003400182fd06120bc400f82c700761784231816302760c740a7804317f6011421d89df18e600f463e8c4117aa1ecc0d080e10292184a022c20b025a04fa021c0030086068c35180b317d5010e5ef83b117f900ee0018c32801b007401d80eb00863aac022884b058e089c01481f70e7a1ebc002800301d6003402480e51f963e047b681a501161a02024c0eb19d500ee16380eb0086089c01481f70e8a1c6c00f804500923b1c7c08f79021a00ea024c0eb008633aa022c0eb1aba010e0228043000a33a407280b70b5a053a022c2c7044e00a40fb873d020a03ac00f80450256178412581630276098c0a780e509fe32ec0d482ad023d011629082270052092c90b827b090204aa021c0051d5101060018c7a807b000c5f4403b886204c200fc009003e00140018ae0803f)) (q (ReplayFast.packedGroup 4 0x242c0825301d60c2417e82b90032007c011801c803f03ac0018005058e002415c801905fa0c7418484630b02094c178855908ae123400f806300ee019c035807b0106052432386dd0d2a2da401a825700ca1c9c40e8283096a444c48683af00b9007e00180050012094c00ec06d003a00da00cceab00b2010c025804903b20112003c3950079000e001801f000600647ed8039010a001c075886f00124fd405f8631001a0084012804f09820182012c00300124fd4044807f00560212010c46301d609e4131803100aa019c03d8077010600840344019800e000c163830b003241a200fc2c51629001e00180071fb61a2c00493f501121cda003c30b000d000e00182f1004a007c02a806f00c5007e0018025007203ac02a806700c6020c9358057003e053c0b3866b0cca030418f846300f606540dd877900ee00cc0fc406f859601f2012c00301d600e402a800900de49ac0e6400380060092042c25b0011000e00e80eb001a03ac13c80550072000c9358853029e296c07285b1008100e64928008804709ec01c400b8016008a000c00102a500c60188022808f00040234015802a008a041c27b042d020613d81b880fb0004324407b84f6080a03bc27b03cd01d6251802280e70004136407180022f5a037d2b7004501b68b8802280d7) (q (ReplayFast.packedGroup 3 0xea003c0030032007402a800501d6003c00a844101460034003805080270064001801100aa0074165854b003e04cc98a800f024e03ac13c888304c601d4009806900f6020c03b80270809007e98a80c90075000600c801d00060014075800100b5007600180190022001402a801d0a56063403881c700ce253c12c80291286007c90080731291007e32380ff08c6000c295801900220014075841f0c66017c05d802f003e26e40e6887100a608d436f85bd0439007e697804d00b60424855401d80060064002801d04b21d2c1668071008e25240338453005247ea00ec18d00e2071a00cc00300360b1400182c7000a) (ReplayFast.packedGroup 2 0xc00d801d00320afc0028001000e09648328078800b003400282710162000c02a8001001215e400c800b063e019c03d8083032a010401f827f02d100360008003002200b2002c0010006004401680eb04f2000c00485790032001400580171995001e001801d0596015400c8011262a007c00980070102)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32280 : (runProg 6 (evenMask 217) (s32280,get4 s32280 0) p32280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h44 h82 h86 h88 h90 h94 h100 h102 h104 h108
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32280 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3831,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,(R (R Z5457 u32 32) u96 96),Z917,Z917⟩,⟨Z2110,Z6746,Z2110,Z2110⟩,⟨Z2912,Z7359,Z2912,Z2912⟩⟩,⟨⟨Z178,(R (R Z4525 u32 32) u96 96),Z178,Z178⟩,⟨Z1133,Z5833,Z1133,Z1133⟩,⟨Z2339,Z6880,Z2339,Z2339⟩,⟨Z3112,(R Z7529 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4881,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1424 90),Z6147,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2530 113),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3327,Z7739,Z3327,Z3327⟩⟩,⟨⟨Z603,(R (R (R Z5144 u32 32) u78 78) u96 96),Z603,Z603⟩,⟨(R Z1918 u102 102),Z6555,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u100 Z2693 100),(R (R Z7205 u82 82) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3632,(R (R Z7848 u44 44) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z966,(R (R Z5605 u32 32) u96 96),Z966,Z966⟩,⟨Z2141,(R (R Z6774 u44 44) u108 108),Z2141,Z2141⟩,⟨Z2968,(R (R Z7390 u44 44) u108 108),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z226 65),Z4622,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1201,(R Z5862 u126 126),Z1201,Z1201⟩,⟨(R u38 Z2359 38),Z6922,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3188,(R (R (R Z7552 u44 44) u88 88) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z450 65),Z4901,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6218 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2548 49),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3434,(R (R Z7762 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨Z676,(R Z5183 u78 78),Z676,Z676⟩,⟨(R u38 Z1936 38),(R (R Z6611 u44 44) u108 108),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2750,(R Z7248 u82 82),Z2750,Z2750⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4038,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z983,(R (R Z5728 u32 32) u96 96),Z983,Z983⟩,⟨Z2170,(R (R Z6813 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u63 Z3019 63),Z7451,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4745,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z5991,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),Z6974,(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3247 63),(R Z7612 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4955 u32 32) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1786 u36 36),(R (R Z6330 u44 44) u108 108),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2607 49),Z7135,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3491,(R Z7799 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z744 79),(R Z5250 u93 93),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2001,(R (R Z6675 u44 44) u108 108),Z2001,Z2001⟩,⟨(R u63 Z2826 63),(R (R Z7275 u82 82) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4238,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5745 u32 32) u96 96),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2229,(R Z6849 u104 104),Z2229,Z2229⟩,⟨Z3071,(R Z7498 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z356,Z4807,Z356,Z356⟩,⟨Z1376,Z6062,Z1376,Z1376⟩,⟨Z2496,(R Z7019 u104 104),Z2496,Z2496⟩,⟨(R u63 Z3267 63),(R Z7667 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5058 u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z6410,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨Z2669,Z7167,Z2669,Z2669⟩,⟨Z3547,(R Z7828 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z789 79),Z5294,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2040,(R Z6714 u82 82),Z2040,Z2040⟩,⟨Z2872,(R (R Z7313 u88 88) u104 104),Z2872,Z2872⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3848,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z940,(R (R Z5462 u32 32) u96 96),Z940,Z940⟩,⟨Z2116,(R Z6752 u82 82),Z2116,Z2116⟩,⟨(R u49 Z2932 49),(R Z7363 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z4534 u32 32) u96 96),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1154,Z5839,Z1154,Z1154⟩,⟨Z2345,Z6891,Z2345,Z2345⟩,⟨(R Z3120 u108 108),(R (R (R Z7534 u44 44) u88 88) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z408 1),Z4885,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1434 90),Z6162,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u113 Z2535 113),Z7058,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3353,Z7746,Z3353,Z3353⟩⟩,⟨⟨(R Z613 u108 108),(R Z5165 u78 78),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1923,Z6563,Z1923,Z1923⟩,⟨(R u49 Z2706 49),(R (R Z7212 u82 82) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z971,Z5650,Z971,Z971⟩,⟨Z2145,(R Z6793 u88 88),Z2145,Z2145⟩,⟨(R Z2987 u26 26),(R (R (R Z7406 u44 44) u88 88) u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z237 65),Z4650,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1235,(R Z5870 u126 126),Z1235,Z1235⟩,⟨(R u38 Z2363 38),(R (R Z6941 u44 44) u108 108),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R Z3201 u30 30),(R (R (R Z7558 u44 44) u88 88) u108 108),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z460,(R (R (R Z4910 u32 32) u78 78) u96 96),Z460,Z460⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6227 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2568 113),(R Z7094 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3452,Z7766,Z3452,Z3452⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z5189 u78 78) u126 126),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u38 Z1940 38),Z6622,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2764,(R Z7253 u82 82),Z2764,Z2764⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4090,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z987,(R (R Z5732 u32 32) u96 96),Z987,Z987⟩,⟨Z2180,Z6825,Z2180,Z2180⟩,⟨(R u63 Z3036 63),(R (R (R Z7469 u44 44) u104 104) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4762 u78 78),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1330 90),Z6006,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6993,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),Z7644,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5005 u32 32) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u100 Z1796 100),(R Z6362 u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2623 113),(R (R Z7147 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3498,(R (R Z7809 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5261 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2019,(R (R Z6680 u44 44) u108 108),Z2019,Z2019⟩,⟨(R u127 Z2840 127),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3735⟩⟩,⟨⟨⟨Z153,(R (R Z4326 u32 32) u96 96),Z153,Z153⟩,⟨(R u86 Z1053 86),(R (R (R Z5749 u32 32) u96 96) u126 126),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2238 u108 108),(R (R (R Z6864 u44 44) u104 104) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3086,(R (R Z7505 u88 88) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z369,(R (R Z4851 u32 32) u96 96),Z369,Z369⟩,⟨Z1389,Z6071,Z1389,Z1389⟩,⟨(R Z2504 u104 104),(R (R Z7028 u44 44) u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3295 127),(R Z7671 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z573,(R Z5069 u78 78),Z573,Z573⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z6438,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R Z2673 u36 36),(R (R Z7174 u82 82) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3575,(R (R Z7833 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5301,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2050,(R (R Z6726 u44 44) u108 108),Z2050,Z2050⟩,⟨Z2882,(R Z7318 u88 88),Z2882,Z2882⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z950,Z5495,Z950,Z950⟩,⟨Z2125,(R (R (R Z6759 u44 44) u82 82) u108 108),Z2125,Z2125⟩,⟨(R u113 Z2947 113),(R (R Z7372 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z188,(R (R Z4540 u32 32) u96 96),Z188,Z188⟩,⟨(R Z1176 u88 88),Z5847,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u38 Z2350 38),(R (R Z6903 u82 82) u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3124,(R Z7542 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z426 1),Z4891,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1464,(R Z6182 u82 82),Z1464,Z1464⟩,⟨(R u113 Z2540 113),Z7067,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3394,(R Z7752 u104 104),Z3394,Z3394⟩⟩,⟨⟨(R Z617 u108 108),(R Z5173 u78 78),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u38 Z1928 38),(R (R Z6582 u44 44) u108 108),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2731 113),(R Z7228 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z975,(R (R (R Z5659 u32 32) u93 93) u96 96),Z975,Z975⟩,⟨Z2155,(R (R Z6799 u88 88) u104 104),Z2155,Z2155⟩,⟨(R u90 Z2995 90),Z7426,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z247,Z4682,Z247,Z247⟩,⟨(R u90 Z1265 90),Z5931,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2367,(R (R (R Z6954 u44 44) u88 88) u108 108),Z2367,Z2367⟩,⟨(R u63 Z3233 63),(R Z7562 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4925 u93 93),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6268 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2573 113),Z7117,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3458,Z7774,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5211 u32 32) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1944 38),(R (R (R Z6635 u44 44) u104 104) u108 108),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u86 Z2783 86),(R Z7257 u82 82),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4148 u32 32) u78 78) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1004,(R (R Z5736 u32 32) u96 96),Z1004,Z1004⟩,⟨(R Z2185 u108 108),Z6840,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3050 127),(R (R Z7480 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4773 u32 32) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1343,Z6018,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6998,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),Z7648,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z5011 u32 32) u96 96) u126 126),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u100 Z1800 100),(R Z6378 u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2634 113),(R Z7156 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,Z7815,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5265 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2027 u104 104),(R (R Z6686 u44 44) u108 108),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2849 127),(R Z7288 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3758⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4426 u32 32) u96 96),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u94 (R u86 Z1110 86) 94),Z5817,(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2316,(R Z6868 u104 104),Z2316,Z2316⟩,⟨(R Z3095 u44 44),(R Z7509 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z376,(R (R Z4855 u32 32) u96 96),Z376,Z376⟩,⟨Z1394,Z6090,Z1394,Z1394⟩,⟨(R u49 Z2514 49),Z7032,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,(R (R Z7678 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z586,(R (R (R Z5091 u32 32) u78 78) u96 96),Z586,Z586⟩,⟨(R u38 Z1874 38),(R (R Z6474 u44 44) u108 108),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2684,(R Z7184 u82 82),Z2684,Z2684⟩,⟨Z3589,Z7838,Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5307,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2086,(R Z6731 u82 82),Z2086,Z2086⟩,⟨Z2886,(R (R Z7338 u44 44) u108 108),Z2886,Z2886⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z961,(R (R Z5600 u32 32) u96 96),Z961,Z961⟩,⟨Z2133,(R Z6763 u82 82),Z2133,Z2133⟩,⟨(R u113 Z2956 113),(R Z7381 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4546 u32 32) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1181,Z5857,Z1181,Z1181⟩,⟨Z2354,(R (R Z6910 u82 82) u104 104),Z2354,Z2354⟩,⟨(R u127 Z3162 127),(R (R Z7548 u88 88) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4897 u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1553,(R Z6210 u82 82),Z1553,Z1553⟩,⟨(R u49 Z2544 49),Z7080,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3417,Z7758,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z634 15),(R Z5179 u78 78),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u38 Z1932 38),Z6598,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2739 113),(R Z7234 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4008 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z979,(R Z5694 u93 93),Z979,Z979⟩,⟨(R Z2162 u44 44),(R Z6804 u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u90 Z3007 90),Z7445,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4710,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z5970,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z6958 u88 88),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u63 Z3238 63),(R Z7566 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u90 Z499 90),Z4933,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u100 Z1752 100),Z6287,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2595 49),Z7131,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3465,(R (R Z7789 u44 44) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z737 15),(R Z5221 u126 126),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1977,Z6662,Z1977,Z1977⟩,⟨(R u63 Z2808 63),(R Z7270 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4194,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5740 u32 32) u96 96),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2210 u44 44),Z6844,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3061 127),(R Z7491 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4781,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1369,(R Z6034 u82 82),Z1369,Z1369⟩,⟨(R Z2476 u44 44),Z7012,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3263 127),(R (R Z7655 u44 44) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z550 79),Z5045,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u100 Z1847 100),(R Z6386 u88 88),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2647,(R (R Z7163 u44 44) u108 108),Z2647,Z2647⟩,⟨Z3536,(R (R (R Z7823 u44 44) u104 104) u108 108),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z762 15),Z5288,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z2033 38),Z6703,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2859,Z7297,Z2859,Z2859⟩,Z3762⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R (R Z4472 u32 32) u93 93) u96 96),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5826,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2327,(R (R Z6875 u44 44) u108 108),Z2327,Z2327⟩,⟨Z3101,(R (R Z7524 u88 88) u104 104),Z3101,Z3101⟩⟩,⟨⟨Z380,Z4876,Z380,Z380⟩,⟨Z1414,Z6130,Z1414,Z1414⟩,⟨(R u113 Z2526 113),(R (R Z7039 u82 82) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3322,Z7683,Z3322,Z3322⟩⟩,⟨⟨Z593,(R (R (R Z5140 u32 32) u78 78) u96 96),Z593,Z593⟩,⟨Z1911,Z6538,Z1911,Z1911⟩,⟨(R u100 Z2689 100),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3595,(R (R Z7844 u44 44) u108 108),Z3595,Z3595⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5311 u126 126),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2102,Z6742,Z2102,Z2102⟩,⟨(R (R Z2908 u88 88) u104 104),Z7354,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3832,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z922,(R (R Z5458 u32 32) u96 96),Z922,Z922⟩,⟨Z2112,Z6747,Z2112,Z2112⟩,⟨(R u49 Z2920 49),Z7360,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z179,(R (R Z4527 u32 32) u96 96),Z179,Z179⟩,⟨Z1135,(R Z5834 u126 126),Z1135,Z1135⟩,⟨Z2342,Z6881,Z2342,Z2342⟩,⟨Z3115,(R Z7530 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4882 u126 126),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1428,(R (R Z6150 u44 44) u108 108),Z1428,Z1428⟩,⟨(R u113 Z2531 113),(R Z7050 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3328,(R Z7741 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z605,(R (R (R Z5145 u32 32) u78 78) u96 96),Z605,Z605⟩,⟨(R Z1919 u102 102),Z6558,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2695,(R (R (R Z7208 u82 82) u88 88) u104 104),Z2695,Z2695⟩,⟨Z3633,Z7849,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,Z3878,Z35,Z35⟩,⟨Z967,(R (R Z5606 u32 32) u96 96),Z967,Z967⟩,⟨Z2142,Z6775,Z2142,Z2142⟩,⟨Z2971,(R (R Z7391 u44 44) u108 108),Z2971,Z2971⟩⟩,⟨⟨(R u65 Z227 65),Z4626,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1204 u22 22) u32 32),Z5863,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2360,(R Z6925 u104 104),Z2360,Z2360⟩,⟨Z3194,(R Z7553 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z452 65),(R Z4902 u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6219 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2549 49),(R Z7091 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3437,Z7763,Z3437,Z3437⟩⟩,⟨⟨Z689,(R (R Z5186 u78 78) u126 126),Z689,Z689⟩,⟨(R u38 Z1937 38),(R (R Z6612 u44 44) u108 108),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2753,(R Z7249 u82 82),Z2753,Z2753⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4054,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z984,(R (R Z5729 u32 32) u96 96),Z984,Z984⟩,⟨Z2171,Z6817,Z2171,Z2171⟩,⟨(R u63 Z3023 63),(R (R Z7456 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4751 u78 78),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1324 90),Z5994,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2401,(R Z6975 u104 104),Z2401,Z2401⟩,⟨(R u127 Z3248 127),(R (R (R Z7613 u44 44) u104 104) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z512,(R (R Z4980 u32 32) u96 96),Z512,Z512⟩,⟨(R Z1787 u36 36),(R (R Z6331 u44 44) u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2610 49),Z7136,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3493,(R Z7800 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z745 79),(R Z5251 u93 93),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2002,(R (R Z6676 u44 44) u108 108),Z2002,Z2002⟩,⟨Z2829,(R (R Z7276 u82 82) u104 104),Z2829,Z2829⟩,Z3721⟩⟩,⟨⟨⟨Z139,Z4242,Z139,Z139⟩,⟨Z1023,(R (R (R Z5746 u32 32) u96 96) u126 126),Z1023,Z1023⟩,⟨Z2230,(R Z6856 u104 104),Z2230,Z2230⟩,⟨Z3075,(R Z7502 u88 88),Z3075,Z3075⟩⟩,⟨⟨Z359,(R (R Z4827 u32 32) u96 96),Z359,Z359⟩,⟨Z1381,Z6063,Z1381,Z1381⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z7020 u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3269 63),(R (R (R Z7668 u44 44) u104 104) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z562,(R (R (R Z5062 u32 32) u78 78) u96 96),Z562,Z562⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z6414,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R Z2670 u36 36),Z7169,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3553,(R Z7829 u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z791 79),Z5295,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z2044 38),Z6719,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2875,(R (R (R Z7315 u44 44) u88 88) u108 108),Z2875,Z2875⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,(R (R (R Z5463 u32 32) u96 96) u126 126),Z941,Z941⟩,⟨Z2119,(R Z6754 u82 82),Z2119,Z2119⟩,⟨(R u113 Z2940 113),(R (R Z7365 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u100 Z185 100),(R (R Z4536 u32 32) u96 96),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1155,Z5840,Z1155,Z1155⟩,⟨Z2347,(R (R Z6896 u44 44) u108 108),Z2347,Z2347⟩,⟨(R Z3121 u108 108),(R Z7537 u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u1 Z411 1),Z4886,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1435 90),(R Z6174 u82 82),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2536 113),Z7062,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3357,(R (R (R Z7749 u44 44) u104 104) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z614 u108 108),(R Z5166 u78 78),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u38 Z1925 38),Z6566,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2707 49),(R (R Z7213 u82 82) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z972,(R (R (R Z5655 u32 32) u93 93) u96 96),Z972,Z972⟩,⟨Z2146,(R Z6794 u88 88),Z2146,Z2146⟩,⟨(R Z2989 u26 26),(R Z7409 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z238 65),Z4658,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1259 u26 26),(R Z5871 u126 126),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2364,(R Z6947 u88 88),Z2364,Z2364⟩,⟨(R Z3202 u30 30),(R (R (R Z7559 u44 44) u88 88) u108 108),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z470,(R Z4915 u78 78),Z470,Z470⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6230 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2569 113),Z7108,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3454,Z7767,Z3454,Z3454⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z5192 u78 78) u126 126),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u38 Z1941 38),Z6623,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u38 Z2765 38),(R Z7254 u82 82),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4106,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z988,(R (R Z5733 u32 32) u96 96),Z988,Z988⟩,⟨Z2182,Z6826,Z2182,Z2182⟩,⟨(R u63 Z3037 63),(R Z7470 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4765 u78 78),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R (R Z6010 u44 44) u108 108),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6994 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7645 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5008 u32 32) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u100 Z1797 100),(R Z6370 u88 88),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2624 113),Z7150,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3500,(R (R Z7810 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5262 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2022,(R (R Z6682 u44 44) u108 108),Z2022,Z2022⟩,⟨(R u127 Z2841 127),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3739⟩⟩,⟨⟨⟨Z158,(R (R Z4328 u32 32) u96 96),Z158,Z158⟩,⟨(R u86 Z1059 86),(R (R Z5750 u32 32) u96 96),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2240 u108 108),(R Z6865 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3089,(R Z7506 u88 88),Z3089,Z3089⟩⟩,⟨⟨Z372,(R (R Z4852 u32 32) u96 96),Z372,Z372⟩,⟨Z1390,(R (R Z6082 u44 44) u108 108),Z1390,Z1390⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z7029 u44 44) u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3296 127),(R Z7672 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z577,(R Z5070 u78 78),Z577,Z577⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z6442,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u100 Z2679 100),(R Z7178 u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3578,(R (R Z7834 u44 44) u108 108),Z3578,Z3578⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5302 u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2055 u36 36),Z6727,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2883,(R Z7319 u88 88),Z2883,Z2883⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z951,Z5499,Z951,Z951⟩,⟨Z2128,(R Z6760 u82 82),Z2128,Z2128⟩,⟨(R u113 Z2952 113),Z7375,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z194,(R (R Z4542 u32 32) u96 96),Z194,Z194⟩,⟨(R Z1177 u88 88),(R Z5849 u126 126),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2351,(R Z6905 u82 82),Z2351,Z2351⟩,⟨(R u63 Z3127 63),(R Z7544 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4892,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1469 u30 30),(R Z6194 u82 82),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2541,Z7072,Z2541,Z2541⟩,⟨Z3395,(R Z7753 u104 104),Z3395,Z3395⟩⟩,⟨⟨Z618,(R Z5174 u78 78),Z618,Z618⟩,⟨(R u38 Z1929 38),(R (R Z6583 u44 44) u108 108),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2732 113),(R Z7230 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3978 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z976,(R (R (R Z5660 u32 32) u93 93) u96 96),Z976,Z976⟩,⟨Z2156,(R (R (R Z6801 u44 44) u88 88) u108 108),Z2156,Z2156⟩,⟨(R u90 Z3001 90),(R Z7427 u104 104),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4690 u126 126),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u90 Z1271 90),(R (R Z5935 u44 44) u108 108),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u38 Z2368 38),(R Z6955 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3234 63),(R Z7563 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4926 u32 32) u96 96),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6274 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2575 113),Z7128,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3460,(R (R (R Z7777 u44 44) u104 104) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z732 15),Z5216,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1945 38),(R (R (R Z6636 u44 44) u104 104) u108 108),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u86 Z2792 86),(R (R Z7265 u82 82) u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4158 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1005,(R (R (R Z5737 u32 32) u96 96) u126 126),Z1005,Z1005⟩,⟨(R Z2186 u108 108),(R Z6841 u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3051 127),(R (R Z7481 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4776,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1344,Z6022,Z1344,Z1344⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6999,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),Z7650,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z543 79),Z5030,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u100 Z1801 100),(R Z6379 u88 88),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2635 113),(R (R Z7158 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3519,(R (R (R Z7818 u44 44) u104 104) u108 108),Z3519,Z3519⟩⟩,⟨⟨Z758,(R (R Z5266 u32 32) u96 96),Z758,Z758⟩,⟨(R Z2028 u104 104),(R (R Z6687 u44 44) u108 108),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2850 127),(R Z7290 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3759⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4428 u32 32) u96 96),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u94 (R u86 Z1111 86) 94),Z5819,(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨Z2318,(R (R Z6869 u44 44) u108 108),Z2318,Z2318⟩,⟨(R Z3096 u44 44),(R Z7510 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z377,(R (R Z4856 u32 32) u96 96),Z377,Z377⟩,⟨Z1402,Z6095,Z1402,Z1402⟩,⟨(R u49 Z2515 49),Z7033,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,(R (R Z7679 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R Z587 u44 44),(R Z5098 u78 78),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u38 Z1875 38),(R (R Z6476 u44 44) u108 108),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u100 Z2685 100),(R Z7185 u82 82),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3591,Z7839,Z3591,Z3591⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5308,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2089,(R Z6734 u88 88),Z2089,Z2089⟩,⟨Z2896,Z7339,Z2896,Z2896⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z963,(R (R Z5601 u32 32) u96 96),Z963,Z963⟩,⟨Z2134,Z6769,Z2134,Z2134⟩,⟨(R u113 Z2958 113),Z7387,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4548 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1188,(R Z5859 u126 126),Z1188,Z1188⟩,⟨(R u38 Z2356 38),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3164 127),(R (R Z7549 u88 88) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4898,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6211 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),(R Z7083 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3418,(R (R Z7759 u44 44) u108 108),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z657 79),(R Z5180 u78 78),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 Z1933 38),(R Z6602 u104 104),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2743 113),(R Z7235 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4022,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z980,(R (R Z5725 u32 32) u96 96),Z980,Z980⟩,⟨Z2167,(R Z6805 u88 88),Z2167,Z2167⟩,⟨(R u90 Z3011 90),(R Z7446 u104 104),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z300,Z4734,Z300,Z300⟩,⟨(R u90 Z1317 90),Z5978,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2397 u78 78) u126 126),(R (R Z6966 u44 44) u108 108),(R (R Z2397 u78 78) u126 126),(R (R Z2397 u78 78) u126 126)⟩,⟨(R u63 Z3239 63),(R Z7571 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z500,Z4934,Z500,Z500⟩,⟨(R u100 Z1753 100),(R Z6294 u88 88),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2596 49),(R (R Z7132 u44 44) u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3467,(R (R Z7790 u44 44) u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5236 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1978,Z6666,Z1978,Z1978⟩,⟨(R u63 Z2811 63),(R (R Z7272 u82 82) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4210 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5741 u32 32) u96 96),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2212 u44 44),Z6845,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3062 127),(R (R Z7494 u88 88) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4782,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1370,Z6042,Z1370,Z1370⟩,⟨(R Z2477 u44 44),Z7014,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3264,Z7658,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z551 79),Z5047,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u100 Z1848 100),(R Z6390 u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2658,(R (R Z7164 u44 44) u108 108),Z2658,Z2658⟩,⟨Z3540,(R (R (R Z7824 u44 44) u104 104) u108 108),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z763 15),Z5289,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z2034 38),Z6706,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2860,(R Z7308 u88 88),Z2860,Z2860⟩,Z3763⟩⟩,⟨⟨⟨Z175,(R Z4498 u93 93),Z175,Z175⟩,⟨Z1129,(R Z5827 u126 126),Z1129,Z1129⟩,⟨Z2328,(R (R Z6876 u44 44) u108 108),Z2328,Z2328⟩,⟨Z3106,(R (R (R Z7526 u44 44) u88 88) u108 108),Z3106,Z3106⟩⟩,⟨⟨Z390,Z4877,Z390,Z390⟩,⟨(R Z1418 u26 26),Z6134,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2527 113),(R Z7043 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3324,Z7685,Z3324,Z3324⟩⟩,⟨⟨Z594,(R (R (R Z5141 u32 32) u78 78) u96 96),Z594,Z594⟩,⟨Z1912,Z6539,Z1912,Z1912⟩,⟨(R u100 Z2690 100),(R Z7200 u82 82),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3596,(R (R Z7845 u44 44) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R Z887 u22 22),(R Z5312 u126 126),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2104,(R (R Z6743 u44 44) u108 108),Z2104,Z2104⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7355 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3842,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z934,(R (R Z5460 u32 32) u96 96),Z934,Z934⟩,⟨Z2113,(R Z6748 u82 82),Z2113,Z2113⟩,⟨(R u49 Z2921 49),Z7361,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4530 u32 32) u96 96),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1136,Z5835,Z1136,Z1136⟩,⟨Z2343,Z6882,Z2343,Z2343⟩,⟨(R Z3118 u108 108),(R (R Z7532 u88 88) u104 104),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4883,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1429,(R (R Z6151 u44 44) u108 108),Z1429,Z1429⟩,⟨(R u113 Z2533 113),(R Z7051 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3351,(R (R Z7743 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z608,(R (R (R Z5146 u32 32) u78 78) u96 96),Z608,Z608⟩,⟨(R Z1920 u102 102),Z6559,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2700,(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),Z2700,Z2700⟩,⟨Z3637,Z7850,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,(R (R (R Z5607 u32 32) u96 96) u126 126),Z969,Z969⟩,⟨Z2143,Z6776,Z2143,Z2143⟩,⟨Z2976,Z7395,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z232 65),Z4642,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1205 u22 22),Z5864,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2361,Z6928,Z2361,Z2361⟩,⟨Z3198,(R Z7554 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z455,(R Z4903 u126 126),Z455,Z455⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6222 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2550 49),(R Z7092 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3439,Z7764,Z3439,Z3439⟩⟩,⟨⟨(R Z692 u30 30),(R Z5187 u78 78),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u38 Z1938 38),Z6615,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u38 Z2756 38),(R (R Z7250 u82 82) u104 104),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3682⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4078 u32 32) u96 96),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z985,(R (R Z5730 u32 32) u96 96),Z985,Z985⟩,⟨Z2172,(R Z6822 u104 104),Z2172,Z2172⟩,⟨(R u63 Z3024 63),(R (R Z7463 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z4757 u32 32) u78 78) u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5998,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6977 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z7618 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4991 u32 32) u93 93) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1788 u36 36),(R Z6350 u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2621 113),Z7143,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3495,(R Z7801 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z747 79),(R Z5255 u93 93),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2015,(R (R Z6678 u44 44) u108 108),Z2015,Z2015⟩,⟨(R u127 Z2834 127),(R (R Z7277 u82 82) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3722⟩⟩,⟨⟨⟨Z141,Z4246,Z141,Z141⟩,⟨(R Z1046 u22 22),(R (R Z5747 u32 32) u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2236 u108 108),(R (R Z6858 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3080,(R Z7503 u88 88),Z3080,Z3080⟩⟩,⟨⟨Z365,(R (R (R Z4838 u32 32) u93 93) u96 96),Z365,Z365⟩,⟨Z1382,Z6066,Z1382,Z1382⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z7022 u44 44) u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3270 63),(R Z7669 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z565,(R Z5066 u78 78),Z565,Z565⟩,⟨(R (R u100 Z1867 100) u104 104),Z6418,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R Z2671 u36 36),Z7170,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3561,(R Z7830 u104 104),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z793 79),(R Z5297 u126 126),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z2045 38),Z6721,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2878,(R Z7316 u88 88),Z2878,Z2878⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z948,Z5484,Z948,Z948⟩,⟨Z2121,(R Z6756 u82 82),Z2121,Z2121⟩,⟨(R u113 Z2943 113),Z7368,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z4537 u32 32) u96 96),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1167,Z5841,Z1167,Z1167⟩,⟨Z2348,Z6897,Z2348,Z2348⟩,⟨(R Z3122 u108 108),(R (R Z7539 u88 88) u104 104),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4888 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1436 90),(R (R Z6178 u82 82) u88 88),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2537 113),(R (R Z7063 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3359,(R Z7750 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R Z615 u108 108),(R Z5168 u78 78),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u38 Z1926 38),Z6570,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2719 49),(R (R Z7214 u82 82) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z973,(R (R (R Z5656 u32 32) u93 93) u96 96),Z973,Z973⟩,⟨Z2153,(R Z6796 u88 88),Z2153,Z2153⟩,⟨(R Z2990 u26 26),(R Z7416 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z239 65),Z4678,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1260 u26 26),Z5903,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u38 Z2365 38),(R Z6949 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R Z3203 u30 30),(R (R (R Z7560 u44 44) u88 88) u108 108),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z472,(R Z4918 u78 78),Z472,Z472⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6247,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2570 113),Z7112,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3455,Z7768,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z727 15),Z5209,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1942 38),(R (R (R Z6633 u44 44) u104 104) u108 108),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u38 Z2767 38),(R Z7255 u82 82),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4145 u32 32) u78 78) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z989,(R (R Z5734 u32 32) u96 96),Z989,Z989⟩,⟨(R Z2183 u108 108),Z6827,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3045 127),(R Z7472 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4766 u78 78),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z6011 u44 44) u108 108),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6996 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),Z7646,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z5009 u32 32) u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u100 Z1798 100),(R (R Z6374 u88 88) u104 104),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2632 113),(R (R (R Z7153 u44 44) u104 104) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3501,(R (R Z7811 u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5263 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2024 u104 104),(R (R Z6683 u44 44) u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2846 127),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3741⟩⟩,⟨⟨⟨Z162,Z4354,Z162,Z162⟩,⟨Z1065,(R (R (R Z5751 u32 32) u96 96) u126 126),Z1065,Z1065⟩,⟨Z2241,(R Z6866 u104 104),Z2241,Z2241⟩,⟨(R Z3092 u44 44),(R (R (R Z7507 u44 44) u88 88) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z374,(R (R Z4853 u32 32) u96 96),Z374,Z374⟩,⟨Z1392,(R (R Z6083 u44 44) u108 108),Z1392,Z1392⟩,⟨(R u49 Z2509 49),(R (R Z7030 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3298 127),(R (R Z7673 u44 44) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z579,(R Z5071 u78 78),Z579,Z579⟩,⟨Z1871,Z6454,Z1871,Z1871⟩,⟨(R u100 Z2681 100),(R (R Z7181 u82 82) u104 104),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3579,(R (R Z7835 u44 44) u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5303,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2083,Z6729,Z2083,Z2083⟩,⟨Z2884,Z7333,Z2884,Z2884⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,(R Z5505 u126 126),Z952,Z952⟩,⟨Z2130,(R Z6761 u82 82),Z2130,Z2130⟩,⟨(R u113 Z2953 113),(R (R (R Z7378 u44 44) u104 104) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4543 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1179 u88 88),(R Z5851 u126 126),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2352,(R Z6907 u82 82),Z2352,Z2352⟩,⟨(R u63 Z3128 63),(R (R Z7546 u88 88) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4893 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1470 u30 30),(R Z6198 u82 82),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2542 49),Z7074,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3397,(R (R Z7754 u44 44) u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z621 15),(R Z5175 u78 78),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u38 Z1930 38),(R (R Z6584 u44 44) u108 108),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2733 113),(R (R Z7231 u82 82) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4006 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z977,(R (R (R Z5661 u32 32) u93 93) u96 96),Z977,Z977⟩,⟨(R Z2158 u44 44),(R Z6802 u88 88),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3005,(R (R Z7429 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R u86 Z276 86),Z4694,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1277,Z5954,Z1277,Z1277⟩,⟨Z2375,(R Z6956 u88 88),Z2375,Z2375⟩,⟨(R u63 Z3235 63),(R Z7564 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z489,Z4929,Z489,Z489⟩,⟨Z1712,(R (R Z6275 u44 44) u108 108),Z1712,Z1712⟩,⟨(R Z2593 u82 82),Z7129,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3462,(R Z7780 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z734 15),Z5218,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1948 38),(R (R Z6654 u44 44) u108 108),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R (R Z2800 u102 102) u126 126),(R (R (R Z7267 u44 44) u82 82) u108 108),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4166 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1006,(R (R Z5738 u32 32) u96 96),Z1006,Z1006⟩,⟨Z2187,Z6842,Z2187,Z2187⟩,⟨(R u127 Z3056 127),Z7486,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4777,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1364,Z6026,Z1364,Z1364⟩,⟨Z2454,(R Z7009 u104 104),Z2454,Z2454⟩,⟨(R u127 Z3260 127),Z7651,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z544 79),Z5043,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1808,(R (R (R Z6382 u44 44) u88 88) u108 108),Z1808,Z1808⟩,⟨(R u113 Z2636 113),Z7159,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3524,(R Z7819 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5267 u32 32) u96 96) u126 126),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2029,Z6694,Z2029,Z2029⟩,⟨(R u127 Z2852 127),(R Z7291 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3760⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4454,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u86 Z1112 86),Z5820,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2319,Z6873,Z2319,Z2319⟩,⟨(R Z3097 u44 44),(R Z7511 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z378,(R (R Z4857 u32 32) u96 96),Z378,Z378⟩,⟨Z1403,(R Z6102 u82 82),Z1403,Z1403⟩,⟨(R u49 Z2524 49),Z7034,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3319,(R (R Z7680 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z5116 u32 32) u78 78) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1885,Z6486,Z1885,Z1885⟩,⟨Z2686,(R Z7192 u82 82),Z2686,Z2686⟩,⟨Z3593,Z7841,Z3593,Z3593⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5309 u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2090,Z6738,Z2090,Z2090⟩,⟨(R Z2906 u104 104),Z7340,(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3873,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z964,(R (R Z5602 u32 32) u96 96),Z964,Z964⟩,⟨Z2135,Z6771,Z2135,Z2135⟩,⟨Z2961,(R (R Z7388 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4550 u32 32) u96 96) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1189,Z5860,Z1189,Z1189⟩,⟨(R u38 Z2357 38),(R Z6915 u82 82),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R (R Z3175 u93 93) u126 126),(R (R Z7550 u88 88) u104 104),(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4899,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),(R Z7085 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3420,(R (R Z7760 u44 44) u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z659 79),(R Z5181 u78 78),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u38 Z1934 38),Z6607,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2744 113),(R Z7236 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4024,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z981,(R (R Z5726 u32 32) u96 96),Z981,Z981⟩,⟨Z2168,(R Z6811 u104 104),Z2168,Z2168⟩,⟨(R Z3012 u126 126),(R (R Z7448 u44 44) u108 108),(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4740 u32 32) u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1318 90),Z5982,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),Z6972,(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3241 63),(R (R Z7573 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u90 Z501 90),Z4935,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1763 u102 102),Z6310,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2597 49),Z7133,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3488,Z7794,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z742 79),Z5241,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1998,Z6667,Z1998,Z1998⟩,⟨(R u63 Z2814 63),(R (R (R (R Z7273 u44 44) u82 82) u104 104) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4212 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R (R Z5742 u32 32) u96 96) u126 126),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2214 u44 44),Z6846,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3063 127),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z349,(R Z4783 u126 126),Z349,Z349⟩,⟨Z1371,(R Z6046 u88 88),Z1371,Z1371⟩,⟨Z2478,(R (R (R Z7017 u44 44) u104 104) u108 108),Z2478,Z2478⟩,⟨(R u63 Z3265 63),(R (R Z7662 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z555 79),Z5051,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u100 Z1854 100),(R Z6395 u88 88),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2660,(R (R Z7165 u44 44) u108 108),Z2660,Z2660⟩,⟨Z3545,(R (R (R Z7825 u44 44) u104 104) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u15 Z765 15),Z5290,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2038,Z6710,Z2038,Z2038⟩,⟨Z2870,(R Z7310 u88 88),Z2870,Z2870⟩,Z3764⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z4522 u32 32) u96 96),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1130,Z5828,Z1130,Z1130⟩,⟨Z2329,(R (R Z6877 u44 44) u108 108),Z2329,Z2329⟩,⟨Z3108,(R Z7527 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R Z401 u104 104),Z4879,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1422 90),Z6138,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2528 113),(R Z7045 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3325,(R Z7734 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z599,(R (R (R Z5142 u32 32) u78 78) u96 96),Z599,Z599⟩,⟨Z1913,(R (R Z6550 u44 44) u108 108),Z1913,Z1913⟩,⟨Z2691,(R (R Z7202 u82 82) u88 88),Z2691,Z2691⟩,⟨Z3613,(R (R Z7846 u44 44) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z5432 u32 32) u96 96),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2108,Z6744,Z2108,Z2108⟩,⟨(R (R Z2910 u88 88) u104 104),Z7356,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3847,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z937,(R (R Z5461 u32 32) u96 96),Z937,Z937⟩,⟨Z2115,(R (R Z6750 u82 82) u88 88),Z2115,Z2115⟩,⟨(R u49 Z2930 49),Z7362,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z4532 u32 32) u96 96),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1148,(R Z5836 u126 126),Z1148,Z1148⟩,⟨Z2344,(R Z6884 u82 82),Z2344,Z2344⟩,⟨Z3119,(R Z7533 u88 88),Z3119,Z3119⟩⟩,⟨⟨Z406,Z4884,Z406,Z406⟩,⟨Z1430,Z6158,Z1430,Z1430⟩,⟨(R u113 Z2534 113),(R Z7054 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3352,Z7745,Z3352,Z3352⟩⟩,⟨⟨Z612,(R (R (R (R Z5147 u32 32) u78 78) u96 96) u126 126),Z612,Z612⟩,⟨(R Z1922 u102 102),Z6562,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2701 49),(R (R Z7211 u82 82) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3639,Z7852,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z970,Z5643,Z970,Z970⟩,⟨Z2144,(R (R Z6788 u44 44) u108 108),Z2144,Z2144⟩,⟨Z2977,(R (R Z7404 u88 88) u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z233 65),(R Z4646 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5865 u126 126),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u38 Z2362 38),Z6930,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R Z3200 u30 30),(R (R (R Z7557 u44 44) u88 88) u108 108),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z459,(R Z4904 u78 78),Z459,Z459⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6226 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2551 49),(R Z7093 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3451,Z7765,Z3451,Z3451⟩⟩,⟨⟨Z693,(R Z5188 u78 78),Z693,Z693⟩,⟨(R u38 Z1939 38),Z6619,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u38 Z2761 38),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3684⟩⟩,⟨⟨⟨Z88,(R (R Z4080 u32 32) u96 96),Z88,Z88⟩,⟨Z986,(R (R (R Z5731 u32 32) u96 96) u126 126),Z986,Z986⟩,⟨Z2179,(R (R Z6824 u44 44) u108 108),Z2179,Z2179⟩,⟨(R u63 Z3025 63),Z7466,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4760 u78 78),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z5999,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6978,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z7625 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z5004 u32 32) u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1789 u36 36),(R Z6354 u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2622 113),(R Z7145 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3496,(R (R Z7808 u44 44) u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5260 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2016,(R (R Z6679 u44 44) u108 108),Z2016,Z2016⟩,⟨(R u127 Z2837 127),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3733⟩⟩,⟨⟨⟨Z147,(R Z4250 u126 126),Z147,Z147⟩,⟨(R u86 Z1052 86),(R (R Z5748 u32 32) u96 96),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2237 u108 108),Z6861,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3084,(R Z7504 u88 88),Z3084,Z3084⟩⟩,⟨⟨Z366,(R Z4847 u93 93),Z366,Z366⟩,⟨Z1388,Z6070,Z1388,Z1388⟩,⟨(R Z2503 u108 108),(R (R Z7027 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3272 63),(R Z7670 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z568,(R Z5068 u78 78),Z568,Z568⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z6430 u44 44) u108 108),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R Z2672 u36 36),Z7171,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3572,(R Z7832 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5299,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u38 Z2046 38),(R Z6724 u104 104),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2880,(R Z7317 u88 88),Z2880,Z2880⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z949,Z5486,Z949,Z949⟩,⟨Z2122,(R (R Z6757 u82 82) u104 104),Z2122,Z2122⟩,⟨(R u113 Z2946 113),(R Z7370 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u100 Z187 100),(R (R Z4538 u32 32) u96 96),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1168,Z5843,Z1168,Z1168⟩,⟨Z2349,(R Z6901 u82 82),Z2349,Z2349⟩,⟨(R Z3123 u108 108),(R (R (R Z7541 u44 44) u88 88) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u1 Z415 1),Z4890,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1445 u96 96),(R (R Z6179 u82 82) u88 88),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u113 Z2538 113),Z7066,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3392,(R Z7751 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R Z616 u108 108),(R Z5169 u78 78),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u38 Z1927 38),Z6578,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2727 113),(R (R Z7220 u82 82) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z974,(R (R (R Z5658 u32 32) u93 93) u96 96),Z974,Z974⟩,⟨Z2154,(R Z6798 u88 88),Z2154,Z2154⟩,⟨Z2994,Z7424,Z2994,Z2994⟩⟩,⟨⟨Z244,Z4680,Z244,Z244⟩,⟨(R u90 Z1264 90),Z5907,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u38 Z2366 38),(R (R Z6952 u88 88) u104 104),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3232 63),(R Z7561 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4920 u78 78) u126 126),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6255,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2572 113),(R (R Z7113 u44 44) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3456,(R (R Z7771 u44 44) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z728 15),(R Z5210 u93 93),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1943 38),(R (R (R Z6634 u44 44) u104 104) u108 108),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2775 u22 22),(R Z7256 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4146 u32 32) u78 78) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z990,(R (R Z5735 u32 32) u96 96),Z990,Z990⟩,⟨(R Z2184 u108 108),Z6828,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3049 127),(R (R Z7479 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4772 u93 93),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1341,Z6014,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6997,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),(R (R Z7647 u44 44) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5010 u32 32) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u100 Z1799 100),(R (R Z6375 u88 88) u104 104),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2633 113),(R Z7154 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3505,Z7813,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5264 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2025 u104 104),(R (R Z6684 u44 44) u108 108),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2847 127),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3756⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4358,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1075 u93 93),(R (R (R Z5752 u32 32) u96 96) u126 126),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2295,(R Z6867 u104 104),Z2295,Z2295⟩,⟨(R Z3094 u44 44),(R Z7508 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z375,(R (R Z4854 u32 32) u96 96),Z375,Z375⟩,⟨Z1393,(R (R Z6084 u44 44) u108 108),Z1393,Z1393⟩,⟨(R u49 Z2510 49),Z7031,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R (R Z3316 u96 96) u126 126),Z7677,(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨Z582,(R (R Z5072 u78 78) u126 126),Z582,Z582⟩,⟨(R u38 Z1873 38),Z6458,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u100 Z2683 100),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3585,(R (R Z7836 u44 44) u108 108),Z3585,Z3585⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5306 u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2084,Z6730,Z2084,Z2084⟩,⟨Z2885,(R Z7336 u104 104),Z2885,Z2885⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z960,(R (R (R Z5587 u32 32) u93 93) u96 96),Z960,Z960⟩,⟨Z2131,(R Z6762 u82 82),Z2131,Z2131⟩,⟨(R u113 Z2955 113),(R Z7380 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4544 u32 32) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1180 u88 88),Z5853,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u38 Z2353 38),(R Z6909 u82 82),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3140 63),(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4894,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1471 u30 30),(R Z6202 u82 82),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2543 49),(R (R Z7077 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3399,Z7755,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5177 u78 78) u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 Z1931 38),Z6594,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2738 113),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4007 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z978,(R (R (R (R Z5662 u32 32) u93 93) u96 96) u126 126),Z978,Z978⟩,⟨(R Z2159 u44 44),(R Z6803 u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u90 Z3006 90),Z7444,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u86 Z285 86),Z4696,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1287 u93 93),(R Z5962 u82 82),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R (R Z2395 u102 102) u126 126),(R Z6957 u88 88),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u63 Z3236 63),(R Z7565 u88 88),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u90 Z495 90),Z4931,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1736 u36 36),(R (R Z6276 u44 44) u108 108),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2594,(R Z7130 u104 104),Z2594,Z2594⟩,⟨Z3463,(R (R Z7787 u44 44) u108 108),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z735 15),Z5220,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1950 38),(R (R Z6655 u44 44) u108 108),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2806,(R Z7268 u82 82),Z2806,Z2806⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4174 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1016,(R (R Z5739 u32 32) u96 96),Z1016,Z1016⟩,⟨(R Z2188 u108 108),(R (R Z6843 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3057 127),(R Z7489 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4780,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1366,Z6030,Z1366,Z1366⟩,⟨(R Z2475 u44 44),(R (R Z7011 u44 44) u108 108),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3261 127),(R Z7653 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z545 79),Z5044,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1817,(R (R (R Z6383 u44 44) u88 88) u108 108),Z1817,Z1817⟩,⟨Z2645,Z7162,Z2645,Z2645⟩,⟨Z3525,(R Z7821 u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z760 15),Z5286,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z2032 38),Z6695,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2855,(R Z7292 u82 82),Z2855,Z2855⟩,Z3761⟩⟩,⟨⟨⟨Z172,(R (R (R Z4470 u32 32) u93 93) u96 96),Z172,Z172⟩,⟨(R u94 (R u86 Z1122 86) 94),Z5825,(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2326,(R (R Z6874 u44 44) u108 108),Z2326,Z2326⟩,⟨Z3099,(R Z7523 u88 88),Z3099,Z3099⟩⟩,⟨⟨Z379,(R (R (R Z4858 u32 32) u96 96) u126 126),Z379,Z379⟩,⟨Z1404,(R Z6103 u82 82),Z1404,Z1404⟩,⟨(R u113 Z2525 113),(R Z7037 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,(R (R Z7681 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R (R Z5127 u32 32) u78 78) u93 93) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1897,Z6534,Z1897,Z1897⟩,⟨(R u100 Z2687 100),(R Z7194 u82 82),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3594,(R (R Z7843 u44 44) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5310,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2093,(R Z6741 u104 104),Z2093,Z2093⟩,⟨(R Z2907 u88 88),Z7341,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z965,(R (R Z5604 u32 32) u96 96),Z965,Z965⟩,⟨Z2136,(R Z6772 u104 104),Z2136,Z2136⟩,⟨Z2965,(R (R Z7389 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4552 u32 32) u96 96) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1192,(R Z5861 u126 126),Z1192,Z1192⟩,⟨Z2358,(R Z6918 u88 88),Z2358,Z2358⟩,⟨Z3182,(R (R Z7551 u88 88) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z449 65),(R Z4900 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),(R (R Z7088 u88 88) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3432,(R (R Z7761 u44 44) u108 108),Z3432,Z3432⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R (R Z5182 u78 78) u126 126),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R u38 Z1935 38),(R (R Z6610 u44 44) u108 108),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2745 113),(R Z7237 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4034,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z982,(R (R Z5727 u32 32) u96 96),Z982,Z982⟩,⟨Z2169,Z6812,Z2169,Z2169⟩,⟨Z3018,Z7450,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z305 15),Z4743,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5990,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),Z6973,(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3242 63),(R (R Z7592 u44 44) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4936 u126 126),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1765,Z6318,Z1765,Z1765⟩,⟨(R u49 Z2598 49),Z7134,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3489,(R (R (R Z7798 u44 44) u104 104) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5247 u32 32) u93 93) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1999,(R (R Z6674 u44 44) u108 108),Z1999,Z1999⟩,⟨(R u63 Z2815 63),(R (R Z7274 u82 82) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4222,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1021 u88 88),(R (R Z5744 u32 32) u96 96),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2215,Z6847,Z2215,Z2215⟩,⟨Z3068,(R Z7497 u88 88),Z3068,Z3068⟩⟩,⟨⟨Z353,(R (R Z4802 u32 32) u96 96),Z353,Z353⟩,⟨Z1375,Z6050,Z1375,Z1375⟩,⟨(R Z2479 u44 44),(R Z7018 u104 104),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3266 63),Z7665,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z556 79),Z5054,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u100 Z1860 100),(R Z6398 u88 88),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2665,(R (R Z7166 u44 44) u108 108),Z2665,Z2665⟩,⟨Z3546,(R (R (R Z7826 u44 44) u104 104) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z767 15),(R Z5291 u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2039,Z6713,Z2039,Z2039⟩,⟨Z2871,(R Z7311 u88 88),Z2871,Z2871⟩,Z3765⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z4524 u32 32) u96 96),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1132,Z5832,Z1132,Z1132⟩,⟨Z2338,Z6879,Z2338,Z2338⟩,⟨Z3110,(R Z7528 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4880,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1423 90),Z6139,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2529 113),(R (R Z7046 u82 82) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3326,(R (R Z7736 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z602,(R (R (R Z5143 u32 32) u78 78) u96 96),Z602,Z602⟩,⟨Z1917,(R (R Z6551 u44 44) u108 108),Z1917,Z1917⟩,⟨(R u100 Z2692 100),(R (R Z7203 u82 82) u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3620,(R (R Z7847 u44 44) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R (R Z5443 u32 32) u93 93) u96 96),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2109,Z6745,Z2109,Z2109⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7357 u44 44) u108 108),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32280 ok32280)
