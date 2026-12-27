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
private def s37344 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293523) (lf 1098979471933243440) (lf 57349)) (node (lf 10805780625) (lf 1116971880747565072) (lf 10805780625) (lf 10805780625)) (node (lf 61028197556295) (lf 9150566962934502342742) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 1098953083654373384) (lf 1957999) (lf 1957999))) (node (node (lf 9740061028098951421956) (lf 10939293754) (lf 127555697705016) (lf 9740061028098951421956)) (node (lf 127554691580040) (lf 1080947481775046680) (lf 127554691580040) (lf 127554691580040)) (node (lf 134704470319253) (lf 909832138022010900) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712114419) (lf 8707908114877520871436) (lf 16712114419) (lf 16712114419))) (node (node (lf 44533509398537) (lf 954858789453594670) (lf 134154512400466) (lf 44533509398537)) (node (lf 31339772796951) (lf 9150404808059149271080) (lf 31339772796951) (lf 31339772796951)) (node (lf 15034196180) (lf 14966784056) (lf 15034196180) (lf 15034196180)) (node (lf 1007711) (lf 882798990016725028) (lf 1007711) (lf 1007711))) (node (node (lf 31337759285257) (lf 963849490866077712) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630279) (lf 9150593962542034059310) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 9002641686692668473352) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 101166210285606) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597579) (lf 3440993) (lf 115454224498736) (lf 1597579)) (node (lf 1315106069256880132) (lf 7895963151853741735960) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5436465169) (lf 105015306608690) (lf 5436465169) (lf 5436465169)) (node (lf 16040911055) (lf 828739301008506892) (lf 16040911055) (lf 16040911055))) (node (node (lf 6198790635083801870468) (lf 954852740864573456) (lf 1062957271447371844) (lf 6198790635083801870468)) (node (lf 1433647) (lf 963865983540641820) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 115461539381284) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 93468420816916) (lf 16577880279) (lf 16577880279))) (node (node (lf 1204243) (lf 113260637044794) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 8855392010868080934952) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 141302345474209) (lf 909835989198389318) (lf 141302345474209) (lf 141302345474209)) (node (lf 2105473) (lf 909828284765110308) (lf 2105473) (lf 2105473))) (node (node (lf 1269787) (lf 6715398548333900709904) (lf 1269787) (lf 1269787)) (node (lf 15637979273) (lf 8043744286519220420662) (lf 15637979273) (lf 15637979273)) (node (lf 66528037642281) (lf 74772159692808) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326251) (lf 8707773021182350671910) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 1062977062656868400) (lf 13221568645)) (node (lf 8486322024707362447522) (lf 8043600154838469885976) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 133605092925651) (lf 945860934235734024) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279994892218925104) (lf 1044912086343614476) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1155085) (lf 927831143637172248) (lf 8707773038774536716358) (lf 1155085)) (node (lf 62125695688745) (lf 981901273039798300) (lf 62125695688745) (lf 62125695688745)) (node (lf 120410684874907) (lf 1062940778773078054) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283625) (lf 882786896194338836) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1220629) (lf 1080980469741125716) (lf 1220629) (lf 1220629)) (node (lf 101717107875993) (lf 1080956277868068904) (lf 101717107875993) (lf 101717107875993)) (node (lf 1925351) (lf 1564752) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 111056043720740) (lf 3187075) (lf 3187075))) (node (node (lf 270359) (lf 9150404794865009737744) (lf 270359) (lf 270359)) (node (lf 1053962173398212802) (lf 8043735292514105196622) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15638241449) (lf 909801896485978120) (lf 15638241449) (lf 15638241449)) (node (lf 3350935) (lf 828755795293700138) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 9002893914660080746552) (lf 13355786375)) (node (lf 26940786647049) (lf 927825094444171288) (lf 26940786647049) (lf 26940786647049)) (node (lf 64327672045651) (lf 891817738975625228) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662515) (lf 909804095912099852) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956871) (lf 783718705078321192) (lf 8707854105766852788298) (lf 9731956871)) (node (lf 16308920467) (lf 136347764326428) (lf 16308920467) (lf 16308920467)) (node (lf 6510321749) (lf 120959097602096) (lf 6510321749) (lf 6510321749)) (node (lf 16846315739) (lf 9002956945263654748180) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838675991) (lf 6715299469142098378768) (lf 5838675991) (lf 5838675991)) (node (lf 175930450837536) (lf 8043708253324154880046) (lf 175930450837536) (lf 175930450837536)) (node (lf 7852630117) (lf 15839518828) (lf 7852630117) (lf 7852630117)) (node (lf 3522833) (lf 1062977062656868388) (lf 3522833) (lf 3522833))) (node (node (lf 1564827) (lf 8855391997673941401616) (lf 1564827) (lf 1564827)) (node (lf 7315529797) (lf 1008919574550937678) (lf 7315529797) (lf 7315529797)) (node (lf 16040943819) (lf 9002839845076273135624) (lf 16040943819) (lf 16040943819)) (node (lf 3260743) (lf 8707908131370195288106) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 990899676335603760) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 927825091356753944) (lf 1335331) (lf 1335331)) (node (lf 100949364644900102929432590) (lf 1008923972597448790) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584210991) (lf 127552476479496) (lf 7584210991) (lf 7584210991))) (node (node (lf 10268778631) (lf 756683904920084496) (lf 8707854095871248138296) (lf 10268778631)) (node (lf 1400875) (lf 927833887449874460) (lf 1400875) (lf 1400875)) (node (lf 134704470204565) (lf 9932890132) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114389) (lf 909808493555646484) (lf 16712114389) (lf 16712114389))) (node (node (lf 82209907429028706310520840) (lf 1080959579020197934) (lf 129757136912476) (lf 82209907429028706310520840)) (node (lf 11437512781245968695318) (lf 1008898681950650408) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 778327) (lf 891820491177246788) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 97859890708516) (lf 2105595) (lf 2105595))) (node (node (lf 10330428900450345598984) (lf 79173158928400) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12027736550504384708614) (lf 1116988373421981742) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 7231790284410349322248) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 882796791798988838) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3539297) (lf 129749620490288) (lf 1089541)) (node (lf 56628540137479) (lf 756688308603781144) (lf 56628540137479) (lf 56628540137479)) (node (lf 7584096337) (lf 120959097626716) (lf 7584096337) (lf 7584096337)) (node (lf 1974385) (lf 9395535884) (lf 1974385) (lf 1974385))) (node (node (lf 2885804043) (lf 1080953530431176720) (lf 9002956971651933814852) (lf 2885804043)) (node (lf 61026049777679) (lf 95665833492508) (lf 61026049777679) (lf 61026049777679)) (node (lf 1108007568553951382) (lf 120959097602084) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577650871) (lf 81369229557780) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 10939760698) (lf 5570207763) (lf 5570207763)) (node (lf 3825655833) (lf 8265105207707556298792) (lf 3825655833) (lf 3825655833)) (node (lf 1153045214564941984) (lf 14966898758) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056893) (lf 1044936275599491108) (lf 1056893) (lf 1056893))) (node (node (lf 14698111123) (lf 7895990169053459496976) (lf 14698111123) (lf 14698111123)) (node (lf 127556637982856) (lf 8265123229802647207990) (lf 127556637982856) (lf 127556637982856)) (node (lf 13282196226605860044840) (lf 1062924286098178056) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3162419) (lf 9002956955159259398182) (lf 3162419) (lf 3162419)))) (node (node (node (lf 882786900221427845) (lf 3506545) (lf 107764085456946) (lf 882786900221427845)) (node (lf 1384489) (lf 819738703387082776) (lf 1384489) (lf 1384489)) (node (lf 133604958691475) (lf 1044940126038065160) (lf 133604958691475) (lf 133604958691475)) (node (lf 1153054011731837160) (lf 7231952416195958210572) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731940491) (lf 92369915805724) (lf 129755660517446) (lf 9731940491)) (node (lf 3288670225) (lf 116556554731548) (lf 3288670225) (lf 3288670225)) (node (lf 9224371956933029609626) (lf 12819185706) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302812360888) (lf 8560172037099036901396) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10182981044251920580612) (lf 117658683932758) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711622825) (lf 8264961095818015064110) (lf 16711622825) (lf 16711622825)) (node (lf 1990891) (lf 14093639762) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 115454224498724) (lf 3285391) (lf 3285391))) (node (node (lf 221199) (lf 1080943082922786832) (lf 221199) (lf 221199)) (node (lf 8634058124478159274122) (lf 954876379022393422) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712016041) (lf 1044909887320358920) (lf 16712016041) (lf 16712016041)) (node (lf 3473729) (lf 882798990822244394) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355901063) (lf 3416479) (lf 909828285167910968) (lf 13355901063)) (node (lf 57727112224777) (lf 9150539907251877609496) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327135158293) (lf 9396019212) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315699) (lf 9395896332) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706443) (lf 927833893154439208) (lf 1062964968028782672) (lf 13892706443)) (node (lf 12416606357) (lf 7822203205952626606120) (lf 12416606357) (lf 12416606357)) (node (lf 6510321693) (lf 134153237332016) (lf 6510321693) (lf 6510321693)) (node (lf 70926889558125) (lf 134150351650836) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10268893319) (lf 7895891089861657165840) (lf 10268893319) (lf 10268893319)) (node (lf 581699) (lf 927837189072076846) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1062970465587028060) (lf 7852564517) (lf 7852564517)) (node (lf 3326229) (lf 801731996492890150) (lf 3326229) (lf 3326229))) (node (node (lf 8191210140627507527822) (lf 8265105194513416765456) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315529741) (lf 8265105231896812109908) (lf 7315529741) (lf 7315529741)) (node (lf 15772246187) (lf 107761266884616) (lf 15772246187) (lf 15772246187)) (node (lf 3293515) (lf 11945787440) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 108857020432432) (lf 1335429)) (node (lf 417827) (lf 1008889885857382424) (lf 417827) (lf 417827)) (node (lf 131405532684431) (lf 8855446081551400173658) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449731119) (lf 9003001974662858768392) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731907717) (lf 783715955024183312) (lf 8707755023276515573828) (lf 9731907717)) (node (lf 15771984011) (lf 1008898681950502940) (lf 15771984011) (lf 15771984011)) (node (lf 1098995421161226388) (lf 1062930883168428052) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147479) (lf 747678905225494548) (lf 8121147479) (lf 8121147479))) (node (node (lf 79724190736521) (lf 1116999921649516590) (lf 134156257230956) (lf 79724190736521)) (node (lf 135802102669491) (lf 7822347321140702724136) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827031) (lf 13154902084) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 393252) (lf 2056439) (lf 2056439))) (node (node (lf 101715094446217) (lf 7600815242275805528080) (lf 101715094446217) (lf 101715094446217)) (node (lf 15503909063) (lf 7896134305132256542774) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 8117233999950018412552) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 8707745999584586399782) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 1044950569250865200) (lf 4630585349)) (node (lf 96218610196615) (lf 7822203197156533583896) (lf 96218610196615) (lf 96218610196615)) (node (lf 12396716473473078771728) (lf 860280996443275272) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129722695729) (lf 747674509326467084) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11476770955) (lf 79173158985744) (lf 134153572876356) (lf 11476770955)) (node (lf 131403384971431) (lf 954876376337989660) (lf 131403384971431) (lf 131403384971431)) (node (lf 104576584825608357357961242) (lf 134153237332004) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528440295481) (lf 1062930883168043028) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12013707411) (lf 1008919577168183374) (lf 12013707411) (lf 12013707411)) (node (lf 3825541145) (lf 8265123222106065813544) (lf 3825541145) (lf 3825541145)) (node (lf 876647) (lf 945866978798223434) (lf 876647) (lf 876647)) (node (lf 8657969249) (lf 909834881834975268) (lf 8657969249) (lf 8657969249))) (node (node (lf 51129237020685) (lf 9150368766067990708240) (lf 51129237020685) (lf 51129237020685)) (node (lf 6107553867) (lf 1116992771468492854) (lf 6107553867) (lf 6107553867)) (node (lf 16712016103) (lf 7453232278088559411208) (lf 16712016103) (lf 16712016103)) (node (lf 3424567) (lf 134151559610406) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617319431) (lf 3309941) (lf 129754318340146) (lf 2617319431)) (node (lf 57727112241189) (lf 1116976278525132824) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605361344659) (lf 666609717040283660) (lf 133605361344659) (lf 133605361344659)) (node (lf 140753663525096) (lf 101164465455116) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1140973579) (lf 100066497314844) (lf 990902974870585418) (lf 1140973579)) (node (lf 11216124826914795094032) (lf 1117010363385823260) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6510321755) (lf 107764957872176) (lf 6510321755) (lf 6510321755)) (node (lf 1153058410180968632) (lf 909808493958610964) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14295408787) (lf 1117015863829921888) (lf 14295408787) (lf 14295408787)) (node (lf 1414197357163462698) (lf 927837185984905262) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1990819) (lf 14765514844) (lf 1990819) (lf 1990819)) (node (lf 3178761) (lf 129749620490276) (lf 3178761) (lf 3178761))) (node (node (lf 10551960966120767406094) (lf 8043708236831480463376) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 5436432397) (lf 9150548944137946316878) (lf 5436432397) (lf 5436432397)) (node (lf 7315742795) (lf 7748434226463977652232) (lf 7315742795) (lf 7315742795)) (node (lf 3178821) (lf 108863060230186) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13745036271623) (lf 3359103) (lf 12348686392) (lf 13745036271623)) (node (lf 57728185999369) (lf 9150548914451132366872) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327135043605) (lf 1044912086343999500) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867123) (lf 115458116829196) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7600842263877932630150) (lf 1080956280485314600) (lf 16375513168) (lf 7600842263877932630150)) (node (lf 16443138197) (lf 9150368779262130241576) (lf 16443138197) (lf 16443138197)) (node (lf 68725718556701) (lf 12819251250) (lf 68725718556701) (lf 68725718556701)) (node (lf 14020102025499227619420) (lf 9003056024455457079316) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14429642899) (lf 9150269686876188377104) (lf 14429642899) (lf 14429642899)) (node (lf 1630403) (lf 9150539919346505515054) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 5460866824533992112136) (lf 15638241477) (lf 15638241477)) (node (lf 3375389) (lf 91264834207782) (lf 3375389) (lf 3375389))) (node (node (lf 270365) (lf 8265123208911926280208) (lf 270365) (lf 270365)) (node (lf 7315628045) (lf 8265123246295321624660) (lf 7315628045) (lf 7315628045)) (node (lf 7584194667) (lf 9002893888271801679880) (lf 7584194667) (lf 7584194667)) (node (lf 3457359) (lf 891813885987192880) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 111056043720752) (lf 1335431)) (node (lf 1315073083908046852) (lf 6420223625954293252120) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1071978770998018190) (lf 9150666047623862812768) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194319) (lf 7231790286609372577804) (lf 16175194319) (lf 16175194319))) (node (node (lf 92919001391241) (lf 89619861815312) (lf 8707773037675025088580) (lf 92919001391241)) (node (lf 1941675) (lf 819750793317302300) (lf 1941675) (lf 1941675)) (node (lf 47834326425623) (lf 105015306240036) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130803) (lf 8707610881700160389140) (lf 16712130803) (lf 16712130803))) (node (node (lf 79724123619464) (lf 963870386754863158) (lf 79724123619464) (lf 79724123619464)) (node (lf 135801968418983) (lf 8855364989270316662824) (lf 135801968418983) (lf 135801968418983)) (node (lf 12986944728738600452128) (lf 1044942872669577284) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2023615) (lf 134148203610148) (lf 2023615) (lf 2023615))) (node (node (lf 828750302635278484) (lf 8264898028930557345808) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8486466157489704943750) (lf 9150512902146787754038) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 74770012209160) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424553) (lf 108862791794726) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630683653) (lf 3342697) (lf 16375513136) (lf 4630683653)) (node (lf 100617059360903) (lf 783709906368053272) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438002440724053245970) (lf 882780300131205128) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 111225898279995991999184944) (lf 882782497342357516) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 11476885643) (lf 89620398440472) (lf 8707908145663846449220) (lf 11476885643)) (node (lf 1071961176664227982) (lf 1080977167783411740) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510733439131) (lf 12819152934) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872528070710259515448) (lf 101165002326036) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12013756563) (lf 113260637421646) (lf 12013756563) (lf 12013756563)) (node (lf 11511308765289750265880) (lf 8855446054063609479208) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1925349) (lf 990902975072010314) (lf 1925349) (lf 1925349)) (node (lf 17249018081) (lf 1044942872669356068) (lf 17249018081) (lf 17249018081))) (node (node (lf 10478164982626875817996) (lf 7822239221555506102288) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 129207314800843) (lf 1080980466318344250) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175145189) (lf 93467615510536) (lf 16175145189) (lf 16175145189)) (node (lf 3391803) (lf 990885382684278826) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4765048839) (lf 3424633) (lf 7748515317645549535288) (lf 4765048839)) (node (lf 31338833174537) (lf 8043708241229526974488) (lf 31338833174537) (lf 31338833174537)) (node (lf 8929206032956583854226) (lf 860285394758287372) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7718199347) (lf 107761535320076) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723147) (lf 117658683621404) (lf 120959835799626) (lf 5301723147)) (node (lf 11289920813158002606098) (lf 1080987063388209180) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725718605909) (lf 115461539381296) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615707) (lf 990873288056635412) (lf 8389615707) (lf 8389615707))) (node (node (lf 14295408773) (lf 136350381604984) (lf 14295408773) (lf 14295408773)) (node (lf 1564847) (lf 1080959575597203502) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 15570108511) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 15570108452) (lf 3326217) (lf 3326217))) (node (node (lf 1564833) (lf 927820696397660176) (lf 1564833) (lf 1564833)) (node (lf 7315628107) (lf 9150566958536455831630) (lf 7315628107) (lf 7315628107)) (node (lf 16040960235) (lf 101164197019656) (lf 16040960235) (lf 16040960235)) (node (lf 3342661) (lf 1062942977796210730) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79790579942186610048679940) (lf 3506559) (lf 1098979471933440056) (lf 79790579942186610048679940)) (node (lf 128104447402121) (lf 8855446045267516456984) (lf 128104447402121) (lf 128104447402121)) (node (lf 134705007206611) (lf 828743701672427540) (lf 134705007206611) (lf 134705007206611)) (node (lf 13724936103172250681444) (lf 134149814779916) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 44531361898505) (lf 819750800632234030) (lf 1099008059235991632) (lf 44531361898505)) (node (lf 2007189) (lf 7822239234749645635624) (lf 2007189) (lf 2007189)) (node (lf 123160135155924) (lf 882810542673657912) (lf 123160135155924) (lf 123160135155924)) (node (lf 1056879) (lf 91264834125860) (lf 1056879) (lf 1056879))) (node (node (lf 7896026202252887867526) (lf 819734300642738192) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11953940565910645915652) (lf 963865986091106350) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1099008067021611204) (lf 630578719991365640) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3522845) (lf 1062940778772693030) (lf 3522845) (lf 3522845))) (node (node (lf 6509830169) (lf 9150593946049359642640) (lf 6509830169) (lf 6509830169)) (node (lf 12249124504285802479628) (lf 1080980467123880020) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 13429788193594314408036) (lf 9127460872) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293521) (lf 12348489776) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 90117) (lf 3342675) (lf 909834881834975280) (lf 90117)) (node (lf 15100813465) (lf 756688302966538264) (lf 15100813465) (lf 15100813465)) (node (lf 43435743043599) (lf 981902374833176662) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211051) (lf 115457848393736) (lf 7584211051) (lf 7584211051))) (node (node (lf 84122371432583) (lf 734170311808974864) (lf 129754720993336) (lf 84122371432583)) (node (lf 1044936279962468488) (lf 1116976278794076184) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134705007206597) (lf 909808494965243924) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662549) (lf 747678904554389524) (lf 16443662549) (lf 16443662549))) (node (node (lf 44533509529617) (lf 963865988708352046) (lf 9003002015344788996178) (lf 44533509529617)) (node (lf 65424767508531) (lf 819747499480105000) (lf 65424767508531) (lf 65424767508531)) (node (lf 1826911) (lf 990893079467360312) (lf 1826911) (lf 1826911)) (node (lf 974943) (lf 909820588183601188) (lf 974943) (lf 974943))) (node (node (lf 31338296188937) (lf 1008885487810871312) (lf 31338296188937) (lf 31338296188937)) (node (lf 12027736550504854511682) (lf 1008901982364893230) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274535) (lf 666607514057605128) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 8560118003799113007142) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3473761) (lf 655408) (lf 1335443)) (node (lf 1368103) (lf 8264898033328603856920) (lf 1368103) (lf 1368103)) (node (lf 62128917192783) (lf 105015709261880) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911023) (lf 882782497342259212) (lf 16040911023) (lf 16040911023))) (node (node (lf 1138699) (lf 954870333050617872) (lf 1098986069003206724) (lf 1138699)) (node (lf 26941189349415) (lf 1008901980485435420) (lf 26941189349415) (lf 26941189349415)) (node (lf 118211661586583) (lf 115455096930340) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 8707628896098669903892) (lf 16577880247) (lf 16577880247))) (node (node (lf 1543675923) (lf 117658683621434) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 9150539916047970631720) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140752589668572) (lf 945864786217418822) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658067577) (lf 101160438923300) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959660571) (lf 783705503892357136) (lf 3959660571) (lf 3959660571)) (node (lf 15570878660) (lf 8265105215404137693238) (lf 15570878660) (lf 15570878660)) (node (lf 108807751488355205487820840) (lf 9127100424) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359023) (lf 11140726822) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000375941) (lf 3375473) (lf 1099005860212703280) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 8264961083723387158552) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211795902611) (lf 12818907144) (lf 118211795902611) (lf 118211795902611)) (node (lf 132507192107241) (lf 1062926485121531916) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1946263563) (lf 1008895936929988632) (lf 13288210502) (lf 1946263563)) (node (lf 3288719377) (lf 1008922871206674460) (lf 3288719377) (lf 3288719377)) (node (lf 9224371956933029675210) (lf 105014769352746) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238713) (lf 7748515297854340235284) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15944596496389) (lf 1008923975214694486) (lf 15944596496389) (lf 15944596496389)) (node (lf 136901614297257) (lf 1116985074887098408) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990887) (lf 778320) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 13556596772) (lf 3195139) (lf 3195139))) (node (node (lf 270351) (lf 819734305340571664) (lf 270351) (lf 270351)) (node (lf 981897982089117834) (lf 8265096221399022469198) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712081641) (lf 74772159791112) (lf 16712081641) (lf 16712081641)) (node (lf 3375425) (lf 101166478721066) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 891813886658396216) (lf 11208351879)) (node (lf 57727649128485) (lf 7896161310237346398232) (lf 57727649128485) (lf 57727649128485)) (node (lf 51132995624981) (lf 909832137485139980) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880275) (lf 111060070252556) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745239183) (lf 878297596123529256) (lf 8707908148962381332554) (lf 11745239183)) (node (lf 133602945163411) (lf 6715398561528040243240) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725987057749) (lf 120952655151152) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250203) (lf 120956211920916) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838659603) (lf 684626312090026000) (lf 5838659603) (lf 5838659603)) (node (lf 175930450772000) (lf 8265069182209072152622) (lf 175930450772000) (lf 175930450772000)) (node (lf 7315693637) (lf 16376127604) (lf 7315693637) (lf 7315693637)) (node (lf 3195157) (lf 1099005860212703268) (lf 3195157) (lf 3195157))) (node (node (lf 1237135) (lf 9150539902853831098384) (lf 1237135) (lf 1237135)) (node (lf 5436383245) (lf 9150666037728258162766) (lf 5436383245) (lf 5436383245)) (node (lf 16040943787) (lf 7453367386077380771848) (lf 16040943787) (lf 16040943787)) (node (lf 3293511) (lf 828760191729549360) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1044942872669356080) (lf 1106053)) (node (lf 303139) (lf 954846689523630104) (lf 303139) (lf 303139)) (node (lf 131405532717255) (lf 9150666042126304673878) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449960527) (lf 129751499767816) (lf 7449960527) (lf 7449960527))) (node (node (lf 11342520455) (lf 756694357259911184) (lf 8707908139066776682552) (lf 11342520455)) (node (lf 10994736874783047434250) (lf 954855485616750620) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1098999269653364932) (lf 990873288258060308) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443547861) (lf 81369229459476) (lf 16443547861) (lf 16443547861))) (node (node (lf 82209907429036952849072140) (lf 1080959575597277230) (lf 134155183489116) (lf 82209907429036952849072140)) (node (lf 11437512781245968597014) (lf 1080956277062320168) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 778319) (lf 909834889686761540) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 101158828245028) (lf 2105591) (lf 2105591))) (node (node (lf 84122774184073) (lf 6420223621556246741008) (lf 84122774184073) (lf 84122774184073)) (node (lf 14430101703) (lf 954863182198292534) (lf 14430101703) (lf 14430101703)) (node (lf 15638257863) (lf 666607517010395144) (lf 15638257863) (lf 15638257863)) (node (lf 3260709) (lf 7748515307749944885286) (lf 3260709) (lf 3260709)))) (node (node (node (lf 872488965) (lf 3162467) (lf 134148203872304) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 6715398552731947221016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6510223377) (lf 129755190755423) (lf 6510223377) (lf 6510223377)) (node (lf 62129856946281) (lf 1062926485121433612) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033517067) (lf 1080971122617221136) (lf 120959433146436) (lf 5033517067)) (node (lf 11142328842871013425166) (lf 954863182198259740) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1108007568553853078) (lf 120952655151140) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9150697582724241866934) (lf 9932505108) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570453523) (lf 954876381639639118) (lf 5570453523) (lf 5570453523)) (node (lf 8120639543) (lf 8855401018067335692328) (lf 8120639543) (lf 8120639543)) (node (lf 140752589668512) (lf 1062958376529264710) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658034801) (lf 1062950674377408548) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111115) (lf 8043564121643404345360) (lf 14698111115) (lf 14698111115)) (node (lf 15570878600) (lf 9150593966940080570422) (lf 15570878600) (lf 15570878600)) (node (lf 13282196226605860028456) (lf 1098953083654012936) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3309875) (lf 120957419880486) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1105927) (lf 3539313) (lf 945853783786258482) (lf 1105927)) (node (lf 26940786663461) (lf 927825091356999704) (lf 26940786663461) (lf 26940786663461)) (node (lf 133605361377491) (lf 1062954524547579912) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507124990184) (lf 7305739392490930634764) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9731940485) (lf 107213658325020) (lf 134153707094086) (lf 9731940485)) (node (lf 7583703081) (lf 981902372551442460) (lf 7583703081) (lf 7583703081)) (node (lf 9224371956382669815962) (lf 11409285162) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315284664) (lf 8707745989688981749780) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10182981046450943836164) (lf 1008926174237950042) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711622809) (lf 8855256906177794457646) (lf 16711622809) (lf 16711622809)) (node (lf 1925315) (lf 1044950575089516626) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 655396) (lf 3293443) (lf 3293443))) (node (node (lf 778267) (lf 1116971880478621712) (lf 778267) (lf 778267)) (node (lf 5436432453) (lf 8043744299713359953998) (lf 5436432453) (lf 5436432453)) (node (lf 9150666052579048063144) (lf 1062924286098276360) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3506497) (lf 107763548586026) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13356032135) (lf 3473789) (lf 111063023042616) (lf 13356032135)) (node (lf 31339370061833) (lf 8043744270026546003992) (lf 31339370061833) (lf 31339370061833)) (node (lf 64327672045637) (lf 14966423564) (lf 64327672045637) (lf 64327672045637)) (node (lf 16309182643) (lf 990868890010124300) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222791) (lf 927848736896958504) (lf 14764703824) (lf 11745222791)) (node (lf 16443187379) (lf 7895990182247599030312) (lf 16443187379) (lf 16443187379)) (node (lf 68725987057693) (lf 882810542271004722) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 8560280123490093989908) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282175639) (lf 8043465042451602014224) (lf 12282175639) (lf 12282175639)) (node (lf 614467) (lf 7896161322331974303790) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 1062977062656868447) (lf 6778560549) (lf 6778560549)) (node (lf 3375385) (lf 828753594659766310) (lf 3375385) (lf 3375385))) (node (node (lf 1318945) (lf 8855401004873196158992) (lf 1318945) (lf 1318945)) (node (lf 7315628101) (lf 8855401042256591503444) (lf 7315628101) (lf 7315628101)) (node (lf 9224444023324234301610) (lf 8117450172732132589576) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391821) (lf 990889780730806320) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 945864778902454320) (lf 1597573)) (node (lf 1368227) (lf 1080947480969052184) (lf 1368227) (lf 1368227)) (node (lf 1071978770998051014) (lf 9150593986731289870426) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 110620845065368920025317422) (lf 8707908112678497615880) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 92919001325701) (lf 878297594512916496) (lf 909834882237677636) (lf 92919001325701)) (node (lf 129204361715851) (lf 1080956277062172700) (lf 129204361715851) (lf 129204361715851)) (node (lf 9003002017000365523092) (lf 105014769303588) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147447) (lf 7231871355800711905300) (lf 8121147447) (lf 8121147447))) (node (node (lf 88520417976457) (lf 95668451377198) (lf 8707908158857985982556) (lf 88520417976457)) (node (lf 101717107859607) (lf 7896134297435675148328) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827023) (lf 13154115652) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 120952453464100) (lf 2056431) (lf 2056431))) (node (node (lf 101715631349897) (lf 7822176171160722800656) (lf 101715631349897) (lf 101715631349897)) (node (lf 14430036103) (lf 8043708257722201391158) (lf 14430036103) (lf 14430036103)) (node (lf 16577781959) (lf 8707529810309797806088) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 9002893904764476096550) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3178857) (lf 14764703792) (lf 1409392645)) (node (lf 127005338443943) (lf 8264925054926368129048) (lf 127005338443943) (lf 127005338443943)) (node (lf 1728595) (lf 860285394489851912) (lf 1728595) (lf 1728595)) (node (lf 62129722499121) (lf 8707610877302113878028) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13624254603) (lf 89619862355984) (lf 8560280149878373056580) (lf 13624254603)) (node (lf 855780147877691534) (lf 963883575726948380) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104576584825608357357895706) (lf 828753597277077542) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528306077753) (lf 1098959680723877908) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161191059) (lf 1008919579315667022) (lf 14161191059) (lf 14161191059)) (node (lf 8120639529) (lf 8855419032465845207080) (lf 8120639529) (lf 8120639529)) (node (lf 942183) (lf 13557555274) (lf 942183) (lf 942183)) (node (lf 1056881) (lf 107757508788260) (lf 1056881) (lf 1056881))) (node (node (lf 10477894764999764770828) (lf 783705508321542160) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 7181295691) (lf 1008919572671742010) (lf 7181295691) (lf 7181295691)) (node (lf 136904835915945) (lf 91268592222216) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522871) (lf 8707908129171172032550) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4764803079) (lf 3252619) (lf 134152364916786) (lf 4764803079)) (node (lf 31339370061863) (lf 83571205685272) (lf 31339370061863) (lf 31339370061863)) (node (lf 8929206034056162730178) (lf 105012755988492) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1990771) (lf 8117396131735627300876) (lf 1990771) (lf 1990771))) (node (node (lf 1140973575) (lf 10939219996) (lf 1044946171204337738) (lf 1140973575)) (node (lf 1466419) (lf 117656066375708) (lf 1466419) (lf 1466419)) (node (lf 68725987057755) (lf 111063492804656) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056315) (lf 111060607123476) (lf 2056315) (lf 2056315))) (node (node (lf 10268876933) (lf 123156242071648) (lf 10268876933) (lf 10268876933)) (node (lf 1414197357163462682) (lf 954858784151781422) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1597603) (lf 14764728412) (lf 1597603) (lf 1597603)) (node (lf 3211529) (lf 134148203872292) (lf 3211529) (lf 3211529))) (node (node (lf 1319067) (lf 8265069165716397735952) (lf 1319067) (lf 1319067)) (node (lf 6241738821) (lf 963883578277150798) (lf 6241738821) (lf 6241738821)) (node (lf 7315742763) (lf 97865662087176) (lf 7315742763) (lf 7315742763)) (node (lf 3195205) (lf 111062083518506) (lf 3195205) (lf 3195205)))) (node (node (node (lf 22541129293831) (lf 3383707) (lf 990893079265935416) (lf 22541129293831)) (node (lf 89464347826477860678582308) (lf 963853891463200792) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12544200348022960848916) (lf 1062926485121916940) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 66528306159701) (lf 120955675049996) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1187857) (lf 1116985077504344104) (lf 1062970465587003472) (lf 1187857)) (node (lf 1515669) (lf 783718702461075496) (lf 1515669) (lf 1515669)) (node (lf 8389369885) (lf 990889780932476978) (lf 8389369885) (lf 8389369885)) (node (lf 14020102025499227553884) (lf 91262686642212) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12282159239) (lf 684626316519211024) (lf 12282159239) (lf 12282159239)) (node (lf 1663171) (lf 954858786836348974) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 630578717038575624) (lf 16443613413) (lf 16443613413)) (node (lf 3391773) (lf 11140464678) (lf 3391773) (lf 3391773))) (node (node (lf 6509830173) (lf 8855419019271705673744) (lf 6509830173) (lf 6509830173)) (node (lf 12249124504285802479684) (lf 8855446078252865290324) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 8389501035) (lf 909801896888844296) (lf 8389501035) (lf 8389501035)) (node (lf 3490127) (lf 909828284765110320) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 13556596784) (lf 1597575)) (node (lf 1315106069458231330) (lf 6715371531134182948888) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 8781650092016033906830) (lf 1080987064193646688) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194287) (lf 81373255860236) (lf 16175194287) (lf 16175194287))) (node (node (lf 10268844169) (lf 107212047859728) (lf 13153992772) (lf 10268844169)) (node (lf 15906201741) (lf 95661404307484) (lf 15906201741) (lf 15906201741)) (node (lf 12618104422856248672326) (lf 107764957872164) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130791) (lf 9002758786880050085908) (lf 16712130791) (lf 16712130791))) (node (node (lf 87970662170764) (lf 1008906383028650038) (lf 87970662170764) (lf 87970662170764)) (node (lf 7010591510958326464662) (lf 9150512894450206359592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450695200) (lf 1062957277017636932) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958111) (lf 97861903990820) (lf 1958111) (lf 1958111))) (node (node (lf 828746454143238280) (lf 8855193839290336739344) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15637995717) (lf 8855392018564662329398) (lf 15637995717) (lf 15637995717)) (node (lf 1908841) (lf 828737101985251336) (lf 1908841) (lf 1908841)) (node (lf 3162411) (lf 8707755006783841157158) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3178861) (lf 1044956066809086000) (lf 4630814725)) (node (lf 127005875364007) (lf 819738698957897752) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438020455122562727954) (lf 891817738707189768) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 111225344864161882050265136) (lf 76971183046668) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 13624369291) (lf 756694357796782104) (lf 9003056050843736145988) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 1117005965339246620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003542139083) (lf 11140849702) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710259417144) (lf 9002839851673342902292) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161240211) (lf 113262784905294) (lf 14161240211) (lf 14161240211)) (node (lf 12416639145) (lf 9150593959243499175976) (lf 12416639145) (lf 12416639145)) (node (lf 1990885) (lf 1044946171204460618) (lf 1990885) (lf 1990885)) (node (lf 17248952545) (lf 1062957271447273508) (lf 17248952545) (lf 17248952545))) (node (node (lf 10478164980977407000588) (lf 7896026197850478526480) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 120410416439435) (lf 1008923970718318650) (lf 120410416439435) (lf 120410416439435)) (node (lf 132506789388457) (lf 801715503818473480) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440955) (lf 1062942977795948586) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 107764488110136) (lf 9597689991)) (node (lf 57728185999399) (lf 8265069170114444247064) (lf 57728185999399) (lf 57728185999399)) (node (lf 8929206034056095482002) (lf 828739303625916428) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 8117450174931155845132) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301723143) (lf 123156241842204) (lf 127556905664586) (lf 5301723143)) (node (lf 11289920815357025861650) (lf 1117015860944044060) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8389369947) (lf 115455096930352) (lf 8389369947) (lf 8389369947)) (node (lf 8389615675) (lf 1062930883168305172) (lf 8389615675) (lf 8389615675))) (node (node (lf 954846693886673028) (lf 684626310076760080) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825606689) (lf 1116988373153038382) (lf 3825606689) (lf 3825606689)) (node (lf 7852597349) (lf 15571083368) (lf 7852597349) (lf 7852597349)) (node (lf 3375377) (lf 15838576676) (lf 3375377) (lf 3375377))) (node (node (lf 1826977) (lf 7896161305839299887120) (lf 1826977) (lf 1826977)) (node (lf 6241738765) (lf 981897976786665550) (lf 6241738765) (lf 6241738765)) (node (lf 16846266603) (lf 8117396129536604045320) (lf 16846266603) (lf 16846266603)) (node (lf 3162439) (lf 120957688315946) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740061023700435124228) (lf 3539327) (lf 115461069619256) (lf 9740061023700435124228)) (node (lf 128105521160329) (lf 9150593950447406153752) (lf 128105521160329) (lf 128105521160329)) (node (lf 121510330785941) (lf 882810540257738772) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724918087124272316500) (lf 8560280119092047478796) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 26939175837705) (lf 95668450836526) (lf 120960372670546) (lf 26939175837705)) (node (lf 134152768077972) (lf 7896026211044618059816) (lf 134152768077972) (lf 134152768077972)) (node (lf 123160135155924) (lf 882806688410271800) (lf 123160135155924) (lf 123160135155924)) (node (lf 1056863) (lf 11140382756) (lf 1056863) (lf 1056863))) (node (node (lf 1253401) (lf 79168729743376) (lf 1253401) (lf 1253401)) (node (lf 15369674949) (lf 8265123225404600696878) (lf 15369674949) (lf 15369674949)) (node (lf 1892455) (lf 76974940848136) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 1098969576328527910) (lf 3359007) (lf 3359007))) (node (node (lf 270353) (lf 1008885489690476560) (lf 270353) (lf 270353)) (node (lf 12249124504285802430476) (lf 1117009264142909524) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16175177963) (lf 990866690986868744) (lf 16175177963) (lf 16175177963)) (node (lf 3162451) (lf 990893079265738800) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 90119) (lf 3375445) (lf 107757508788272) (lf 90119)) (node (lf 15100813457) (lf 783709901133414424) (lf 15100813457) (lf 15100813457)) (node (lf 100948774286038799349235726) (lf 8855446079352376918102) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584211047) (lf 9002956938666584981512) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731907719) (lf 89619861569552) (lf 134152767569976) (lf 9731907719)) (node (lf 1044936279962468488) (lf 783718697226534940) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 121510330671253) (lf 945837291984273428) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641205973) (lf 81367081975828) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 82208726765350394861289480) (lf 1008901984982138926) (lf 9003056058540317540434) (lf 82208726765350394861289480)) (node (lf 30239992635415) (lf 927833887450021928) (lf 30239992635415) (lf 30239992635415)) (node (lf 794719) (lf 1062954527768805432) (lf 794719) (lf 794719)) (node (lf 909407) (lf 11408850980) (lf 909407) (lf 909407))) (node (node (lf 84626873552489231146975240) (lf 1080943082922541072) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12027664488512300269574) (lf 9150666020136072118318) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6912794663) (lf 6124985639985762959368) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 8707691956389057855526) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3490145) (lf 120952453726256) (lf 1597587)) (node (lf 30239724216359) (lf 8855193843688383250456) (lf 30239724216359) (lf 30239724216359)) (node (lf 53331750412305) (lf 107764958093380) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040714415) (lf 909804095509135372) (lf 16040714415) (lf 16040714415))) (node (node (lf 2885787659) (lf 981874338628845584) (lf 115461874925636) (lf 2885787659)) (node (lf 26941189349391) (lf 1080959575597105180) (lf 26941189349391) (lf 26941189349391)) (node (lf 1108007568553951430) (lf 1564708) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781975) (lf 828743699055116308) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 123156241842234) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 954855488301465640) (lf 1515577) (lf 1515577)) (node (lf 123709958095008) (lf 13289119814) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658067569) (lf 12348489764) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107144219) (lf 7600842263873569800208) (lf 6107144219) (lf 6107144219)) (node (lf 13289160840) (lf 8855401025763917086774) (lf 13289160840) (lf 13289160840)) (node (lf 13282160193960349040680) (lf 990866690986508296) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3211569) (lf 1044926379995037734) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 3457393) (lf 1099008059235991600) (lf 13221601413)) (node (lf 8486322021408760414342) (lf 8855256894083166552088) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133605361361107) (lf 9127583752) (lf 133605361361107) (lf 133605361361107)) (node (lf 141303419347177) (lf 1098955282677366796) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1946296333) (lf 1080953530968047640) (lf 1062958370958999622) (lf 1946296333)) (node (lf 7583703087) (lf 1080980466318344220) (lf 7583703087) (lf 7583703087)) (node (lf 8191345281055680184474) (lf 882810541734133802) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956185273) (lf 107762072190996) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46731190542357) (lf 1008923977362178134) (lf 46731190542357) (lf 46731190542357)) (node (lf 136901614297241) (lf 819750793585803310) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892547) (lf 1826896) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 990902974870536228) (lf 3219847) (lf 3219847))) (node (node (lf 778273) (lf 927820693310488592) (lf 778273) (lf 778273)) (node (lf 1053955576127045770) (lf 8855392031758801862734) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136905372803241) (lf 9127198728) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408193) (lf 7305793452179133595690) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 3375485) (lf 108863999754296) (lf 13355835527)) (node (lf 31338833158153) (lf 8265096191712208519192) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327135158341) (lf 909804096918732812) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880243) (lf 8117477196528920117260) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892722831) (lf 92369915953192) (lf 14093533264) (lf 13892722831)) (node (lf 1089971177395601554) (lf 783718698031890472) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332555767837) (lf 127556167467056) (lf 53332555767837) (lf 53332555767837)) (node (lf 138004951548122) (lf 127553281785876) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 5838921751) (lf 7600743184681767469072) (lf 5838921751) (lf 5838921751)) (node (lf 1441222253261226016) (lf 8855364992568851546158) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 7315693605) (lf 16375513183) (lf 7315693605) (lf 7315693605)) (node (lf 3277077) (lf 1099008059235991588) (lf 3277077) (lf 3277077))) (node (node (lf 1564823) (lf 954842294161932304) (lf 1564823) (lf 1564823)) (node (lf 7315628113) (lf 1080977168588996686) (lf 7315628113) (lf 7315628113)) (node (lf 16846250187) (lf 882780299124572168) (lf 16846250187) (lf 16846250187)) (node (lf 3162443) (lf 882803388063301680) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138821) (lf 3473751) (lf 1062957271447273520) (lf 1138821)) (node (lf 319523) (lf 963853888912588824) (lf 319523) (lf 319523)) (node (lf 113813078204559) (lf 1080981566635507798) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449960495) (lf 134149546344456) (lf 7449960495) (lf 7449960495))) (node (node (lf 84122371432581) (lf 756683906732064784) (lf 891820483728162884) (lf 84122371432581)) (node (lf 11745452171) (lf 963862685005709340) (lf 11745452171) (lf 11745452171)) (node (lf 990909030104334484) (lf 1044940126843371540) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1117027414004498644) (lf 9932406804) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 82209907429036952849072136) (lf 1080971124630487086) (lf 129757942218856) (lf 82209907429036952849072136)) (node (lf 101717107957927) (lf 1116985074618155048) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843423) (lf 909834883244310596) (lf 1843423) (lf 1843423)) (node (lf 2105583) (lf 107756703318052) (lf 2105583) (lf 2105583))) (node (node (lf 101715094462601) (lf 6715371526736136437776) (lf 101715094462601) (lf 101715094462601)) (node (lf 15503843527) (lf 981884780365168694) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 7748299118475156291592) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 107763280150566) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3195235) (lf 14093533232) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 783709901938868248) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7583965201) (lf 860264503768612872) (lf 7583965201) (lf 7583965201)) (node (lf 70926084186217) (lf 747674507178983436) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9597722763) (lf 1116982327450206224) (lf 127556503011396) (lf 9597722763)) (node (lf 11142328842320922066958) (lf 1080963973643681820) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 9076798001593970114710) (lf 127556167467044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 990873288056373268) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 963883580894396494) (lf 10134659219) (lf 10134659219)) (node (lf 31339772715033) (lf 9150548923247225389096) (lf 31339772715033) (lf 31339772715033)) (node (lf 843877) (lf 1098987173548294214) (lf 843877) (lf 843877)) (node (lf 8658034785) (lf 1098979471933243428) (lf 8658034785) (lf 8658034785))) (node (node (lf 119857170497674) (lf 8264925050528321617936) (lf 119857170497674) (lf 119857170497674)) (node (lf 15570862216) (lf 9150666024534118629430) (lf 15570862216) (lf 15570862216)) (node (lf 136905372803303) (lf 6789149491433807593480) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326259) (lf 127554489745446) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1006706695) (lf 3178869) (lf 11946033202) (lf 1006706695)) (node (lf 31338833174565) (lf 1008889885857628184) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410953375891) (lf 1098983321566609416) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753663541484) (lf 7453313345080875483148) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 79174300680324) (lf 95668450738204) (lf 8707908146763358076998) (lf 79174300680324)) (node (lf 62125695639569) (lf 1008923970718318620) (lf 62125695639569) (lf 62125695639569)) (node (lf 1810525) (lf 105015306240048) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 9002893894868871446548) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10268876947) (lf 1008926176385433690) (lf 10268876947) (lf 10268876947)) (node (lf 136901614182553) (lf 9150404811357684154414) (lf 136901614182553) (lf 136901614182553)) (node (lf 1925283) (lf 1062964973599031378) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 120952453726244) (lf 3318163) (lf 3318163))) (node (node (lf 188431) (lf 7822347307946563190800) (lf 188431) (lf 188431)) (node (lf 6241787979) (lf 8265105228598277226574) (lf 6241787979) (lf 6241787979)) (node (lf 1925227) (lf 1098953083654111240) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 8560172049193664806954) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7305658333200028598407) (lf 3506557) (lf 8707773031077955321912) (lf 7305658333200028598407)) (node (lf 57728186064937) (lf 8265105198911463276568) (lf 57728186064937) (lf 57728186064937)) (node (lf 51132995510293) (lf 990868890211549196) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056519836713138) (lf 1044912086343876620) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706439) (lf 963877533915988008) (lf 15570108496) (lf 13892706439)) (node (lf 1466517) (lf 8264925063722461151272) (lf 1466517) (lf 1466517)) (node (lf 8389369941) (lf 891817741525762098) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658419804) (lf 9003001981259928535060) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429659287) (lf 8264825971336519286800) (lf 14429659287) (lf 14429659287)) (node (lf 680003) (lf 8265096203806836424750) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 1099005865245966440) (lf 15906709733) (lf 15906709733)) (node (lf 3424537) (lf 882796790993518630) (lf 3424537) (lf 3424537))) (node (node (lf 2214830105) (lf 9150548910053085855760) (lf 2214830105) (lf 2214830105)) (node (lf 6241689613) (lf 9150548947436481200212) (lf 6241689613) (lf 6241689613)) (node (lf 1941613) (lf 8560172030501967134728) (lf 1941613) (lf 1941613)) (node (lf 3490125) (lf 1044932977064558640) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 13288128560) (lf 1138823)) (node (lf 1400995) (lf 1116976278524887064) (lf 1400995) (lf 1400995)) (node (lf 999912930287337614) (lf 1008926171620704346) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194347) (lf 9003056017858387312648) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268778629) (lf 819744752043212816) (lf 111063828348996) (lf 10268778629)) (node (lf 1053937981793255562) (lf 1116985074618007580) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1098999269653250196) (lf 12818186276) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7986798647) (lf 7748380189865518874644) (lf 7986798647) (lf 7986798647))) (node (node (lf 720655664502898824) (lf 107214061666350) (lf 9003056064037875679324) (lf 720655664502898824)) (node (lf 135802102669479) (lf 8043708250025619996712) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843297) (lf 990899676537126980) (lf 1843297) (lf 1843297)) (node (lf 2056383) (lf 127550328537124) (lf 2056383) (lf 2056383))) (node (node (lf 6789122479188201341064) (lf 7895963147455695224848) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15503777927) (lf 8265069186607118663734) (lf 15503777927) (lf 15503777927)) (node (lf 16577781927) (lf 9002677715489687502856) (lf 16577781927) (lf 16577781927)) (node (lf 3227943) (lf 7453376409769309945894) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3211625) (lf 15570108464) (lf 2483134469)) (node (lf 100616656707719) (lf 8855220865286147522584) (lf 100616656707719) (lf 100616656707719)) (node (lf 63227757764691) (lf 860288693024784392) (lf 63227757764691) (lf 63227757764691)) (node (lf 62129454063665) (lf 93467883945996) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11476787339) (lf 79173159247888) (lf 8707854102468317904964) (lf 11476787339)) (node (lf 1071961176664260774) (lf 981897974504865820) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510733439179) (lf 882796792805621798) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259515496) (lf 7231952420594004721684) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12013723795) (lf 1080977171206242382) (lf 12013723795) (lf 12013723795)) (node (lf 8120639513) (lf 9150566937645734903848) (lf 8120639513) (lf 8120639513)) (node (lf 106994141370981130044981282) (lf 13556768842) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056865) (lf 13153894436) (lf 1056865) (lf 1056865))) (node (node (lf 85837127537679366701088780) (lf 819734300911386640) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 5302214667) (lf 1117005965339246650) (lf 5302214667) (lf 5302214667)) (node (lf 15638257833) (lf 8117315064743311228936) (lf 15638257833) (lf 15638257833)) (node (lf 3277113) (lf 93463857463338) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617434119) (lf 3375481) (lf 7453367412465659838520) (lf 2617434119)) (node (lf 26940786663433) (lf 7822347312344609701912) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043744303020015894674) (lf 860280996711710732) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679251) (lf 7453367388276404027404) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154255887) (lf 113260637044764) (lf 1062960569982255178) (lf 3154255887)) (node (lf 32439284424723) (lf 1008926169741606940) (lf 32439284424723) (lf 32439284424723)) (node (lf 53332555816989) (lf 12818448432) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615731) (lf 8707773011286746021908) (lf 8389615731) (lf 8389615731))) (node (node (lf 117108257235077) (lf 1117024659922944112) (lf 117108257235077) (lf 117108257235077)) (node (lf 1414197357163397146) (lf 963865983540740142) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 8929278100447367282850) (lf 14967079004) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227913) (lf 14093533220) (lf 3227913) (lf 3227913))) (node (node (lf 1319063) (lf 8855364976076177129488) (lf 1319063) (lf 1319063)) (node (lf 7315480645) (lf 8265123242996786741326) (lf 7315480645) (lf 7315480645)) (node (lf 7449960491) (lf 9002812823478508863496) (lf 7449960491) (lf 7449960491)) (node (lf 3260741) (lf 8707773023381373927466) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13745036271621) (lf 3408255) (lf 1044936275599687736) (lf 13745036271621)) (node (lf 101716168335497) (lf 8265123213309972791320) (lf 101716168335497) (lf 101716168335497)) (node (lf 12544308438262509764628) (lf 105013292859412) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727597867109) (lf 127552744914956) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 26939175854093) (lf 92369916493864) (lf 1098999263142838352) (lf 26939175854093)) (node (lf 2007225) (lf 819747495050919976) (lf 2007225) (lf 2007225)) (node (lf 123709890978005) (lf 1044940128856637490) (lf 123709890978005) (lf 123709890978005)) (node (lf 14020102025498824900700) (lf 828753594659684388) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14429642887) (lf 756683904920027152) (lf 14429642887) (lf 14429642887)) (node (lf 1728707) (lf 8265105211006091182126) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 6789032397843495747592) (lf 15906676933) (lf 15906676933)) (node (lf 3440925) (lf 990883183661023270) (lf 3440925) (lf 3440925))) (node (node (lf 2214797329) (lf 981863891926204432) (lf 2214797329) (lf 2214797329)) (node (lf 12249052440094292082700) (lf 1008922873085821012) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 68727060930661) (lf 111059801817096) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211601) (lf 101160438923312) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 990902974870536240) (lf 1204363)) (node (lf 10773348921001831055364) (lf 756688304174596120) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6510223439) (lf 1117015861212676192) (lf 6510223439) (lf 6510223439)) (node (lf 16040943823) (lf 8117234002149041668108) (lf 16040943823) (lf 16040943823))) (node (node (lf 11342585993) (lf 927831143100301328) (lf 990899676335702084) (lf 11342585993)) (node (lf 1941645) (lf 927837185984806940) (lf 1941645) (lf 1941645)) (node (lf 12618104422856248672278) (lf 108864469516324) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130775) (lf 7231889370199221420052) (lf 16712130775) (lf 16712130775))) (node (node (lf 87970662170760) (lf 1080963977066709046) (lf 87970662170760) (lf 87970662170760)) (node (lf 9076653869361651925158) (lf 927833890537193512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106390194929471084095471648) (lf 1062957271447494724) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1958079) (lf 1062947375842476068) (lf 1958079) (lf 1958079))) (node (node (lf 828750302635278472) (lf 9150341744470226436112) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 13356277897) (lf 9150539923744552026166) (lf 13356277897) (lf 13356277897)) (node (lf 66528037642343) (lf 882780298319003656) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195179) (lf 909818389563260966) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9463472261) (lf 3244397) (lf 1062970465587003440) (lf 9463472261)) (node (lf 127005875298439) (lf 7600878297068635340824) (lf 127005875298439) (lf 127005875298439)) (node (lf 102158438020456222074355730) (lf 909832137216704520) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 111225898279995991998988336) (lf 9395634188) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 13624500363) (lf 783715955561054232) (lf 9003074065242245660740) (lf 13624500363)) (node (lf 3288719401) (lf 113258019799068) (lf 3288719401) (lf 3288719401)) (node (lf 121510733373595) (lf 14966636582) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775554793) (lf 7305793440084505690132) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161436819) (lf 963886879429279828) (lf 14161436819) (lf 14161436819)) (node (lf 12416639129) (lf 1008898683830009896) (lf 12416639129) (lf 12416639129)) (node (lf 1876163) (lf 1062960575552520266) (lf 1876163) (lf 1876163)) (node (lf 141303889133792) (lf 1098986069003108388) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 10478164982626875768844) (lf 8264961079325340647440) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 129206509461643) (lf 1117024657037197370) (lf 129206509461643) (lf 129206509461643)) (node (lf 16712016101) (lf 828737101985349640) (lf 16712016101) (lf 16712016101)) (node (lf 3506491) (lf 7231952432688632627242) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134560903) (lf 3506553) (lf 8117450199120411656248) (lf 10134560903)) (node (lf 57727112241161) (lf 8855364980474223640600) (lf 57727112241161) (lf 57727112241161)) (node (lf 1744981) (lf 882810539720867852) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 8560172032700990390284) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301985295) (lf 131952334995484) (lf 129755928952906) (lf 5301985295)) (node (lf 12282388627) (lf 123153624596508) (lf 12282388627) (lf 12282388627)) (node (lf 6241869853) (lf 1564720) (lf 6241869853) (lf 6241869853)) (node (lf 8255266875) (lf 115458653700116) (lf 8255266875) (lf 8255266875))) (node (node (lf 1237015) (lf 6198790635077291409424) (lf 1237015) (lf 1237015)) (node (lf 8657510449) (lf 95665833590830) (lf 8657510449) (lf 8657510449)) (node (lf 7047258181) (lf 15839256684) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 16375513124) (lf 3457297) (lf 3457297))) (node (node (lf 1269911) (lf 8043735258429244735504) (lf 1269911) (lf 1269911)) (node (lf 7315480589) (lf 8855446074954330406990) (lf 7315480589) (lf 7315480589)) (node (lf 15906726091) (lf 8560117987306438590472) (lf 15906726091) (lf 15906726091)) (node (lf 3211591) (lf 127554758180906) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740061028098481635332) (lf 89619861889040) (lf 9002956965054864048184) (lf 9740061028098481635332)) (node (lf 101166412513416) (lf 1008889887736987672) (lf 101166412513416) (lf 101166412513416)) (node (lf 134704470319301) (lf 882786897200971796) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724936101522781798484) (lf 8707854071681992327180) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 44531361882121) (lf 927837191689322542) (lf 127557442535506) (lf 44531361882121)) (node (lf 1499191) (lf 8264961092519480180776) (lf 1499191) (lf 1499191)) (node (lf 15034196186) (lf 891817741928415288) (lf 15034196186) (lf 15034196186)) (node (lf 1007735) (lf 990883183660941348) (lf 1007735) (lf 1007735))) (node (node (lf 31337759301653) (lf 927820693310242832) (lf 31337759301653) (lf 31337759301653)) (node (lf 14295801989) (lf 8855419035764380090414) (lf 14295801989) (lf 14295801989)) (node (lf 7449944167) (lf 8117197971152999383048) (lf 7449944167) (lf 7449944167)) (node (lf 3408159) (lf 7231952430489609371686) (lf 3408159) (lf 3408159))) (node (node (lf 6509830161) (lf 9150666003643397701648) (lf 6509830161) (lf 6509830161)) (node (lf 1695823) (lf 8265123247394833252438) (lf 1695823) (lf 1695823)) (node (lf 16175177957) (lf 1044909887320621064) (lf 16175177957) (lf 16175177957)) (node (lf 3195219) (lf 1044936275599491120) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 155655) (lf 3391829) (lf 13153894448) (lf 155655)) (node (lf 123156108083344) (lf 819738698689249304) (lf 123156108083344) (lf 123156108083344)) (node (lf 100949364644900102929465358) (lf 9150593984532266614870) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 120955406614536) (lf 7584211023) (lf 7584211023))) (node (node (lf 92919001325703) (lf 107212047613968) (lf 8560280143281303289912) (lf 92919001325703)) (node (lf 127555698237576) (lf 819747494782369820) (lf 127555698237576) (lf 127555698237576)) (node (lf 134705007206549) (lf 12819005460) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114405) (lf 882786895388770324) (lf 16712114405) (lf 16712114405))) (node (node (lf 82209907356971112272592904) (lf 1080959575597105187) (lf 127558113624156) (lf 82209907356971112272592904)) (node (lf 65424633159703) (lf 954855485616898088) (lf 65424633159703) (lf 65424633159703)) (node (lf 778331) (lf 1062950674377728056) (lf 778331) (lf 778331)) (node (lf 14093889000144529899614) (lf 1062942977795899428) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 10330428900450345598996) (lf 1116971880478375952) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12027736546106338197510) (lf 1080959576402952238) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040927463) (lf 666607514862911496) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 7453367402570055188518) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 127550328799280) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 9150341748868272947224) (lf 56628540153895) (lf 56628540153895)) (node (lf 62127843434513) (lf 115461539487826) (lf 62127843434513) (lf 62127843434513)) (node (lf 8855513644349823500462) (lf 76971182948364) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033271307) (lf 1008895936393117712) (lf 8117513256112264724548) (lf 5033271307)) (node (lf 61026184060971) (lf 1116988373152940060) (lf 61026184060971) (lf 61026184060971)) (node (lf 999917328870719638) (lf 778276) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781943) (lf 882786895388868628) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 131952334995514) (lf 3422724115) (lf 3422724115)) (node (lf 3825655849) (lf 8043744278822639026216) (lf 3825655849) (lf 3825655849)) (node (lf 1153045214564941984) (lf 13288333382) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067553) (lf 990893079265738788) (lf 8658067553) (lf 8658067553))) (node (node (lf 6107389979) (lf 7822203192758487072784) (lf 6107389979) (lf 6107389979)) (node (lf 127556637982856) (lf 963870384137617462) (lf 127556637982856) (lf 127556637982856)) (node (lf 13282196222757368004648) (lf 1044909887320260616) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3244337) (lf 1062940778772955174) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 101167015591986) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 9150404799263056248856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410819158163) (lf 990896930509520904) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153054011731837160) (lf 97865930522636) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1946263557) (lf 89620399226904) (lf 120959567364166) (lf 1946263557)) (node (lf 62125695688721) (lf 1117009263874179100) (lf 62125695688721) (lf 62125695688721)) (node (lf 9224371956933029675162) (lf 909832139498405930) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284712) (lf 8117450179329202356244) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10182728842672787832836) (lf 1080981569252753494) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416524441) (lf 7822239238048180518958) (lf 12416524441) (lf 12416524441)) (node (lf 1892515) (lf 14094426194) (lf 1892515) (lf 1892515)) (node (lf 3252619) (lf 1062960569982205988) (lf 3252619) (lf 3252619))) (node (node (lf 221207) (lf 1008885487811117072) (lf 221207) (lf 221207)) (node (lf 1053962173196812426) (lf 9150539936938691559502) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175145129) (lf 990866690986606600) (lf 16175145129) (lf 16175145129)) (node (lf 3440961) (lf 7453367404769078444074) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208417415) (lf 3391869) (lf 8707755016679445807160) (lf 11208417415)) (node (lf 57728185999397) (lf 8855392002071987912728) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734814781461) (lf 12818939916) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315731) (lf 8707773006888699510796) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222795) (lf 107213658472488) (lf 990907372917112912) (lf 11745222795)) (node (lf 1515699) (lf 7600842277067709333544) (lf 1515699) (lf 1515699)) (node (lf 8389402717) (lf 129749620613168) (lf 8389402717) (lf 8389402717)) (node (lf 68727732084845) (lf 129752305074196) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10268893331) (lf 7822104113566684741648) (lf 10268893331) (lf 10268893331)) (node (lf 565315) (lf 9150512897748741242926) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1062970471157170268) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 7231889380094826070054) (lf 3293461) (lf 3293461))) (node (node (lf 1564815) (lf 8043744265628499492880) (lf 1564815) (lf 1564815)) (node (lf 6241787917) (lf 1117005965608026190) (lf 6241787917) (lf 6241787917)) (node (lf 16846250155) (lf 7748515291257270468616) (lf 16846250155) (lf 16846250155)) (node (lf 3244363) (lf 97861903990832) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 1098986069003108400) (lf 1204357)) (node (lf 352291) (lf 981868287690506264) (lf 352291) (lf 352291)) (node (lf 131405532717199) (lf 1117010363654537302) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449927727) (lf 8707854069482969071624) (lf 7449927727) (lf 7449927727))) (node (node (lf 92918464454789) (lf 878294295977984016) (lf 108864805060676) (lf 92918464454789)) (node (lf 15772016811) (lf 981877083783626780) (lf 15772016811) (lf 15772016811)) (node (lf 1098999269653364884) (lf 1062954525352886292) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 1062930883167944724) (lf 2023543) (lf 2023543))) (node (node (lf 82209907429036952849055752) (lf 1116988376039227438) (lf 134155988795496) (lf 82209907429036952849055752)) (node (lf 101717107957911) (lf 92367298707496) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827035) (lf 945863680263340100) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 5369102372) (lf 2105535) (lf 2105535))) (node (node (lf 88520954912905) (lf 756683906128085008) (lf 88520954912905) (lf 88520954912905)) (node (lf 13893165191) (lf 1116992771199549494) (lf 13893165191) (lf 13893165191)) (node (lf 16040911047) (lf 81372987424776) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 8560172046994641551398) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483101701) (lf 3309923) (lf 990907372917112880) (lf 2483101701)) (node (lf 100617059377319) (lf 7600842268271616311320) (lf 100617059377319) (lf 100617059377319)) (node (lf 62128917192721) (lf 105012487553032) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695761) (lf 7231871351402665394188) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403029131) (lf 1116999919636250640) (lf 129755526299716) (lf 10403029131)) (node (lf 96218744414351) (lf 1116992771199516700) (lf 96218744414351) (lf 96218744414351)) (node (lf 1794139) (lf 129755190755364) (lf 1794139) (lf 1794139)) (node (lf 66528440393785) (lf 1044916484390125588) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10403094675) (lf 981897979403911246) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136281) (lf 963862687556223016) (lf 66524279136281) (lf 66524279136281)) (node (lf 876645) (lf 111063492853834) (lf 876645) (lf 876645)) (node (lf 1056889) (lf 891820483057057828) (lf 1056889) (lf 1056889))) (node (node (lf 15944730714125) (lf 8855220860888101011472) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663051) (lf 1080963974449463350) (lf 1663051) (lf 1663051)) (node (lf 16175145191) (lf 7231871349203642138632) (lf 16175145191) (lf 16175145191)) (node (lf 3359031) (lf 129753513033766) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1543577607) (lf 3277173) (lf 115460666966066) (lf 1543577607)) (node (lf 22542605918217) (lf 1080947480969297944) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605092909203) (lf 860268902083624972) (lf 133605092909203) (lf 133605092909203)) (node (lf 140753663541480) (lf 828739302619283468) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1171471) (lf 107214061027356) (lf 13556645962) (lf 1171471)) (node (lf 7583703057) (lf 1080981565829988380) (lf 7583703057) (lf 7583703057)) (node (lf 53332555817045) (lf 105015708942384) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058410315186360) (lf 8707754996888236507156) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 117108257235091) (lf 1080987066810892384) (lf 117108257235091) (lf 117108257235091)) (node (lf 1116994424628641944) (lf 819750798014988334) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1990851) (lf 1062964968028889170) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 127550328799268) (lf 3350935) (lf 3350935))) (node (node (lf 778263) (lf 7896134284241535614992) (lf 778263) (lf 778263)) (node (lf 7315529803) (lf 8855401038958056620110) (lf 7315529803) (lf 7315529803)) (node (lf 7449976939) (lf 801715505831755784) (lf 7449976939) (lf 7449976939)) (node (lf 3547567) (lf 8707746001783609655338) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3539325) (lf 945857082321141816) (lf 1122313)) (node (lf 57727649128457) (lf 8855401009271242670104) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327672045589) (lf 1044940126306500620) (lf 64327672045589) (lf 64327672045589)) (node (lf 2007157) (lf 1062926485121794060) (lf 2007157) (lf 2007157))) (node (node (lf 13892968591) (lf 1008898686447255592) (lf 15838576720) (lf 13892968591)) (node (lf 2007219) (lf 8855220874082240544808) (lf 2007219) (lf 2007219)) (node (lf 6241820701) (lf 909832140035276850) (lf 6241820701) (lf 6241820701)) (node (lf 14020102025499227619436) (lf 8707908119275567382548) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12282159251) (lf 8855121781696298680336) (lf 12282159251) (lf 12282159251)) (node (lf 1614019) (lf 8855392014166615818286) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 1099008064269221996) (lf 16443580645) (lf 16443580645)) (node (lf 3490073) (lf 891803990382477350) (lf 3490073) (lf 3490073))) (node (node (lf 2214830097) (lf 963849493416689680) (lf 2214830097) (lf 2214830097)) (node (lf 7315431437) (lf 963886876812034132) (lf 7315431437) (lf 7315431437)) (node (lf 68727060930667) (lf 8707745983091911983112) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359055) (lf 882806686598234160) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1062958370958917680) (lf 1204359)) (node (lf 1466531) (lf 83571205439512) (lf 1466531) (lf 1466531)) (node (lf 1071978770998050958) (lf 1117012562677792858) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194343) (lf 666609713080860684) (lf 16175194343) (lf 16175194343))) (node (node (lf 11342520453) (lf 878301992559493136) (lf 8560199085085080240196) (lf 11342520453)) (node (lf 1400973) (lf 92367298560028) (lf 1400973) (lf 1400973)) (node (lf 65426781003847) (lf 6375735332) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986667575) (lf 91269397528596) (lf 7986667575) (lf 7986667575))) (node (node (lf 720655664502898824) (lf 100066497347638) (lf 9003074085033454960744) (lf 720655664502898824)) (node (lf 100617327796375) (lf 8265069178910537269288) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450695248) (lf 1044942878508122180) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2023663) (lf 129749620228132) (lf 2023663) (lf 2023663))) (node (node (lf 720660063086346376) (lf 8043537100045640073232) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 127008023109831) (lf 8855364996966898057270) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 747672307484622856) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 891803991053746214) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3309929) (lf 15838576688) (lf 2483200005)) (node (lf 127005875314855) (lf 9150368770466037219352) (lf 127005875314855) (lf 127005875314855)) (node (lf 102158438020456222141603906) (lf 882810539452432392) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 111225898279995991999184976) (lf 828739301008605196) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13624270987) (lf 107212048400400) (lf 9003002007648207601732) (lf 13624270987)) (node (lf 1071961176664260750) (lf 1008919572671741980) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003542139091) (lf 122606687223846) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445950943288) (lf 7748461254658811691028) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161207443) (lf 1117005968225271886) (lf 14161207443) (lf 14161207443)) (node (lf 66524279021593) (lf 981877086065737768) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892581) (lf 14966931530) (lf 1892581) (lf 1892581)) (node (lf 17249018097) (lf 990899676335603748) (lf 17249018097) (lf 17249018097))) (node (node (lf 10478164982626875818004) (lf 7600878292670588829712) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 99740291233317385788735498) (lf 1008922871206674490) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803301) (lf 8560036922513145774088) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359035) (lf 11408900138) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764917767) (lf 3408249) (lf 882806687403638840) (lf 4764917767)) (node (lf 57727649128487) (lf 7896134288639582126104) (lf 57727649128487) (lf 57727649128487)) (node (lf 8929188018558074372242) (lf 105012756086796) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679219) (lf 882782498147827724) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301739535) (lf 113262784528412) (lf 115462277578826) (lf 5301739535)) (node (lf 63225878470707) (lf 119855089664028) (lf 63225878470707) (lf 63225878470707)) (node (lf 6241869909) (lf 6375997488) (lf 6241869909) (lf 6241869909)) (node (lf 8389615723) (lf 9932767252) (lf 8389615723) (lf 8389615723))) (node (node (lf 14295441557) (lf 131952335093872) (lf 14295441557) (lf 14295441557)) (node (lf 1564855) (lf 1008901980485533742) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 15570821224) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 14764703780) (lf 3293449) (lf 3293449))) (node (node (lf 1319055) (lf 9150512881256066826256) (lf 1319055) (lf 1319055)) (node (lf 5033730061) (lf 8855419053356566134862) (lf 5033730061) (lf 5033730061)) (node (lf 7181262891) (lf 828737103596027912) (lf 7181262891) (lf 7181262891)) (node (lf 3293509) (lf 11409162282) (lf 3293509) (lf 3293509)))) (node (node (node (lf 22541666230281) (lf 3441023) (lf 1062950674377605176) (lf 22541666230281)) (node (lf 128105521160359) (lf 981868289972715544) (lf 128105521160359) (lf 128105521160359)) (node (lf 121510330785989) (lf 81370236092436) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727597867093) (lf 129751768203276) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26939175854089) (lf 107213659013160) (lf 1062977062656868432) (lf 26939175854089)) (node (lf 16443187349) (lf 7600878305864728363048) (lf 16443187349) (lf 16443187349)) (node (lf 123160135155924) (lf 1062954527366152242) (lf 123160135155924) (lf 123160135155924)) (node (lf 1056887) (lf 882796790993436708) (lf 1056887) (lf 1056887))) (node (node (lf 14429905047) (lf 783705503086903312) (lf 14429905047) (lf 14429905047)) (node (lf 1613893) (lf 8855401021365870575662) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 7231754255613330292744) (lf 16443547845) (lf 16443547845)) (node (lf 3490077) (lf 1044926379994775590) (lf 3490077) (lf 3490077))) (node (node (lf 270361) (lf 8855446040869469945872) (lf 270361) (lf 270361)) (node (lf 12249124497688330010636) (lf 9150666041026793046100) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 8389533805) (lf 8707773004689676255240) (lf 8389533805) (lf 8389533805)) (node (lf 3244369) (lf 945857082320945200) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335435) (lf 3408225) (lf 1062960569982206000) (lf 1335435)) (node (lf 10773348921001831055364) (lf 7600815246673852039192) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7583965263) (lf 1117024657305698416) (lf 7583965263) (lf 7583965263)) (node (lf 16040943791) (lf 76969035464716) (lf 16040943791) (lf 16040943791))) (node (node (lf 11342651529) (lf 927848735286345744) (lf 1044942872669454404) (lf 11342651529)) (node (lf 15839084684) (lf 954858784151683100) (lf 15839084684) (lf 15839084684)) (node (lf 12618104422856248573974) (lf 111063492804644) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130743) (lf 7453250299084138692628) (lf 16712130743) (lf 16712130743))) (node (node (lf 87970662154376) (lf 100066497888310) (lf 87970662154376) (lf 87970662154376)) (node (lf 9076653869361651925142) (lf 8265096200508301541416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450596896) (lf 1098986074036666436) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9445859000902036996286) (lf 882806686598234148) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 828750302635262088) (lf 756683910557270032) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 15637995657) (lf 954863184882860086) (lf 15637995657) (lf 15637995657)) (node (lf 66528037642341) (lf 909801896485879816) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309867) (lf 111061815083046) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3211631) (lf 1098999263142838320) (lf 10000343173)) (node (lf 6715398561535624495238) (lf 7822239225953552613400) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410953392339) (lf 909801897895477256) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991730552880) (lf 990868890009862156) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7453250302387237781643) (lf 89620398686232) (lf 111063962566726) (lf 7453250302387237781643)) (node (lf 26941189333009) (lf 963886874261880860) (lf 26941189333009) (lf 26941189333009)) (node (lf 138003407855819) (lf 1044926379995160614) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775456441) (lf 7453367392674450538516) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7748434236364146507923) (lf 1008922875703066708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 9150666016837537234984) (lf 16711622839) (lf 16711622839)) (node (lf 1876131) (lf 1062960569982378058) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 909835981346619428) (lf 3162371) (lf 3162371))) (node (node (lf 270363) (lf 8855256889685120040976) (lf 270363) (lf 270363)) (node (lf 129207314768011) (lf 7896161339924160348238) (lf 129207314768011) (lf 129207314768011)) (node (lf 136904835899561) (lf 882780298319101960) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522875) (lf 7453313361573549899818) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208302727) (lf 3539321) (lf 8707746009480191049784) (lf 11208302727)) (node (lf 31339370061861) (lf 9150512885654113337368) (lf 31339370061861) (lf 31339370061861)) (node (lf 51132995625029) (lf 882782499154460684) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662547) (lf 8707745985290935238668) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956875) (lf 10939760668) (lf 134153975529546) (lf 9731956875)) (node (lf 16308953267) (lf 1117024657037197340) (lf 16308953267) (lf 16308953267)) (node (lf 68725718605853) (lf 778288) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255135803) (lf 8117513229723985657876) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691192343) (lf 6420151563962208682000) (lf 3691192343) (lf 3691192343)) (node (lf 175925618933792) (lf 7822347324439237607470) (lf 175925618933792) (lf 175925618933792)) (node (lf 7047258149) (lf 15838576735) (lf 7047258149) (lf 7047258149)) (node (lf 3490065) (lf 1062970465587003428) (lf 3490065) (lf 3490065))) (node (node (lf 1269903) (lf 8265096187314162008080) (lf 1269903) (lf 1269903)) (node (lf 6241787973) (lf 9150593980134220103758) (lf 6241787973) (lf 6241787973)) (node (lf 15906726059) (lf 8707691939896383438856) (lf 15906726059) (lf 15906726059)) (node (lf 3227975) (lf 129753781469226) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740061028098951421958) (lf 95668450910254) (lf 120958627840056) (lf 9740061028098951421958)) (node (lf 127555698237606) (lf 9150666008041444212760) (lf 127555698237606) (lf 127555698237606)) (node (lf 117112149942421) (lf 891817739512496148) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641320661) (lf 9003001976861882023948) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 44533509398541) (lf 927848737299611694) (lf 129756465823826) (lf 44533509398541)) (node (lf 31339772796967) (lf 8855256902879259574312) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832845012) (lf 12819300408) (lf 14832845012) (lf 14832845012)) (node (lf 1007727) (lf 1044926379994693668) (lf 1007727) (lf 1007727))) (node (node (lf 31337759301641) (lf 954842291477118992) (lf 31337759301641) (lf 31337759301641)) (node (lf 1026937276495052932) (lf 8855446057362144362542) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986815079) (lf 8707493781512778776584) (lf 7986815079) (lf 7986815079)) (node (lf 3440927) (lf 828753596270444582) (lf 3440927) (lf 3440927))) (node (node (lf 794657) (lf 1080943083728535568) (lf 794657) (lf 794657)) (node (lf 44535523139655) (lf 8855419057754612645974) (lf 44535523139655) (lf 44535523139655)) (node (lf 131957302051044) (lf 1062924286098538504) (lf 131957302051044) (lf 131957302051044)) (node (lf 3277139) (lf 1062950674377408560) (lf 3277139) (lf 3277139)))))))
set_option maxRecDepth 524288 in
private def p37344 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x395a8bece6b21e60fbc84e517981c604628b0c7cb104b209c412483d83fe0d9241ac471024e052a10fc55f043d1ffe2c2805907111e46100819c8ea7093c3a6c21d0e8b01ec3a0c7870da3218c3a942218c361932015c557005642042b88f2520b6082c01d8221005642042b8905b0ada420c3c6874d0fae0f548359181005642042b8905b06ce3c9401d856f22c24212015c7411bb21d143688575210600ac3a7c7ff20d51b463a08dd91e4a09a410587450aae087c3a787411bb2416c8be8745005641ac1b590850aae1e343a687d706f20f5c1e9845d08e211943688e5120fe3ae483d8043230e128c0ad819d040614023a7c7411bb2416c8be8745005641ac1b590850aae14f429d874f0f1a1d343eb837908ba11c42328eb920f6461c22b474f8e823764792826904161d142ab821e8e8f082c3c2821e8da31d042cd83a88d9b1b4438586cc8e8b00bc792402b805614f429c874506ce0db482d907b0aea420c1e384b520fe0f9483847458e8237642ab917920b615d4792908304d21e447288045043a1e3c3a7880320e218bc29e853900560f1c257917d210a155c29f87870f121d143a38835107a16942d585310a6616042c190651f0201ac013812107ca41fc25a907b087619dc2fc517f901221cc3b551798e820ddc2cd83aca2c3155c29e853906f211ac2329179078d00ae3a08dd922fa42142ab801d01663944015918320b60d9c8c2837922fe458483f51858e8237640598e510056155c3eb874d0f1a3c94134821ca30702cc728857522db1e4484147db9ca20f8c83847418e821f6c841857520b645fc8b6907ea2ff0fb41e9917ea2db155c3ed908322da3c947fc90470f1a1d343eb857520b60d9c3a0801d22fa42148c1906b22c20de28c1c7db210615d482d9171879641c28b0c53d0a7611742329170a08f098c10e47db8fb61ffe1e790708fb71d0483580b31ca21e461f490708e8345f484287db0a7e14f4792916120b60104013879123061d023c8c6550cae41ec09e90468e931bac237867c8e833c943c88eb9006e45f4842820b0aae087c3c2874110561e2c3a4916120b615d484191851f86174c3ff906b06d6463a3ffc5570a7a14e43ff83c6a30b0a5c792916120b615d48418e510f223ae401b820b0aae087c3c387450f4a14fc29c8ff90c62464c16882a105291e463ed853f0a7a3c948b0905b0082009c2ba90830aae14e467f8d01230a086c3c387450f4a46447e182950f223e041579195025a394408980cc8f2314e4792853f22c2416c1058557230a086c3c2874123223f0c14a82a10f22160c1158059231946561508ff90c620b448c9c0ff20e14646792820b22fa42143ed853f0a7a458482d8041004e04c482386570aae15d4841918504361e143a0813320f620ac1b685d3231f14d42c0918d873a419210dc20b043546168c18f24a2df082c8b75161a2fa421429e8539230a1e143a087fb231a00f401f8e511d720f5c1f6847120d641fc8b083c6a31b46143c6874d0fae3c9401d83670fb645f484285570a7e14f401391871d7211c41bc518b87ae41aa8c3c78d0e9a1f5c1b3917d210a155c099907b08ca0de28c2d1851e4945b62ba8f250076416a3edc7db00be3e0410685571e4a094401d905b0aea420c8b6821a8fb71f6c8c38f24a313214c41e518780be3e04106855704a2087a3edcf250096018483287850e821e4402f8f81041a1604128822b0fb63f0c1518ff88fb7018483285810f0a1d0402587db06d245b484185750536416c728838707fa0f5c8a8906aa2db017c7c082510aae1e1c3a2883500c241942c0916d0b4945f62b9917d2105461601d8557043a460e1318ff8a3030f541f7917fa0d602cc728517d8aee416c1f09070a2f70f5483547ff8ffe11bc2349179a0fe12d483d47ff8ffe213c8b0867d0dd641fa8bbc749109e19f28bac6a902ee0c7a8b9c20b044145c683d84b508b145be01a8220a2db18c47fc516b831e062c0f451698c8a190c38f516788d204a40a551658ad208828b1c6a902ee12a28b0c4af096a41ec1b68655025210ea8afc14b0ecb1e2c4208764a2bb1af4360871ea2b7062435d91598ede209c42e51578c3219328aac61b0571076e0ed81d509521c7c22085e70aa9454e286852aa2a30dcc8a846518b1a09dc18980670489192e325870d0ca145462f480bd078904be29985a6825b04bc09681e8a29f00bc07b8f10a29b1ea4430884ca27f44fc3c8514b8c4a105a8a4c3590c4a0ae28a3c359056d451628986250835450e28984168fc7206c3f1484390e6210a3f2c8610fc945063a087daa27f2184419448986de1222781c5d30ba23c0a3cdc8610f353f1e2e985d11f8d44f63a487fea27716041c351398b4e44de3a288348fbb1d143ee44898aee12241bf42b386b20aca3f4c74d0fd11e4e3c988630f3944d64308790a267208c3aec8470eb944c60b88175004d44be0b9816f004d05a60b48167004d44b606a82c3021944ae0358244a2531edc4398864a24b1c3c386828d056d243631a863321150876105821c9157449448682c31155449e16282cf1345449616282cf1125448e031806703d1448616282cf1361447e022837e9c2f447c890802b005e385a890d11f1b0600d46b8511f805a00cc01b8d72a237446c88ece7707da442288dc3ef07d639ca88cc1ff06c1) (ReplayFast.packedGroup 6 0x209c3f647f3904e1fca3e0c827102d1d7e413875e8edf209c3b7478f8f821e3a3acc7c10eb11eb63e087ac8013206c00447f990361fe2400c81b1001211642388448fe3211c3f8480b90b6202a427c86910cd204e4348812900f21a440347eb90d21faa3dcc8690f7120b6439882c8e9721cc3a5481190e62042404c87310111fbe43987ee8f6f21cc3db47af90e61eba420c841109d1ed642087b48fef214c3fb47e790a61f9a3d3c8530f4d184e43186128feb218c3fa47a590c61e92415c86110551cfe430873e8ff721843fd470790f61c1a41fc8750e0d20c643c8706905f21dc383482d90e21c1a309c83f0c2514d64168534905720ac29a4783906214d23c0c82f0a6907463c081d08eff1e0c0e8477b8efe07423a5c77b03a100263a580088e871d0c004473f8e7e002291dc047090a0dfa258c5070961126e284849a893b142424e449f8a12127a202c50b08091026285840888770db421d52398a0a146a28bc5050a2d14662828518a44f0dbc913521983fe4862295c50d0a55149e2868526a3db084c8f6511f86de447a8ebc51123ad47e610a91f8a3e30dd48f851b38b2e46ca8e3c1fd238d20f639a883ca3570dcc8d551b78cd646da8c6c373231946661b991988fff0da43ff51838a1e460a8aac35922a90ad61ac82b485770d6415d441b8a26106a910c373223d130e28784c286ff0dbc1bf43c986e60f221e1c37307850f061b983c0882b144c20a44138a26104a20cc51308310c761ab831c86430d5c190432386ae0c8a229c37508a5091610982448483084c12042478426091a22dc37508b511561ba8454847f084c11f44ad8a2212b2255c511095512a628884a886370d5c18d431f86ae0c7a892c0e722490b9610b82e4852b085414a439986e20e621e2c37307890f1e1b983c688b30dd422c44a58a221292253c511094d132e28784ca898f143c26344c58a1e1312264c50f0991149628685248a47143429145298a1a14a290dc371244147de1a2921a8aa7154c8fb51638a22458a8bac35722e9194610986508913011c2445237823a018c1215235830e48ce410876d90b61db215bc23f048a164415b477d8efa0742918c03906f11e6642d8798901f209c40747b190b61ec2917c61b0c9148b6100811c90a319ec1bc87d710a13a6e0938fa89d2b3a5474d522b8ece2142914c063243e090a913c57506fd4896101819ca447017c03583a8a44301ac2cb8398a43f03ac073802686f30d9c1bc521d8a8a006c121521b86ae1a7c0b5831ea433141439a851aa42f117422b8edc9f171cd42728145240646949084edd9dba11a42328ec49dbb3b7423890a488af0dd422b4e979f1a11c474b4e95a42e3a542388f8aa42f11a42328e92a42b0d640719154a42705b47c9521183e2483e0d181b6a14f11a4853520d8e5a139490181f3105206dc3bcc7cf0ef147ee0ff91fa8a3f141428f520ba15a3b942369106a413185c30a8554a40f0d5c0b5831aa40b208442cc85b10b1480e28281f309ca146a900c333066a0cac50d51f38b1a172a881c05f007e028285bceed216e119c8814fa986ce00e40a4876906f1115e335845696032c048f94f938a221a941c884aa9d373a6c7d484671f2547fe101819888af04f422b51fd818a25c28fdc5050e6a146c8b08362a3f30dcc2f48554a3ef151400d82448a4f080c29351f58ba6029429a828b10621e863e087a096030cc41948b00a3e7291c1938a26a3e304cc22c51ef802e02828f6c05f048947ae2ca85910e3d0b6610882d8a3d30dd40998456a3cf0dd422b4837906e1d5e40d87569087084c2c682408f47210c3d151e581aa0aaa15cc3590571478e2ae85a6a3c3174c2eb9098a3bb0ad473ec6230c3e1552295c73b0a55399673291dd1cb60f5473e51dd9cca47741e98e5ea3bf15741bc51dd87b239967338e6507d639528edd1db1b7a03f471b51db81fe04046ba51d98e221c2436751d782da12a28eac3db07ae42d28e9c1d303ba065a3ebc81b0fad47460e981dd0339473e094803708d245948e6c76502911d9e40d87668ed31f643e08768a3970fac1f68d7ea257165c89544178a1a039420b51c98e520d828e3c5050e6210bc28e51c58f361e128e1c3710a2614441cc51c1840a467a8dfc6bf0d8a1c7a3d4c0ab0515047e43087a88233047c0eb8118a37b08048ddc0e5022d42f68dd85690aca42f28ddcf3b0ac23cf2851c26104aa3bda7b6cf0d049e3db20cfc19f2142159c87c419f8ac2158c851419b833607540cf51b982ae12528dbc13d08b546d636887d2a30b0dc403280ef073132de1b88513230a32da8d9c30d225546c684d83eb21d546be013912f05c60c7a8d6d09b07de39a28d5c0b3078546a643987a2a34f3a141278e90836b141428e81b5234b207c3b9c8690ee5468e0b6819ca343210c3f7519f81c604728cecf0f1ee2093c6e1519b8bc2189a121c2130485466605983c4a257084c8954e61a0520f5480c4e579cc2428472b90929cc339841eb83d51cdd398686a83ef1cc1465e2f283c50782007c3708554a32b093c7a84df39bca37fc1ea8df2a32715bc36185caa3230724085518f834a12ca72bc3dd07aa395a8a5c51301de452a8c6c0b3078d461e1b882b9082e46160358398a3071b8422284c69af337946ff83ef1af146068c090a107da39ba8c0c3eb07e2)) (q (ReplayFast.packedGroup 6 0x4e4e1328f14a7234e449c98f2904c23ff29c9c26f04d23c2a9c8cdbd1bba098c6cd538fa08e48e23d9c51f22361ecc414538da25e009c16e831ea71744c425553898d260cbc35b537d865e4df288dc32f02be3996349830a90d33994434911b21294d860d186db26c14c8636c9320a70f05dc0f45385a70a3d641368f10a70b097c1339034a70705dc2564a1789a6285a9c0c1f903114dfe34886b8a6fb057c9624137827604dc0f4537b888e13f29bccb0b16824b3c5495377a1ba39dc1eb90ae95af139c27484d115ad4dd621f84a4a6e7139c2748a16a6e310fc248536f82a2009a9b6d29f02d60bb40cc4ac989ce13a42708ac8a58b1cb460cc1f925892b6e5ef8c19183a304c94a8adaa6d74dac4fc841d13ad4dae215842117bd4bf6076861925f94d769ae8c18a6d318940778418a6cf0e741cd8280a673059499c5365873a0e6c14353638f721f1292fc1ff24bd4d863db8354a5131b7c944535f8b8e192a9aec41d17c544b627985f70e4a07cc21492d1225a49e2978c1ef0e4a0314978519183de1d7c3bb9190a6b303140f7842b26b14d6e06b81ef084a4d6696891330215055607582390571053e0a78155004d4d5e21f84a8a6ab068c0f79355036603d407d877b0eda06129aac7750ee21db43a580f703094d4e028822ca677189499d535183c60c8a9a7c2c70c794a4e94981bca69b4cac0db534b89ce13cc56d534982de0c6a9a3c7f110454d160b081d0a68705dc2555341a47248a4378533f81ae03545b352798e4e49e299ed21f05714cee07782b8a6731a5c184533782ca1a5c4185335835207a2999c7090e1a1324998c1df22854cbe385870d26354cb694781b8a6571ddc3de529183461b6c94881b8a25b208c37f912ca6534a3c3785327851a451a991c16d235d12ce1aa932309654c963db874b06a60574169831ea6471f043de5321834a12c298fc1df09914c7611782b505661c5c98c531b845e0ae498cc1e306414c5e21f9162a48f03bc923531585360882989c085004d4c460229226a61f17b4966530d807e477c013530ba3be0282984d22924714c1e0ef811ca60b081429553038ee606e2980c84322560eaa92dc1ff24b54bfe06f811a9cc33984802475b8eb6101a97ec38f08314bee1c583a2a5f3204c40f52f786c64bd60dc92f38eee1f2a95ed2bd06f14bc62fb8760a5df075c8a952ed82da12aa975c15f03114ba63858320a5cf1ca494c52e58d421c7a971c611080d4b86332871ea5bf169c96ed1370f0d4b6e3e588250a3d4b6639f878522e51d8606a86090ec14b5e0d181b8a5ab1ca41b1475b8eb6042a969c1ef022a4b4627587270a394b3e0d186db06a94b3639492cb86c64b2637992c7909e1f12926d24d0c794b1628f923303114b0e2cd92c180de088c14052bf83924a6295ec78f0fb14aee36f83b10965023e04780cb02314ae61b0876f03114ade8978320a56b027408c52b381ba1022958c5c70c9d4abe14e8118a55b17f42aa52ab8196032401352a9a25e0c6a953c4cb099210fc28052a58d2e4a8e0b2849e822b068c27581f3103e1dcc06281b8813302641008114a54310bc167925aa53f05ac18f529d8586035494c529b8086033294cc36324c6042a94bc0e102394a562fb872509e6069436c83b10de649bc25952938eea1db40c352918de64a3e3bc886ea51b039408e528b834e1b7c1aa4f6d9eda06e2944c1a709654a1e14a829ea50b0a2414f528383ae078c0cb528182d60c8293fc38d0aa949f602f8242a4f70e7c08e5279a47a14728c8d191037149de2c68242a4eb05840c4527383be045a938c1a509be1b64259526f8f8221b28dec09b237949b61c58414a4d705140db46f987161064320c717095518ee32086f90c7549a60f892678e660d8a932c0d706c60434931c75f0f9549860719146a4bf1cd41b1525d81c6492292dc73506c649668b0851ca4af05ac0cc525587c238e2929c1b9234a1472425c7cd1095494619882c906bd493e1029152a49b492c28f476f8ede1f2a925c82510911d6e3f7875aa493186c8a352478c4a451a922d13d0fa9490e36c84b0a4830f5c799523f83c6067291ec6f32453213c40f51f58fae1e028efc05b00ba07a2418c1d110611d86085863d0ec2212a8eec6190831475600a80a090a3159c42851cf8c32191a8d7c38b0955214e36c8852a32f035c086518f8c32193a8c3c72722fb13ac91c51658572455431185caa277039c159512d908a18f2851c61b0569411e3df88289edb030408c4cb78de2158437941db842a076a580c359230d1d1e2b3874690f7083c8fa487986ae46ba15bc213056d21de1ac91dc836b07cc0da4753805e1d4a43ac213245121ce8518f6c8a371cb428d47498ac21d22438d18122f921a61ee91d490cf00c48ef4863a4022c02430c20b239d216e2888cb68f53175c3d448538a0e463a423c369227520d601b9164843f082c10f482786e6465a40dc0391069205e2af90468433082c10c428b841e0a2a1dbc36b076d1f3e0fd912c8a3b141428e438386d20e0a1c4c369071108b6106822c8457083411542db84220b6a21cc36d08710e161b48384870f0da41c3443786da10da21ec36d087912ce28384b2880f142c203477f8f9e1dfa3e6c7cf0f991efe3e787be8f671f3c3d947618f9e1d820e8c82703a11dde41387768fdb) (q (ReplayFast.packedGroup 6 0xd6411f8241002e4fb221ac03b041616041b3821d0e8e1e343c387d7226e0de49f285a50ce617c4415421fa83e0d5c1ac8c4118ae323410f801700be0b942a186610482347c6968c4d196235bc12480312859087e646835706b208fc12382490af6087c64d8d1b04360e0e3c391370b4a18c4668421f86ae0d64123854305ca04c411f824927f6507c21a8383193a348c10f8c7e886b32bc6a68c8f043f00ec10f846725790e0e1ab8359048e150c1728131003a15ec2a0823f04924fec1c18ca118ea119c01c83790fa644dc2d2863119290e0e1b3820b0076087c3c2878d0f0e1d6c8a087d7226e0f541bc85a5187a17c41e28c2d10560ff421a8382991b507c1ab835919d633b464c8cf70076323411f8249043e09242c08787226e16943188ccc991b00ec02f8c3304d250b262bcd17195a35b467a803b27f60bc46a58c8d08ce501a620cd57285e327c6888d5d007632a41ea8c3d285231042e98c3127ae330c3188249188f506c8b94c4187aa30f4a1a86530cb2310261ec03b195230f49eb824919a531061ab8359185a092411f824127ae00542a08c41078e12d41f58c46985b00ec1ab835918ae310410e878d0fae0de41f583ef08ba311ca188c2c98af00ec654835706b2017c1238541043a1e1c89b85a50c6233641f583ef19c2500c62b543587aa00ec1b38ca9042214d43c187dd0f1e50cc124821ea867507c1ab8359047e09049eb804b002a150461d8c3d078a0ff44234ca9a83e0d5c1ac857b0b02091c02f8c3a993f50bca0f835706b2326c6178c9d196232bc9eb805f0b02092464a82470c62150c2d2883319520f5464f4ca986ce0844a148c930ba632a4415542f8422507c1ab8359285e0924134823f0482326c64e8cb1195e012c00a85410a8615ec1b382951926174c1ea8c9f078a0ff442387dd0a6a32a632c8ca9194150be677942f194932a61ab835907d60fbc6548c5308f250c625a80b308b20f1c00b8541048d1d6e01883e107de0f543ad542fa85e3442a06c02f281950be0178d5d285b0f841f783d5043e1d6e2c080530f0a1e343c391410eae44dc423807d00f616940fa80d70c6218ac3ad542b805e1e1410f542986b2509e2f480bd0529334e10e878719a644dca12c6310b495036a0687d8989f16041b49426989332e4a0f8c4f0aae15c42bb857506b20d5c29b82410492091c02f8539002a0a5429d801705ca31240258d571a4a0d6414a8cc9194a00bc6b1820f0b020da4a12821f0f0a509e8a0882b108e175c2e983fd078a34f2a12c65719e131266268c4b187631246178c311866174c1b485810416195c41594218f0a086aa0dd2dd0b4934862af82671a41505e005837ea81b1e3c10f53ed8a860b92627cc4f197144f689e87e0a5bf157c690d2df043d33bea0f8d24998f00bc10f4c4f989e3502631c70f06ae1c646314c818a1603740e84c6f86562582631c34f0d121b1a630c12727d931663c29141108d3156400878c989f507c38e81e706ae0d6420c940d06fe002c006800f0052011c0208045047e091c12485410a8616d414a83c505ca313c1e88c811a42331c61e8c9f19de0da410780a500a6049ca0793c4989f31bc6278c6118b2318c6168c5318aa0da4108812700a602ac10f940f80121e32a06d41f06ae0d64a07940d28365044a1094171086163413b8247002a005c1e2854928470b9417d54218e2a078423e8483098d506ea0d8d51079a34caa0fc35706b250762cb806b048d506ea06940f03ca0d5c38c8359090611dc254921b282e210c1d0858d04ee091c0258d631886321c67f8ca5283306049d754178e1e07648a9940f0e321b1c1d593d7013a09d49b5941599fe358c3598d56a81b503c38a81e1247611fc2639411281a3542a09c5c30d8d50361f383cd28265034631541387ca0f3469e541186ae0d641e083c30a820054123540f8e3a079c1ab835908320e341c78246a81b0f340f08715098e34cca05c5dd2319502600a80cca80f4af48b954058b020e0aa01c4b523194ff62bb93fca8031e2c4208678a7ff197c34653fd8906447a9fdc35727f304f433582e4a7ef17742ff53f58ae2447a9f9c0c1250946268c485f8a45712d427f484d8cae049c91582d90f56047c3b3884d02924fc619a867aa4570cac1948149245619ea9f7c57527bd052e0d8814aa7db05243b2821ea7d7027c0ce53e9806e05243b2821ca7cf1c3c38c86cea7cb16048f153e3a2e619ec9f0c8410f154f7e020837ea7bb195c33d53db8cbe47c29ecc70f0e321b1a9ebc35706b24f5602f823ea69f18249a753d38db620b29e8c7af0f854a6639981fb059e4a629e7c21504260ad29e6c44f09594f2e39b85c50c914b8633492e0a7931b6c37953c785c204fc32f82faa64f009c90f9326a78b00dc10c53c3818a07bc0dc53c1a28e0ae414782330aa94efe38584aaa77b454c0eb9142a777077426552e381ba4b8a9dcd14308320ee493f53b782da065a9dac70b27671c5c32453b18d22058424f53af805e09942b4807d0e831d0410e53418e4e4d029d6c7390d954eae06f80e1004d02360468083004d4ea69318364a74f068c36d8352a74b1a9c19153a389a20ec420e90d0a7431a5c0b2830aa73f13ac0dc539d82c21a4424e539b8f621eea9ccc4f325214e5e3c78782a72b2a0c9488a509c27410470982611ec1) (ReplayFast.packedGroup 6 0x32c62f483c6995f4b7410e4cad84de3c62654c269198d32861868244993f160c9a94c9d8b02169a64dc72926c60d8264cc2e7050d325610588030f1e20d2647c6a9270532361cc806107591e5611582d10f4e1e5263dc4b523e11d6e6528d1118f61d6a63fc72f06c230bc35c4c7b8ad600ec22e94068eb71d6c6884c758ad2195c10e8c5d85b2047c3c2475b994a1d6c6334c498e961f0a3adcc3b0eb611b4643475b9876321c6a88471189215ac01d8c5d043a1e143cd8079041a337415187a90eb648ac6994c5d80f2092c1268ce905ea333a629c1f125ed312614b8cc8987715ac6264c35825630d261bc56b007645ca61ac659087530ce39786b918630d94617c7cd10bd219e16d87ad0f0520de3978364901b07ec97347e1a26a08aa3d1c00f003a03323adc4671a8d19ce1958335145517c6359867a8b47160431785a487fb01ec41b85a4876b18d42d243b38b0216920b1c65f23cd01e665c835706b231240b1884304f201e41d98d11076a00ec0188c2e876b0ed417c8cb0876b15ac1ab83591086092410e878d0fae1d5c1ab83590b1a091c025884304920ed403e835706b2210c13c8c42876b0d5c0bd83590b1a091c00b800b06f211740ad43b3876634441ab8359108609e42c68247009609246528c87076a060462143b5807615ac2d1407987660d5c1ac858d048e0054025800b1086092413c941f076a01e42b385f1193a30bc63a8031030211c41fe91b506f117c62f88c430302321a2f8c5670076168e10e878d0eae01f46214079993630dc6688c7b0ad200bc0c0821d0f1a1d5c03c80f301f6033462e43b59a22159c1ab83590b1a091c00b80150096002c421824904ee09e41da85a3019a03cc62180310be1168e2b385a3192a30bc629803101f617c61bc91b500f5168e2b3843580761d6a1dac45d03ca07640ce815a87670d5c1ac884304ee33fa1c4c7e30f01087e8bb87e082c731240b1821f0abe157464d421f9a2e15ac65641639aae32e46248ca5043e1c3c38c81630d5a0ecc3648573076a1e8c1da835706b200ec10e84350f0e44dc2d1806f071215ec14382408b47507c1ab8359195230ec2d1805f0c52323c12343b58492099c13493d718690ece65c86ad06ae0d641c18349048215ec1d9838904d2310a1c4c03b07110ece1ac8cb906ae0d2412085370706312461b82690f450e2610e8787226e478a0b1ccb9189232941058163076a0d9c01d85f1043a1e143c6878722821d5c3eb91371862219c22e847108ca30cc64691e30b4a19cc415860318fe014c1fe8387071201ec20f83b301ae4e7420387f1101931fe65c941f05e631fa646d41f06ae0d642bd85810482091c63f8347187b002c00b815a9867507c1ab8359186615ec2c0824719fa31fc005804b002e4ebc0bd815a986719bca0a91e29863087c652803b0be208743c3913706ae0d646548c4300be091c29b85410b4a18a42ff45f180760d9c105835706b20924134823f04824f5c2f88ca9002a150461982950cae30c48b98785228220ac2eb943282c732e46248ca5043e058c22e8c3d189b00eca034c3d989232e468f85730f46092413493d7186d1e8e65c941f189234242c0820b0bda0d5c1ac821b0f0a1e343c3879b22821d5c89b85a70b4a18a439585ff0a8217742ef82471a163314025805f0f520e1c61b860907fe00bc3d1807a82c732e46528c3d02c6310641c878f043530f61ab8359049209a412093d7189a14dc2a1868c82c7058c1da485d8ae61a342a485fe876b3124688416399723124652821f283e00ec10e878d0fae0de40b18d2d076a0be463f43b58ae6119c9ff8d2282c732e46248ca50076087c10e878d0fae0de43c2914106ce082c1ab83590b0210d42d286291882119c61e832502c6012c64c41638e560e1c1c48607083e1a449bf885d101e1fcc24e81cd02c6101c1da8008987b18a465c8c49043e0d5c1ac8c931879310665c8c49043e329421a8581007608743c687570f0a45046468c870c520d5c1ac8c4100be32661238c938a6e323e2a085fe988331046264c8d8e56014c1fe807b071207d419a816126fe315e8ac81868f470b1c9a787a323c9313e1938b9c989717748cc4c418ae60d5c1ac82f70d1a150c61ec241048e017c1434c2d8ae61a323a3c4b508a517ce2388e9a886b00ec3a3821c87fb014c03e438384ea4f5a10fc21f283e0ff46848d171936346c2c08435186e09a40178383043910d6a0f8d090b024f5c13a824919a233e431886b304364b742d143fd843e17cc6778d57086a32bc01d83fd18964f5c13a82491a0a087435987478f0e44dc9f243fd8076160432b821106ce014c134942b281a45044158379070e11ac23283fd0766359c6a68d3d096a504221acd57194a195c1ab8359086a0924134823f04824f5ca1a80150a82174c14a8c308be7087c2f98cad19ea00ec9fd85f11a96092461645f386ce507c3a38c9d19da34ac105803b27f617c469182490caa119410e87850f1a1e2c3eb884110ce19f465485f310551d1e64693fb0be209243a38caf1a9a00ec616c4650eb74af410e47478be209249fd858106ce0d5c1ac8435194219542328747048e15042a182e5003a04c414a8c75192600e410785d323ea0de23a3c36706ae0d640258015002e017c1728c2f0a92219c14a87d11926083c62745f186ae)))) (q (q (ReplayFast.packedGroup 6 0x48de93e923699ef139c0fc8cf6aa03098c7ae54ff84c6095c77c54fd84de09541308efe8deb1c8c33b86f4a9f70314a2841bb828a06eaa7cc9a5083a26b2a7bc983083a25f2a7acc570d7153ce2108b66a9e310ac2108b62a9df05dc19154ed8b06506c61b4cf7a61233daa75c165093953a6960937ca9cf058457d54e5845e09faa71d1a5247153868d2934ea9bf1e5c66954dd83a6131aa6dc33506522eb28bfd17f03115366275946ca9af0cac7a254d582e21162a69c22f29a30cec13f4ded9e7209846f64dfd9bfa09bc1318da08613057c184474380f61b443a14dfd9e9e09846fe54cfa7a6272292cc73524b24462a66c57328cd1ece0fc87b2a9971a4c19786ba8deb13b437a54c986f61a2c2bc54c79c1218c47054741805e1d02a62c38b0c4d530e39a8c18a98304e40f454bf8dce20b26bfd4bf1bee0f5c6bf54bf87aa37d23c9c2a319a61e4c10754bd8ea63ebaa5dc02f1952014c3a251598312456435c54b982ee0c82a5bc03b04391f863f08784a31346243c454b5a8de1e12a10c79b284144ce899810699a7161466954b383aa454a0dfc1f1239106f640987c4837706ec0df81bca963068c90654af838e06daa56c7b1061152ae90d9185056552a65fb832b1735529e254921aa94b0cac57f54a384da094c77f53a18f5e4e82a50c72f2571526e38687172935527e4cd8991293b108c4cc490d921a41dc3189074a9371a1c36454999632107459c549780ce0912a4aca2506522bfa715d45f1e760f8c7154f5f9e6e3d1c79d83d31ebd524e0358242a923365c12b8da6a8f3019ca3c513f9b46095477d4d678b06359c89f85a4a7a31cbc0fb93d0a91f275420e89f6a91b07dc68d548ba8da2fcaa44d46d14f1521e876863121dd52167648eeb1de1346e1b08d1b0f8d520e38687170d9d520607f8e28a8ff1a4c0af8830a8fb3d6412b8efaa8f7017c02e83228fff0bd436347e382be3062115c79304551e5e3cb87e30ffd51e61898244a8ef0f546cf440787ba101a79fc20322a53cbe79783d51e7d4f4688d93d106c151d60168d9ca57307dc95c54739eb218c47ad546b83ee51aaa38c1ff28d551be3cd820ea8db48648b09118a8d71cd496d9118a8d31acc888529383da4a4aa33c70d0e2e1b1a675c22f19d53d1634986ba9e6f3d1479b83d91e613d161ea83eb1e894816902851ea8cb038c15954639046211431b54618562189aa2fc3e107d2388aa2ecf3307de389aa2dc657024e0b6aa2cc6711055515e0938d1e960346145805327a79e4c9a9e0ce7d27811d86163876090f3153c43c54458d4251122f8c55b0be133a62ac8ce898c300dc630539f83e64e7a9b6c33d26d94bc621692f0a53b07ec94e54398b0e50e2a1bc0370439168e2ac85a2a577069c95d52a183fa4a82928c1f524a1146e282851aa7b705cca1b4c9f84ba327a675c16b19d54f3635093cca5ab07c496a52d183e64b423d4c2032345083e10787a8a2331cd488c448189024f6aa2ac0e523b9514e0e981df02353e5e2c085831f2d514621080d703f647249318106a89f4e44a26c25f04da369aa25c0a52893174c1455447896a0f1aa22c5510a9e44c401383930955510e0748414a2ef157401d9176a6871aa49a154418b0e162438f43098d260c22a1fc0b1015a451aa1ec51d268e1022a1dc7170e2619b490454398bb215b42aa406580ca07a2a1bc23506414e4e1358271272550d606b8425080950cea179431a86203f40808e3ca86335ec07f8dc4a85f408ca16cdf901f639a2775c46b08e23baaa15c33f06920902a14c5830455509628980e503d150560fb8186a82307c40fd81f712b550362828509180d13962728ee2a80f18742aa53ed8e26450a9f2c0d7084e181c20453e18cc21a3299ac50f26694ece102811aa7071a243665353869606629a7c1f303714bde0f892d69a9b0cac1948a7a9a6f486416588290f9a20f268fc65705b132f665e8d1f18d635346aa83db1a6e33f41f88d609a3f32f49fe8d551a3e351669b83cd1a8932f665e83810b360e8a8afc03722be0872973cb11163e108c59051c5978a2fcc21289e0906b082c41a91c50f514b2e20f8b16a57f1f8c3c652bd8aee447a8dac765236949ce234867aa3eb157c1318caf076947c609382d8a3c700e41bc87d1023e049c16c911b1f5146de9f0821ca36b00dc0a4517784ce08728b7c27523d90ed62af82630769305e2688c168ea701443a94d6f81820a7a40bc035102d35b609582da8fab0ffc3ea4d678b06014412e822a9a9b1434287848309ed352e3b581889a7b1dac404849e9a5344d41164cbd8a22144c65e921b1a5134b602392269a57492c31e4d238abe45ba68fc50f0a2646aa3eac0590b0a0e1a24cd1770fa9125e2ba923a8807143428784fc8803126424b8403080220c206dc42914b9036606c80db0e7d346e42c86ba9a2f4b1c3774a77863e0c8416f82370aa9283e5078d1714ea13ac53b4d1789aa137c53e4d0b909618da684d2c70de11d063a080809a0b0dd48db4cfd8a1e144c67cc5dd078133de39386f499eb13cc21680c503de1c9416792bf25ed33be39486d92595285e109827e941f283c50b8a1099db1cdc3674ceb86820c82674c26f284933860e9927299a701641154cd18b1a3282400c8010f55331e9d986c6998b17741e24cc3841620d265cc5410485) (q (ReplayFast.packedGroup 6 0xb0c51a55e9858a26b2aabc7172aae501aaf3c137095156d6ada95e58d26346aaf1d09b21de0f5486755e181620332adec011003e0332a18cdf92b7a41c2a16d4312859544e7a595131fae433c76b883521e1502600594089adb195c6b655df93f228042758986aa231c4c38b9510855b037415655dd819255aaaedc5bb0bfa192a503c32b140d53860d194e094770cac51d42f7813a0bda3cac0590f294c262759308abb315cc2ff55d7840a039408d5361a6c21f0aaeac73306c1574e05c95c2ab9f4c943e14c17982e573a4aac955058a243aae8c72f06c1573e9a58c1c982f4d2c60b42f7a55e0bdaadbc13302b556ae1628b6cab4b163c1cc4ba5974a132aa5ec5f724f1529e0728414a913107c55b4d1b8e5e346a961c2c503ee07c45024ba58992111c280491981c201b217bc2f712322e9403595b8974b0a0448cc2f706e21c5c2e081192ada2464109827700d6566c955831f174a04f4a534ba58b1e0dc430e838f05c5246607982f704fa0c94ae7839b297a18cc08c956d011e17042cd858f06e21c34927935f2b561c5c48c862726ba15342f1872f174a5224254839303ee4aac96184430a020f94ae2491986760c94064858f06e21c34927861d2af20e2c1c781eb05ea0b9c48c85552b4a14041f295be923324644aa54bd9eb642bc2b594bc99d3160467442f785ee0eaa3a6c02f0e990bde1d2836f02320324047935f2b5603cc124871705ee0c9413e82132b96566c02595b72ba218cc70587451eb557466fc87451e9556dea6d95b728830cac52242f78e1a1c5cab684ab0e3a1c6c3899441249e4d7cad580f32b9e0bdc8cd8ba520d60f3c8414ba58b360cec13b82f52ba618cc9ae9489174a5236397948c85ef03ccae781190b82023c1d2837f06de55b438b861d01ca10548c695d105ee084c13b959b2672501a17bd5790e1a493c9af95ab01e609f417b82f52ba618cc4a7895511ba563ca4455d39eb644442b494bc85ef501c955844505c20bdaae8c249009601b413b8f251bb21d1601787450431573e6fc90ef1e9641c42b2875304ee3e8aae6c0672b353e6603d805300a23e62ad9c4430951521ea4386350c664432a5ece0b297a3d6a5d2c6910d262e92a44d5b326e65222ae5d3db271957267d782a31fbd571e28084fd08ee132aae2cfdb05463eaaae1c5e30529570605f8026ab7f44241f090aaab7b060476b55bb801a4a1aadbd5b714fd56e614082870676566aadbc2c5146d56d60f881f714260b145024ed19da23b6c1ea8ec0ab6729e41628a32a71754fc9c549198e5e0d843e388591e8a1aec348891885c7085c2aa82e3255555b60ea956cab2b1984aca55b1842a0a7aad7c14f032d56b6867909b07a643aaad5c3472b31569ead38ad8ab531ca460e55a7858a2a8aad2c7130e2e153c3368449004d566e38e87130e361c34acd55a38bc20f12ad0c71d0e36567e05780ad03d15676215841d1321566e8f58246ab3348b40f18790a60f074c983559786ea0dbc2455595aa761242ac9c01d02b5480e1979202ab231c8c2739238ab1f0cd4274946ca5870cd41b087c710b21db419d8b4b02be4f44a6b92c30311563619a94d8919f23344679208aad70754ab5558b866a52baac4d129279155e6072809d0239538e0ea831ea73f13aca71939ea527203c3e5520d828a13bc9494c5798ae1aea901c72303da051433b957885ef07540e987130e2e19b417b813e838f480c0e381452419323664683a2ab0f0b7cab755858e1a1c5ca09543d89ce50f2ac1c09f2ac95606109827caaff0cf4a99557d889619b2abdc2611b6531260af81a3189152be0a281f709e247243e387cb0eda1ddca57557982be1a4ca7a5577888255d60ea84a8aae70cec99c5571836e06cc1f383db25c555be18f831d02e6090aa56d4ad0ef555b60f1811caad7078c08d556985a6551aab3c4410951543e278950eaacb0d1caa15233a46648e2ab1c38b094955860a294f4aabf084c10b831ca95f52bc0c3555da7a61b6c43286f0aab7161c2e55559a74e068c9a6555787165492a03c621280d555638687170b921b1aaa9c7230cee1ae2aa8c71d0e3604b40ad554f9dce18c4772554d813a4702aa5d08320b60fbc7285549867655220b2c85902ca19bc9bf5549845e5502aa3c7130e2e1104341866caa8b111433653a1a5ea0d8242ad3a110a9550e0ab819aaa830b7c18e553f86ea0dc4252553d82ee0c8c8b1953b842e0dd433585548c83075432055398e1a1c5ca9bc5c90d9d54d619e929ea6730b7c18f41658d2e0594389871710161ec499c553385be4a7a91ac5a12a4d480e0fc8145246a480aa98d08104c63c92a97c70d0e2e1a0419f86caa8df51bc3e8552d8aca0872a3ec215042651927d6d47d04c63eb2744ce8907aa3a3a99cc49d267210cca95c2d30cd93eb61258facaa03540488755298882475aa93c6910d75549622084a4aa471554a90c44122c5513ea27826b2721547e101852aaa3b002c12355178e4e545aa8dc347050d546633b86f0aa2f139c28b551581360462a70d4e10a31535625594d50949544e7d182a31fad544626581dd0959543e378928fa51e06daa86c1612571542e20e943caa1315cc3635309a6124f22a35c33528d5541e131824b1b6d53fe35990ec9f4b53fc7d255058b72192aa81c2611eb13e967a7824b1f49) (ReplayFast.packedGroup 6 0x2d6c34582f72c0a22bcaed9209064a1c3438b82c3065258245a64b5b8d160bdc30c8b81115a10845a4868b0c324cfc17b8b810a161ecc624872916b5312619d80c51c9d2d6e16181ed16b62d346248360915b0bdc34586191702142c5a481ed0e2e26c439480dd115a0c9463789cb03461b6c992886526be17b4a7bc4f3279122b617b868b0c322e044d880dd16921ca4456850b115e07b41b087cb2bb648240f687172bfa07440af9607067627025c0c9d705862d9a5a4d613140128ce02c822c937b26f4a7b8a33137a53dc919868b0c32580c38b81f517020cd41618aa316ae2d8c0d186db0a1647243e587c303a2057c5a495cf86764c92a7bc68b2c0626f430c872d03fe53dcb0d82c3140a28b451784eb022a109428e54f7ac061a2c4de8619066a0b0cae794d929ee2a72ae7cb6929ef1094a35523385862e0a4e3c2c3169d26f6b01868b0c320bdc3008717246625b44d689fb1306271c4e99411066a26f40d186db0a1603748e4833b2b9d48ceb01868b0c320bdc38b872d03fe48cc4ad895f12c625cc4b280dd0db6068c27585052c3a5362919d233066a51aca6c94f6ac4b509c14f5233a46651aab01c2f713f2580ca7096132c3f587c21592d0ac3f0b0c08a8b5aac070bdc4fc868b0c321c5c4d889d701ba272c50086db130e068c39a95df03fe1414b01961da4720c94637932510391a2e17b95eb2c3e587417b91210f660b3c3459618a4d713c4935535589e658928bec72322f91a2e19d81f511561c5c19a82c3154a2d64ac58b6f23921f0c3db93a70d160b4c0a09354ac4f13cc3bb962583464f0a9aad175063e57cc0ae850926a9587e17b95eb2c3a57e417b81f722421cbc19d961f130a26bc4e4833523924d8cb12561f85ee4484af7833505ee0cec89087b30e2e587ab12c1a30db6180438b93a7259e0b4c1529175063e57cc0ae85090d2220c2345c7170676557c9d392cf05a60a2418e82fb053e08dc34586830bb21552b0fd1270db607dc39791c92c3e1f1c3e187c505121db43db884f053e4e9c2f682d30dde0c7c337815d05f605040c356238bee4f22b10c7af0f6e446c15192ceab135624967561f858a4724893936112ed587617b94f3abd607dc89089bf25831a4c1978d1b0b36057c19792c0937f53cc4df561b858628e24dec72f13a627ec4de89c703ee142c34993d30f8657429bfd39d26fe10cc337943a9703035c06a8b6293f32e044fc560f807a0332b06c4c916f54b0e26685228f671ecc14e935e8f671ecc17b870d25863cfcaf4551388422f72961c2f72242583c17b95f92bd6448496180c103ee1cbc19a9513130a58344e455138c660b14893939912ed4b0e961951305ee22ac3d995e904061c5c1a3951b142e57ec01e816b2b42572a960d3d125825282b0bc2cf2c2d58661618b86ac1f583caf5561785862dbab07c0c12c1d544e17b92c3224257aca89833520e1585683894ffa9fe43c2affc9e1058a269aa89c33b2812566cadc803d019a02cc05882f305ea544a9edc5d90bfd48ce20e89d8a26707fc28f47b38f664b0c14e864a8f671ecc96189108f6744cc96182f70f6648cc50b95eb1156145438e871b0e2e0a1cafd806f007a572c05780ad0856081c0f4815d066a4b12919c7b305ee57ac89985152586081c38b95fb27b6285c45595b90f4601bc01e80272b420574396833524664b12afdc28704fe017cacd54e9909e1bb23d9c33b29d20bdc96191332bd653cc21587b2a9e70b3caff54e986760bdc9619133064a57ac39689bf02be1ecc919c1f9281257ecadc82c500de26149c084e924651ece39694e90f6544ce96191331223027ca8d48af922222baa70c2c3154d44ce17b91332be225c2899d4e105ee4484b0987270c324cfc0fc851525860304a04934b2b7201bc89982c329e544ce899851cac270b0c5c454e183f20bdc89086190a2a030450089cb26d6139ca708986ac2305a40ce55ef858a25daaf2c38b268556d609e8458a58756d4961809f04fa0bdc2c387172bca584494f55e5a812091a42ad1212bca1cb4af789bf06562154a6b561185da066aaf2c2cf058607ecb058b4aa58756d42cd80c105ee171c89095eb25860a74af2960f83ea0b3c1618335170e2a945ac960d89e64bdcafbd2f32ba15796af580c12bf2448419a81f72bee0b144c2958b09e65234ae889e10d221f2caf78777262e57940dc55f7935e17dc84152c385ee171caf591210b364b0c16782c3066a2d2c349948ca587171caf5859b03ee0cd496182c52bed582e349832b1a355826a599338ac0f05740af9339138157f60d189ca937f57f44df4a2b858628aa637d607066a31bab03c97106522702488c2c312215816161890eac07577ca3689f8ac030b1445455ff85862d2aafec2c5134157ee21489aeabf326cc16289feabeb0a8c41a55b58b8e56d2af2c1a513e556d6ada82f7064a166c1a3833b2bd60b0c0fa82f722420b3caf28b4aabdb057c95c55b585ee57b417b91210b3605ec192833b25860b14ada89bea58705ec4d789a125865792af9d5f52bdf57cc4d455e9abde57a2afac2c32be957deaf289beabdf0b3caf755f5859e2ddaaf4d5e913ed57ce16289ea94670b0c5194b8185862e02af8c2c3146d57be1618b7ea24357bc89082c3170957be89089fcabdb0d1caf5d5eb059e0b144af55eb92de))) (q (ReplayFast.packedGroup 6 0x41661e58fa09be316441214de79ea20f547a04dad84a236b26e8c25125bd36566ca847108ce41f26cad06108d241626c6c6550cae37426c4cde71b1236342328d949bcf379c23884671c09379e6f884691bcd571e803903908e23aaaae1c04308f656da6e4cdc904ce366233ec6550cf956ee6e28f73049e3c42adccdc52b6b40d412e8f72aad30b9cab4557796720b1457655738abe1d4aab4c323069d55966e28f1104d240d2aa3cdd91e4a093c7c05533a94a2cfaa90cdf91e96093c7d154f1869e0b9ca7754e18c3a4634a5354cf9f02420412e8dd8947b0cac51e54c59d1a0604792519b8816466aa1ccec50302416aa0cd11108ca43fa9c7c03908e221427b7c05300a23dba9bfc66b2b694dde01b8d88a69f158c7d453478ac642f299fc1ed2c154b6e81b902325870f3c80d52bb9b8a405481c8f111ff23aac0299418a0070f3c1f09002a51f4d1c971526f836e4bcc9334a078346314a4fcca0713f13b7e2b28752940f0cd45034d4d83fe07dc461497b9a9a25ec19a8a429d8f3b7c2328ec6a4a71ccc1b2524d9c7a401c1eb901a971b06940d18b8c98eb049c63a524b8e6618f2919d033200e0f4c80d5161a49618ea88cd2db1079411e7fc90350d6640e2695c13102b53126398924c89cb05142724bb19a5614625d2c1ff0e6a147c8b0925e971f1ccc31c4b818e6618e4425926696b756dc3364a778676557c53b411783aa078c08b449b8d22126a5aac37106de0e925a8c28d01920a7a5a4c1ff03ee07c45084b4589b6226a517c6db034628aa516c6d9034a137c2584a2ba51e1bca4fccaaf065228524e3c1f703e228524e2c22f067626f604e827c93770ac413e49b78fd6207a4dad2d1208e4b3a4bfd35709f925ee6a68baa92c329441948b8e92bf06a45d247958b0a1e5248ac42926b922de17082fa85ef2a0c1948bb082cb059417b820311571c348a94855888a140217bc5bb05ee190c45b42f785ee05942dd88550e2e0d04aaf88ab2a6650e4488485585ee2154af448cf8b1e531242ac2f702ca1c5c1a388cf0b36027c13e82232b3601ac9768854919f0d1cafd48ad89ce14723d9c1dd03c602fc0b442958e3a1c6c2f182952ba602d40f446af859e58622ddc1650f661c7438d8347053e178c14a95d3016a16ec10181e902d6573404f827c8b771ecc14f85e3052a574ca1382892b6222b448a816505ee1c4c30082c303f61ca44af861912c216ec5518b5716c64b3c36d850b0f6e1ee43e18865107e574435786f1099a137cb0645bb8c32008430085bb03f653c427386db0a0a1ca446745bb8c321ca40fd83470e2e2a6c5a884eb084a147441487cd22320cac5a29533241216ec488496193f2587ca70495f859e0b0caf48aa516b2045496781a309d64b443de80ff0eee4d3a48ac2f7169248cc39682c315522d740d1868b885607f434548ff89d61c9c9c748ada6be22b2467c51d103a207c41493d3109e1f3437886af223122b617b87b302ca448414f85e32b76574ca1388ad09fa21a445b8571074255941bf48b792220592456d5e92bf2139c282872f0e26180495384c92be6571c348921926ee20742fb94ce913f39e41ee90de91371ca495d926f2791221e42793c88d170314274925282cb221c0b2868b0c321c5cb0d95f1113e142c06b88cf03de4d7c2f6889b0db6068c45b833b264a22b245bd61b0db6233c3918601116d233e1618a04916f22b49e98693145522b6b0d872310ca13cc379489f858628ba44dc2c31459221e0b282f712e225cc345861912ca257c4ad941126be17b427989630a161c8c300871703464f24436886510de32043db93d30f9a05749d3869306c20b4c4b08325063d1bd6062929082cb0594345888729c2226c2f681f52bb618643008717066a0b0c3978aa9153a233c28580d70842574454d87cb0f861f143f993d3109e102434886f507022a84a928a9e910f0bdc34595db02ca186430b86150c0207dc4c38887131222144be83350e521554285889b0bda57444bd87c30f8a4f4c42786910d261bd44c089792a4225fa44bce4f01f6375a0b2c897115a26f434587b302ca227a457c0c52731226e9af868a82cb07b430c83350586562c8e487c70f861f1442788af02ca0064ad8889b11f922be01088af2b860a7a457c61911fe006c44dc6432b7201bca7d41658f6e1c8caed870d02ca4b3c144829f0bda4b0c9e441658c2e18542aa885910161c5c5a9889b16aa4dfc0b282df1689227eaed81ed0c32185c30a8717066a0b0c489891516d2155428580d72ba21f2c5ae81a303a205740af9573138d226eabb852a912f0bdc34588ad2bb622dc0f689bd0c2e18543d9870d0e2e0cd48e487c3113e142c457889b112e15544da833b2c1126d60f6833523921f0c3db958b0e460bdc30089b7137626d24dbc1ed2581227e0f6833523921f0c3db87c710b2202c3918619134a227444f89c52c424e9c4db82d3067645d49bf89ce916f1a2caed88ad03da185c30a82f7116622dc2aa83350e5e57443e3880b10b22d6c19d82df22ea4dfc4f74b5ba582270a4ddd3d3274e26e434882d32a8e26ea44dc2132b62224444c86432c42534444a489783da224c44d81a30db65884ae78896915f142c39181ed0c020374449889113460cd4ac591c924121b6c4d387c3105a1edc34893a72ad226a2456c9bd115a) (q (ReplayFast.packedGroup 6 0x155c6b2837f001a0f4463b91bb01fa31128ddc5090a0a46f41c58be92376276a63bc3d1001a311407e8c77237b331469a4c77988a0304284850507165a2c4f491bd14da2b340a28c77011e09a4594568ba37614244c089ef0e02072c0e286fb0a1219dc4f6963f12d20514515568988de3222b34c5dd0aa952b62cd83aa99b710dc4018ca3a95a329a62acc55086d325ea02913d086d31366898d5f1aca156c1e58d3507c60f7c63480b3192e3134238855b079634d40598c970bba354ca01969f1946336c02180cd01e65a8a626d669189a32aab34c5dd280631346514c978ab6142c28284652d3a10dc014803b0ffa325c3fa86352d2502ae28585070156175c1db4c7b8a16141c284850517fa0e2c5ea455798f6155cb524cdf8e6e59a22abc5572d165aa466f862f008a329c13196890a16141421883cf01e634d4b55c0b301995aa62ba8d5e99cf18d467356a787d231a2b45cca718d215d4b4583e919cd5a9663d85711ab15a2e28585050c6a205c07f968aad47142c282863504c610c4b44d689043531ee6898c7b07be354ab50c63519bd31ee6538d6507c60f2c2ab803b2d3a14ec29c8c4d08e231a463d969f9906500c6424c7b88ba11ac6a98d4918f634d2b4ec46506f2491421bc5070a12195421b542582265092b4dc0b3004d5a660588026ad2f0f846af56958a161414b49c43101e60332b48c0ad0166450aa02c50b0a125012b47c133004d5a3639d8522ad1710c4b44c7f70f115a1e32c82d8a95b1e3c65452a189d64a82293c7390a4d1cc6398851ca4b307fc92c4125824a048c09394acad0b0d5c34f871ea55b17ec9564cb1817a32c2b41c2030a49448e8918246abf73eb4afd56818d4a12aab3fc3750886487a995c1a3259e4cac9e153e38ad24f8a9a6c1a3269a4b3ab3ec0eb048959ee8a89673078959e627984db159559de33386630e3d59d666291512ce7039c8a356538b1a0912ad7c723262b1b6c96791290de1340632e865b0e3d33fe4a2894300de01dcad78a6c8eeb340467f81e88def497439d93152ca506160af81b70eea1dcc3b687b10f8a06141b0835f04aa1bdc18556718d361a642aa476f86621dbab37c5c906920a1a31ec607084e18f2b2fc1fb2cbd59b683d908508ca416ab35c16b04061a7c8fb834503320bc49d656698d3a1b1ab33c69d2ccb0e2c8d7966383c61062b30c5c319d9597e9d4810cacbb1a7c675565b859e494a41ec73b0c9d1dbe03b82c927021dbc41e56598ede494ab2bc38b26d15956072927b28a9020634e84aa80ff0204000807eaca7038c9d956218e72148a577d64d15de0b0c4cd55ffac2e57fa7bbd6211eee099c12d8ef2aca317741e4564f8b261c7ab26c2cf058a262ab25d3cf004e487c02f82b8ac9326741678b3e9f07092c12f8f82ac8f07ec794564583f60d8a3b2c037043a051e3b28146ac87153c2a893c7004d041e0fd810724c60d82759ceb3201240fc2388eaca533109c94c56219ffa58847855031a062402c2338eaea05f402481784671d5937066e383d91b81590638987090c9144660ff91189ab71c4c384864c997b32f46ad563f840658f639c9152ac77171439b864eac7315ac233812927d158de2b685410bb646fc2e5540fa81e0862b1ad2cb083e2644b158b1aac671ccc167899f2792263ab18ca85058a2a4a733c3711ccd290e1988327148555de15895f0a9235244abb562f88e230eab16c2c515e14bc616392f09f63178c7d84f618ad63d829a3c5ed268d559e3509566a6731a8c99c55498d465522184c32f061154963509524a5671844959562b8e72493ab14c6a32afd54a63509528a9731aa4a5c54938b2e524a9e6c1712799076e0ec81da8803142c20048678422219a7bbcf77049a3c52b10c2511ed5399e2c785549caf395c72ace6707c20fa41e78e54ac1b18941b9960d2b45587e1e79054ac3b42ac73983d721b1586e1028528ac330fb41ef8e4eac2712e40d650998bc20f02733ce6707a20f8c84c4e679cbe0f2c733560d803e39f2b04d09b2c0f0fb473456059e963e8c12890ecac0739a486783d7213557f67878c3b200957ee788903504a23dca7dbcf111f6e40e475588352035554601f9550abe3017c6f855db8e261c5c25695d383ba131a882c4dd09d22fc2712ce2707963892778d10508ce3bc2a4cc3e707da4012965d49908524b2a759d5d31d6611ac75355d388de11b480755cf857a0b2c5b74b65857a2d92adcc33314f52be61958af8a37708148dd4bab864e0ccc5d55507a102095c7c045918b220902425c84b24a5524615e82cb16fd2ec63988bb09d6f3adcadc5463944a0b1450c546195c60b1457f4ef59dea494a925c1590091483639894630a393ec62c894609d2f3a5c7d851959b9609a478b51179f4e46546ff507d87d20f3c7314fa9883e2f7a5c7c3e92419212e4258b8e9e533bd49334eff95fa0cac59d4d739ae6369277ac84b24953aee2b487529ae736741f68d729d6f53f4a8394909d6b2ba41628b209bbb09843a24db79d6a3aec2328eb69b5b08040cb4da790c63fe26cdc12908ce3ea26cbc55f222d09c61388dad1b4e365c12d8d9a9b5b36b4133824d1b6d36b66d68ddc84e33bd4138825904ca3bfa77ad07d1dea0974794507d84d2093c7c14df79be60f2c1f08df69ec3158c2ae8f60a0c3157c2b2856b2171) (ReplayFast.packedGroup 6 0x155c9f693bb087e124401f92c9073e346469c83e107c635ac6258c70a77735942ab87f503b64fb42858505126624c42848bcd0a062f0c6ac839f2776502c25384a5190a07740ea81e502e231b426583bf2619502e282850b03b62f0c6b2855727da0e8ca05809113a62f8433b8bdf0b8652b62168bdca81735942ab81db0a1614145e187f527da0e8c9dd8509179a4d0c5ca844b126624c4a5681dd02da44c452d9557281613241df85550b622c9c5ef53bb8a16141449989310dc62f842d893baaaaf1424282850b179a2f0ca56816d0aae076c9f6844d096a142c2828bc3227a3592a56cd650a1214142858bcd01021ff63fe8bdea7db142c2828933126214245e6839d00824b241bf53bb8cee2f7a964c43f2a4a4dd425387110d4a07748988555077e132a687d407082610641dc81e32d021552671c1dd03c64fb42654cb5a77612a2626d6971a25279e0ef840d0995076e28585070a1214140ed89e717fa2f5463d8bc1894e12940f1871708312c9e1978c5693cf2c9c497c5090a0e300c229873b17fe10b44f382052cf224bc2924b61ac7a1a74aba4b2783b61c042858507038a1bec59384a923ae0754292963d22a6133439d8b6114b22f645ed8bd7066a17dc5c9d2c906c12d8659381db2ac52c9e0ed870b22a6075425382030a461334927869d0716142c28381cb038a1bec55a89d114b22f6419a8b15a7862b2e979836083b7141c28481db180632d4284850703b61fd46b28705038a114c39d8bff1596133437585251702081416789e6959714240ed8507196a114c39d8bff125e149410289e7059e338a497c5090a0e1cec5ff850b17961c040e28521085a17dc4f392cd059655e459344538a12141c38086fb0a46493c79f84cd13ce2b2c53584530ee61ddc3e2886d25aa494437982cf164e17b49af8bfe88a7072c9e141db8aae32d422987f51aca142c28381cb038a343c1c584a103b62f0462687392c7e4eb4363852314b20c942e48ab5099a051458a833f030a2e4a0edcd650aae1fd465a84531a1e0e2c285850717b6142c6b285570fea32d42298d0f0716141c55a94ad040a27440eb8441125e12841ba81cb0df610b406284f317ae314c39d92090586076c9248b60a95b142c1c58507156a1c040e285250a5613345eb8bdb0bee33d496689d1058a0b2c5b0954d1629343e28585071a1e52b4292852b2c7a454c23b870b0e1a0e8c1d284ab0b96078c04e8419156a27445eb8cf517b552b62858507039607140ea81d7040a080c25580810e161c5c2918419099a2f6452c8ab513a20cd4afb93c29a1f142c2838d0f03aa075c10184ab01021c5c20c8bc117b2296455a9331828a52b2687d63d22a61c2c38684ab2cc63132229c5431a1e454c385933108a60e44a6a53319a1e454c386963d0a5614942a0850b0a0e11dc2ff93311f260e4490981e302ee0e8c20c8b930b6a2f6c52c8bd706520d3c2fb8d06a663150c2a0850b0a0e14245e5845b071a00741e384129a1f142c283850903aa075c7c98bcb071a188420c4cc18fea3562626c50b0a0e31345e04cb58a0a141c4a5850b17aa14245fe83750aae31ec9a1936917522dec6878bf10886555c209841903c6039405b80ed2d0246bc4f883c7004e091c385842d0bba0df460886470b8e2cc41128cb507c23302687c5050a0e142c5ea8c7b26d22dec2848bfd26862ea46b28d0f182210b44f880e508321c5ca7084ab022e573404e8b31044a32ea687c50b0a0e14145ea850917fa1864b338c130cee3052642d3311a1e11c4642533188ca4cc2b54c413082a1c5cb52c1e309595a8e20984150e26077c26556a18a12141460285090a0a529cb4fc42d13d14cc62348c7ca63f104c20a8713263d130e26184c50e264cc289ec5050a162adc22e8a5b18ca05146868c7d07a2056c0218c5e9a77142c284913c9a7334ec1e58d189a63276c2168bea989b142c2838c4c99070f3c68e4c6587be11941f183cb08e234e46328c832b8634c2a88d51108251b8e37086e30aa95a7630c9142ad2b17dc6b4569393d25a2e2168c04ab271c0c0e286fb0a12141419a86bb22b6217c03787cd06ca040494689e8a95b0cd462b540b88e211bc68a4c578e0607140e786fb18ad50160728418a27b2efc5e8867717a510de0298437227a0e128dec9ef0cee27b28ddc0bb078d456e38181c5039e1bec8ad4ca38e2e102c2564c97801a564a636c5890d421552626cbd90cee2f6a3fec67717c11fde1f283e906fe011463647f58fee0f8468987f507ca354a3facc4d0fee18bc2ab8d650a1614141e78d491a6a48ec6448469086e1ff43fa843107d203cc6348c77808a5aaa62ac5330cf531363fb83e10aae344c1f283e91aa631a423b911e8fef31346af8c550fee4c4463447f79aca1fdc23b845d18ee352421b839d1006328c62247f7992e01041ce8c691a4e50143ef87f70fce0a6c66580ab1a6a02ccb50969499b703b40134ca78a1614242828bd12c422f3264bc36f0b36359428485051aa631a462280450756325c1e68d35281602cc6628447087e0e3c01389430a4a08140664c9788ba336c6a44c55989a31542ab8d6500820dfc1ce845d07ce354c23b8c779a4e325c6a44c55989a155c62a923b07ce354a62acc4d1aca0f9c63b845d188a354c6538477195231546a44c77989a357ca5683e70182))))) (q (q (q (ReplayFast.packedGroup 6 0xb145c047fd93b219dc4eb47df89ea4d5c0ea85248cc70b04261c70d0e16599220bc5430a8e0e5c68742c18156155c28585090582105c38687390e762f446078c0b085a17dc33189ec882f02ac0ed8d650e02142c0e581c50df61424291924f22a6133427a8203082e2efc69d8bd3139e2acc52b842d028a2f3c51585c30bda331a20bc0ab03b6148c27a924f0582142420b8bed13b610b45f586190b86193a20bc0ab22a6080c0eb81db0fea155c6b2841724de450c30e86190bfe10de6328c831a19105e3ef8d5907361052160c0ab03b6155c6b2850b0a1210dc26186770582454c0eb8bd30fce450a160cd65098619dc21b80ab03b6155c28585090e762f4c16084170fcf1f7c93744c38156076c285850909862efc27a85230a4a1cec1028bcf085a273a261c4370156076c2ab84c309ea565c291852526661cec0e981d7040a0ee49fb9183083214243f3842d128e49fa3f3c50913de27ac4c085f709e635a2261c0ab086e155c28484c30e762fac5f7842d0bee276c331c41727ee357a261c5090396071437d8523249e454c26689db157e080c0628a63066a4e8221bc6ad0156076c6b285090e1a148c92784f51a76186469882c18d5a19dc8de8185885a3032055c1db0fea35942848505015610dc2618d5924de30e41c5818522860b04603867718110b061c585090a0a1864602870d0e2e49bc8a58b750d96172459482c105e6571a0c2c7e7015603a4284850518720e2c4a187fd06ea0e3c09980270822140c0f384c308ba47a433181410aae076c1c686e31aca10dc93781df0992133422b914b0fea35640e581c502a62b345368c3f281a17248df8b292ade0cc40c28ba2987f02ac61c838b03ae1fd4ac947e78aae076c05587fd06ea03943f384c318721fd421b8d59073e311408095c6987302ac6b281db086e130c9378413082a1c5c30c81e3235e5a823fecd6503b610dc261926f01565a8c6b281db086e130c93780ab190a1fd46ac85570a1214141b8838b071e0e341cf89430dc6279c2659143035606a430c8027180a010c670969e898710dc05581db0aae142428284c30ffa0dc41c5838f071a250c5f486e3091612444f384cd028230245668c39077605649b74c398a1214144a181c522862eec38b94072a5655623fec4c30156076c284850517822fa43fe83bb28851ff60ed8557015610dc1d183a50a0a14245e08945128612443fe86e1159a302401f936916ea30e420c91dd0e2e3014336842d02624c4c4f44c39807e14242828943128a039407689e9029e4bc405085c718091ff601f9407082610641dc83bb01ca03b42aa814f0b6a0282261c4370156076c2ab85030a1214141ba84c3074a1ff44a18be9088e1114a03841308320eec26084b503ae079c986849489870dd421b80ab03b61fd42ab85090a0a0e2c1c7838d12862fa422294070aaa0ee48a5914316ea075c0f180e501d21f9c6048acd25e234e4602839f0b8e2ca467f8c3f079630e221bc0ab03b6155c284850506de130c21b8c7107160e3c4a18be9088e11141be8027280e0eec074914298e30dbc28485050ffa250c5f48447088a0df423b9407263e10641dd8cda8ffb112c21f893f1a1d10de26187f51aca142c28487fd1ab20e6c6228d49086e349a3fec3a11ab1130e2618d650aae076c05587df06de1fd46ac839b0826529c20a87170fce078c8d780ab0c321424282968a8fcf142428288a713d20e2c2258d0e898735942ab81db01561f7c1c2923b09851f7e22e837f008e5a246a984b5070b32242348d488157076c3fa85570a1614242828bcd126224cc63887fd2aea3304055911f2ac502ae3fe8cc10736142c28285570fea076c2848bcd126224cc63893bb0dc655e422585551a4e311469a8053070a1f7c3f380ab079e332c2ef8d5eaaf3132c0ee9557094d4eee3fe850b0a0a24cc4988509179a076c3fa855727762f0cabac37d2592555e1cd8d58a82f06a401353bb8fea35642ab87fd08ba4884638850b0a0a24cc4988509179a076c6b295572ac6505c9dd55638a1214142858bcd1f26484c2da811714b62c5c4e980771889555e2ab87fd073611749108c710a1614142848bcd094e045c4e98c4501fa31a29ddc44d089612d42aa83bf004e011cb448d528ffb31c428485050a162f340ed85571aca0eb41d2858b07264eec5e187fd24df344c232846b1a9212d46a947fd8a1614146b2855703b631c41d683a50b1614245e6839327762f0c3fe8be10cee2f7c2e185c917ba2c5c16595c6a27b0d2c0cd47fd8a1614144998c71074a0eb42c589310aae14245e681db0ffa128c2268d6507264eec371913d001a06ac2648be1099a050428585051786072c0e2867717be170c2e48bdd162e056c1a58ab70f22274c166926ea8170b2c425513d8a1614144998c71074a0eb42c589310aae14245e681db0ffa11346b2839327762f0c013815322794fb658b85c917bd1ff628585051aca155c0ed8c71075a0e942c58509179a0e4c9dd8bc3126224cc37184cb03ba12a434e87fca7771414285893112661b8c2848bcd087e122c24893bb0996257c0d58159004d4eee285850517c213349dd81590a161414499893126dd4eee282850b126224cc3718509179a2adc0a0843f038a0efc2aa8c6d0cda0b4caac8bb298e3142c2828933126214245e681db0fea) (ReplayFast.packedGroup 6 0x2e9c19589468f5b142422981db15762b4c16080ab0c324f6c606842d1e7e27bc539961b028a0be446c44538156117404c86ad05821a3432d865d1576076c28484530f5a1864567842d249e26023d6c5030e3e194e0ec915288a702ac22e80990d5a0b04346865b0cbe197432993e10a0e140c28484530e3e01e46138c21025610f440187ad05b20bfc4a3c2f51845114e55d84530156117404c86ad05821a3432f865d03b6142430c9153249e074c10184cb081630ac2cd933114de10b44b444539576076c22942c1815615cc2b791cf03b614241608ad3159e17dc6738d6a85832aec79f8ad1128e02ac2b9856f239e15dc0ed850914e230341608d5e94e302ac2b985770cde1c040e581c50df6198c25a88a30e02072c0e286fb0a1229bc2fb8a712a1d2b4604c8abb03b6141c2848c0322a6141c28482032b1629aa4a3c0ab0ae6251a55dc0990d5a076c05585090a0a29b456685090a0a302422e850309e230a455d86191a02302c3464abb8a1214146048c0510ba5a52536c45d0a0128362fb8d5e91b302ac64883e907c231449fe8c7c8133236428481db0a0a2b345068a6d281a302427885090a0a02ac604866f0e02072c0e286fb05de1bc48fb886d10de2e8c3bb87cd037203040e286fb0a12141496a836101fe0c9c4f48b2901ca0262538cd4f08ce3472506c1db11b202ac2848505159a1424282866f0e02072c0e286fb1146302246cc1db015619bc38081cb038a1bec2848f3f22a6148c92781d703b212042668f3f03b602ac337870103961bec2848ad111b228344b49329278523660ed80ab0e02072c0e286fb0a1229c446c8981085a2b3c30c91dd0b861a0455d4ad18156140c284894913de10b4606861923ba170c6808abba2860e343f3864694e319bc451448194e22b444518c0e83b7076c0eb81e3157612048a985070a0a304c34e91ae8903141428380ab03b62aec5c0838b01de2dec07289f103ce075c0ef8503184a484c5e0934322462ea42408cbb276e089404f8b3098570e8c9ef83aa984b1174055866f0e06141c0e281cf0df6141453a8c2517520cbca7a814515a930963378c8f26fe45d4192833b22b201dc5984c0b8ae615bc3234b81a5de076a588c3e318e52aee0ed8abb095a2c4455f8413096a2e025e4c5770ade0e8a5c0c45d16292dd61b28c2f0d6d2d9e1b980ab1456343a58ac0ab1aa60f7c1f38d1318d215dc9104b119576076c2568bc1157f1c4425089e6895b079c0f185030e3e0e2c25684bf08252aee0ed81e30e2e10442554a2b8fce251e2bb87f58fea251a4e7c999085a2ce249bc5030fea24dc38f84bb128f34541f08d68926f30941f08c2a870b450c4e786630c324f6c1c248a389e24ca493547f587be0f9468e46218ade1a321cbc621072e10620edc0ab03b61c143fa865f10970e2c5e047f58e2e11741c594d48fcf0dcc2b9966883b7076c382c38b0831076e05581db0aee15bc331840b07450b061f0862f1a31076e05582c10cbe1c5ca9f861d0c42076c2aa4663815615cc2bb8557939e0e1669f83cb1a390b0638b8bc10952102c67141db8c321874310871708ba0044109953d06fe076c92791532b7a07549ed84ab0816395a0edc2130c4a18643108717015614144a78905123610b41c593230746229c1d288c3013a464c477832d044a32ca055cd650aae076c05582c10cc6454c0eb83850e0a1f9c9364705870a02ac331915303b2075c0ea81db0a4613d492782c10aae140c38288a31142105c3fa8717280e1ff622584a88feb1b8c38f91430d420ee42aa4705870a02ac331915303ae076c29184f5099a0b0421687fd0e0a1fd45fc47fd958a1fd61c591dc8e0b1c040e586fb018a4f0c629877710da1bcc2f691572cae585a1c2c0ab03b6198c29184f5099a493c380850b03961bec1c28bc915622734062842d2786314c5e28777059221b458886f3086f17b49af43858156198c8a9820303aa148c266924f05821fd46b2850b070a4d0c04087fd086e2f9c55e933114c110de28581cb038a1bec33b8abb14be2e641948b14870b1c146b2855703b602ac3318523070a454c0ec81d503a60b04285850306e210dc7c989370dc6132c22584a1109524de49b8677127110de055866322a607640ed85230582140c34e8b6119be12dc1cd9169086d212e904871e8e0b02ac331915303b207540ed8523249e0b042ab8d650a16140c382869d01021b1c5b084b70e3e4f6c1cd84379aca155c0ed80ab0cc6148c1c29153040610da382c7fd085a212a1c2c4b524de48ec1c24663858202ac0ed87f51aca142c38587090e76198c3ef87050a4a074c0ea8205099212ac4a3955724dd251e5e287a9885a2732382c1db01560b0438587df0cc61cec39c87f50e0a142c0e287a917922f1c5e285f713da10b458889cd170255341628b5e8f5302ac26686630e761ce46b2850b03961bec42587a90bee0fa43198c5315791ea62858d6501561ce4331873b109610b43fe87f5128e2f9c4f68b1d013a1ea24f6c705038a0ccca0549478a16359405587390cc61cec425842d0ffa1fd438281c50cee251caa6963505962e02425cbe50cee2f8a3d4c66301561ce416087f51aca1c1428581c5085a1ff4aa6894717ce2da43d482c51095273e1e783e11a191ea619283350f5229824a3c7050a16071433b85f716ce)) (q (ReplayFast.packedGroup 6 0x236604c850b0a0e14145ea8509179a24c4499854f065a0e44371884b8c8e1eb628084c6872f0e5c5888d1c8ddb153c05593ff01360cb41ce85090a0a142c04c8bcd0a9e141c5ea893312620e4437180ab0996475c32d8555185a0efc6af80cd072d191e2a780990a16141c2828bd5126624c42848bcd065a0e443718393015610fc3d683ad0dda296ca9491d701360254385871713a61bd426587e70c8e52b23d6c48306fa131c37ac1ab282d1bb628485050a1602645e6850717aa10fc1968393156e24cc49881c50df60eb437681ab03522ecc013803f012200f424689d3099a2f841cb86f48ddb1424282850b01322f342838bd5087e458c5ca83290a9e24cc498832d07221b8c05584cb05ea1bb2382c03d2d351bb604c8cfb07c20f8c6838c4b18b50cb628280990a1614245e680ab065a197c32d84a4865b141404c850b0a9e24cc4988509179a141c5ea80ab065a1c14376816d01021a32376c50b0a0a141c5ea8509179a24c4499870517864d0c5ca8ab70cde1c0c0e281cf0df6296c37683292ac22f7a382c37d25911bb6282850b0a122f349a18b9514b60ca455b850717aa1a74040937502e22f0c0a286ed18f21b0c61546ed808e056a196c5050132142c2a78933126214245e6850717aa02ac1d2832d02da025404092c90d190cb62a780990a16141c2828bd5126624c455b83a30dda1b8c1d2806f0a122f349a18b950b3602ac52d832d0e0a1a748ad8bde8e0b142c2828a5b0b362adc2848bcd0a0e2f5428184ab26ea07540f181e51786051462b8bdf0d864574aa88c78865b0cbc19693ec8ddb142c2828509179a4d0c5ca859b0a0e2f5435292130b624dd452d8bdf17860514593439787d20e5a25ed6a71abd103e37187e709910e5e1f08c5e830b4cb437840998132130c2a78509097a14144a18945072e061404c870d0156103c3298c05085a27a407293b88ca71cdc346440f815612f42848505081e302422e86ed1599103e2a78509097a14144a18945072e061404c870d0e1202ac2418479081e0ee42aa84bd01321c342848505071a10641d180e50b5e5a4a2a7c0ab0ae615dc62644c1895a345cae844bd872e026439d8709015612f427a93330a4a0ee40e995d9098e11f43fa44bd81321cec39c818501561a342bb80ab10ba31321cbc0990a0e1424282839709862ff21cbc397125d12b6055866f0e06071437d862f0c662dd21cbc4c301310e16102852485830cd41958a40830b02641c2873b0e72061405586610e1619bc3808507038a1bec2848397180630041609683099a114c192832b253e2e82229c6f1258e5742160c5090a0e2ffc6008c03015619bc38181c50df60b04229859b0d6e217c3e691c888a702ac3378703038a1bec6ac86b90c6a30c21c2c505030a141c04c870b0e1a02ac32f8509070a2ff20c2c0ab0cbe02643868709081e06142298b148903131c0e9852488a71a0c055418581561a0c0c28500881f104c4f39142830b0e5c04c84cd0a76152438681cb0df6142439d85ff081e4da420c80e52be606145068acf13d6105e0628c52830b06144f7440f813202ac39d87390a420e5c32f85510a9e1c3c38687090a06279c8a184bd077607a4207816902a6025417a819a881f152429d85ff015619bc38081cb038a073c37d8509081e12046af841714de2b3c19a8b8e882f18bcaab83e11a25103e2848bef17da2fac53185f7066a0bd46834397813202ac32f870d0e160e161c596a50831026605583850132197c1cb838b2d5102661c280ab013215dc2b792fa872f103c1cb8453070902661c2840f095a194c04c85030a0a105c49f843f109512b61ba837306e2544220bd407082e343c37185550772450c0f38abf0e3d103e1cb83850ca6026405585070a0a1eb45f84397870a0e2c1c280ab072e197c5e043978a0e194c2828397129a252c1c2809917e212b4a03841903c6103c0558bc12d0211f43f387f4895b2f24055440f8ca614142838397129625341c280ab0cc6103cb5484130cbe501a207c38b07090e5e1c2839707164c7a1cbc3850ca6026405585030a0a0e5c0ef81e7081e103468084ad0e221a94263843f127e2d9a1cbc385072e1c4c3824397870a0e5c1b98653013202ac281850511b20e2c20c95db087e130449f8a2b1005236632f84c703ba07846518d00870b194c28485051812194c2828509070a2b32401c6e30aaa0ee4264438581560e1404c86530ddb0bbc17c82f50a1214145f48689180e13cc6458d03195633cc19a8333278a00dc09391cc870b02ac32980990a0a14245f483850d062b346048483099a250c33787010396071437d86f110da1ddc9e181b913d20f8c1f483d128aa463c68e8d0d0b161f9a1c2c6530a12141404c8be90a0e2ff45668c090156120c2668943128a19bc38086fb180a17dc21686ed13d221b40728777070a0ee44018b2911b2503433f86852ce2501c9fb893691b316844f648038396071404e8f6c8ca7148c401865309ea24ba329c803013214243298beb085a493c4ed4653815618642848099100624f428188d90ca6340246cc61918161a3429585c303ae473c6159143071a1f9a401d15303aa075c37c47ad88f2212a229c4b510950b062838509066a29aa0edc14511b1026604c86ad03b6117405585030a120b04346865d0cb6114c3d6871f06ae) (q (ReplayFast.packedGroup 6 0x251e06b9298928b1a8c16f83229287096412e86ba927f1c94b11493d885e45848e349378d3e1b3a499cd951b6d24be8078e4507c640aa496c3e707ca397a495c12b2d0d23662af821a918323049208f4091830f441f18f3090af215c1f183ef21ed215e85c83e9213d212e38b95f1064116fe2ee83c689030af424045b38b6616fc2aa47f787c60f5c69747f58fea392472783cb1c991fd68c5905707a241523f0c3e12239152e2a595b08fbf128c0f4479187c60fbc7a84703a1da0f8c73a47018ada1bee32385fe8de3416c83d84671d711a368d683e907c2396233fc33114fd19f632d8663a0fa433c1ee8e688cb743bc73b83d121b9191e2a085390b95155e878846521c9153e2a3853f0b95152e2a6853f0bfd14f62a5853d0bfd14c68b1912a8a5f4d0ca4994b88a430d6439d861b0e3d141e1ab816f2982140e34f831e89830b7418d44bd813e066a256c5830b49121e77390af08ce43fa240c327044a3daa12dc58305fe096c2d38833226a047c116800705b1103e2b491b70cf90efe2148730872f00ac842907b08ca11a482d923b1d710e4e09484690caa10ea196c57527ed0bc602280cc85830b04297852d045708ac14542c1843a073c3c285310f360a2a0edc55f04d232a496e8c9c839f1f8410e41cb89d607cc9a041c58d3a12920d5c6850cfe15520a7d2090c9d02ae17791748133053c05581db058202642bb85250a46074c39c81cf0cbe11f43464099829e0b0405581db0aee0264380850b0396071437d850909ea0bc45598393065a080c0d542f18156076c2bb814f058213d41bf800d01320bc48a981ab0e161c242a4865f078a32d2178c1db015615dc0a782c109ea0dfc008800d27fa0dbc04c850303a607540ec85211f2612f43718cc50996197c61685550d3a176438f42c183b602ac17884830df607140e585070a161c0404c814f27fa19bc5ed83bf2c7a14ac42e84bc83b7053c04c80ab0cde1c0428585070396071437d850903b62f2c1788bdb077e454cb1e852b0e162f6416080ab10ba0e5c2ab42c1899a19bc23c916323ae0b04229439781320f048d585dd072d0efe55a820513a21334062818485e3142c04c8507029e02ac3378701038a1bec29296830a46081452c87390e7627445ec8bd717b60b3c19a82f106c9076e0ed80ab0ae614e404c866323320e5a0edc14f013202ac285850903b6150c0d581d504060efc7c98ab2877f3e4c1c9c14f013202ac33787010a16072c0e286fb0a122f4c52b88a3177e13d42918ca70e760cd42608bce85e312b468b41db829e026405587010a16072c0e286fb0a12076c32e865f05e22acc19684f509010bc6055865b029e1f7c178432d97a62efc33784f11146295cb1f8bd12c52114c1958b9085e302ac32d865f0cba15240a7809916c212a40ee81d50a56132c8cc885d072d076e0a78099015619bc380850b0396071437d85090356080c0ed82f1125a24e446a88c1087e228c49542f18a121bec0e281cb0a161c040558099029e076c1ba81ab03a61b8c2aa82f109ea103c3fa42f18a121bec0e281cb0a161c040558099029e076c0d5820303b219bc281868d0e72148c25a82f10aae176438f869d177e2f4c4518a5685e3053c39c820503b2026428585030a122acc4be869d085a1c7c30a8ab883b706ac10181d30cde073c27a868d16c22efc5e98a5711462aca0e7c4c70e12148a0d5c5252c7a13d4346414f8a16141404c80ab0a9e14245e6832d0722073c1cd8393073e053c0d58a5b02da076c254865b0d3a1a320edc5090a0a142c04c8bcd0156153c1968391039e0e6c1c9839f029e197c34685090a0a142c04c8bcd0156153c1968391039e0e6c1c9839f029e06ac52d816d0b861b0c5ee8791085a274a0d5c50b0a0a2f0c55b866f0e02072c0e286fb05e1053e28585070a0a2f5449989310dc614245e68701038a1bec0a78a5b0d06076a0a7c43f126624c433791d70d3a2f7c0a784c7099a121c0cd8be1064a114a0a7c1ab029e474a0edc5050a1624c449985550a122f342838bd5087e458c5ca859b0dc619bc38086fb0652076c5ef938910ae213c1df86f502b22f8424684cd0de10efe49989310dc6131c26686f117c1076e21f85030d3a1b0c9ab8c2303ba45742f084ca839f02ac0e78689039e02ac340850b0a0a02645e18ab7015619bc38081cb038a1bec0ed8a5b05e3228c5f041db81560be428485050a1602645e6850717aa073c34e91d7089a24c419683910a9e24cc2aa86e307262adc055866f0e021bec0ed913d012a026c04f802713a62c5c1df84c9099a0d2c5f0966117ba0b3468492d483b71bd404a91d2839f0cb428485050a1602645e68393156e24cc498850717aa02ac32381db03a61bd40e78a5b012a054c9db41cf8a1614145e18bdf0a122f343378703038a073c37d81452ac20c941948c89172a0bc48ba41db8a9e026428585070a0a2f5449989310a122f3419683910dc6212c0ed850b0a0a02643238bc30a9e141c5ea8933126214245e6832d07222adc055865f11b2103c27787f50fee35a246cc0ab0c8e197c282850b0132141c5ea84b5185a1bb402284bc8ddb0eb401e8e5483b7142c28280990c8e2f0c2a7850717aa24cc4988509179a0cb41c886e307262adc055837f11b2197c2268555004e0eb41df86ed0992296c0ad8c2d03b5) (ReplayFast.packedGroup 6 0x3e325ecc3e91c5d215e1ce839f10ae0e741cf806106e200f45ee8027042a192c5ef82b5056651f438681d722a62f6484f90b90c6622a4215894e97b3154429f960d17b12f7e5ef910d07c243b25efc2150c96427c7c790b91f9a18cc151890897bb02cc5edcbd9213e2f4e5e990b897b32f645e983cb21c52f6687b83d521a5215e42b8e8110ae2f647364bd387c22f4a567cacf21d92f6642b83e11cb92f5e1cf95fa97a70f3c84b4bd1896a13f25e7c371056a491c1598a410e2e5694381921e979b1cdc0a74bcb857a0b244d34bc98e6e56143274bc18a0213f425a8490977f4dec2804bb392be13f22f9c5670be529062a48a4097530dc41c895228fb70b2c15e82c9135d12b62108b1685b312b416c87db20e22e9e1f090828fb712b416c829d0fb52e8e07280df07892e5667c80be96233e041518fc28e070dc41c881710e050b6e32b82da8e0712a422785548b3f098c7c144ad85b20e741cf8b1115761174256859f0d5a1c0c34686b317460f8c5ca4ba39cf2217473b4b958d5a53fc42e90ee8b3f12b416c8b1104be167c5d1809f013623c45ca4ba3895a2c4412f859f1746027419a8a24974700f416c839f00c2028450b8b9580c20dc43d18705053a2b4486783e121b92b461e583d521dd12b6588825f05b200ec2b5821d0f0e44dc55d859f073e1ab403083710c9612b404b8a1704fe165c5b3864f0e121cec14e8abb08ba2e8c27b8b9507af0f5c5684ba3974243ac1f18e7297430f7cb034b9588ba1bd43d684b50e061acc5c7910b07be53fa5c7c65f0fcd2d9e30d8164895b0e7c325856b04be0e74030837116ce12b41098597171e45d416f92ac971f524c5c0d21b16eb0a6492344ada97229cc327870b063a117422b82ef05da485c74a84ad1de12d9e1cf912b0d5a218c04d951f162a2c9c2158b6186562632593d0ed095a3e8a58ac32b15f92c4616c8f4b16220f847ad4b119e960f8c14e8e2887af0f2c1eb8e6895a3433c1f18e62959f03fc73a4acd8526451a55fc70b0e2e193a16cc39d073e42b41ce905b073a0b6479a43bd877a450a16cc39d0d6642c484d82ef2092157c35990b104da086c3c28787023e44dc1da853306560b6409382f91d892aee12f84358ad610d255bd4932256491c8ba921a8b3f0e741cf8abf290e18a455d8ab5156e167c31a90ad0ad600ec1ef83cb043a441c86d878d0bba500c3eb90fd06f21194aec910e8b3f2aeca4386290d5a43b484d94ff0b3e45dc01d878d0fae2b341bc4ab79576521c31486ad156e426ca7f8c3b159b117442e4abfa0e218d48404abb9e9618d47ac4ab78c6a39d41f190ac956b09b412f8f58956705848bf93b0950758acb1f80a094f714ac39d81d5029e193cab38a738c325692538c7390d3a1b3a535c0e30571298e072969c94b71a7425444b1834a12c252cc02b0b96420252bc16b292d294635494ee948f12d49bf4a41851e21da298c531243528561e389e7197127b62f284bb078d27ae2db967093cf32c492383c292fb09144218063228d1d8625a84588e63080c0b5834127d513560f780c50ec112c60f984d50e624be4258477586524baa38ac2692975103e16582cf133d0b068838631221108b64c282c3154907860f0822d19e24fec38a82c1098e35440ec870f0a52351c03c81e503ce1c6417782ed05ce32946b18c870eea1b2c2b4803708c204a4126840f27d2457c26f84eb066a304a160c22d19e24fec6a3807903ca079c0ec81e10582358c32a82ed05ce329464387750ad200dc2348129049a08749f4878b10824fc2160c22d19e225f468883570cc20b9400789d0845b329403c81d903c207940f382c105e61dd412682ff05f2358c2b4897d1a22011c10d8785226a047c68f8007025608b46a3858308fe56dc6ab83a103390b064f58c67194a321c01b897d1a2201e44f3829919923374052824b05460b0402c80511a4a0e7462149e793d635744f3829e93d73294643803712fa344403c81e703b20a5c0228cc9053a33746ae824b054654b42e987850f3644d41458005014650a40668d57074204724bec97d07c635024bec97d1aba0a7463349e7852e319c1ac942707ba34ca106c11f041a195c093882b0e7e08a468f497d87c23502435c51125c91bde54186f714f6279c4b88a1509d621ac0778a5f084a4b4440f877323fa25f2435c4eb10d6451c144932b14a1279e50a8a830dee29ec275886b01c6451c144872713da294496787bd0f6e1ddc43292f707d24f2237bc6f7150627ac4f386f694574b8417249e78bda1cec435864c8def1bdc4b881fb15061ca450a91fd13ce4e5237bc6f714fe21ac0719147051229445418a1513ce271e9679129127d21ae541861b14fe189452f86010bee107c4358a270596271c794486b942a271c30d8a7f0c4a297c279841f0bee21ac5284a0d8a7617fa435c62514be186c53f87330a1618049e4886510d621bc3db93d3108a1f349d386372baa0c0c2cd832529ca291a4f7c2cf084e3ca24f6c289136a29424f5c5f714fd27a624a94470921279e54184f31429276e0d484470989274624189818aee0dfa4bed2f714a1070ea6d8a7e821f00fcb4741098212070c087496982be1dfa4a6c99f12ea13c44c940db81b629e420f8a5a81b7107406d48079eae11bc7ae4475a47211d4403881e92971ca40d284df18a5)))) (q (q (ReplayFast.packedGroup 6 0x2f5c1cf864b0a22027c04d8aee8a2306a42468857001e2f5c1cf864b00c21eb428880a10ed62ce4b15834e8ed706a42468bd7073e192c2888a250f5a2bfc0af832500de1cd495c4511873e192c04e95eb073e192c04e8b510f5a06a42468857003a0c94030806f137e57cc0af838b01e21dac10381710a22078409b8a5b294244823b5c061013a06a42468857003a0e7c3258b512be60e2c07881710f5a26fc0af81f7064a0e7403781e103121dac3d78bad22420c241698c0103a608b460395ff0886054409f4c07828a0bcc7738ed707c23b12600c1710a2204dc6149152975b0d240d44b5183520d2404e87ad03520c941cf864b070201bcaf5816103ee2acc6038bac8f5b06a42468857064a0e7c325838100de1a743d6809d068657cc89095eb03ee2aca3d6c1a9091a215c34e8bd7064a0e7c325838100de289459581f7067e2acc59f469d94a204f48b1448d84ea524a0d4c39f0c9606a4246809d0f5a0e7c246869d04fd16ee292852303ae1c348a3448d891a0e2c0d48023073e192c03083710b76524c298912b22ea04f416c8c2501221f7e5a880268b7712340d4839f0c960e745eb94b9184d12360d48023073e192c1ce806106e2123438b95a50c4a16eca498bd710ae2bbc007801d01364adc3ef448d80460e7c1ce806106e212345eb885704fe003c00e8c3f1896026c3ef8357256e30040b7859302720e6499d94252c49312e61f848d073e09fc5eb864b15de4cec621d151056930fe2468857003a003c1cf827f17ae06a4011864b073a01841b88c3f0732164c95b8c27984e1f7a61fd33b22860394577448d83520e7c325839d091a521c5d38ab517b9309e04d8b0185b23092246c09f160208bc0d4839f0c960e74a43848c960302740d4839f0c961eb616c91208d3b0e7ca43822f013e06a41cf864b073a123616c81c3174d0a4e79a8f5508ce3a320d4c39f0d9a0a4c3d68223197a165ca0f948323b206a4b1e873903ae1b3c68096850d3a2c04a0e4293873e1b343d68223197a520c8ec8023292644acb428739091a00f414f82af05252f7e164896e959b25741678a24891b1eb4a49839f2906018456680a101c61b341118cbd23b244acb42873909192b361cf86cd0f5a088c65e948323b244acb4287392926165c011806106e2025452b91f7264e04c40cc81d705251eb61cf806110ae09fc0078a8306e2008c42b801d001e309c1cf827f17ae0e7424681d703c61f7c6178856891b008c149440d88861eb2011c2130046215a149c1a9081a0a4c2cb848c85270e7ca4181a905260e74325837117ae215c15c8aef001e026c61387df8c96521ca4a8ba68f5b05c452d448d873e520c36683712926451c2f48c4a881b0e7c8ec9483035201848a187ad23860e64206869d0bd61b3c387848d051e524a246c39f0c960e745eb885705722bbc0b884a9091a04da3d6d143073e192c1ce859717ae4b2caf1440d873e520c8a1864b00c2470c1cc869d0d9e1c3c206914729262f5c42b829f15de05c408995e6881b0e7c030948322860e6434e86cf0e1e470c325839d081a2f5c42b82b902e22bbc2548bdf091b044c72b440d80c20e641cf86cd225614c48ba86872a750a4e0308371001a007442b9327292506a61cf948323b21b341b8809f013a285c13f82070446507c2cb8cbd035206ac20683bd2436123414991470bd6507405d93868527507c05c8293187e07a2246c0b5016e17aa206c39f04fe165c3668a1706e206a40d5809f013a025c1ce8061004e1b341118cbd283e081ca4191d9019a10340968507026e507424691470bd22eca206c1e3081a486c34e95b2881b103472b41a9873e09fc50b809d012e027c1ce806106e206a40f187ad004e03343ef80ef283a1a7cae547dfa4361a74254844d0786395a3d6c27f0fbe03a490d41a98d9a09fc1118cbd040e285c8ec8acd1886507c1b880270a0e04dca0e89e703521eb2566c27f2906450c90d87df019a395a3efc20704fe2b343ef4c43816631323efc6cd04fe14041118cbd283e47641c595391886395c1e080bb016e1f7c2634acd8d9a088c65e8207159a1b3c38683bd2436310c72b8c4d817a0a7a1dec0e907792b362cb87170d3e1a74a0e91851599312e34086870aa931168308f611e76156479c4c43a83e50fcacf8c3f82ee5072580cb01228e1a1c8fc4c399eb21acc7ae4c31a8d244325d3d071174e416a617c14d033130a638584a8984f1a7c95b4c25ac920b2c16489fc9847075c0cc4c2193c20b245904c13a6764542607c2b922921c5c8eb95a497bf04dc5ef811a981b458c21981f72b16472459087cb092a4c5c3e084cd26422cca605c325067e58aca30949102be07e4603c6971a7a0622602cb2b058a2baa601c44309213006011801d001e4aa25ffcee708e244425f8ce7108ca39e25eec2d9167d215e42b8bdd0aba2f5c1cf948717e23d2c5fecb27007632ba5f8c39f290e215c5ee855d17ae0f847ad94ed1f5d2fbe2c9869d07312fa61e590dc902f0ed496e881697bb2f741ce90ae97bf08540308371007a5a625eecbdd073a2f7c10a8f3317d22fb61e78f3097bf2f5c42b863117be15642c185a510661e6c89a8005073a3f2a002c2a30ba650a4002828a97d30e74799806106e21c14a2f4bdf873a3e325eec8570c6215645eb839d04361e1c89b85a50b06) (q (ReplayFast.packedGroup 6 0x139614e802281cf008c087880717ae2e04541899701ce0a6c146839d26761ebc4ea960281cf0184272933b06e20acc15a80e70e2e569434e8027012a53c24cbcb81100e2c041a78193012a043c5eb802300c22a0c99d837105320acc15a81df01ce487c38687132b4a1ebc8a98bb3254e0b3c4c889992746265a580c62916022e06087880700460a64a3248078c52043c5eb806f07022bbcb16809b28c62e0416c8325100e2acc60282e714a12e06314810f17ae2bbc04d962d16a30d3c16c4a83859e222a4eac42d083e26424a6d33b00c20dc4048947d28ca038c14682b9004e1c5c38195a4900f07b4b18453186e2151c2c983212bba4ada171c31d06420b8cab544fb87221aa4a9e44e5a67652e4ad283990572164c98c413d85962b32087c4e52256084c0308371021e025419e84fb06324e32087d12b100e458c25185312926186c1cf864f0e761cdc3148061021e028401e85970426008c1b8813d2ace4ab2403d4931702008a3efd4811e9514c60118299021e440c895949300460e741cf9247243614c416c9175184a0bbc3664531a926491c298921b22560c9419f82f5184a128c2f687df13aa201c16582cf129927560e38c210c6a540433b889b859227fa3efc6a90bda4d5c24a84cd0fbe201e1658acd2c6607dc43787cd2ba91f7e0e38635059227244ea89f3113627fa31acb41181a2a4a27dc4e52256043c109839f00c20dc404a833d23ee0b649c68abf1849139603085972256524c087821300460e7c1b8800d01ce0284b14833d068a0b642b986cd042658a49568c24868b39f42aa85df228d04f6030810f01420034881949300460e741cf813d16ea524c30d864f0a620d1490d84a322561aa43908b490b2e084c1b884e5063e0c9431a844b2ca231ec27d466b95222c5ca7d8b3c89f713ec3358ed71c360f9c771466b89f60d843e387cd10b219ac403920b0fbe4f142af8787226e16942d5857f0afa554c3838b0f0dbe2cda335c4fb2c3a194e8828ad7158518d610992ac89cb19ac95643458ae6197c329413d821e440c6108c25027a071c1a2814505922a4a1a2ced701fe386a0e3cbdf144904f6397896f130a27dc19a81c6821f01842cb821300460e741cf83710136024404e949301c62a0ca29956b023608140878027264e0a3438b861b0c4a02fc298921b171e04f40ad83450c6a139455a87df15b72b145f994d917f1139659c8b21144a139454946358a620d1456d90eb0c6a39ec1f190b295b714c41a296090c6a482c16592e6827b4d5c67c410f80460274a49810f05324982087c01d013a524c0718a83023608141b880610426008c0d482a101360e741cf87170e1a186c15886250a62486c087813d088611343818ab72ca215cc19286c709f62b6c5a88bada1e23b5c8678f4b106a3f5a5a8c0db25961f7c1658bf32b1e2b1256dcadb182e51b2541c09d2256524c109806106e24aac0b78a828fbf482c131848d900e3a321a2c4b509f506a62ec85df24c1040e39384eb2b11008e03083710046123408180910fbe123408180e3013a026c0d48023073a0e7c03083452676519415c95a5051e1c5c34e8703069e2bfe3438578868b06a42cb916f067e01848e18103013a51e48d9848d068a038c1ac8023073e192c1ce83711506514c08d84b9053e04fc102828f05ea15e439e96770aa92a0e030859723860074071809d06b2044c99a8137142a1bb68a5853089730ac414f434585e606a2081c39f290e06a417984b917ae165c0d4916f068a0e7c32586ed03ee040c19e896e8ddb018425c8bd70b2e06a48b78249068a0e741cf8a830dda0cf40504a8397ae0924011806106e22a0c90d853122a20a7c382844d23552a0e0d4848d064a0e7c325924705120b244c289c913fe4d848e4485789e64caa25cc345091a06a41cf864b097209d44cd810301fe108442b8b1907ca491c1448b0b16824cac549485796162d045498729273112e61a2848d073e0e746228857003a12e43d7885b8ed63cec1e58f468ed70f845f644b9803a1ebc25c876b07c20f3c7c38ebf0b0620e601b91f48ed72fa47c8876b1d9512e625c8bd28f5f4cecad18c4289730f848864345891a0a840d4839f068a092413a8857290e12e23d6d0ed17fa3e24760876b8b0600dc62344b9873a0e7c62284b91ea21e8ca2e44b9964e20cc41c91350f1e0874000803b1f1250a484f4345873e12e4a438344897306a403084b9001e02840c68193003a1dac24683590446165c42d829f051e0abcabb9335026e14c41e39142868b0d143d6876b091a06a4192839f0c960e741c08bd72676266c58c80d703f657443e587f3080a0ebc72b47ad873e192c61243458352018425c800f01421dac192839f0c960e741a28a8322562f5ca438b392302496225cc76b091a06a4011839f073a01841b888570446165c8d9916f10b61eb4050800d09720cfc0f5829f05120c943258c250e5e0d843e187b7290e3d2c876826326f112e68b7831528f20d6414f828f055e55dc0f4864b067e0bd40d685790dc6155438f866d0e7a12e429247ad891a008c0308371012a009c146829e8ed706a4030803d01421dac2cb833d22dd1dae0d48061007a0284246839f0c962f5c99d948713360e7c325806f06962c6406b80c1064a2cfc39781068a232c642128b38891b0e7ca4381a9091a) (ReplayFast.packedGroup 6 0x3d0c7a583cb00350d762338ed680370dbc803836f1e6a14f41ba836f214a0dcc84a8371211e006c12f835b06ba1f7c150841b11ee232c47388eb0db6068c20094df11da3e34647855280370dd41b790a506e642541b8908f16aa006c2a2905b11d2092c16582c91f1a45bc90e8ca105fa106c824892b0f56426c3fc83ff0862235ca6c893a91d30dbc1b9909506e2423c3ef841b159d1f7e1b78373212a0dc484787df11d22b3e47583ff213514f61b78f3516aa0274124836f06e642541b8908f0042004c0668e59006a08643c3913707ba42bc29e86290b8e42b42af83b2959b16140e74ac187a60fb47314a8d8e4e4e7a541d13f049655ea53dc7110e121b2a519c5851465298e76e90b11dd2119c880497f845e09f24a6c1f91eed23a61b88373294d238e0fe842f1761224e3ae88230a39223e18a8244910f030496b480983fa31223ffc3d521a11ff673f8e1101f640fa20dc62506e20dcc077841a8fbf1f7c16482bd11251f7e44782c311c51eb687d90ab08ca442a38dc619082519ae07791448c6b44ac99d443ba48a10ea2cfd2cf26c606fa272c633136912fe38f84bf09c914c64bf85008a3715cc1a244fb8d0e1b32272d67708b1138684d90f108e23b5a24fc0b9053d124e26884e909c22b02202c4eb03e649e21c8c7390d9d07e62cf94a32a0d04ee25f849280ab23c416288e080470e7c02a80230e6e193c38b810f8ffe520a011c10f17ae01540fc849f09ca008c1cf8061080a2b3404a813b26762fbc15a8391179d139654188f08277043c02a8bd703f2127c2028acd012a01841cf8371042a0a340b4802702760534272413b86b2018460782b902761c6ca41819303d113960eb9352880b018402a810f03f2127c011839f02f6028400884050e2e1c342ec86c70ae61a04733449f80460e7c07181a9057253344a643918e1a54220fcc055021e2f5c011839f00de0e04577809b28c607e42ec9483119e302c60241f9821e2f5c0fc9631021e2f5c577809b28c6024402a8023073e01841b88391064a0ca436694610ae61a7c19094b90a620b8caaf912f077a0e621c8caef2c565364a4841f995e60b145a040e78bb2176c38f4055821e2f5c02a809b01ce07e451281f7167e0e740378381066a2acc5958391069e294417482eb0c690e460fc80e7021e2f5c5ee42d9899a14920fcc02303f217f41c841f980aa4c14087921501362f5c01185ed073a0e0410a88f311de22ec47088f50e5a07e427395c5089633dc474866f14c62f0417982d887230154982810f09ca026c5eb802300de0e041c8849f14462cf427d8b2903ee0cd455944fb8e464c1404d8a2328a602441ce806100de0dc41c587df09f62c54af68afc893f0e4402a810f09ca024404d8bd700460e7428d8a2909ce485450c872d2ad619ac510869124322074404838106e2127c95181c11436112c4a28a1f071a4ab2335d21514320e041b8838b0fbe287c08d81eb0895146e1c8872d00aa043c90a84e517ae0e741c081f90cd62bcc34e851b0896208458e880b07164ec4597469d974258241f38e588cd7139c0878bd700aa1394a29838103f2146c410880b276219ac39692150122026c011839d00c20dc43d687df16a213ee1b884fb0d3a17742ef95c08fbf037c9d58cc50d3a0f5c431834f20b51eb6575844b162519ae1c5958d15190e4602a9305021e4854048809b17ae0e7c1c08b3b144e2d0c57881f90e4e139c2258b1b0716298c1c880bd077613f4ae2444b81ba1844a85439196761c9c51381f900c201bc1b88b2d14e6058491c864f10421c2c3b69381064a4e34431405589ca039c0878bd700460e741cf806100aa00441c885fd0fbe221c030839f00aa00441ce8023021e2f5c07384e5012a00fc1c8806f0bfa1f7c2fd87ad0896288c161833515da4cec33547df86e229ec295873b03aa193c291814f0e2e29cc3fe84fe8f5b0e7c030806f06e2267c4ae87ad133229ec4c9958b12e91eb61c081f92b22208440593b1132a0e2c27d959d26fa2632225c7df08562b3c2af87ac87232cfc4cd8aef26762c6422583911671112e2128acf21361f7c2ae8bfc872317b43978a930722075c14c82b2872314948a984cd0e1a0ad45a082892b122c2a02ac0e7021e2f5c0118061014201541c88b3904062bbc8a9870d080b0a6415a4391821e2f5c0738055133613941c88e69018a2a4a1c8c10f17ae039c02a899b084a2c6499d8aee80ab018405084e501ce043c5eb8023073a0e7c1c083712a3e221c202888b1332267c27380552b3a0e2c1c68619132a4ab432786910e164864410880b254655fc4c64055933e547c4cc888b07020e444ca86912a2e3e8c876909b1042160c2ae880b164e4a8c24f883300aa34a2202c02300c202840878bd7073a2e0420282992145101639681fd0046043c5eb839d07020dc42258807171e10ac27384050a3a2f4c410838d10164ab41618aeb0d224a8cb148ae297a70b0c573440583fa035c2024b8f85862bca202c72d09ce147440e87ef080a0ebcb01444b8e5a07f41c0838b2b3a0e4447488e111ea035c308943c87230e2c1c88371255a1a848eb844b19f2580a5c0d51f17020b0c5764b81a676186cb3a8b170842580a580d4d912e9221e59d899d03fa17b42158b430e6a139c28e8b0d110e207a4cbc2c315e1201e44582c311c1))) (q (ReplayFast.packedGroup 6 0x490c0de81be8293109ca4e40018002001c0a4438987120e1a036c5470b1a162c0368026855b18441564c858e2e1c34364447b88f647a2641c20b281d1e5e27a852903aa4d5a2d5c797146516a62c682130ade1b048ae8d010bce1552296c5ab0a5a16a263ec58f2c9d2f3604f966e8027004c5e6434580260d1228dc0130a3531ee009933c93d7004c4f54a41802629022d9c0130b6506ae00981aa8e0b004c38248038026200a371c0130dc531b60098c6c8deb004c37a414f8026053a63cc0132c9531ce009967098e3004c95b4c6980264ab2633c0132c211ece00987b294ef004c53b4c658026572a630c013280d317e009943a98bb004c9934c5b80264eaa62bc0132781314e009938c98a3004c73e4c4d80264aaa43ac01310e9312e009920890ef004c43b4c49802644ba0b4c01302d1311e0099130804f004c0134555802615524f3d15113ce4264b394c45a8a602fa621c161298530fe10995fa929300dc32b93e2923f049c32b8c5c8bdf000c10b8213123e24a446f88b303ee29440d180d506be25242f787ca9853247c61088c6836f1cdc0db4c27842e084c19f835c9843085c109833d240d219e093865710cd305e389864e921307cc48449058a762412546c1f31519303e39496448763136c1d84c0d8e524f22218c609086101563c0805498170b2cb2648798aa221e230ec735226514860fd965a8a1b143429044c182de13021dec61d0779301e04c8cd6922702646a1490f80260a84001921e92131c9c98449058a865652481c3771bed2406a70940491fb07b493548fb866a523247cc335294121e6351887891c353f4ada48cd83da45f245ec32927a1224639794d690ff491ca55487b80060b0cb0080028f4303948a1478380ee04123c0c2bd00051bce46d842b11091ade92f9645114d1a563e191a90f9603540fd91e5060e074233ac7292c8a4b5444246398b8e0a022f7c5092689175629584fc8a7b0af40f892cc811b0064008808c8a0b057418d425984b23bea185c6db03fe14140d192d109d6207492c87b70e960c041a94303a7922262171c4eb24b508a611488d511be17dc16bc1fb0a7908a6062894719ea24e2113c41f085a2272001c003041351f41098215214656f42a5408daa3e0282001c8cd03e2000c10b82130412089c04689050e76244c39488fb034608a42f6829d27924eccaeb956b10ca21bc06788fd0f6e1f3428593a706c21d2c1928301063623e2114c0130db61ca400188cd03e2006429f854d0426151cad891570c9a030447e87170c024bdc28587710ee61edc41687c5274e0d84192830305c623e2046c913044e082446688fb0db608a406092f70ef20232114c003119a07c4ad885ed259a101420e811911fa02740119454844f082446681f1112256f406289130e5223ec94885ed2b61082646684f3122506e6ade95b0836f170c8e740098db64b32001c913119a07c40db91c90f9221143e187b70f961ddc3e38859180e2424399887f0412084c47d81a3274e4b3c6058009117a0d1c19e834b11c2153c47c890f0596168416a82d70d261adc33b86750372000c3028227197e4f4a001c7810f061d9c3d0828b000602940a481b2837317542f78638801307c48e487c710b21ccc10b8213001223e4528833f0676240c487923511c100260f891c90f861edc96793a70db6068c3e2884f0f961ddc3e387b10e6621fc10482d505ae057c480814309e606e43798cb7014a512c43d879f0d2a0024114830a920307c48e487cb0eee2402605c1f123921f2c3bb821705f60504480c4f3242106de4668913180e085c109832505f606dc45e83350652302c48741b791f6068c0a0832503e2085c1098157240e240447c84f1065606dc4878779011a58fc4824c07980e2332605c35d11f1301e0f88909122619bc39988fb03461b6c27981850182152a602c0c12b6130062148bfd89d2496a5f8c30927364e9a5f7c15705f502360f984eb10521b52041c01304022fbc041808d25564bfa5f7c013023248b407092aa91ff07b447f93a697db1894ad14be98b1a09e48f64bdf81664a6a5eec483244d2f5e30d884a97a7160c2af82510b4d2f3e2b5855d1e292e861288c60828f330c01b8146971f40848158ea910c23c3a5c0c69b0b312d566c68dd50cb23812577c7db15dd2d4658f8a8b29b22c92596cc21059e0b2c4c941c78302371209ec13d038d2c9e216841f12c92c562b685fe962717241a48ae3813a0a1a567c1f72cb25052560c56706f127be39b922e92771cdca0948f78e6a4462476c7370b8a1b22475c71724c123a639c953691cf1a7c19046d78e961dc40d946d58e4e48e229ac6d70daa14d246bc69306561ae2465d3c924524862429c5a11a351fe619a81f72cb51f7e0b284128f572d9c324421f8ab6087c4234553857a47ea2a2d4e9103d14f630389ee89ab0d3425e44318e660b1431f441b8846181c9064401885a13521d8c3b110a50dd69b193a686e72fc472c437186e2097c1298efa86e33c441268f7286df15aca5b435d8d3e0c72019c0331099029e1058035014e4b62012c20b0aca17449cb917280430f5cb01909507a2396200dd61d158242541ed8e588027006c1b78c3b08ba0d741b983d716aa00940108013019a026c0ad435d86ea0dc41e5835d21c90dc61b9837521ae119c769436f86e6) (q (ReplayFast.packedGroup 6 0x54c48748a18aea0d1244ec6f503d121ee43d826104c6385244cc80d25351836278860c912b0ccca524199840605b40cc488b921e0aea442c06700c607a240dc56724611da6238881b0ed22b02441c883110a3b842358ec2910b117c2308ecc91073b1c776451b8d06146a440c0ef23b902e605c81e883971b6c0e5487d86921b3243dcf19208609a46e6486f867631921e1c3c5078617942634867a98a368a185c56504350196185806490470c2c9854229861608a22d4c30b0b5120661858c7c81cf0c2c07344bf861612fa40ac30b1455141e1858506901b0c2cacf4807861659da3f8c30b1a011f3e18591228f330c2cb1b478186165a123bfc30b22d51de618592e0826f0c2c09b471f8616477a379c30b23d51ade18591be8d2f0c2c8ae4695861645a2096c30b025919d6185871e83d30c2c0f4460f864a4e4ca278dc88c1b1c8ca8c418583461b6c0c245ef83e22b2c90845ab98e61b2a2a5c05f04f249da112c2251f5114fe2178b168a271e1c89b83b28a1f0e942c585ca8a1714ec2e54403805e4b7a185c30b08063552282c27719a112ee0808c6e8903162c1cc44398666313a139c273178510de01b8dd0844f208c3ae822686c7277427189f48617351467e850f0a2646ac6b083f118d50c16072927b083104ee25d813a860707dc96042d582fa1b2a055c2f501550afe34b94ea84e710942138bf2845300f498542258a2a24520dcc157227905f634386810aa9051e16182c915d90436a499342818704a42338438811b11fc696405780ae000c04682bf042e084c06189291102234c39492d50f8646a408689170902089417a82f31ed23bcc8f28f7b1d2215a4307860d10cd043610b821314a2308449188bf02c201dc19892b88187015c001808d057e03540fd80c311be1b6c33a87c70f961e643af8147020a043406095b10bda0f9c966414780060afc10b821311c201dc2cd88b9184223442408225064e0bd417982731ed23dec74882d5028d030e04681fb00ae000c15f95bd2b6217b406186db09e64b32061c0572b7a000c04682bf0426031470f8e2d044a09342f78c28811b015c12480c311661ca433a8899110a1f1442794f70bda06e202bc17d116605f4181800301aa023402b82171252237c0fd81a30452255c30c8c072c76256439796450f8e1f2c3d881d106160c14195815f06c63f8a182c21306020c1488d8f6b06c70d1c463430b98520cd42f743038586000a0bec08d02fa000c161801f0022221406684f32b62152c39488990bda4f2443787cd037e0c942e38a1682fb02340be830311521c94442867511321f1442785f729ed0c0e181873b00ae186444288990c9a13cc0f886db261d0c0e39488a70d6e139c3e2884f086e0c0a0bec17d01190c1e33782fa82fb015c0be86190006035410985c70c9e0a0450b864b0e421cec037809f064a17b46a6965f08561bcc457892482fb0c1c21688dd02fa249a183c30700062374062872925390c1e00186090bee591a046c88b119223d4046817d11c9023600182a101190aae30c92b0850710ac273925a84531ccc001842d018a4a72113c1fd0215083626f8c8681331ce49de40578132015c106842111a9083604c8057041a108449c420d8132015c210809900060b0c33a87cb0eee4d54490417d981e589c3e54099910a07c4113888511661ca4001889d01ba083445480570132007c2a683c5083a229ca8f88830452228427a88a50762069440a88190fe21de43e6877f2ae205f41b04229ab7a133444288b30a7e004422e814506fe39542f68a2f1131089e44e820d1152015c20e968d114d08361138057841a221400180570c521824106889d113222cc392887b0346000c06e850b042e084c0f883630f961f0c64091a927a60574155868f060e0c8c44a420d8452015a063c15f02c216aa02bc057018e083449288d300060b0c5fe420d9132031e02b8283018e2e9445340c7818e07f400180d50506007c2a6821324be08343e5829d0ebe0f14086806f194a2032106c0030e6a301494e40c780ae254c02b80c7050624c446d81a3000618442858675041a1ca43e1869527a50a0e00182c300ae000c44e88a70a16037415e888b116622140d181f3042e084c968830b103a225419d85050e95083600182130e5259143e5875f0f9e01bc8ce8213123601bc47785c706760a0a063c8dd00ae253c43d82e312ad015e02b893510f6255c46e89270db6068c45488dd03de000c308850b042e084c39486750f961f0c640882d02ba1a3c34a83231239023615e880680af084c6518057011a222c8ce80c38f02222a02bcca31166227444281f1041a226444281a30e52092443e8003042656f4ad884f30bda30349488a2f2b1221b406380c305461fcc6408ef92566015c0918c829947000c1618ca3041b007c2a683c52b7a329412482170426085471d8f711f6a3f9c7879019014a00d410c836b0bae1e1489a820d1fea285c17f839f14664042106c27b05e60bd48138ea92056157c1064ca58492085c109821504fa0bcc71d8f711f6a3f9c7878dc32032385c7548051014a0dac0938c829947084c0468ca3101b467400180d511ea2324062880c9947000c15082bf100d01960348064994316f42d88554993b03148c84c9189ce0efa647c0ed004d322e0e6818899130cf492b4c87834a) (ReplayFast.packedGroup 6 0x4e40f443719c4a348c42183709de334f47d34c29985222bc1518f7f1f0a0f847be4ec79d8e0462776c28f24b93b868a8829e9dbb170c6914ecd981a0a7a16ac5ad0c8a17ec4f582d49d8f348c1d08e250b86351c728907107c6416a761c08518991b2639b86c89d8317ec49a4d238c960a74691864a9d2b0e8c0118e919fea3fbc1f18e369a47348c08c4af595ea0cac5864e819aaa4172691cd2305324972691ce8127aa38943148d471a4533266648a289d0338943274afb83e2582c68d869115f539fe27784f317e9345e68b8e7d990e06fc0f884f325e939ee0f88b92949b29f452686db172539c60d88c8697271ca45c94d17857a2e0a643caa3057a2a4253ac7291a2e4722508d2b9141f29f45088a75141e321a736c69d1ce643ac733c3e321553986280801a9cbb1b8c3364e259c4a39749af4e5f9a5219d272ece5f1c4a0a6c92e8e5d0b8e0eaca0e8280988f311c2544d1d9896347272fc1191cbb02747124e558a2a140456490d922163eac7ab90331fb657d47714e53959251b24edc4cd15ae276c5644e259c4a026c69fd56d1a7d393e68a8dc71eea093c78949e5a16e279485388829c4b38941a74e4d8a0212dc24846158e6e18526eac4e709d22aa46ea8a969c8b179c717c1e10d6d38b6393923d2a2d185630a86488a8b1c9c2a2851c9c4b170c55f82f51275388e11792149c2b0b4c9d3479585461e52702c2df18951a9635286749bef088c03c805f260e22124abc27704ea255a6eac2bd11ed36b66d68ff89b6b16e42aa411baad6046c19180df042e0b740134da59c0e3d5c13090329207240c6f44d159a2a36d41258da49ba32a0cadd4dc984de098c6d14db3804636ca469c69d20650dc61b888d29b6f571c6d9cf111876401a6d6cdd904c23c92327c5c30c9d2f262e18bc89b2b078434b4d3b87024ec2680c7111a01335e0a9814d004d185630a861719ad348e8408f251ca23e042af8d230b060944a0d424d84ca09346d947f78eb61fdc68849398c2a185c49c44bf80f21bca012c36b004904ee33a84bf100e04ec69d4d8da926336a086c10d14a101a61d58069032d35ae2ad83fc9ad315a43a648c7848600544634d6583ba02fc6244d5989ce35626b1c3571892009c0f48139064535865ee83a29aaf1bd48dd48c19182355c7114d5f871a515257ec737157e004c2b986c89457288c1948afc8e3f1c7c5154d5d8e5e281a307c60f272135662798a909a3305c468c4d57918238926aad61920e60f8c7294d5382c223e26a8c61b2be10f36811901b079a40ca6a7c8731b7d2a1e54a832b150d01a6034816d073135360968137092135266248169069d0ff612e83fc9a8f026c43140bb81761bd41e44d459f4e350e82c8f909a83240c6f74d3f85e636b269ecf8907aa3e7269dc5e50dc934e61ab8555194e1de4ab74d358cae3d4a699c69f067e1b3a698ce0b221a3d6c38a90c89a5f2c0c1958b429a5316243554d27994e4a7a611c1e3184534960f186510571347e9a891549a3b17ac2aa47cf8f9e09f268cc443094d345613082551df91c0ea2287032799215642a84fc91eb021494b48e591ca23d447789091191344e2b3856b268e3d923e7c58d0f9d343e3f88807092134360c096389a130f4c86e4d0785ce0bcc09f4d038e2e1c343654d018bd631b267fc151004d1d268a6874899ef1c4467b4cfd98e61b1a67dce4f20d20f6c8394cf78bd6329a34dc69b048d33ce639893a99c307846704c6b802a31aa678d223048d305e3848c1699db2b5c55184f31705339e442823e99c71bcc3e74869878621a2670cca70ce9337e1ac82b5228e018c5cc4cdd80c60912435c01510d5336e19082e70645335e0be946699a30a8400183590cea0ae465385950489332e4ae8329131933261948b02998f008c1d14cc1952e28a45a1958f16792e66379824496b711b444149e5910611c485b486b80162e62352c86b0d4a15524dcc4711cf1134e17c8b5a899f278c19589b886c70d8c26784d313c932fe3368137088205e265ecad728d932ee4e6842313bd32e6371957c996f04dc8f34cb594ce0ca45cd4cb38d66441a655c47108de42aa653c6a70d461552652c6e3190b1bd42644623885232120d5c2a10006188c30f81ab28cd328e2f28674990b10aca474c7d85f21b325ffcbff215d31ae00e817898cb4fe4248419583ae078c452819481e302d40784b4d969a0ca451b4c4f83c207a2614cfbf1f7a0f2c7e04c05980a420a606d1511cad223e2ca888e980b06047734bfda83a0ea25ccc01718f12bae38887090d912b2e13b91f2945705e40f449f5a6d24b2a4eec945069d256613a927c92af25241d5495383260634406494f832606340f44949867650721fec0510b060ff2327c7372906193a49cc17d190924d667686cd0ae631ca498c131004d24a60ef81e3027d231e37188c6924f46d49e2492592420c82491c6f5098d248638587170c99246e389866d18a1070ea6d94410385245e1948b98922b40e478889491fd1238615e89ac91bf15a4a1b48db988e129a1b6c36906da404a2d5c1ab0b55235605d80b70efd234e7fc8f2504963e02468c2c315d5231e2f283c8917f1b8c26448998316063c44c48b98ada4fda459c5250a4607549df48af9cc2400c80f83cb201922a694792d082df05bc09f48a786ae05ac0f448a5829a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x220462e801d02ce0dc40c887ed1482428c8aa855503be0b8409f845107920a5c72b47ed8402192c4908371067a2fa23b5d0af21360f9485546d580da03321b8c61b0112025462e806d00ae0dc45f48463a2aa0fde4528c2286e3007462942018c960e8410085c3069e218c5d342018c9608042a583a10b722484036805706e21cec295864d03aa2514625437186e20a5c18240839796020a1b8c357053e081c66d803d03ba208a182d4271cad080632583a1073e01b430d888110d6028401e829f051e59ec72b408393260b0c574406da60a020c1b8806d0e6e34ca041c5c300db0c14100837102d6020c0368a17053a0a5c325892124ba0c8c6fb9276860b020c14e83f7010603040368a1706e20a5c92e956d12420c7c1928463060a1b52379c3eb20490c161828a170106030414b925d06e2248403683f72ada0c8c18f832508c6524ca8280cb05fa0e941bf86f307ca249481b46f388ba369427e8477124a12bc8168fe9186a20044954305942e020c14b925d0c960dc4490806d07ee55b4191927725fa0c7c19283048dab3d2c81185b784c237e2182c30528d9154e8128dfb04c23d3228fc31f2abe312228ece2316f5118e4658cc087ef020c089829d0c9601b41b8892128f6595408880c901960a5c92e854b1ac615348cc8323063a0c940ae83a100de0bd417983f71caa1254266946c87ef33b446143e7aa063822041c083023108f626584c908ee1402041c23d010617f42fd837100da30846539534810708f41b8808300da4ed4a9a43059baa13a4273841d157908f6037808300da285c1b88357047a192c04280912ad62afc60b831f0646256410994930af6357c379872107460ddc0868305064a17b4ab5945305320fcc4af8bb31a0e0f9c1e684331422283c5a28161057a2ca21f9c02718b631121f3c9db28d90c1608683250bda0ebc1798304872b0fcc4db851c860b2d241ca83610f961fb418283e71dae0fdc738902287cf0f9c71e8e1b1cea20e47144395a8da13a49b984e72a1a2b4a182cb4928da29341b08ced0f8a05844278c0927922eea11ec08324ba0a643254083823254540418a17073e51542fe85fb0bda55ac1d0859b00da0dc411e854b1dba0c8c3478ca7003e0bd466288e5000608541928b4905e6254472a8495099a154a11ec0830c8a285c321839f28aa17f42fd83a106e205549e79675242a038c11d8cd10dc613f400d4083942e0dc4ab5806d12420c8c18f858d28a649f492e828d1dda56c41d082f3010605bc1cf85b926d2155422883c91cad020e036956b06e2248450b83230b1a354493e925d051a024463c406d80da1cdc11e821706e2192c32685b71c0901b61b8808300d90bae2318b5b21510ab6156876b1a8609546a042ad9be6445c12a8d3c80db01b450b945506e2186411e864b12420ab41759493248e0a340358217060a01b4a2a823d0c960e7c08c430f861e390c92a8e3a861f0c3c80283ef20510c3e1f483e320190c160658c5285d70c840ea8304855b0c341878cda8273097c6e2406d942e085c169823d05d6030406580c906e231241738d5b12420c8411182dd189a08e41ca813918b601b416f85b91896155436a864d0e420b7c10b85551b5a2d247118e2d083a147c40e91a90fde0ab477c4b059a463fd2492c2bd1a2e321c0d18b568dab33045a48d5911962dec36a881d23521fbc492841d160a0ab615692e305120ebc2f54b0594322a1447f8ae4924b287c58288ff1511232e6ac946d1ab22cec5488b091aba068c73e484b9bae098479141398192085c0658c4906ae04e4492476b8ed60f3c130824b1b610e5611e864a85d70b9c11e83712ad60464490864b06420e842a58c0d24b908f61758371042e17f42fd8ca705ba0b7c6268c69189608f42d783950b3104e610b81130222017c09c81e885d70baca2a8371042e0b7c1c68c6885d70dc41758083842e0b7404142eb86e2085c2fd82eb119624d442548cb8bfa085c2fd8ca706ae190c32287792ad631a42c683209097046414c925d05d617f41b882170bf6329c2f68a1706ae0214048956b182e0c84425867524fa1c842bd8c5301be31145a483af102e232c7118e2d083a3bec28e833126e53bee20e881d0fde4b8c77cc333066228da716c3330662297a711c3312b71232e6608b7b1ab2232c28b8e2d103a1b6c3f78b0525c62b92465cb7b083a232c5824b7b96760cd45114b6384c641d25a2cb5716c62dec5a28b82902f41c48408e511ff2205c7924db39c0e40cc137910685d70dc410b835705d6190c32287790b5e31a2175c371061a0c3c2fe82170bf6329c50b894505d60ba46348c4b0b320464011839d2b8e36ca50bc3710676285a4a8cd1b12a1114e391845288f7132c23d88be942f4d7c14e935f06e2388c08c8edd142e3be411b8c692ad64ce277cce230232534476ec5fd0bf6152cab5831b0642085c6534ec7aabe31c209cc13918993a068198e3d07b6406a724c4cb08ee22fa691cfff07c23fba1b8c3710b8e348a712cd551d020f9c7244d2386e238945714ceda57223e4ad44c29866a0cac5244af995f22c8a1b8c3711d8e0a5c92e437186e2389476e8863013656623cacc2919da3bea1b8cef91d8e0dc414b8d231086348c712862901e62e9c1cd8f811ff23f0c3ca90649df7422482e83e120e53be614e8ec69de7) (ReplayFast.packedGroup 6 0x6a49ea405d812200d41ce83a10aea30ac34494670082004c38780a118f2016c575403581220e7402e80130aea4f6ca0280851abe0c9402083a100de0d3c4ac8a6b006a081408d924e806b52445b28fad21da3d2c7d18e692186518c7cb8035018e4b1496f4959802601740488575073a0d3c9ed9453010a0e8461580411a2e256462e8ba292b30c340a8816f0892324c450895880bb357c04885750082004c050805f00ba015c1a7894518f5357e04880131a3b15d49fb88ca9a2f038c5d1cc9312b12bae20c8cc5119529b61628ae493bb27746324a498076345a497d4851dd611b488a48eb8dfe4b323ccc50126e213f23cace3b293240920a4c331064e2922048c0910292008c6af43f38e560a7a0a4c30f012302440098ca50f3205242ee8a0d0bfe0fcc65084fa8e5734748a841498292024400980230f322304a5387f504be0fccb1592cb2c050fce009809100461c041d140df99260a641f980df098226dc4758242812305240098799249a17745d1809128a64ecc3958b1527061774aec85010f2a2bac64b95b7098e16fa395c14900261e6492685dd17464ecc748867f0a3a10a471d900529321cac53690248fef177402b8c93141a0a642ff87e7248e13ec823927d129a359c59f41498e1e004c3fb802315de4da466288c10f321c3c011801315de4da466287f504be324c506892f074616f41a281d72c7a0524b01492f827a0cd461247f78fee49342ee87991d22015c0098c93141a17fc3f3927d0ada24bc4a68dd50d6613ec6b3867e9bab402c72083e3204d359e5a18a9516eb33d44ce47f78e1e49345ba8cc48f33359c3cc833f1cae0a7c6068635284d1e6617980131ace350c6528023141a0e8c65087990bba1fda413c8270ce936c617a8db68c6b18d49b44c5398a60b2cb184b65a9224b2c165841d16c9359e6a1802300260e8c3808d5f853e395c68e8c0c8e5730ec70f83e31e1d100639584009a0b13fc68284909a870bd41798db696f70a3c5bd4d418d3e26da62dc6a724f919fe33f8c5b144919fe199867e9a6742b47728471221d348eae78eb49a3b4da4a134d17806a00dc70c42518c5e09445a08b3929b22a4a676cbe922560e8a08dc70b0235142e2a1850a88bf117c8804af7943e0ca457b4cd1858a2bca269cd2b09a5096e2ae865904b532961048054990f40e4803846b206531ee5778c5118f31c3c5ad8c7915dd306656c8a79295e306a3f1cc190fc6539a55ac799162914fe55a95308a232a4c5a08b3912122c2a0a4d49f0a22527c0a4853e98e3318420c4c6598a20ae20d4c1a90bfd316e19a8b3e98af055462e4c53ac620af45524c45a17611bc8594c359fea3fbc1e58ff298133fe481a8e3d1e22408c80d901504ce00d41ff858125be0cd450f4bbba10241942c08816856f4f5c02f93d501c60ada5bdc23b0aa928362a48a0c96b7003c8f74b57892a124427a845a968b2b4c131910f220e118487e4ad385962b6a561d4930b2e21fa30ac06d00ae185255ecf59187642b2450c2091141100e1348402949b0cd4a8640df81be31121a2c20906891da601c876891af1cbc46b4a41a79e31ea29cc539148124162a48904942f082462b4877841221da508c1f3230d283e25a84770a720f1c00e853b08b1276e04b808b013a015c01344bf844612fa284c509266d228e0f688a2814f0dac05347998bb21e6212ec25d1acd26deaaf8c5292a3452ca4944378b0610da009c06d002624ee01e89258e1e0332100d05b22e241aa09dc5fd00da015c6348c4b0b31004e10085fd0bf601b402b813b0b86004c63986811275232e71e902307a2406a0f3d0071c7a0f8c811413b840217ec03680570bfa079c1a78ca70532232c09d48e58746008c6db48cb8a5607540eb8cdb249235442a5883c827701b40f3834f040217ec02b85fd194e0b9ca3d80a10082003c17a82f305320d5c103813b249a008c1d185af0d2a1b8c2ea801a827708042fd806d0e1e33144f48619248e1e54041802314c60e8c322813a918739fc2768adc8f2b14043ca8eb30c9f2b2473f8ac283cf0804036870f03ce01041d080a125fa017c327483989fa43aa327c64f157e01b402b8c7110c617ec1e28801a0e20dc672883d120d5079e036864f040217ec38781e7078a1fd41b883a3004649321b8c5fb00da015c2fe8863194e0d5c32286430b5e1a5469c886b18d219740508669007e0bea0f3c06d0c9e080402b81e7157e0e8c74a838d10c631a416f8b752add079e03692fd014200fc30c85fd0bf6015c32285af073e31a48ee888103ce34e4687880710c60dc23f6d37309d2139c1988a968f2b24bc75690092c5e3c4a387c00d23a91a3634690af1cee0f8c87746f1a2f641b41e590768dab009c14888550aa9114685590b108de3b121b8cff90de2020a100c64b0742080404a845106e206440c9818d00da03043ad8455901a03321b8c4510c960dc42a58201011202541d0839f00da015c22a818f0316053401395a1101a1c3c32644558fda248494092ed2a3e192c2dc85af0b86356c03680571846477436a801d0166208c4008501194a115428088af01061e547af825f090e3bfcace91b090031a0c400482380da015c68e480198ca0bea3f6c06d2bc1114614f864b06e20f261d0830486e3192c1cf89210402022404a83a10b7216bc03680570c36)) (q (ReplayFast.packedGroup 6 0x221493b4423a2c644ac25284a70b2a525a09cc1391b450dee297823f292609040ba968084b309646d142b79c4a355482b429b98c2104a141c1270252413a12dc75f232d08a643887e1045109462169512845324b485a83e91cb507e620f87a8838b0a3c6534137884a04dc4fd842717c104de211842f13b104b620f8bc282271b1c4038ca0822334d478d40e79e9211947a940c793262c941418b1e812338ac3c84085949245ca02ac6252b4900d639e80e6804b452c90d401383c20214012803500260a741d0820900aa345a042c035007a00941cf825b1276044404280910ade004c1d080c7022616c436086c30d7a05f434486812c563504651850118e22fa429c8b652b59044e01a803d004a0e7c12d8111022602142b780130742191c28585cb23e631c42c48d63078a351c1a78200818f00d4012893b01220e8406385b10d821af40be829d194622ba063c035022200942b7825b00260e7c1d086470a1631c41e2829d115d024601a803d03f2024401280350742031c49d8ec3025a32bc09b8d4d14c60714b1e80130535071601283a1006a031c49d8ec3025a36da048c035007a07e401a825b007a031c048812d1d8650240134091806a031c01280130a16191c12d839f007a0714114809122a6149438587090e1a4e2c20c8c79196e4664042825109fd024611481c5006a031c0128013074202447618caf026e298c14dc2fb064a2b4c5a84091806a2d6c11481c5018e0094009850b073e0e840488cb714c62cb212dc0c90e1d094637a84ca845300941d08db6838b071401a803d03f3044c49241c5806a00f401283a1018e3534761892481234d0c04840c783be04441144025804a24ec01a8111022602140fc806f018e008cb15806d194a313412886cd28ce4f64192833f14d6501409b949113ba2d940e296050e6a1f8a063c25b073a009449d962b03f20944a339405018d096e01a893b0222044c01286ad007a0a6c9c1825b1276009414d93832c560ada14dc2f312760094b158085006a0444089829b056f1404441429b80da1a246318491026e313461f88c911e23004477425b82b634acadb812d19b201e46888ce5199a096c66742518d0e09420fcc035007a017c05081130222084c626802503f2141c14d41f9806a00f402f80a103f20a6e14b82b684a31a2461541f9867e00920d0c6ed2925031e036895880bb408c5dd9034804b00d449d81110226021403688bb073a00f40378025194a017462681a104a2218c14e81f920ca3e044868a25167e031c47c425186ae32bc9a441a180da329462680c9069e35241ab8d63266a1c2c38b8901249e29aca488c5309d22d9441c405d92760094042805d03421adc9ea41a1806a044c08893d700da32946268caf019200f428f87170d4e49f40b7c29724c1017601a893b022604449eb806d004a32940428c4d195e04dc09688bb073a00f4037834f06260a749a193351202521c0368ca5189a0d3c0b781a1064a0324060805d249e0e1439084cd13a213fc1bd82971236277462981ed274101761a7832500ba4b2c5958a2518862ce202ec16f0342030419282f518362c142f28b450919009601a893b022222ec1ce803d04a200946d380c900da3b1c3858717249e10644a6805c804b09446228035127604440898085042631340968137195e153443193d5056e47b47528ff71fc618d414d91510af619647858fff1fe600dc012454d806a24ec0898111042602146268caf019222ec01e88791892147c99a86a7142a49f445092da84a300d449d81110226021403688bb073a00f4192834f06ae331c064829d20463dcc81a90370a9a5014386924f04a23c422a6d2db233246ac2a68d491139331e01a893b007a02141098111069e0d5c089831303d21bd44068a15053a4b6a60dc2f50bca123a479c71719ed10964ff8c1b084a2f9245dc93b010a23cc66388ba91e70bcc66388f28d6f00d414b86b693bb518c16582bd1469246e4ee9261111e246a68bd037200e0f848114caf826a3bca582cbf9158a2a345f948f3927602146d888bb806a0324088803d052e0a745828863136e1c5c353914724fa13044a68c4d11e60cd445d4c4586ae218c66749e5886a3c2a49dc93b0069220e755900720663c442368c3a85d72794441846f05d524de39c893693d3511c2a487608d6f0adca3245e586ae312499a84fc88b727a424885490772116a2f0c5e10bca1adc32347919e661e44713492fa90a24bc6224ca38bc2328a63dc44d14b5209ead18826981301044e84bbb8c5e40da4e7c9cf085610a44cd426d84da097c7a74ba38abe32ba5ccd0051e1e40acb178ea896c70c9436647818f022e62575cb631e45256681195fb25950a5620a841326d2075c0f1829487e7215424840df86ae1a7c0734091869e508a01ac0df006a02441ce83f28fef40dc80d83dd1c790f6e811811ba06e0fa471e410f8e2e1c3408740df806a19f202dce69219e0f6c87540358026357c02d8035012215d4652839d010a0e84615938300824fdc06f886317750176965902280b7004c048804100b615d49ed8c7880b7004c048839d074200d402080a100b61c3c02e87f7082901766628c08806b02441ce83a10aea30ac009806f064a00d419f868928ce0174ab5962b280a020408d8a6b1a3a52445b287351f4a1f8ca31411b867e) (q (ReplayFast.packedGroup 6 0x27842108bc49183075c29443d791820f5c4f54c43a156310c7ab4c1589ba3052656cdd114410a56a138294991f0eb40f08ab48c4f102c3134c139826509a43dc87b1ec632b46d54bb18dfe2ec263cc90f056531b61588c5c93e327c44ef4c3f987e3ab24f8c9fb09b227c22aecae5080215745424517818a2a12113c2270a2d318e8128e6b01f637ea62cca95018a2672622c26f04c63672621cee32c5e442a61fcd9101f6387260dd4112ba12f8645e8baf059e270a5e7ca67059e259a5ddcc1f059e28025cec73919f919063209152804b00941d34b61a2a244ea5adc0310072360a4e9c9d328392526786900b04d236fa329d007086a3c4226bc9492925124e24984d70ca52d46654805318b103b620a841301da37c2311c26304de35ca128c62304a12d1670f84351c710b5e530897305ae2a02588c5010c9e0972582cdfd1e1e409c1348dc2835706ac580c90f228d2be6789903b04d2371a05bc0b71989274e5d4921a84a309444e9841f291d29265248322897f12fc33a4aaf81d2323a543c435213527ae6f490b11d763e3212ec25d21551006548899916722bb42008b3a897f12fc313497d9e663e241278de4839f160c0e7469d8d3a399c7394809a1d643c4235909a8f5b31241914737a5264ec222fc4ef09da2a5a1bdc7ad08be11ac1bd445f88be42c226bc4d709de2b5238cc6091011042606281088d4b0d2c00945ad8e221c5c38c86a488c317748dd43ed867a004a1bdc4612149097661d8e2907da3d5a0f2d1cb1bde0fc46bb40b983ca02e403680571d8225f20f2c0b90e6e097403680570b5a0dec32185fb18d227ac36581e50fe125c60368a8b13262c7c59292d3160d132e37184ca86f70dec05c4439955e2a1a138c43915f102e612e951f04e22c044b8825d01720a1403680570bf617f43d48d2f1dfe1c9c44e8a87018a07fc2f68d5925222bd2580c27101720a14580806d10e21282138c0b904e12abe1998327155d2c0614e8971817225c2396c3b9194d1ad639692050e5a1ad248dcfff1fde0fbc71b44f9877213e23d4cca7250102e613e824d04ba02e40a6815312361ea44be85fb0c8a15b4321806d00ae547c2d78d392866227425040b98336097205ac0b501712b4ea0892cc8f530a744be449b89361ea2568c3291739287e07d8dea85ab25742108a1e84bb0b5412e806d00ae3b0416a8970843f195410f42d584ba01b402b82d504ba0dee2e2837a9493078c9258d6484bb2b44036825d14920a1413887a9053a50ca568ca4912e129ae1f78dea94930974036805704fa218c1bd85af0b72190c32285fb18d234e46538ce10cd2347a50acd8f08e238324dcc9b91c3527966f480fb1cb109763148a151492279412e4a49a99e18a4524425d9bb23e0482d908116220972524cfef1ed63ff47858bcf29d928864cc8975133e24244c74a158b8e551c4f290a300da3fe46ec9071162204044c549e585322e9a4e8d471133125f613e837a92e30a141bd476b8ed60f7c1f0910892b3078c6b248f7816e07a22aec90915e509762ae825c8f2310ac47b437b86f6192a251c49109461e424a8c20708a923e68d588228a3314644ae437b8b860dec39d806d00ae25442b8852b2a3e23e40ea864d10c64ce462548f992a215c41bd873b00da015c29581d50442193462588f92672210a47cc73b22ae19342918959223e23e24acc4f521321d3e3a7908292a30dec39d8221174e0dec295951f03aa248443185e5064123c64f28fee89370cc4199897086f7126c0cd815302ae23241bd4869820237721bdc5b906f51fbe30d8c5686f7126c0cd81530fde16340f2837b02ae22ec8e8806d124a58a48f488f12926090c8ee8015019a14044344925a2560e92478c06d00ae2dec92447ef8b86126c0cd815302ae23245d3824d0936066c0a0892125022a1c77f8d2f03e213ac508881f0ee6483c57a449b8b86126a28cc2c31431126e03688f102721ea4431851d0b5e16e402b89211ab650cc24d8045124a55bc16f8c4b0aaa0a4606680b3052217aa24dc7a903fa0e941c0842b213643bc568856307d6433c28c8bdf1042207476b943110161fbc5138d9b286a126c50f838b144123c66ec81391ff201b4838810109432664580899e86f701b402b837b0846186c4a8870b094223c24a8c37b0a9a2494895493b857a53e2492c61b02aa2492496c25f04d63682478c8f126860dec14786ec8a9b4d0c2a64925936e007462e491b8c362902486c441092123e66ec908320e23e047288f2501fa3b7a256d59d095a2662478c55518da201c25248efa3120872378c6f120be587c82b41ad802e06b20a4c149199123262b8837e8bcf179c37241e583b207940ce48bb83ae48fa44ecb611339225eb29824c84b3045450841c79ff2071c75541399b5a04e46d6826b04b122166fc8f4b21de3b7c7d14883883203b493b48799e1e370c1328ff490e3476c44b8ff4883717dc20d424d849a551a40cc57123e51f8e65383208fc30f5486c47a992ba0cd44ce47918922125425085308ddb16344be46c38cea20643554065802a005cb098064835b00540d688848d6f329c18e46a7aade210a32cc56f0b9518f665085e30bce1a5a2f2d49307491536a4b84aa8a0f254490d448d8c7a46849f2446583ee494a0acc15919fd09666e282651e2109361268258884b) (ReplayFast.packedGroup 6 0x66a2d5cc730d9e16c42d54c71871a31c2620c3a7292602e2616c4831859169e2af8c410b4d2f1e2e486cc94ab2954533842712cd245e5e389e3084e2fda12bc335122d001612b80048cd75024657424189d20902189c66b062532ee2e183ac996f0cfc6a04c658412319263dc17118f514e6104853887db0cec1f64931842e24c246ec05700da237248ec05700da2472462c05700da23124a0c05700da2502659c1e3197d11ee371847a8e0714ec381438986d20e2264fc7171a0131d63718e4895fb2bf432548c78426231a636c46f1965146e104851a97572eac77f46058c0618144154273a38a09cc65d4c5d8b6a1552569cca715a5104e209848098931c345804a1f871e119a4acca1f1cb509ce217827281ff040407f8d7c91ef256418f45bf88c231ac2df446188c223dc2df4c158a861a8cab74be1921e2e66628914695a7256453b4ac792f610ac637471982aa08e438b8ec68b5b025404480268abb1c2c2d644018802288428887190ab92ad622f864e956747cc28588769557286419a8af0949b19dc61245df8c1e47cc126450f8a1e0eb215dc2bb263a539499787110e2e177c2e08ce093fb2aac1958ac692a3329c53b48b392b20c6a43acc6f018a27e23d9d1ff033602543d94459846e09fa15dd31d045e0a3413e8321012e3122120c4f3182907668c2921b057501a61208035069201540348575156a07641cd963d07ae3352034c241006a176419f834900ae01542ba9467065a324c034942b1d6e408c4e7963d03ae450c4ea8b190842266a120c0550aea00d402b8349067e2bbc034c5ff1926283429c967d068900d602a806908b20a7401a80570aea0cf42ff8c93065a47b429c8aef119501a614c8459006a0bcc02a8575067a324c9ed8701065a4a0c8a38aef04823adc8a19023139e080c03443c7803a04fc22383c68fab077c6ab841488b30d1c01a40eda296524c0764413955e31848a1431388261054031959a841b10cc10640a5a8660d8c1e84035806a1c0401a827704920154179839b065a02948118eab202a3dcc788901b278a0b5e95f87d483f307e4216842117c507e64fe841f13ad048616b8b27149e284c27986db15a5029602a80350aea17fc13b80570a7257ac02a85750bfe09dc02b853922420cec18189be80c307844a8403580c2015417981f9069e00d457782fd0026029201ac37d0aea17fc2ef8c9327b60d5c15a9147061a0c5418981df03ae21d401a813f08ee1492052c29d05ce385c78890351b8a09a422c406186760a7402a857502420a041ce832d00de02940fc80610e2a232c35791212bd61c8c52695f28e2b1c5423b88b28e2b1294253870b296501861eb80612045116681c8eab1e2231d47f441218676048201ac0350bfd048613a80a5283a0eaa052c0550aea015c05285390bfd029605280550aea0a841798299248e4f6cb3a8fb6814b08c4119827504920a740fc82f300ae01542ba8299141a17fc9ed832d068a17340f181df054211741be8c5d0242341c23b967f10fe116470b8715014a1e7c3cd87670f0a0864746814b1c510296145820f014a398a38acdb91fba38d47828fd101f61c5222cc2a107a3442c7ab8ee31fb620d486c41f987a20cf40fc41978406065a0fcc3d103f201542ba837f0082003c00582f300ae0cb42ff8c93141a176c122853915de05ec8e98ab308b2479c11e8b6184064eda559cab31e210f460fc80550aea0dfc02080290016324c1e882431d6e2bbc1a782fd1e2208643c291351ee640d464f8dc487a307e402a82f307a1226e207889b16810f462ba85ff0bbe0a841968fb70aea17fc2ef82a1065a0dfc0209311184a2cb45d6943307a219dc20789fe83f30d1c0fc4ab39d5640e4430902c8d4b371c07e8e3e83f301542ba837f00820a04111800b05e60c9419d832d0bfe324c2ef824705423edc2ba85ff0bbe0cb41bf8041262217b492382a1175a50cc0fc8ab307a219dc35286f687a3437c1e88e7895672eec5f082d693e350cc25048cf846231b223ac4e308e91c761188c5c86c70d8c4f846fb98ba091a352c987295e28021ebc057141a4fdc14d825080ab01542b683d704f6176437d46278f3644d41078fc519a63d9a2ecc3490d49119e557841880ab01541d144119d524084233900480c357a489095eb26fa26fa02ac3d7013a0f5c559870d119e064479f809f004601541c585d92bb209445cc405587ae233c04f8023012a2acc3868f3f0326063402b858f0bb21c7403080552b4a189c20881e90dea13f491944cb8dea132a467c3d70026025c13a8057156617643868717198e233c1c58b6113b600746238443053a32da4edc09713b633361468c78996f004c13a8cb696c32d845f64cb79cc2454c29181d503ae13fc25482b3089a32da663cab30bb25764a3383d70026163c030805502ca189c14e924c95670f5c04e82f515660f5c04f8023032236da559c3d700260d245594a87950e3d2a559c2f5053a0bcc1eb801304ea01bc1928299056a331c6db8491070257ac89081f7156657cc1c5843f19f20082663cdb72bfe298c010922b1cd91c165578705082932de14689da995f015c3d18704813b0274647c09b00251abe35795f888f311e49ff43d785ea0eb41eb85c9191d0f5e14e83ad0e0209dc2b693f728660f5a4f5cf191ef6093c6e641f983f2)))) (q (q (ReplayFast.packedGroup 6 0x19bc17782f907560eb41c08ab7065a0b84175810f06ba0ad4a4a8cc919962bbc39281c7091a28745018a1914362bdca0892a103461b6c30480d50a1202641c58b2885c321c417042eb865a01a414e82990bda015c42e81d306fa22cc43142e192ea267c4c781f10db629d207fc08d00d20a74366860f01fd074e4388975133e263c0f884f30db6188a07fd433093603fa09dc4f3145d03fe649802b1bb2421452c88711e4a17fc2ad8ca9133622344cf8889133a17343c2859d28b1031e5778400811b17ec2fe80690532015c04682ef05f203fca8f8d27182e066c044809513ca4f544a6813b0d06197c2808caf1856248c0118241205e031a09dc069129a2afc02b8c6902760e3401184ad204503fe04682ef00d20a7402b80130c1e2afc60b80ff014a053c41e850d0d0630542c88863178621c428c8483010503fe3408afc811b17ec2fe80690532015c046951f01fe0bb40ab8d271a5a14040e98ced185625340118c87018d074e3fe83a681ff0234a8f805700d21b242fd85fd053a0a642f682fb157e066c044809513ca03fc170816b0f524db416e89b717ae524c0e981d7017e119c1d784ad2c2a2c6c54a8b3b15e222a45a142e18bda0a6414e80690bfa015c364808d05f6547c0cd80ff13ca02540448abf02f64fe49ea8a2105d60e741bf813b091e0b8427e80270706150c26583bb09590e0e5c79615132d0bae24882ea81ff2794a8f82fb03360254044817b00ae25346a89493047e0e8c61582dd08ce03fc1c182c9208e2b821c1c2c9208e4dac5c78477204903fe07f95df0a7903fe823893b2c29023602b80690d920a74009860f01fe0bb455f8c17014a31040a7808d0cd903fe03480130c1e015c364829d05f60b4c55f8c17014a053c41e850d05be16444318bc310e214644ba899f131e26745f8898c814b004ca19866680d303fc17a805700d216bc63486430c8a029414e82990bda0bcca8f833d0dda428c1c181e907420bac0f0880685d714041754383aa3e0e0c1d083f323710e0ea8f81e9a86632b2034c2f500d20bd414c80a50bf6305ca8f82f3070607a4150861b2492491cb3d81df09920d6612083d083d30e0c0528359012a02240c6819305ce0cf4179829d2a3e05ec9ea8abf0bf617f402b95fb1cda0e741bf813b08ba123c224844f03d21f542564383814a0d6404a8089031a064c173833d05e60a642fd8057182e547c27e85010dea0f1c32e8d5107062c04673465d85ce0bcc60b8abf11ca0e7423b8b9483d3015c0f081e9121e2abc9ea95fb095a113a1e3c501078e2eca227cf4b1dae43b48268ba11f450d66052833d053a547c19283ab22560d62053c0a709d213cc4fd40a5814a03fe17a8068814b015c05282f5199d029e4c184e7131102962fd80ff0aea004c192829d053217b402b834f06ae329c052859b0b5e19143218695073631a437186d3268619743bc8807089e5a3429584cd092e07ac0ea81d719b649248ee8243118e012c05394330c472e4c4cf40a7802650cc29e86231d5640e4788901b1c7a0a0c2b480a68c4725c43488d1a889f004c27e82410d4a369451040a5889e5a340098325053a27c4311829d002603fc1a7844f05e60b9c17a8575053217ec6158057194e3adc56184d70b2e5794150861b2cf631a465c80a48c47113cb46844f00260a743118cc11ab21a94333c95d12ea2674ac789988c4703fc1a785fb0aea004c14c80571d6e0eac5d48ac2889f03fc02b85750bf60d3c653844f06fe1404005814f107a150c30d8243002653c44ef448392ea52bc4cf444f869e03fc23b9163090615d40098325053a0a6402b82e718be20f41d58ac306b33adc4f840ff80aa004c14e829900ae0bcc17382f5009203fc30d92491602077c0f1813f199e0a6402a90a3249203ac447924706b20d3c11d8c690cce113c34a8c8c81ff01540098cbb14920bd4179805500260a742f6834f06ae1b8431180ff0c8a190c40382eb85d6020c46940ff80265a3407f4623853a17b402b8c69029e16bc07fcad7125e3acc31180fe95af193c0418af9018d1b8602b85fd0bf6329c1ab850109fe053c3708adc829f1cec2fe8c690b5e053a524c2f500aa015c66782f505e6125402b80550bfa17ec1a78ca706ae0bd417382f3002629242a18c630e760eb43218d0e9493015c02a85fd0bf60d3c65382e700260a7414c8c69189616bc41e8cd317a22b5c5244cd385ea0bcc2484c3faa3a0dfa47bc69f11ed30762da823304fd2f0e00988631e163dac7fe8dbd10e255ca56ec69507592b5e2d785970751104620895fc95ab35646698a968483090456b8add09b62b525cac66d02752b260fd93a9020927961fb924887e70fcc28049df907a29cc1d54971857a26a24acc9e5200d1ff655b80b88e0717f42fd855d03a607540eb8f93235e31a465c8b950e050c5e18b81e881ff140451087fd0c9e03fc4b847fd88be3acc3fe8c3f08e22562461c64f1592230a4e6c9cd13be10845e149cd883a10ac4e64ae1a6962b842748c1c872b07f41ca46c389fa12dc3614cd389d22cf2631c4fd10aa3972352cc6301ff03fc3524c41957e305c2868c40999f17f42fd8cf28a3f1a7cab7851f003a2c02078c2af01e11b262fe85fb0b8631cc3644cc789020e9265fcaef204514f64e58a011362261c36d853c995f15d4696837f012a) (q (ReplayFast.packedGroup 6 0xa1c04b93f719260a7414c805719e20bbc47b407980d2002402b85fb0b9224d401ac06906920022010c0690012008402a8bc68043002402b8cce801301e40108009065a00d414e8a0d185a3a0201ac069006a01e4004958310b900d603c82ef05f200d40108009065a0a7414c8057141a324c42e8c2d06fa11f404c80bf014a448205fc5730a3624a45f0409986e233ea010c0790ae600249fb829d004101e601a800900d201e419693650132408c05f809f033622ec24b84152d06094205fc069006a01e49b280992046002419685750bda015c0a7812103f2411c1d081c7092e0f3204cc03500f202640349583195d02de09b867704e50266034803500f24d94004857500ae053c04c80bf03f202dc15d80a4817f02640048079006a0cb405f415380a61d1205fc069053a015c734805b10ea125c15d91212bd658541d094308133002403c8035065a0a74400407980f20a740f34079806a0024034829d0532015c03c809f0336474445d951b04fa0e940a681530ada01ac01393f7017d01e614e81dd00f239e41f190b080f307740048a0d006a01a414e829900ae07a422e8079248e0aec05b82b72cda1fd404c84ff089a1d820f4c035001201a414e805703d202dc15d91210d66008445c8abc83d31fd401593f683bb43c401a800900d20a7402b81dd00f20aec83888751cd107760348249150d053e50693f70535043e03c95fe816f070c2168c6e814b0cd4af54099856e1fd43a38cc5192e24ca03cc6af0cee448201ac00905ea00d2004c0690b8e0a6402b8099050e027c04b8abf182e002430d9249183a2c040ef81e318d24f1c0a884d2801301a42e38c17157e026413f8287012e027c04585fd04920a742f6805700f20dfc052883d0e76053c300861916ce566c16f933909a6075417d85290cde197c2668411180e3a4405b8421021e40c40fd81dd17ce00245da41dd866a1cbc3588a4b2aba29820e9c1a32a1d043e5a280c5156102dea0880b7066a280400489ca816f25cc0048962814b01a42e38099050e025c2fe807906fe0a742808e6c80f301a42e38099050e022c13f805700f220f40a7852b021e566a03cc45d00d2171c60b8abf01320a1c04b809f011609fc2fd85fd053a0a6402b8207016e029430c82ab098601e44db81e9003a0904233839d04b901e61118079283a0c4c3ea846703ba16fa052c0b700d2171c04c8287012e09fc2fd85fd053a0a6402b81d300d2171c04c827f0bf617f402b89d3016e0a1c04f8207182e2afc1118079012e022c14e8247046e355c1e09375014908de2bd8057190a09048758ac7102d02de03485c701320a1c04f8207182e2afc13f8097011617ec2fe829d053217b402b84cd0baa1bd405b82ab0e4207a4a0e824706260e8c2bd83af06ee205c4bd8ac7072a31ba0f4c9b707762b4a05bc9d3074635849ba8497047a02dc17d41dd888e131a0e9c951046e2b4c0ee8c6923060f0205bc22300f202dc18b80a5816e0f1400e871e813301a42e385fd0532015c17982e705ea2afc60b80990542186c8519249248e1434b3a823303be31a463188bf06b1026617a82e700d2171c2fe829d0532015c4ab8281012e026441e852b2d1a186430b8c5f0e06323423b93ee813301a42e389570502025c17a82f30bfa02941bf8098814b01a44ab82f505ce0d1c19d82f3040e01a42e382810116305c55f85fd053a0a6402b81e1014a31a4631866d196611142308241119657141e840a58b8e2afc30b859926ce12545e08020813314044618c42811b30fc6784069811a01a414e809900260e8405285c30b6215b49fb8a0d249a2bbc1fb8344814b023404c8013014a547c38040a5811a026400983a10ada01a414e80570e0217ec2d786450c86155405280df83c21fc2052c0a50a021a744048b10814b055c4828bee813301a40e9808d014a170c14c963d03ae1ce4b1080df05662bbc126856d27ee58fc14e93db0132493424b9023038e2c9c51240df8b8615b458a93db01be1bb20e9c243011a02942d885c300d22c542ed8a0d139e15b49ed93f7053a0a642f681d303d215b411186ed00f21a5c136800b24ee0a841a281e30a060bb45d6426d8dda147c17682dd160249dc577804b1e1e370c81581c7275d090e04680a50b8615b4034824d01fe4fdc076825081ff21e4063c92d1095029602b829900d2023407f80a5053a17b438080c703a6053c2958863021f075499c40a5811a01a414c8057014a031e0cd81570ada1c0465785fb0b5e190c06380b8814b015c14c8069011a03fc14e80a481ff15b42ef824d0bf616bc32180c78aaa031c35186ec818f031c376914703c64ce2063d58710850236087808d018e03fc009963f139e01a49c18caf05c1043e03480c701fe004ca4191d927ce02240468299129a1e0439c810f19260944923927c821f043c1368aea821f409c78782671fe9031e07f8013018e3cfc385820326da1c340468069053a0a6402b8a0d192647b44a682b5021e0be43f387b2818f03fc0468069053217b45068243129a273c170857510ee031a170c3a30046408a121c08d1926283407f8013011201a414e829914ae090c92383f7114209448a383a3191a1c5c01185310f29043e57790471686267459f8a9525e22bc207fc0ff00d2066c1d68157195d03fe034860f011a0a7414c85ed01fe) (ReplayFast.packedGroup 6 0x116e1f0845a814b003c052401980321bd22a8c5510ccd03c639d915680c7018c078470186ee22ba11fc2450a86084c29b8b99047d177e12485de8dfb00f438246f58016287a370c20917c1199e2a186668dab08545bd46c98d3e21ba34dc7390d9e24dc34d46c383921a2a351c4eb0d434b4420289b5103e17b41448773110e0a7a20ec5fb0c990eee2e28349127104b61dd842902590c4e1898429083a2ae21e5c3e107be0f2c870469d8b823172071c0e318c91a1663087a089c7038c50b44d98492004a1b1c6850b7a1b32139c273026e138c26c836317aa109c6084697a306200a34ac09d001119ee1ee8ed28ceb1cec3d544cb801a02cc26546678d4232e232ec1e3063e3372322d21b06390a16923809f2346486c24082848967078444c41a7834e12ca24cc0e30931134626884db1679179628e84290cfd006e00d828688273d2c2f284128c870274320c1e10035188e254839889db13b449f461f89e624fa30bc2df1829123624692ca8c130b2c4fb45ff8caa49ca2fec241107117ee03680088bcf4dac19984ac80e3001c03887648bcb15a487845db88e2206a2e6c275002516fe130874c8b330994686404b81e63134025874c8b2315a4017826504390fb61f6916e876b2e8c1da45138abe09a42898ca88b1f157c28994368aeb0fdc15c457392a61c3a202c6db080915b63f091088a7b0a3c66f410583f60412294cf2107aa3caa28fc56511dd146e13f801289f70924009860e896f15a4a00821c883312dc20c406580da01921c8c39109f631ca284c5f7206d024e049890e89a707dc348833518651326266962089871a7c47444198716130c9778418880f3bd43e5875f0fe6101c08544b787161c3432044a381364ad400981188933026c009811c892f3e245ec8f90891b026c036833101b50dd61ba92d4890715a410d878b108219ec9ee8655209508ae2c2822a88c3428484983d92139116e1f587fe88af46c4877403584ea00d2227d4c71b89111e27a843f0f2e14a438894dc87af3fb46dd82691e1107a60ef81e8878f270c50088bd12e50f06479832280370bcc00d4027a0723c446e28ebb1ee5006e08c83490676009c13b806d01e60a7414b9465088e0f1c224873d078203cc0b294050f42006c5e08885118656fa1e3c29d004e09dc07983c1053a009c13b829728ca111c196834906760c9404d806d01e60594227873d110a115c06d83c70a02394c77195a7028a0f5a227c027053a09dc14b9465088e55b41a4833b0b3603cc10288f5074a22141c2924f0902113c3858c4d0952300c226c44d09fd115e24a84911a1e13f425b843f1cbd111e13b829728ca0a7406585c106920cec2cd80f307360dfc983956d0782221448c8165280a113c6268d07088e11dc8d583850482114e86c83cf2211113e04d806d00062554ae4863311ba231499f891c88930814946444387b24252013c2e7004d104e7d18f4b0ea637e2208c58f23350f1e1ef83e51f223cec3a98dee804f0a04013895684670f3c80e416f88ee0dfa013c119052e032414e8281042655b4983808f064a0a848e08233046205bc9309247004e187cad183c712be0904208903f1d5a3c4c7dc8835203910468e092610e2e084c1d5887f014a090404d806d290e32f460c948a835301b40d4438da21a0e3473a416f8e2605ba206c63105a110060168d6a87e740cc71e83f1206d0f9e3bc85e70ce90da61b480530e8508ae151805904550f5ead58bf287a31cb447943c19b8a3c447b98edf206d059e0b38c2e87772f1420e8bf286370c6c62d929e8137026c69f9598872b29449d28398871b0f7486d43839bce3cca05fcd7f017d04860908948844b08949ae437194da2c2a1acc45705f50d5e3e78286868b2e7c1958bfa865b344c85e4317842601ac0134313a9122b62086c10d07310bae1f58d0885c351dc6d4405580aa0a7a15dc56709310ade4799534855755946e483e684db314c274949084bb18aca5f4243933617dc4cf41e983c604fc55741e78a9617920eec6fd08a5064e88b83eb12f906361ef900c80b737c402d40bd848213f4727401b9a1e006a032c2f3031a0a5c032833d2a3e063402b80090c9616e42d78d5b092212540c98089012a02f45d986d48327002432585c725060e948959155060902f68fc80bd03cd0196004864b0b8e2f241a7818d052e0d5c32585c700260e942dc8d5b124212540248193178201920c9c52b0a1a07546c640658922125402b820710aa2efc251806508250636004829f01821d6c0f481dd0326063401e845483bb00240ee829e847b353c4398d9d049636ba11bcf651e3a17cc74741e98c96171c00981dd83ba0e920f3c449004d077632585b90b5e356c24887a328120774486843f071623e20eec64b092a120453991572d22116c39d85af0b72053a0c8c7dd0ec5053e1f984fd1c9a208a090cc451bd902fe6f78de307ba35da052c01d0886311a04cc5c9075901e6ae3865280d30f0c262405b8e2e2944191817314e500d60c88012804322fc1208e4e8037128c24a86c309210026034801b006a4d9400485c9290658ec19686cd050e025c5ee96210aea0a741eb805a803701a400485c9053a0a64010857300f2015464993db27ee0a1c04b83a3013221fc5808a7118f6103427b801a8133008400480790ae601a42e4805504fe))) (q (ReplayFast.packedGroup 6 0x9723bdc9131061049648981248ecb244ca3f474b92264f4a3a1c91326491c1e489882e8de7244c3bd46ef92261df20e8c91303a11aee489874a8c9f244c3834649922620fa2b6c913105906362b69029031a40f22b6c56d200a0f94804456d87c21bca235d24713cd1146228874308d63b8a175c2eb0ad9037e2b780df0aa918ee10195b68c3b026c2594447ab86026c94d443f888e1c2c384843e8c27128c00445678ace2b0442887d30a6644e20ccc4b30331110e130821c85d70bac22190ae8adb15b4855449787c6125a2e2c2490136004c19280fe8b7f026c0368331064e29120a9c87102a63ffc6de8f0b123615941cd874d00a63fc20a9d54b073616fc0a98ddf1bae0fa46ba45bf9e4638841f48f2a82a716fc0a990668b7f15942df805320c60fa472545a19e3e0fbc79544598136015c487828d08b114be39d864888b305a462743bf9a462cb415083be87770eec3b2808287772dcc22c859b07762dbc23289a70c3a184c60787c9108a17dc31d445996e60eec5b7873308ca269c5a98c0f0db61f1442784590cde17dc37744598a5e2d8c30e43bb8a5e18742d08a3106522d1c34f833115d20c9400185c511da0eec34093cb08b231a2309c3250b4228c42978465134e0ca41988b4715d21a7c47486128c3b14bc30e8465134e168451881f506be1f2c32784c9153e119464e89a68c9f14bc23289a7085a10845b78b5f001206da30ec5a1146211944d38b6d03ea0d7c3e588250c9e18722d0c52f069614bc2d08bcd15d116862d084652bfe3fe42978327168e47dc1698a9f16a60dd45b945a18a5e170c3258465001114be2d0852f16e211944d381fb0e5e1aec5b6951f14621d940418ae906ca01dc3e3876d0f2249d45b5841908422d7a3c8c465134e07ec5b8872f0b421d9404183650f8e1db429786bb16da547c5188ae900ee322cb2f476588ca1da429746bb96e21aec518864f28d51aee23289a70b421aec04187908d771d94297464f88ca10ac4d3461388562db22d0cb710b420cd451845a18a5e2dc4199876515d114be54f8b7316de119467a89a688cb184c03683bf1a46201c04d8a3106622dbc23287c710b21ccc3278b710b42549c35d889116d61a3c5a393430a5e524ca78464f877e193cb158b6c8c9f184c03683bf1a46201c04d8a3106622dbc23287cb104a07dc6488b72877f201c309809b0f2e0efc036864f14ce0cc456d464f8c9e201c04d82cb100630045054803900e0cc469b43bf8136200c0368bf314ca0cc41df48078c262ba44038797163d201e545806d164210a459285f7080a2c1a401c1ff03ee2992309c6132a9a2c4c04d89c500da18ac56d862b16920efe32787332baa1f2c3e28825109e0efc5fa9623176d184e401809d050e027404786130c81200e4038b6d013628c45b9880300da2dbc04e844916be181c2cd8733153e107c2fb8d0b037d201e5b9880729b22a7a403c09b1462200e19a85c916e11d8e2f6876290031c949cc47ff85ea190236bc09d23810d4e0d1835289af0a0426b828682ff05fc0c086d687c71ffc1f183ef1f4d1ffe71983e11c6107860f0894e894f0784253401b83c2006a3fec1e111a902d60f080b487cf07841f3435783c20d5a25fc1e1097d10960f08424835b07840d647f583c235322f0c1e10bc11fc60f088268fcf0784651411383c2044a3f0c1e11a1d1dfe0f088148ef30784406477583c21dfa39ec1e10ef110be167842f174910fe9ab843f2ba5114e22990ea8c7b081439e45a983c20ac42d4421583c2085431e446d89d607cc96891a525ad11ae236846a8a4307dc3ba440783f60b3c30380d7080e1482246c06d09191f7662892608fab0b2c668457383c215ccb0747cf801a007438e47ab801a1eaa0e7c55f039d1eee19a95d08ec7207c3b9881d0f6e1d8c96b47b38d12340a3d5c01d19991c7638e8a40812733ac117871704fa0ae426080928f2f081424c479599ae066a226c00904410296052844d09511e0604e92ae8ed300249af47658b8e24423b1d3f3259d1d8630c841c8eb7192c128445b82ae47fa1e9c45b21aa0f4c87947478c324da444147458542083a002c79b226a0012235c46b1dd11a9e36d87290d4e0c945c946a7a79228bc43281410f6e385417d458598723c921c4c23118f108466de8ff51ffe3f8c7b590011fe23fcc7b782110cae16142b083888c5718ac19a832b147d18ae5688a688c2726041d645ff8d663ba22e7c78b108217fa12bc257147a297a211c58d0d4d0d9e557841481fb390c07e902886ab1fac3e242bb81f6040473742a988462b0a0f6c06d0136289206cc64b133502a62b08657005a0aec2ed938f0dd21b9c3e887d30ed217cc0f6811f28b6068ca2b8657024e0844238803906ce03641aa85d3105602a43a2857d28fd02a602680a90e7d0366349815f024e084401c83670f761ef43dc87b110b2074441f91e3299603642be862b0b9e0aa4309474592d2217ca65474388a232ac236910a88ab078422a40a1813a028215dc2bb15811cb674f83d51d390e261ff85d107111c7ea499277074d1c1619f88e68e07150cb14824486ff2cb4526889a801f283c23b837f001a003c4f446f5a1b60f3c87644a7aa4a12948b188db094e34643858711015e02c40ea86e119c51b7e64a83928d93126491b4667984e1b220d3c6df034d) (q (ReplayFast.packedGroup 6 0x26c03685712c56493c1a791f30e16336a034c0070742018432080c9260e01b410b857100d24b2c04080bd23e6374205ec3a10ae216c435f86c528561fc463a80bc8103085c00383a100c2190406493070ae206a407185b10d7e1b143f88c7509fa0202034c0070742018432080c9260e085c2b8806901c616c435f86c50fe231d42fe40e380da142c8f980e280d3001c1d080610c8201b4079857100d247cc2094069800e0e84030864101924c1c03682170ae216c435f86c50fe2408c63a826d1071018600380c9074255b4983809b00da085c022857100c21724b1581570a0632dc38c821100d241c406d8b65038d01a691d847f00d2065a108c48d0b8a084417694308423026c03681ed1452280c4ee912d1445055e003809b00c258ac5a485c900da085c2cd8157091a171441f8af7292a05243f6841a82af01843d98a7b000e58ac2e483a1260e01b410b857102ae48ec23f84c7032f09048398f271ff6376c13092ca82af001c036821707423ae417d829727f21bb4247824d09fa4b2c257906f1e461b7c83c4061800e0e84ab6809b00da085c2b880610c8e47cc8cc87e310c60a743a7406180c2001c06483a1008a15c42da827d032e055c43782350622056417d4197874209f42da8007019255b4983806d042e01142b8869d032e0844b2182fb11ea08c433286690c7a12fa108d307233231d491d83850101065e0368a0c82af09f4983806d0a921aac2718357048e0a7410280170c7a508c3f3923b08f60206120845280c3001c06483a12ada01b41cd80450ae2549468c934311b63e4c040847f0b960b9432082fa804321444b0400780ae0e841cd80450ae20a7463b80210b6a17249fa845d2b0603340578c7500c248ec0b784fd0e2a001a094cb2714ba10844b740078146171c124859b050608443d5822f04ee001c0cb8df8800f0b540038eb909763b5a003c157000e04a46ee810121c9055e016820b124e055ca1842d59e9612ec7924283a57640546e28f111d560db41738053005e0a0c6414211abd657cc890869111f5065e6fa83cf1c15055e080818106d24192030c571004216d402b93f518ee011406680af18ea50243d195830b92171c14b829d0736018422982410a4a148c0ea870b0e121c342f58a7729e60f32030c0ad142e1eac2dd822f2a4a0182010c571223e31dc14b829d00ae0e841cd80450ae21e8ca04819718f2008491d82f305da055c23f82d504221c2c64f852300c108462528061275a5a344318aef04210b56479831c832f594c93b8c570fde1b84a97955a80431e8c63b8297053a085c1d0839b008a15c463c802105ce066c1268197038e0b548114197849a066c2cd8aef0b8616bc6ad882305be54944318fc31f020a8c5788afb150900863d1804518f203340578c7700ae0e842b882fb088a07541e0846315de170c2d7834f18ea065c12084fd004243aa231c57100ae07541e0902308c6008427e82510b5e31d2231c45d04060d3c356881a888b1e8c0228c79019a02bca048c7700ae0e840608571088a13340b7846315de408c128963d1ba227540fc8a931aba2c2a231c5af09961752222c0570ae21494010902315de16bc45f824121d5008602b83a10ae2094425685af0041085e10b80570736011463b87a306cd0a569b48294842f0e6ca0285870ae201b41d094a71202085c2e5940526d2059432094a72442240498395810d2e48ec95d42178e1a488422e871700da1ab4aaa86cb088a085c65282f31035111691087130e2e318422282e70cd90fb61cf83ff0bf622042d783a107da428c14b8c0c87ff171c43884631ff241c401583ff0e76186c03680570aea0fdc2c68a5724920a3c2aa933917d2376408081390941118e1ff846307fe0fdc30d883d10d60ffc438870b24920a345f48095136d20f61ff85c7107a186c03688bb24920a3414b94330336015c09c889d02aa335a1ffc8710e7617ec2e3883d00da004c44280c107fe01140218139174e126c28e842b28623304501846d14390ffe30d8885287e171c438870b0bf620f443c8ba710e2186c41e85c70e162214a1f887920e2004c036839b26d241941ff888798ee41aa1ffcdd91ff204042e3806d07fe04e44c848858b8e004c2fd883d00da50cc24d8883a2da394243cc86302aa26da438c5fb04411b0651485f714490c9e4ce83271381037e32c86c101bd21763d587ae8baf175c11548558d76352a2dbc5b71e95037e35e87e701bd191614786e08b2709546c1824b1b090e668ba83990b261912428c3351475212e87290f108d23b5a41fca43145519ce3398b4c907b01b400485c313dd20c627a968c905f4c0c377476980da1da2052d24f040a0e1447a81192ada1c2c0528c4c828f051c4708998905b27641678be4904f097c9e2481b922a3aaa40bc23f2bf5205625c8164901b190413e47f58fea2d5a404c1fb18fd05e62738b3080c305e403046158bf6170c30a4239847232da403d095041e3f2a401c4351d111f4e74684711eb91e5e74e8ebd04563a4a294c5291e3d1e461f583e11e990aee017937681fb0aec07e446187a611823bfc203114d1df616795ee86330b244cb425584c20954741431186220c6413e4599a1d23d4483b8edb214216646ff42458632165412280170efd000e150800318a105fe489817e8153244c054425d9226) (ReplayFast.packedGroup 6 0x107c20343cb87960f4a1c4c00b0711082610487dc882b323c2b9401f803e10521dac537076908ee2a3823a832b1ccc0ca42bb805e110a01dc03b057511360fb87ba8033005c00c44318a7615421ddc465077510762a18c6280e70ccc429407180e601c215bcc21056d0976316825c882b0054265425584aa469a1b1c3630b550ed62a18c70858b1c2420e4197832e0b1218cc8eb1e51065e0cb8a9483771cec438419780da0ed459d873b089a2d0c279806d18b21ca44ce83b516762bc418c819712961f2c59a87771062547c59181bb144d0ed61da8b3f08522a545a18b0d076a2cfc36d81f306710ed654a8b0d03462d0c393806d0d16267219cc4e729790b6639388ac858b2d0c54a83b506722cfc04e82d9058a470457842d986722cfc5a182d915290ed65ba8b3e85b32dd410282d925aa1f14427893f16190ce659f8b430bee0ce20a1c14310990ce659f8a9516862cec214840516190b5e3408687142d05d696a92f311f905c604e80e50df205c40ba811685470e2c0e7422b91764772108c7a30df9073e6309404833317dc4004005800a016604e866a800b0204002827b0055001614e8081000a02745ed960f00120e741d080b1014609240cc827500b1066637a908a80b3016437a90cd21c63f842eb8fb280b31bd4820400580b2027400280092bc5016604e960f000a02040cc82df049209d400482f300b200ec1f083b50b06351202cc1cf079e3e4402c8eca839f3afc02c8f86833302740028009115d001604e80050332174404082492c1e028c058839d079e00ac8618fd704ea408c1158fa283330e7404e80050056583c05880a30012157c040824904ea0bcc0cc8eb120523de480b82d7286d06660cc90c51f363b3c02cc58300b106662c081990bae3f6402c8ea283333e9c74c8059806e0ed2002c081049200141ce809d2c1e002405890c120da3f5413a901f1f420bcc02c82a31daa00dc0e74005873a00f400280b1013a0332002c08100563f4c1248275203623643c28787000a44dc7ce85a31f290206647960f0cd615cc05680af0e1e00240cc83a104220e74647802b010243b487790c304ce163c318902281030204133831b8dea4432040c4150102547c101963f114e2754a994211991e583c004870f015a02bc3ba866b1dce3b4c1e78ed68333323cb0780090e1e02b405787750ae619ac3d18211063630ec22e8bff090e058c0cc850105d50c6e647866b0ae6583c057870f015a1dd4108817b001202c4051940920be3f3c76591e1201a008c12f882721221e143c5822b0f361ed47c8828b047e0a8417e816b063649dc19c82ef1861108615092768423323c2b98421191e19acb078009015a02bc05880a3281222bc2b2803d0142323c259802304be10c410d87850f36084422b86f508c618cc040951f040658fc453953288c73f1c7e4908d051608ac150854b1a79115e12f86310b1e423a108cfc700461cb4108828b0542152c3258aee88630f84af14421991e0b7cb07441b885a0354085875f109210c21b9c32701710db62f18e4480cf010c30980430022011c1874011807e011c0218011001a002c66b815905e60be4033824904fa0a1c2e4861302a6046419bc29f0452108472b9287288e08bc315887506e5019e02182f905e6002c008800d02b2335c01f804702820cdc08c8009053e0a2422980b90c96594c2dc806706da49da19bc2f3007e513c005824d24ee106c008800d02b2335c02380430232002414f828f066e0ff40339338866f04f419b869f275a0f0219bcc2506fe0cdc79682611bc1114ea0883bf113610fc2228a93059e25d2222c4f1269910fe4c782cf161508ee29b854104761ada20dc249083510862f48e568837225ca274413847e0aca1fec5af1b690d9ea53805706cd0f7e3b58456879b0fb42a543c18a0208a21cbc5c70ce904ee39285f702750b963b18a1085370fac6e541e98536105432f866103d10aa6a418b808403173c46f4025874e0094a0e416f94ae4892015c02b1bb202740158dd90402416c1d0907102de0f04841420184020024841420186ee00ac6ec85ed2a960f54335906a805700ac5d390710bf600ac82d8f2500de04e4154843507be080483f85dd2bb2500c1cb402b9ff200ac840806f07360b92154c613110500ae154908320e2166c03783ad00560f061f48e51079e221a154c59b02df0024015cae30946027484083ab075a00ac14e9082805741c43178559013a032c6ec802b01e655b41f2907f247605bc75c802d07fa3e04a49912b05520db699c86d486d31c140b984c1022f313408b431186220b14533431188ca2f3a033c06706210c9e1ff92768623171c93b865107fd0b966ec8f2520ca41c4029886885bf02cc00486f085ab092400481528507000c8a3409397ee0ccca5483351642299c049873117e502d63bc80b5053d024ea548bf706662c84192833514ce024c4f0961704db2b148fd84eb17f108d637a8eee842f00ec5ad4039807200dca3a42119d7e3b2c2e88796835313d421f4197858659120cac72f0e52307a0bcc3e91ce9055e26384c50e2602cca0283c281c713440bc8b36817b1bd48894081895a1c6c4e740698f020022030c1950571009e44e8333064d001e2b8911f000e01b407983a100c2084c4068ca5004d018600383a100c2190403483a12ada))))) (q (q (q (ReplayFast.packedGroup 6 0x356036940906e5029634f8842812703545fb8bf90e46024c56283bf029e02945038bb8814b2b1405280c513c1053e2798ac481ab03545f98093077e09b206ad63f012600cc05280d514cd024e0a78093179a053c0528a67196a072c0fa414f814a278456281ef17f20844129412d8a4249d4029814e8127024c052c0a50136299c198833500662c4c5fb40a5958a02945f58adb013a026c533962b17ee2fe434881bf11f61f1c2cd880b1a760eaa052c0a517e62504a3881710259029604e8941014909a61728908820b01a414f40d5958a2784062833113c20b240fd80d50eba1f241af40d593c20b240fd80d5077601dc08280d7178a4da41c08269066210645f5852117ee58842668bb925ee4bcc928426980ee0cc41648bf30e6a2b240e6876e84a7031423f40d581aa1e0a108c1a3177107d64f095ff17f207ec0fa872917720d943e5877726aa2b120fac9e107760354aff81fb064a024c5628bf903ea4b5465a87c30d3e2ee436d81a30e8507d64f083bb01aa57fc0498211173607d45dc421193c25974aff8bf925aa1f2c3bb9355177107d696a87c303e20dd40d183010d75072e4a0832506620cd40198bf729a64c74aa4828f0b65053e39495272762134c348855b076616043388833226e45044158535108e182c327413b98a60dc409d87d48107004c30e808300260274003829d052e002433585af0b72547c0a7408380260274003829d039607d48dc8451010606320fac61d0025072e1f68008837b3a141348eae82eb515c1eb4163813a1ffa0a1c66f10f90246034864a80bf0944230401f84ce1ac42bf92de801302741d0805700121a541cf809100be050c13d85c90116027cb0787a30cd61bf416f801f0a4a118429181d525d20d6200fc09d07420244004805f028609ec34a85c90b8216d4b07866b05be02c43d189db013e504406080570b3605d40de801f0ce631bc0e182c70835007ea5c831d05da0bbc5ab8d0502c6007a0decc9f11e634a20bac05702ea23cc3398c6f03860b1c4574175915e57ac890832f2a8226fa0a1c0130012024402f803d0d2a0e8404e8f3f2c1e1e8c335870d0162222c57788ae80bf00f404e858d00be09e4050820314ae1152004c6950122002404e83a10cd6578a048c6950285002604e80090122050e1d0868c8123024404e8251073e015c009808b0421024604e8251073e4da42a583a1013e273c0348143092e0244125830e8287050c04f841482870274044839f04a2015c108802b013a027c4e78251073e4da42a583a10012125c129830e80672d04019899b037a28940fa814316422a4c5858729028a13c4ac581a30db6111490785ef032e05d41448771064a525457792470d3e2c6406b8742837b2a4c0e581bd032e1cbc5858033133607bc0a18b21168207b627880c50309072e0de819702862c8433b8b40837b2c2cb1f8b390066266c12c8b4082872d04019899b02862ce40fe89cf05b2207c3b98a9326aa2c2a0a1c0f9152600cc0048b41037a2ccc0a1803313362d04585928510ad06f6019899b1682069420b93c30ee21edc40883b11632491c1449378828706a459580331336031439481ef052e2c2c0d19355030a105c23f87710ee619bc92383250f6e2c649d380d705a61bbc5f78161144900ce549844303da07dc5a08033167213ac50894d9103e1dcc58585110396483c47f8561028500ce1c28a9308862c8404d80130066136c22484f50cfe2c645a08b33037e06f41d8403395262ce4266921910521f345a08033037d110e26d8443032d136eb158b3900661504015403383da0c945a085150a8611740158b0b0a222a4c0d188ff039615842758a8d0066136a2a1cb2116163e2c549454181f258ac59c832528d914860fb8737106d12ee25d92d4882f03cc577872901f2105a267c9e30666264a1a2c62914aa0cd448b42718c5609c404f862b04e2133c1a294a8899f171ca8d4345813627f42678cf50689138e34c866c89b748448d2921889a3236461b93c51d9108b63be822c8997449c5ac82c31391131e9b487de838b4c6c0e2931c898326ec98e44278b8e524c203437b88ba56dc1bd435998de070c213825682c7058c1ac446383461b6c3bd445f883e1b340cb44018aca365a15fc8930211087e19a815f1122235c290911b080250520e8cc970022199a0d9c329005505267a68c3b2139042e062819881f3133456a838502922b5407c8a9709b6042c54740f9829213cc26e80f9166d052622f8a8b09e62c9207ccad501f22a5c085c975021620c4549410b8bee10b403490ee81f313cc4cf80c515aa1334b41899f03de12bc260845f099a28a407c81b303462c3a07cca29133e052407c849d032d03e606980d7066a11343488d530f8e1f2c4048d1b01ee03e4405810b043e4ec20a4c1492c42118a0d9c16103de074435d86f30f961dc4405844d0366065c0a08689093a123c5818433057d131619a802a87a70cd41e944c1966e06a459744bfa3a222ec3bf44bb837a49c2259c7270d864d6224ec69f0d120cfc9d641c18492205a085c80f0ebe12740e681c10215129637b8a3688ff13cc97a81be88f7465413782631b5111964318463869e00aa221c06d03da2a4cac58b4083cb07942214457874a001c1d544439afa29ac707441f986200aa122c70b0489101e2e3874687a7) (ReplayFast.packedGroup 6 0xe0a063c5fb26be031c0b180810122058c2fd83a100da19ac1c14123809e048c39f40c78bf643bc0a085fb033e408c6ad89211e96031c17a81d907ae0dd413083770a1a2f0448141d98282031c17a81d92136138421a41d9812206ee17a8006818f408c04885fb26be01b4063819b28620ffc28c41a788ee4fd20cfcf4b033e02420d0c4710151067e0b18df901fa426c1eb839b0aca058c861805328661d3207ec0910ad60ddc0b185fb1cd235e41f7819f07c603f43a9419f8bf605642138ecc82c702441d085fb0d19056603680910b8e05641bb83a107ae06ec1ff8325286627420acc09102b217ec6ad8921045214341ff80650a0105660ac82ef20460bd406385c707fe17ec490806d03ea108c17f9431033614620acc5fb053e0bd41ff83c882af0d1c015414f8db618320a4d263232d04ee38982c482670d2c098c131033601041d086cd27062602098c047082e0e840dc88c882573b6487a8f4d21ce15a410041118ad21002081c9c9034e27ca079c1a308fd039e272810281bf0c94034829f2baa0a249b04099802e021c38e89bb0711012e025803100d60984ae3406b942a37a2025c04b006201ac69982632b8d01ae74b83cd0011012e018824b2b8d00c63e98f34803702746fc801b009600c4073909b013a1e0407983a500d60e0c0d0856b0ea63bc2035c099013a006c1d2858b009600c4251902301ce037c84d80c900da27b413d811100d6153c32383c5071e05642ab83be80d701b404c804b013a006c1d2858b0062128c81180e701be03244f6827b028255b403580cb013658ac52d8e2f01fe2d24095915103b204ea095d62b01360274ab68b4900da09ec7178141071e24c42818635027504466ca865881bf0274983902309460324065878100da11841e180e5194a0ed40a7827b01be026c036837b09160efa073c4a30192032c04e8781013656dc09995c308ba0e9418b81488063012c04c84a32046006c84d803101921e0403680e702220bd40cf84e106f21f643c782bb1ea20e0c3c885e1288d0446073804b0132006c84d809d0f0203fc095819f022104ae811809d013601b42b7865f2862143c10a820913b9039e025809d00361e0404d806d01ce03fc2cc94310d810446a18811081cf012c811801b00da0bd453184428097039c17c8f4b0f02006c0cf809d0ffe5604124909b094610d402581330aad0446079807f0e821d647458f530fb2176a073c09d0ffe092400d909b01e650c403f86d10f0e0dbc7a540998036055a035c09d00da01ac01980ff013201b403580330036426c251809d0f02408c1308dfd1d160e0c7a885e105ea1e448c68f53280612bc2ed8f490fa21fec1c9409980da01ac019801b213600c425180c9013a1e0404c902304c2426c0368dfd07063d442f082f50ac61e448c68447095e0ba47a480e702223c6c095843b06f10266036806b0066027407f406b8036128c06480cb013a1e0404d806d204655b404c81632b02055c2e485c1074a09f418b806b02a204c401581c312fe25441cc816507be1e8422484f882af02741d6409982c6006c8118249213600c404e8781013601b407983ad013250c42da85c114fe284c03f87550eb21e9c3ec82d103e21cbc0ab819f09c20de20abc09d075a166c1d28381013601b4337815714f209b4274838b0896297200dc4a30196027404d806d08e6006c20184790cde15dc9fe898108fa0e140b1943104fa0a1c9b28a790b36560425385c904da07cc509447988e6006c20184a3013a026c0368643178e50c453f80072c29006e251809d0912001c00d447386ee0f5c03680330807408c7a5878121de0ddc1eb80f30aca18c43a68053080643b222acbb10a89110e24883be887b11441df429b9b8e0a6c6df404980ce01221b6c6c50d7e0db4089426b84d65132208d0871ff618c484442e588f6384a12ec5f7063100d6179801fa1360f5c2088443003e0e7417c90ed218616047a580350b4d007e034909b0912426c1eb8411088643b48778559075637e4015814121e258547a5802f0b22348400f87850f161e1c2be82ed0f36047c3fd8841226e4134296843d0a660b9433c825d0dd62014239443d8702195425b86eb0dce1ba438386491ada24ac40587b9102604ac17e92a5087a507494487452515110e7a582f9074237e41cd90c300a643c46b4800728650c9e2c683270b9500d61d580352c29106e1438196882f1224366441187ae426c24482ff05e61b34b0a827f032d0bfe17982f905da0e847d1802b1bf243c48268f4b0b220bfc3c291351466100e1cd90c287eb5884b46881887db1af434085a90cba0a0a1ebd0230b6e426c7a590230742098c8764375a04609841248b0501fe54846c582f51086380417e830d1986247c6e7435586aa0fd21b8c01306e222940098c2306e30acc141962917d1060e983919f06ad05fe0c1817e82a7177c0a9435f8a46149438594e2865f068c129426983e609a2172c55f18aa100a16fc03b22e50b1e81194312bd50a762d08e2084f72fb420842798bee139c49e426d94f229fc53786910d69089619a822484230bd401541f58b8e0bd405c83ff0845055e224924f070a08141d2956d0e1611e447a8622829f055c0a741cb83f607c44c241938d261a445c8403980723a1a0b8c6af09e608b20a4c149032603e20a7c9012355)) (q (ReplayFast.packedGroup 6 0x1a410a8121047a0bd4282806c842b40cc03483eb206d040e07c903301531054179829707120e5403480a905ea040c1f682f1015a085413780bd058200cc92490d91fb6381c7718f57221657d42898fab2926431a137c04507360d9c875840b08925a340194215808a36cc68a839b24ee0d9c2a983f524920942081c2f5015210541798da5092a1144545821503de0c94583832f164902a617a80f9082a0a5c03482f301520fb400382e50dea0f6413782631b3d02a607c804b092a0efc461840324921cec460406d853601b4822900d1d6258bc78b406d9d6602a40368ead07d63a9a054d00f07d640fa036c06d201202a47f5406d81f20fac43981211fca594c17e806c80af015c2d6401b8036040a1b6c05706d9139e00d8cbe8397006c0e544cb8036132a163c01b058d0bc600d82f089cb015c3ca4171803605c21a2c01b0689133e00d84ce86b3006c1ac410f8036043a0e2c057038910fe00d843e866f006c19b44538036114a0f4c05703d10ff602b83fc85ab006c16a44db803620b20a3c01b028d12ee00d875a8253006c09444b780365042256c01b0bcd036600d80d886ff006c1bf422d803608b2253c01b113509ce00d82728947006c30444a180ae335a24fc0570f590e4602b8390878f006c1e340b7803602da24dc01b1399090e00d8242883b015c20e40a78036029a1b1c05706c5018e00d806283f3006c0fc449980361aba24bc01b10e9119e02b8466891b006cb07448b8036306a23ec0570ab911ee02b8b9c88f3006c5dd447380361282148c01b0521009e00d802688c3006c665445780ae1ea205dc0570175112e00d936a8893006c25644478036126a09bc01b026d094600d82508227015c08944438036273a21dc05711e505f602b817c884f015c650442580362f7a211c01b2535105e00d8c24881f006c3ed440b80362752201c01b179504f600d813c8803006c20743ed803631da1f1c0570dc50f4602b8c72879b006cb1943c98036302a1e2c01b15dd0f0e02b8c66876b006c4df43ab803657fa1ccc01b18dd0e5600d9408871f006caf5438b803644821c4c01b0f4505a602b8168819b006c06642078036081a1c2c01b12cd0e0600d896e86f7006c4d14375803622d21b4c01b11610c8e00d89948643006c4c5431d8036263218bc01b12e90c5600d89c885ff006c4e542e98036263a162c01b12c50aee00d89aa855b006c4bb42a38036268213dc01b136509b600d89ac84d3006c4c8424b8036275a114c01b1349089600d89648443006c4b942158036264a109c01b13ed082600d8998840b006c4ae41f3803626a20ecc01b1361075600d896c839f006c4cf418d8036270a0c1c01b140105ce00d8984823b006c4ad4119803625e208bc01b130d043600d898281db006c4ff40e5803626ba070c01b1311032e00d89fa813b006c4f9409b803625aa02fc01b00bd023e00d822d02e21abcaf482690995015e02b801b811e02743ff801a80db195c3a494568037023c17a82f30036026c065806900da125402583bf0319032e00d84a3013a001c155409b813a006c155809d094655b4047809b01c20bd4179834f0196001c0728315178214c4283845681cb023c04e84a305ea001c00d823d05e6032c0348bc1055a1c02070c01b0946023c04e833f01c20bd400380e522563742072c09d07490386047801b067e57ec89581f28037038403680330196006c2148b3c81c3032c56a84a30182032c047832501362d240708a9123921f2c3bb92f71611038603680330852006a065c385011e58ac17a84a30196026c04e87ff069e0b9c102924f08ae1c2c2c5809d2ada1b2419140cb811e026cb15809d0ffe0d3c173820500d201b41d580e12992143c23b91630195038604e80e10755032e065811c81c3128c047809b2c5602743ff834f05ce08141d6911f0dae14dc22488f50219032e0f180e501c2486c1ca40c99fde3c341328dbe811f00ac04e808f162605cc0c180c9184e04641b481cf01da102ca499179287e032c11c40c99626045c06441cf839e526ca0241839626045c246801a82e72c4c08b801b091a03246138b13023216f42d8809d06d203b48fc82a31586073a08cc6172672075424c40c98036026c036883f085216fca4a408f822e02740ec817315c6023cac085c1023203240c1911f000e4d9434181ce83070274ab6811702e616d42e0958103b21e0400d809b041210a40c1897a8413045c0b985b50b8207643c0809b00da070c0c1d33910de1a148fc83d109fa0f7a0b9c01b013601b42f241358a9e191c8f987e2822f128c09a81170426081404e924f0e16023c064886f030504d608b8205013a4c1c24c9493084a07ca08bc02b137a58ac04d8863249e1c2caaf809d063a0c840b98135022d08066bd83e91c150296052858d07d902960528422825b4ff4003405b85ce17ec326822100b501de0fb88370f8e2164405876d0f9a49d403b812c83eb07c44a584bb07ba33ba0f9c09d0755076600d809b00da036e11280da82c702bc24f4159aa3e1da400940fd87420242063c0c70bf603f41bb83de81fb17ec9af83d7018e03e487540c7818e058c07e80c71dae0ddc2fd806d17be578a07ec159018e03f40b1c0351dad056606385fb1d1600d41bb816302b20c140cfc5fb053d058e0638e8b006a01b45ef83770bf6) (q (ReplayFast.packedGroup 6 0x5446818a4080c3340c030406b85f20a7c1468289002218542c68239292e01ac0dc819d028207ac1018139094e00cc21f8ab5269a01b6167831680d7594c14f828f187a01ac103873906c501aeb2981ad14f6109c34c954480cb00cc032831715222a2439a926480cb01940e78b1d029249a2032d26905c61f2c58b825b0411016e2ff8eb8803301b402d8065003205b494186f8803301cc04885b900ca01ac2fd935f00da186400c871f080e594c56187030da901ce032806b017217ec006868c80cb01ac036805b01220e7c8ee8c2305ea019430c809508ce17eca8f8389078101ae07e806d00b64a0c03591dc80db02442fd80f100e617ec03682f500ca14041ef40738b8e17ec0db806d069e0bd4063839b000e4774203871b03ae078c4a2852b07fa0ee403c84f7092601ca03cc5c70bf606dc1cd806d069e477420380e90c320df423382dd1242127a039d10907d239ca036c5c70bf606dc0638073073647740eb852b00da00aa039c5b90b8e17ec0db86190032004c2e38327017101b628e842b088d01ae1cd809080b7019c02d861900321284074969d0bf6186400c876100b64d7c03684a1003a3124233949305e61ff405c806b012101b62fd86190032016c9af82f30c9601ac1b9839f0e561c6a02dc2f30c3200642fd935f00b601b43b0870b036e192c2dc839b064e47740f18cdb08c901b62fd935f0c32006405c871f07fe192a035c3a1073608aa02dc03f014101468868f5b1dce10dc7d7402d80d6063402d837503060da403683c7044211343e387b106121db40af81f70e5e217c349818703123d1435c821f024e01444a1802d0b06156c32b807b0ea2047c302882b05b61b74327406d80da032c0c6805b014e51b2036c18d00b6060c349820301c207c429580ed005601cc1a381ce80d7063402d81830f9a57440f880e080b70cac0c1403d87fe0c9c9d682508077092417a824d053e16a41934039855e285a01bc1fb021900a610b803b0071009616484a2801b003402d824900f1003604780a9004a00f4014800d006e016c1798297072a0bd41d6806906920d1c19d8397015e491c150824904ee12043d7806b17fe42bc21a806d100501ae034832d00d64254313878504363cbc78087931ded01ae03483d500d602f485f406b85c201ac61d40bd80d20cb40298f9f159a3d0a047c0a9004a00f401b805b052e0e5405e85c7011e491c66340bd85021da4047924724360e9a054c05b068e009401e803700b60bcc14b80c100d20c9425b82f506920cec05e839701ee0a0411180a901e606ac0838119059e045a08cc8bd059e0462083ca09128e0472079c123020e03cc0ba8199078e251c5304175858a251c52540f3949e03cc540412388f2048c0798bbc824706645da894705fd041e45e810708fe562c0d18b8d03522e2a083cbaf078e251c26d40a981520a0207bc069072e09dc25b832502460acc15a81d7115502f603483ad0b8e09dc047924710ba1e6402f40a9a48e2ff2012c0cd016600dc02d8069069202a41a3833b18d61de41038397015e1eac13a8277004902be1c783b506060e2a054c0cd01520bd41928005006e0bcc01d805b049201a4196821d0f0e44dc0348037065a016c1a480b3015e02b414b839501820c941738347067612dc05e80f7020e048e116849901e6132a083c7cf020e1c5c389866d0862110427f410780d21eac50b82770af103de059806905d502f612486292492171cb2083970c724a9c12384fd048215ec2d280bc815303340598069038200de0dd80a905e2028c1f6805b04920bcc14b8389018201a40ba82a1248e44943e787ab0e2e18041118275045e069c0de831b00d200dc7ad855f286e1e143cd80f7041e437207bc0691fbd00de19280371e063d0c07b828b1e0903de1e785590c621e7c3ce879b0fd244dc3d2883b05a217e40e591c90f961fcc07b80d728a233a420440f783962ae41db81a504a500de2ac8631064a50dc3c2878903961e6c3d382d1006e51247e940378ab250dc3c280370c620dac1e785d10a3e472439487c70f961ec43f980f728a2041c5f18b97039a399207bc0370416144c09180f708122f8c7328b96837b0fb40348235037a15647468ea10ba6508414541bd9b263a3c76a8ea3296a32a20d5caad142622f456f41a7808a06ac95e86c682eb02a402d80c1093208b41928347099612dc07940a980d24d7c02dc17505ea001c02d406d9eca3cec7838f4728de176a02dc05b082a0e9202dc17505ea01b41ca839b0152170c03285012a3e1cec02d834e815305d4179806d01520e6c2c58297078a491c43f82f5082a01a42538799034e0efc27a89e7120606f413081c190b60e0a0dec033081617dc84d8ed1070658bc87c41a780d22ffc02585f7006505d60ba8415055505d60548091024300cc0349486815302a403cc2f300f20fb403492da8207406c1e7903680f30bd403c40a99e2201b420a82f3052e0e241ca82f51a860bc409080a91b0e095408181bc824321ec4f58103834e040a054c0ad19861e1408f80a9034e3744081c571008a49dc2829653287e1fbc370871309c62062054d5fb03820bf4186817480db10541798297072a02a4081806d07da3c4417a8069042a093c11981211d6108ce81183e5046508566e08dca824341147dd82e5203e3de4210883480db) (ReplayFast.packedGroup 6 0xe2a0a4c0191129051e00c91f2827f00642e5413b80320e02098c019062904b600c8a4e8257006451a4123803229fa090c01916ed046e00c8212823300640b9411780322912089c019170903b600c80ec81cb0064072410d80322d62085c01916fd041e00c8aa481fb00645a540f78032242a079c019120d03c600c8a8081d700645d740e980322e1a04ec0190139039e00c8b7c81c7038c034903681c7039c07480e31c7a0fa481140e3a7fa038a074c0e720460fa40968e3c81cf408c1f2903281c70034070c0e301c21a5481b9023079e0fb480d40e381c2408c34a811a81c31b3406fd0470c1e106a06ac01914fa17dc53c405b80b63b9203cc07900320b2c164817280f3006403c40cb80320d1404940c78bb21b32004c019001102e60cb8271175610e4a588af4803734bc4da8af48033006400d85fb0cf9006600c801b01bd02c62ca927c812313a415f401b8c2a003400d809107421da41ff8013018e056400c8059095a30d200dc00d0c2a1da400d80d5075a006e00d809105e202c41f685af0ae204ec0658683000d006e3b480e1017201149fa8981003502e605c80910ed20ffc0f340e18ed2004c1ff87690026186ca1f80cd008a0eb206fd151033d037670d867b1dcd035e05980cc80931c741be8048819717ec41140bd89ba07d2057c3350a4102a61a184c2814f031c27340a18006105a047c1650025020e16a828680f714ec20e4073867625fa036c4290671012e9ea9300807b000c1bf403780d212ea011c1f103fe00da00ec1b50392089a00dd0470c1e065a009c003007a065c00d80230346004c19081ef078a00742fd872f00962bb40788ae701ae145c07c8253105e06141928aab02ba19dc035c45b0775012e01e8013003a0c8401182590035008e01e8022803700f400d40138586000c01e81970046006c00e872f00260824035804b088e11ca035c81d1421004e01e802303e2000c0cb872f003a006c1e2801300961f0c43295d1029e0c9426781592a85012e00181970f6e00ec9d3868f0d260b4ca9a831c802700f41e285fb01e209a406e8611079203642cd80230036068c00e86db03e2000c0cb872f040a111c24587650f8e1f2c3e1831d10b2320401d952702ba1a3c0098cdb292616342a6403d85920af42078003055a09ec1bd81d9066606fc3e587c5104a1f04427814f077600f40258a11028d012e2fd80f1035208a41d882ba807b06fc3e588250f8607c400181d90e5e17ec0f986910e961804508826d0a5e166c68d403b8db61edc2b682a7259d008e54282c3062d007657982c3039d006e57282c305d1004e4688322800718541e2801d05ea1854253803b0c2a000c0098023099a006c00e8069067e0d2c2ec829f0af212dc1d4828f08f644ac99d95fb006601b421f92cb0d4201aa01dc01b0026000c00e80690c2a00ec22e834b053e012c09e828900e500ee30a80030026008c1df8491003a1b1400d8013000601a430a8e570bc212d401d86251c5e1f84372403b80d23b82011c4950879006e006801c80270bcc00e4003803a0cfc1bb861500464da4001801304a20f5a009c0030c2a004c00e813300660bd45a48007087e129c06f806c8007004c2b8801b00061854389801d02660e8435f82f500d2588409e800705ce0a7c25c866d051211dc1df8a8300e5006e30a801d002615c43628377064a38bc369803b0b1a1bb41f18289007a454c1fa81eb094e133403d83d705960b245c983cf003501ee019843f138e01b2039c07b006500f630a802326d20ddc01e8251006900f60098571003a1afc01d858d0d8a1bb471783e307ce185417a836d00464da41bb83250d5a01cc01e83d7004a09cca36403d93ea00f2039c4fd091d00f67a590f11096120a01dc615003a004c0118d251c5e4da42b886bf05ea1b141bb86ad0a720ae40ef81d722a616c4213811307c61cf412883d7006a038c09f812b14820df427b4013803a0d2c00980230556185425386ad0066004c03494c728e617dc86481db2219008e895839b0c2a57ec090401d803a00f401186810d0e0bbc055835d04761b5443f4023810600f434086870d1200ec00e866f0c2a44ac05095fb10ee1c8439c828900e500760478023002600ec1d4837700390286a4186cf19be0a3c1e8401d80d200eca418083003a1ce449b853d072100760118b49007a1a2430a83bf0076129c09e9483002619bc015826b00661c9422781812a9e11d4008801d107d023e01e803b0a720aa40be40838076476203dc453028a01b203cc06d006501ce2538033087e2ad498a806c80c304cc1d440238076018401181330759018601d8131074500f601d86cc803b08e400e8c56807700ec1768061052e00ec1778615007601849238073227a04f42de8d03056a09143768155007a50c2039c3710ade020a035c2cf041101860308615001244f2030c615094e00ec16984b7027a01a414f828900c20b2c16483150db60d441988c9a80c312dc30a803300da185421f81a30db600cc09e82d306a21ef43db87770f86039c47e83bf00c208248e4849d08c1018630a843f021600ca01dc61500c20bec2b78681014a000c632887706ba15d407582970532004c01d821100660b3c230406185f2018414b83890022340c580406180d2185400482f9053e0a2400881410c2a01ac126806108a6)))) (q (q (ReplayFast.packedGroup 6 0x6fc06483e101fd002e039819b002e1a7c00540178b92000c03490370b7a001c0cd8047037e093406483e107d6496c06a93ad05de0292005c4270b92000c03490370b7a01cc02381bf049a594c421800b002e1912039c42700d2019c17c8a7b1a060a42031c0670b92000c2d885bd00d21c4438b869907a20a44024c29f23f21fda023c5c90006071a022d03707c2032200fc4c10389001e09a85c9027601a41cd85710742001c17c819b003e4da4039804502a6070ca178398808b0e8409a801f00e604ec1cd9369000e0be40cd85c901820a5c9fe85bb008a036c010817913f211b44bd4045827600aa00fc13b0742001c17c819b05de04d42e48069073615c40e4801f053e01141f693fd03d200ac06d835f0385007e00382f902760e840cd81c9026a09f42e48069073615c41448297052a509c0a980db0322032c081400782760e8409a827d0b9201a41cd857106ee001c14f815305120a540ba8049003e12f4aa1814d008e00d405b871d0896067409b81692b5e072c81c401f809201a414f827d052a05d41bb80db1cd2007c0e481c5092d0126034829f04fa0a540ba8063030604fc0c88049142e054445b419183b606440d381c883230bb4242835e830712f48e8814d040612fc023845906ad04fe14a828900d20ddc09f80cb003e50c4a168074819712dc0e180cb045e05640d281bb039605860a28444827f0a548119037038608bca1392c2826b15c409a81e7035a004c071413583ce0a5c09d80690ae20e840c1814702a604d422b8148826b15c41d0813b036a065c14b806902a6051c900813503c606ac071413b80d20e6c09f800d027504fe0c89023064a01a409f800d053e0a240dd81a50b3e072a09fc13f068e04fc2b88161039a06441d0819303c60acc1448297064a01a419d81d5286643bc6fc8f4b1f4600b42fa8752832715c41cd8161039a04fc29c81b1067605840c882f5064a0e842cd8007020a0a240c941b188fa12aa0c9c195096e0d843e488452046075416781b100ea092c0c988fa83ab50cc07641b1832a0b3c303802d0bee18da09fc57102c207340c883a106ee029c09f8589006a06c40f192832ad106c60e69164832315c40b081cd05ea01a41cd83a105e6001c0c841198542509a076c1190262167c07641919c2e50cc0c88f5b07d238a20c8cdd104321e343ab8f99040105862e481e682770a5414f4115820e039408a810c822f01d4167811682530b241678032823b402c1f78e40817b06dc81b409183fa024204dce110362360203ac221027617dc09480750136047405e929502b20584112412980ea026c08e84df044101d61628221023a01d40ac92d50f8a213c30f813a80eb088403a81d5025213d41628069023a0e1409d84ed10da1ddc39285f709e656241448d6f25ed04a609d85f7023a13cc0ef811d027604a42fb84f302c304ec392811d248e0a24ac482c480eb04ec21481ff023a1a8c162405383f60d943e3885910161db40b092752a4e134c057939d159e014c03a859d070e06448b341dd83ba31fa0f9c2830daa31920f5c6db0c9e07ac3df8301274d07ae0f7846283cf000c07141a782520cd40d341df80d243ca0edc673073205e40c292f113f105e661482f682cb01a402e809f0056146c0c2822f02b20cd40aa412f813e146c015812f024601a402e4123830a08bc091833502b104be22e824901c6194a088d0ed1e960dbc3c3913700ba14b202dc05b01c236da02dc06900b651cc02d85850d9a00ac29f8197013e048a02dc06900ba04bc015825f0d9a00cc04f812300d20444015825f04361e1c89b841f00b6059469986b303b60f84270416580d2044412f837729fe0f3c0b286b303b5059688790db18da11a400790fc825f0594034841f0056097c088821b0f1621043c39137157604bca7f83cf21b601640bc41658056097c03486cd032e027ca43812382460594a728154825f076c359812f0be1076e03491110c620ecc865839d216106ae00191650025067e1bb829d084a14a20add14708261c5c94f40f18712056a075c19f01e20c0c075416982d2126a05bc0b70895021e25781aa802b002c00a80870785074e33b94af0ded05a60ce84f1026d0526192824d03ae10e4192819b0282550c126803303ae34bc1388027032e2bd439286db0cee07bc0e9401b8142004c1fb8003012a02240ed841302d21284144807923fe077c99d802b004e05245d584ad059a006a0efc0892ca600ac0508069290e05220edc7ab051a08fa0ebc0f903ae076cb1f8b3d0006496a0edd63f030d075e001803300d2142202ed48700b906ae658846a803300640d540658032019206dc01901b504d600c813480bf006402f41cd80322b2a0e5c0190995072600c82c682e300640b840938032024a019c0190065070e00c8358821f006408741c1803210fa0cac019032906fe00c86c0837b006418841538032054a094c0190251015600c8054807b006401e41bb803208b20dcc019094d009600c8024816f006405b41b78032090a0dac0190bbd06b600c8ab2834f00640fc41a5803212620cfc01908f104de00c8136833b0064189418d8032142a0c4c019077d061e00c8442830b00640e140a18032028209ec0190279060e00c864682eb00647d8417380320ed20b6c0190755059600c94da82b300641c741558032) (q (ReplayFast.packedGroup 6 0xb7c3c687d7006a30ec22e845114c62ffc1ea8a471da6176c86f4035800a066c00d8053006a011c5e38047052e015c98e8159200d015e9fc849114c606f413888f0806b50e46f4401b85ce00d4034801b002500d602980690069014e00280c9007f097c0154035865a02143c68757000a37a4a1c895900fd006e0028c3b00360994015401b88ba079405f8a471b11004e21a89b907de2ffa002c0050026063c0a6818b00d202d402b4013800a004c023801b05e6002424480c7073a1a541bb802b01c200d40d38295098e109414f401b800a0bcc0028013008e0024034827f05f21b34015803f025e03c464b8336800b006c002834700d20024009805d0065001600d8325000a006c009804704ea01a414f8c130cf901460ac817302aa06ec0d2920302d901060348ecc8037002402d801300360144020898118124e0cb41804702ca038a028c01b0056004c0288203097a322401981d70872009c67a8d2e80a3004c015800900b6006c023808b012e146c01b80690746014490d805d01560612028c0130012006c023808b012e146c01b8069005601743468d17030a53940479691091900de03483912906476434d828f05220a7a00dc06f0012016c0098037012a027c6118187008a01441ce857713024da4341805303e6006a029c02300c9014601b809f010201a434640378012016c0098047012e00dc4c09383025d00de00480370026011c28d8069005601740918d16806f00240348aff27061ab40098047012e016c0288061006e014a030cc2b0b2e05f41de8667011a03bc16b4051801201a400986ad09a21e1c89b805100a7044484d40518d5a01a402983e100a1014e8568bd31f19012e25b849702f227e401081990309004e025801300a601a4015826704be40dc004811c80ab097c16482cb01d9012e025828900aa0b24165805f864a03b202ac05300d2004c187404b8026014c02a4013849204d426c805f002657ec058804b067a54d417780e080bf092409a95fb00a6136434a804106ee0f5c124839d26d2022409a829f051a0abc147805700c2017c01581e101760e34131810280c304cc26c405f84920c94256820302cd014e1248080809357ec023c06100a6000c02381f70066499c3e5805f008e07dc029800300c20124019405f952e017c019406180a601a400180bc80a7014c0e78047032e0cd40fb806123921f144278033036e03e41e6406180a6011c0cb833503ee00cc92987c5109e073c07c893f05d1014e023819700a600cc3fc87cb059e017e07c842d1939014e01982cf03ee2a5c024c0f9085a0972023c13d00ea07ec5148033037e03e42168318808b004c0349037036e018c019401d80ee007402380450149011e02f8074808b01240308045008e0d1c398802b06560a8c67a8a988093007451c8045008e0d1c3988073169d007600e8049155209ec030807b17121fe43e5875f0f8e216419a81a50e6610b41e9810916d210645bc80af2a4e2d447a540498122007600e804904da01ac030404980c2029c67a807b154e029c19a8061059e1ccc1e980530091029e03d81d9066a0114023830300560cec15140a580f601840ec8aa719ea2e22048c01d1705017e02f806080f7011402385c900c21ccc05283bb012209ec0a1887d05f20ab403d84d503461b6c45180748123024403bc01d00ed029600e8061008a011c03b87390152024413d82ad054613cc05382bb09ea0292053c4f300c217dc36c8e7b06523cfc03a40a58b9201a4293807506520d24208409180c207ec167842d01222aa42fb84c9063102460308733059e59143e5842d0992327203bc061170609b4035ccf515450186074810700ee0184095806b01fa011402383490606044a03bc061025601ac0d980fc80d701dc00e810b00d60184095872901ca07ec022804701220eec278958b028a044c0e8807b0db6068caac88a305a60c1a048c12b093a13140894077808a0cec023406b81ca01ac259810a80d70114023806b0152044a035c0610256562c1dd833501ee03cc0728077024206a40bb86a9095208340734061808a011c03080fd014a00740858107022605ac1a080a7012201aa053c045008e029400e810b020e018407e816b06821ca407281fb08b601ec1dd810f03d9029603080fd2cd600740854061808a011c17e809f00c2044c195804502ae011a030c5c9069a0184a0e827e81234b543e2884f029e043203dcb5d1536043467a837a80e70cac015401d80e6007421780e880e709ec00ec01d01ca10a42fb82ad080a0dea00ec01d085e041a00ec42b018a11b400e82cf0219007621581fd05b2011408a842b0e4e02449ac914f01a60344062935b09d600740fe82d9103e1fac410880b0bee09e4471845507f60fe437f86030bb611c43e887d90ace45043f287fb0eb219c442383b700fa4ec406184b0808b092402240499542106454e4045808a0124031c42d014d017e51c8cf5140901160248047002603a4034903701c6041c96a80c509e61f2c8c8900307b6016400680448093004c0728069206e17dc13d4047802601a481b80330bee2bca00bc29700d2001c6098e568017002400b806305f2340c9d6800b05f217240018069000e0bb403d83f3084a108c02f80ad2285002e2e480030b6216f4034800b0091005e2e4800300d240dc003819b008e) (ReplayFast.packedGroup 6 0x634192859b004e008c1b087c30f921edc422802b006e00cc00f806100e6017430084490512003c31f4037847a023c01681b900f20b2c16485930dce04c42f98352805b013c02681a1008500ae0028007067a2492013d28304062d843fa402587aa00b2002c005008a001402f9383004e0094015806909f62bfc023966f018e1a0400a8039006e01642808064806f001401384fb008e59bc04b808b006e009201cc4b700d20a7c144803900aa01ac041808101120584037405f8056001417a8349000636da022c2f318f900ae002802b2706009c36684fb008e59bc04b898080570d240018054804f001402286cd05f2001426a804503ae4e140154005800a0c9402f802700aa01dc0334027800a017c013805500d60cd4033405f800a01a402f805500da00141928911014201de17c808480db0014034802700bf01540248077290e0612024c047066204f2013c055000a0c940348911014204a41ad8333004e03640b5840123fe0ba410486db00d90016002802a804b09fc0244005801a01a400a8069053e0a2402a8025000a521c331805f182603ec2e68034804b0114015400f801e51c40124045801a24440348055053e0a24a43812900bd007e1508044803b007c00e40018002067a047c001046d00e601c801c80630004018408d81320072044c2a10395021e150810e810b00042c24083854206ea040c2a1034901fe467801c80fb0004149407b8002219a03bd4d3003901ce99d801c80e30a840b9406f854205b2035c2a102b1019e150815480cb000479b4063942e0072030c2b900390176159801c80b7000478f405780023c3202ac0011e21014e0008f3480a30004795404f80023a12026c0011e11010e0008d98807f000478c40358002368a017c0011e0900b60008f42805300047ae401b81de007200cc22f0039005e00090531dd23a6c79e401580023d6a002ce29000301a40008029008e005402280051176005c14b83950035005e0008015000a006414f8029008e066c0a680670282550c0058017008a1634158816f18ae02e40154029802a001409c401980320be40008015006a006200dc0010036056a00cc0150002006401f803308be17dc2004019802a1b3402940158032000400a8047067a070417a8001025203e40018079005a07c40db86a680330054006829f0512015200ac00d07b5003e0dc80790b3e0702000c069001e00141438007002a000400c8425120500660078005050e002c003827d000200ac25e804b045e072470583e11bd1005603480188027053425f8203002a1bea000c06900020be40268013005e0004007824900360014014801900860a5c06680d7072a058c2e090af086a0f2c22e94192b86140431d82b7050a0d5a026c013000a0e92017c013005e0924a9687850f36000400c8043052e013415080cd01ae028ca24880707aa3f4a026c00f000a006413e82870b1a0a5c00080430182004c01782492a5a1e343eb85650282006c00e80d7072a170412382b7087603c425b831f08ba05741bc9007034a06ec0e58171034620bc152934c8033003c002828704fa0a7c00c822f04620a34272800b0096020a00cc29f00260c12000c02f001e092400d800505f608643c687670eae0064602801300fa0134000845d090e197c143966f0c41013677380198032003c002819b00a201d42b2802f049208643c687570ece01f4026804f00e200040f780c509de20bc0d1812d19ea294a028c181005500a60078005050d006600c83e11dad00667628013801e00140038286801f0bcc17a82490032004c007806917fe10d200cc01300d2003c857401385e6003417a82490032003c0348012803300640078069215a396413b83dd053e304c84a401985ea0924002800f005254b43c487a7067601a42cd82810026166c4ac9007081a0a845fe400f85e6003c034805d001e006400280071c110066006824906161e1408f800f000e0014140822306760d1c1a4832500360bd402b8631020a12dc00c80eb051203b403084cd1b1e014423b8b551c06016c7068dd323e221840d780f502be2152028c4b7012601440a286f703a60772030c00500c2026c37580c51af901866b883f11b21015e0028dc4801f003402b806900c240dc031865b05ea092401782190f0a1fec003800500d2003c03280fb1a62444487f84d7010e0e4a032c0691ced015e17a806900c2092401782190f1a1d9c00d806300ca41448889109024e015a032c06900c239da031c0691dce01860308063000e0cec1a483251cea03ec082802d051217dc076406180c20bd4124802f04321e1408f8007000a0a04111833b068e0d240348325003601940718631020a0064075828901da03ec42b8e47113e516c06e4065899a092401782190f121e9c00380050502088c1bb833b068e0d2419283af020a12dca1382a101c618c42068019018a04040ca835506c101860038061220e018400383f11ce9018e003903480c3001403080e30c62041414486a500bd01860718631000e0014140822306760d1c1a4801909e603aa02ec0051c15016e0028d7a80af11bc0a5401b80ae006c003800505ce0bb4307819b008d00d6002803480af006c00380051931014e00280de806b066c01a401b85da0bbc00d4035800a011c126860f0ade002c0a3401b80360034034832d000a))) (q (ReplayFast.packedGroup 4 0xc005804b00d2015414f8005000201242e08003000e007408c8e56801f001400682f900aa000c0059543001e004c0088087005100460028003001a015400380690022023425080b3002a00940294013800600140058055001a0be42c6800f029a550c008814100d20a7c40a828900fe004c0378083011202040118444801f550c01e80288003000c0068005000e01a4000805a801b0014001800b000e0154006856f033601ec09e806b094a09f400c8117001e4ffc03e81bc801f1a4c03a84b7000a15bc001800b000e01a422e868300c6033c00d800f13f206140bc802104ae1c9430381ea801f3ae4028805b024a4d3a006c0050006001c006827d097a0bec03d8031037a01ac248801927f100360cd807b0279000e002800905e601a4002800705ea000c173801706760d1c25b85c9064a0034033808100e2020c0448693032a0d8401d87c2801b0014003800304ee01cc00680408007003c001800505ea001c03482e7002d003e0078047096e001417a800700620c9403482e7032a0d843e588250f82005c09e80a1037201e416582c9119a046c0c48495092210cc51684f50139005e81b8057005a00fa007c17b000a0bd4003803100d20cb41738017001e062481b802d00ad003e00282f5000e05ec0188069065a0b9c00b81952506) (q (ReplayFast.packedGroup 1 0x9f49038148800f002c00382970182001402a800100921704001801d00d6020c04481a3006a00bc152817e8017000400280030016012a003c001000a) (ReplayFast.packedGroup 0 0x14004800d00060bb40038001001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37344 : (runProg 6 (evenMask 217) (s37344,get4 s37344 0) p37344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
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
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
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
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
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
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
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
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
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
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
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
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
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
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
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
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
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
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s37344 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3704,(R Z7511 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z789 79),(R Z4903 u126 126),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1989,Z5855,Z1989,Z1989⟩,⟨Z2806,(R Z6868 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R Z167 u36 36),(R Z3927 u93 93),(R (R Z7679 u44 44) u108 108),(R Z167 u36 36)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5055 u126 126),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2172,Z6138,Z2172,Z2172⟩,⟨(R u90 Z2995 90),Z7034,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z372,Z4342,(R (R Z7836 u44 44) u108 108),Z372⟩,⟨Z1344,Z5245,Z1344,Z1344⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R Z6476 u44 44) u108 108),(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3239 63),(R Z7192 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z579,(R Z4762 u78 78),Z579,Z579⟩,⟨Z1765,Z5504,Z1765,Z1765⟩,⟨(R u49 Z2597 49),Z6730,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,(R (R Z7338 u44 44) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,(R (R Z7546 u88 88) u104 104),(R u65 Z30 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4931,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u38 Z2034 38),Z5903,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z2849 127),(R Z6905 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z188,Z4022,(R Z7752 u104 104),Z188⟩,⟨Z1129,(R Z5096 u78 78),Z1129,Z1129⟩,⟨Z2229,(R Z6210 u82 82),Z2229,Z2229⟩,⟨(R u127 Z3056 127),(R (R Z7077 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z406,(R Z4482 u93 93),Z406,Z406⟩,⟨Z1392,Z5295,Z1392,Z1392⟩,⟨Z2496,Z6570,Z2496,Z2496⟩,⟨Z3264,(R Z7230 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z618,Z4800,Z618,Z618⟩,⟨(R u100 Z1860 100),Z5638,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2665,(R (R Z6757 u82 82) u104 104),Z2665,Z2665⟩,⟨Z3525,Z7375,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R Z7564 u88 88),(R u65 Z65 65)⟩,⟨Z965,Z4986,Z965,Z965⟩,⟨Z2112,Z6006,Z2112,Z2112⟩,⟨Z2885,(R Z6956 u88 88),Z2885,Z2885⟩⟩,⟨⟨Z247,Z4090,Z7774,Z247⟩,⟨Z1189,(R Z5173 u78 78),Z1189,Z1189⟩,⟨Z2339,Z6287,Z2339,Z2339⟩,⟨Z3108,(R Z7130 u104 104),Z3108,Z3108⟩⟩,⟨⟨Z459,Z4662,Z459,Z459⟩,⟨Z1428,(R Z5311 u126 126),Z1428,Z1428⟩,⟨(R u113 Z2530 113),(R (R (R Z6634 u44 44) u104 104) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,(R (R Z7265 u82 82) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z727 15),Z4836,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1918 u102 102),Z5818,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u100 Z2689 100),(R Z6798 u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3613,(R Z7427 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,Z7651,(R u65 Z118 65)⟩,⟨Z982,(R Z5035 u126 126),Z982,Z982⟩,⟨Z2142,Z6066,Z2142,Z2142⟩,⟨(R u113 Z2947 113),(R Z7009 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4194,Z7813,(R u79 Z331 79)⟩,⟨(R u90 Z1271 90),(R (R Z5192 u78 78) u126 126),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u38 Z2359 38),(R Z6386 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3162 127),Z7162,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4738,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 (R (R Z1629 u30 30) u31 31) 32),Z5483,(R u32 (R (R Z1629 u30 30) u31 31) 32),(R u32 (R (R Z1629 u30 30) u31 31) 32)⟩,⟨(R u49 Z2546 49),(R (R Z6684 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3399,(R Z7290 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z749 79),Z4886,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1936 38),(R Z5834 u126 126),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2738 113),Z6828,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3647,Z7486,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R Z7527 u88 88),(R u1 Z18 1)⟩,⟨Z811,(R Z4913 u78 78),Z811,Z811⟩,⟨Z2002,(R Z5859 u126 126),Z2002,Z2002⟩,⟨(R u63 Z2815 63),(R (R Z6875 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u100 Z176 100),Z3981,Z7683,(R u100 Z176 100)⟩,⟨Z1023,(R Z5065 u78 78),Z1023,Z1023⟩,⟨Z2182,(R (R Z6151 u44 44) u108 108),Z2182,Z2182⟩,⟨(R u90 Z3007 90),(R Z7045 u82 82),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z376,Z4358,(R (R Z7844 u44 44) u108 108),Z376⟩,⟨(R Z1364 u31 31),(R Z5254 u93 93),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6534,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),(R (R Z7202 u82 82) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4767 u78 78) u126 126),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1789 u36 36),(R Z5508 u126 126),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2622 113),Z6738,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3491,(R Z7355 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3764,(R (R Z7550 u88 88) u104 104),Z35⟩,⟨Z937,(R Z4936 u126 126),Z937,Z937⟩,⟨(R u38 Z2044 38),Z5939,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2859,(R (R (R Z6912 u44 44) u82 82) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z206 1),Z4038,Z7758,(R u1 Z206 1)⟩,⟨Z1148,(R (R Z5101 u78 78) u126 126),Z1148,Z1148⟩,⟨(R Z2238 u108 108),(R Z6218 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3063 127),(R (R Z7088 u88 88) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4510 u93 93) u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1400 32),Z5299,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2504 u104 104),(R (R Z6584 u44 44) u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7235 u82 82),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4807,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5643,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R Z2672 u36 36),(R Z6762 u82 82),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3553,Z7387,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3831,(R (R Z7592 u44 44) u108 108),(R Z87 u82 82)⟩,⟨Z970,(R Z4990 u126 126),Z970,Z970⟩,⟨Z2119,Z6018,Z2119,Z2119⟩,⟨(R Z2907 u88 88),Z6972,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4122 u78 78),(R (R Z7789 u44 44) u108 108),(R u86 Z276 86)⟩,⟨(R u32 Z1199 32),(R (R Z5177 u78 78) u126 126),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2345,(R (R Z6330 u44 44) u108 108),Z2345,Z2345⟩,⟨Z3119,Z7134,Z3119,Z3119⟩⟩,⟨⟨(R Z483 u26 26),(R Z4690 u126 126),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1435 90),Z5439,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2534 113),(R (R Z6655 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,(R (R Z7272 u82 82) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z732 15),(R Z4846 u93 93),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1923,(R Z5822 u126 126),Z1923,Z1923⟩,⟨(R u100 Z2693 100),(R Z6803 u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3617,(R Z7446 u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R Z7660 u104 104),(R u65 Z129 65)⟩,⟨Z986,Z5040,Z986,Z986⟩,⟨Z2146,(R (R Z6083 u44 44) u108 108),Z2146,Z2146⟩,⟨(R u113 Z2956 113),(R (R (R Z7017 u44 44) u104 104) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4222,(R Z7821 u104 104),(R u79 Z341 79)⟩,⟨(R u90 Z1317 90),Z5215,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u38 Z2363 38),(R Z6398 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3188,(R (R Z7166 u44 44) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z543 79),Z4745,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5487 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2550 49),Z6695,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3420,(R Z7307 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z757 79),Z4890,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1940 38),Z5839,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2745 113),(R (R Z6843 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3668,(R (R (R Z7496 u44 44) u88 88) u108 108),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R (R Z7532 u88 88) u104 104),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4917 u78 78),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2022,Z5863,Z2022,Z2022⟩,⟨(R u63 Z2826 63),Z6880,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u100 Z180 100),Z3990,Z7739,(R u100 Z180 100)⟩,⟨(R u86 Z1059 86),(R Z5069 u78 78),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2186 u108 108),Z6163,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3024 63),(R Z7054 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z380,Z4364,(R (R Z7848 u44 44) u108 108),Z380⟩,⟨Z1371,Z5285,Z1371,Z1371⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6550 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z605,Z4776,Z605,Z605⟩,⟨(R u100 Z1799 100),Z5626,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2633 113),Z6744,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3498,Z7360,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R Z7554 u88 88),(R u1 Z39 1)⟩,⟨Z949,Z4959,Z949,Z949⟩,⟨(R Z2055 u36 36),Z5970,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2872,(R Z6925 u104 104),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z226 65),(R Z4045 u126 126),(R (R Z7762 u44 44) u108 108),(R u65 Z226 65)⟩,⟨Z1168,(R Z5165 u78 78),Z1168,Z1168⟩,⟨Z2318,(R Z6230 u82 82),Z2318,Z2318⟩,⟨Z3080,(R Z7093 u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z440 65),Z4634,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 Z1411 32),Z5303,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u49 Z2514 49),Z6607,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3272 63),(R Z7249 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z689,Z4811,Z689,Z689⟩,⟨(R u38 Z1873 38),(R Z5652 u126 126),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u100 Z2681 100),Z6771,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3575,(R (R Z7391 u44 44) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3848,(R (R Z7625 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z974,(R Z5000 u93 93),Z974,Z974⟩,⟨Z2128,Z6031,Z2128,Z2128⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z6977 u44 44) u108 108),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4138 u78 78),(R Z7799 u104 104),(R u15 Z302 15)⟩,⟨(R Z1205 u22 22),(R Z5181 u78 78),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u38 Z2350 38),(R Z6362 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3123 u108 108),(R Z7145 u104 104),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u90 Z495 90),Z4714,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z5446 u93 93),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u113 Z2538 113),(R (R Z6674 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3351,(R (R Z7276 u82 82) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4878,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u38 Z1928 38),Z5826,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2706 49),Z6812,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3632,(R (R Z7456 u44 44) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z146,Z3880,(R (R (R Z7668 u44 44) u104 104) u108 108),Z146⟩,⟨Z990,Z5045,Z990,Z990⟩,⟨Z2156,Z6091,Z2156,Z2156⟩,⟨Z2966,(R (R Z7022 u44 44) u108 108),Z2966,Z2966⟩⟩,⟨⟨Z349,Z4242,(R (R (R Z7826 u44 44) u104 104) u108 108),Z349⟩,⟨(R u90 Z1324 90),Z5220,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2367,(R (R Z6430 u44 44) u108 108),Z2367,Z2367⟩,⟨(R Z3200 u30 30),Z7171,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z551 79),Z4749,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5492,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2570 113),Z6713,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3451,(R (R Z7313 u88 88) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4894,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u38 Z1944 38),Z5843,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u38 Z2756 38),Z6847,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3684,(R Z7503 u88 88),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R (R Z7539 u88 88) u104 104),(R u65 Z26 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4922,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z2028 u104 104),Z5869,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2840 127),Z6891,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z184,(R Z4002 u93 93),Z7746,Z184⟩,⟨(R u94 (R u86 Z1111 86) 94),(R Z5089 u78 78),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨Z2204,(R Z6182 u82 82),Z2204,Z2204⟩,⟨(R u127 Z3045 127),Z7066,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4446,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1382,Z5289,Z1382,Z1382⟩,⟨(R Z2476 u44 44),Z6559,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3259 127),(R (R Z7214 u82 82) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4780,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1817,Z5630,Z1817,Z1817⟩,⟨Z2645,(R (R Z6750 u82 82) u88 88),Z2645,Z2645⟩,⟨Z3510,(R (R Z7365 u44 44) u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R (R (R Z7560 u44 44) u88 88) u108 108),(R u1 Z44 1)⟩,⟨Z960,(R Z4965 u126 126),Z960,Z960⟩,⟨Z2107,Z5991,Z2107,Z2107⟩,⟨Z2881,(R Z6949 u88 88),Z2881,Z2881⟩⟩,⟨⟨(R u65 Z237 65),(R Z4050 u78 78),Z7766,(R u65 Z237 65)⟩,⟨(R Z1180 u88 88),(R Z5169 u78 78),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2328,(R (R Z6274 u44 44) u108 108),Z2328,Z2328⟩,⟨(R Z3094 u44 44),(R (R Z7113 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4646 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1418 u26 26),Z5307,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2526 113),Z6615,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3296 127),(R Z7254 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4831,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1911,(R Z5690 u93 93),Z1911,Z1911⟩,⟨(R u100 Z2685 100),(R (R Z6788 u44 44) u108 108),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3591,(R Z7407 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,Z7646,(R u1 Z104 1)⟩,⟨Z978,Z5031,Z978,Z978⟩,⟨Z2134,Z6050,Z2134,Z2134⟩,⟨(R u49 Z2932 49),(R (R Z6996 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4166 u78 78),(R (R Z7808 u44 44) u108 108),(R u15 Z315 15)⟩,⟨(R Z1259 u26 26),(R Z5187 u78 78),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2354,(R Z6378 u88 88),Z2354,Z2354⟩,⟨(R u63 Z3127 63),(R Z7154 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4730 u126 126),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5451 u93 93),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2542 49),(R (R Z6679 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3359,(R (R (R Z7284 u44 44) u82 82) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z745 79),(R Z4882 u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1932 38),Z5830,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2727 113),(R (R Z6824 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3641,(R Z7472 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z162,Z3885,(R Z7672 u104 104),Z162⟩,⟨Z1006,Z5051,Z1006,Z1006⟩,⟨Z2168,Z6123,Z2168,Z2168⟩,⟨(R Z2987 u26 26),(R (R Z7030 u44 44) u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z360,Z4318,(R Z7832 u104 104),Z360⟩,⟨(R u94 (R u90 Z1333 90) 94),Z5240,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R (R Z2396 u78 78) u102 102),Z6454,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u63 Z3234 63),(R (R Z7181 u82 82) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z562,(R Z4755 u78 78),Z562,Z562⟩,⟨(R Z1736 u36 36),(R Z5498 u126 126),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2593 u82 82),(R Z6724 u104 104),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3458,(R Z7318 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z765 15),Z4899,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1948 38),(R Z5851 u126 126),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R Z2775 u22 22),(R (R (R Z6864 u44 44) u104 104) u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3694,(R (R (R Z7507 u44 44) u88 88) u108 108),Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3706,(R Z7523 u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z791 79),(R Z4904 u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1990,(R Z5856 u126 126),Z1990,Z1990⟩,⟨(R u63 Z2808 63),(R (R Z6869 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z172,Z3974,(R (R Z7680 u44 44) u108 108),Z172⟩,⟨(R Z1020 u82 82),(R Z5056 u126 126),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2179,Z6139,Z2179,Z2179⟩,⟨(R u90 Z3001 90),(R Z7037 u82 82),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z373,Z4346,Z7839,Z373⟩,⟨Z1345,(R Z5246 u126 126),Z1345,Z1345⟩,⟨Z2401,Z6479,Z2401,Z2401⟩,⟨(R u63 Z3242 63),(R Z7194 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z582,(R Z4764 u78 78),Z582,Z582⟩,⟨(R Z1786 u36 36),(R Z5505 u126 126),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2598 49),(R Z6731 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3467,Z7340,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),(R u65 Z31 65)⟩,⟨Z917,Z4933,Z917,Z917⟩,⟨Z2038,Z5907,Z2038,Z2038⟩,⟨(R u127 Z2850 127),(R Z6907 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z194,Z4024,(R Z7753 u104 104),Z194⟩,⟨Z1130,(R Z5098 u78 78),Z1130,Z1130⟩,⟨Z2230,(R Z6211 u82 82),Z2230,Z2230⟩,⟨(R u127 Z3057 127),Z7080,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4490 u93 93),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1393,Z5296,Z1393,Z1393⟩,⟨(R (R Z2501 u104 104) u108 108),Z6578,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3265 63),(R (R Z7231 u82 82) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4801 u93 93),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z5639,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨Z2669,(R (R (R Z6759 u44 44) u82 82) u108 108),Z2669,Z2669⟩,⟨Z3536,(R (R (R Z7378 u44 44) u104 104) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R Z7565 u88 88),(R u65 Z66 65)⟩,⟨Z966,Z4987,Z966,Z966⟩,⟨Z2113,(R (R Z6010 u44 44) u108 108),Z2113,Z2113⟩,⟨Z2886,(R Z6957 u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u38 Z256 38),Z4106,(R (R (R Z7777 u44 44) u104 104) u108 108),(R u38 Z256 38)⟩,⟨(R u32 Z1190 32),(R Z5174 u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2342,(R Z6294 u88 88),Z2342,Z2342⟩,⟨Z3112,Z7131,Z3112,Z3112⟩⟩,⟨⟨Z470,Z4678,Z470,Z470⟩,⟨Z1429,(R Z5312 u126 126),Z1429,Z1429⟩,⟨(R u113 Z2531 113),(R (R (R Z6635 u44 44) u104 104) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,(R (R (R Z7267 u44 44) u82 82) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z728 15),(R Z4837 u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1919 u102 102),Z5819,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u100 Z2690 100),(R (R Z6799 u88 88) u104 104),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3614,(R (R Z7429 u44 44) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R Z7653 u104 104),(R u65 Z126 65)⟩,⟨Z983,Z5036,Z983,Z983⟩,⟨Z2143,Z6070,Z2143,Z2143⟩,⟨(R u113 Z2952 113),(R (R Z7011 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4196,Z7815,(R u79 Z334 79)⟩,⟨Z1277,Z5209,Z1277,Z1277⟩,⟨Z2360,(R Z6387 u88 88),Z2360,Z2360⟩,⟨(R u127 Z3164 127),(R (R Z7163 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4739 u93 93),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u32 (R (R Z1630 u30 30) u31 31) 32),Z5484,(R u32 (R (R Z1630 u30 30) u31 31) 32),(R u32 (R (R Z1630 u30 30) u31 31) 32)⟩,⟨(R u49 Z2547 49),(R (R Z6686 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3413,(R Z7291 u82 82),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z751 79),Z4887,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1937 38),Z5835,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2739 113),Z6840,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3649,(R Z7489 u88 88),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R Z7528 u88 88),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4914 u78 78),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2015,Z5860,Z2015,Z2015⟩,⟨(R u63 Z2820 63),(R (R Z6876 u44 44) u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u100 Z177 100),Z3982,Z7685,(R u100 Z177 100)⟩,⟨(R Z1046 u22 22),(R Z5066 u78 78),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2183 u108 108),Z6155,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u90 Z3011 90),(R (R Z7046 u82 82) u104 104),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z377,Z4359,(R (R Z7845 u44 44) u108 108),Z377⟩,⟨(R Z1366 u31 31),(R Z5255 u93 93),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6538,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z7203 u82 82) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z593,Z4769,Z593,Z593⟩,⟨(R u100 Z1796 100),(R Z5591 u93 93),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2623 113),(R Z6741 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3493,Z7356,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R (R Z7551 u88 88) u104 104),(R u1 Z36 1)⟩,⟨Z940,Z4953,Z940,Z940⟩,⟨(R u38 Z2045 38),Z5947,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2860,(R Z6915 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z213 1),Z4040,(R (R Z7759 u44 44) u108 108),(R u1 Z213 1)⟩,⟨(R Z1154 u31 31),(R Z5120 u78 78),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2240 u108 108),(R Z6219 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3068,(R (R (R Z7090 u44 44) u88 88) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z426 1),Z4622,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1401 32),Z5300,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6594,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3269 63),(R Z7236 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4808,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5648,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R Z2673 u36 36),(R Z6763 u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3560,(R (R Z7388 u44 44) u108 108),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z88,Z3832,(R Z7612 u104 104),Z88⟩,⟨Z971,(R Z4994 u93 93),Z971,Z971⟩,⟨Z2121,Z6022,Z2121,Z2121⟩,⟨(R (R Z2908 u88 88) u104 104),Z6973,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4124 u78 78),(R (R Z7790 u44 44) u108 108),(R u86 Z285 86)⟩,⟨(R u32 Z1200 32),(R Z5178 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2347,(R (R Z6331 u44 44) u108 108),Z2347,Z2347⟩,⟨(R Z3120 u108 108),Z7135,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z484 u26 26),Z4694,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1436 90),Z5440,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2535 113),Z6662,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,(R (R (R (R Z7273 u44 44) u82 82) u104 104) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z734 15),(R Z4847 u93 93),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1925 38),Z5823,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2695,(R Z6804 u88 88),Z2695,Z2695⟩,⟨Z3618,(R (R Z7448 u44 44) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3877,(R (R Z7662 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z987,Z5042,Z987,Z987⟩,⟨Z2153,(R (R Z6084 u44 44) u108 108),Z2153,Z2153⟩,⟨(R u113 Z2958 113),(R Z7018 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4224,(R (R (R Z7823 u44 44) u104 104) u108 108),(R u79 Z343 79)⟩,⟨(R u90 Z1318 90),Z5216,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2364,Z6410,Z2364,Z2364⟩,⟨Z3194,Z7167,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z544 79),Z4746,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5488,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2551 49),Z6703,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3432,(R Z7308 u88 88),Z3432,Z3432⟩⟩,⟨⟨Z758,Z4891,Z758,Z758⟩,⟨(R u38 Z1941 38),Z5840,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2750,Z6844,Z2750,Z2750⟩,⟨Z3672,(R Z7497 u88 88),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R Z7533 u88 88),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4918 u78 78),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2024 u104 104),Z5864,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2829,Z6881,Z2829,Z2829⟩⟩,⟨⟨Z181,Z3992,(R Z7741 u104 104),Z181⟩,⟨Z1065,(R Z5070 u78 78),Z1065,Z1065⟩,⟨Z2187,(R Z6174 u82 82),Z2187,Z2187⟩,⟨(R u63 Z3025 63),Z7058,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z390,(R Z4366 u126 126),Z7849,Z390⟩,⟨Z1375,Z5286,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6551 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z7211 u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z608,Z4777,Z608,Z608⟩,⟨(R u100 Z1800 100),Z5627,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2634 113),Z6746,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3500,Z7361,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u1 Z40 1)⟩,⟨Z950,Z4962,Z950,Z950⟩,⟨Z2083,Z5978,Z2083,Z2083⟩,⟨Z2875,Z6930,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z227 65),(R Z4046 u126 126),Z7763,(R u65 Z227 65)⟩,⟨(R Z1176 u88 88),(R Z5166 u78 78),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2319,Z6247,Z2319,Z2319⟩,⟨Z3086,(R Z7094 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z441 65),Z4636,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1412 32),Z5304,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u49 Z2515 49),(R (R Z6610 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z7250 u82 82) u104 104),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4812 u126 126),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u38 Z1874 38),(R Z5683 u93 93),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2682,(R (R Z6774 u44 44) u108 108),Z2682,Z2682⟩,⟨Z3579,Z7395,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R (R Z7626 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z975,(R (R Z5001 u93 93) u126 126),Z975,Z975⟩,⟨Z2130,(R Z6034 u82 82),Z2130,Z2130⟩,⟨Z2912,Z6978,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4142 u78 78) u93 93),(R Z7800 u104 104),(R u15 Z305 15)⟩,⟨Z1235,(R (R Z5182 u78 78) u126 126),Z1235,Z1235⟩,⟨Z2351,(R Z6370 u88 88),Z2351,Z2351⟩,⟨Z3124,(R (R Z7147 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u90 Z499 90),(R Z4718 u126 126),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5447 u93 93),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u113 Z2539 113),(R (R Z6675 u44 44) u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3352,(R (R Z7277 u82 82) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z742 79),Z4879,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1929 38),(R Z5827 u126 126),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2707 49),(R (R Z6813 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3633,(R (R Z7463 u44 44) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z147,Z3881,(R Z7669 u104 104),Z147⟩,⟨Z992,(R Z5046 u126 126),Z992,Z992⟩,⟨(R Z2158 u44 44),Z6095,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2968,(R (R Z7027 u44 44) u108 108),Z2968,Z2968⟩⟩,⟨⟨Z353,Z4246,(R Z7828 u104 104),Z353⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5221 u126 126),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u38 Z2368 38),Z6435,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3201 u30 30),(R (R Z7174 u82 82) u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4750 u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5493 u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2572 113),(R Z6714 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3452,(R (R (R Z7315 u44 44) u88 88) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z762 15),Z4895,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1945 38),Z5847,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u38 Z2761 38),(R Z6856 u104 104),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3686,(R Z7504 u88 88),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R (R (R Z7541 u44 44) u88 88) u108 108),(R u65 Z27 65)⟩,⟨(R (R Z886 u22 22) u26 26),Z4924,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2029,(R Z5870 u126 126),Z2029,Z2029⟩,⟨(R u127 Z2841 127),(R (R Z6896 u44 44) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u100 Z185 100),(R Z4004 u93 93),(R (R (R Z7749 u44 44) u104 104) u108 108),(R u100 Z185 100)⟩,⟨(R u86 Z1112 86),(R (R Z5090 u78 78) u93 93),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2210 u44 44),(R Z6194 u82 82),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3049 127),Z7067,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4454,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1388,Z5290,Z1388,Z1388⟩,⟨(R Z2477 u44 44),Z6562,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3260 127),(R (R Z7220 u82 82) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z615 u108 108),Z4781,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u100 Z1847 100),Z5635,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2647,(R Z6752 u82 82),Z2647,Z2647⟩,⟨Z3517,Z7368,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3810,(R Z7561 u88 88),(R u1 Z45 1)⟩,⟨Z961,(R Z4979 u93 93),Z961,Z961⟩,⟨Z2108,Z5994,Z2108,Z2108⟩,⟨Z2882,(R (R Z6952 u88 88) u104 104),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z238 65),Z4054,Z7767,(R u65 Z238 65)⟩,⟨Z1181,(R Z5170 u78 78),Z1181,Z1181⟩,⟨Z2329,(R (R Z6275 u44 44) u108 108),Z2329,Z2329⟩,⟨(R Z3096 u44 44),Z7117,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4648 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1422 90),Z5308,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2527 113),Z6619,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3298 127),(R Z7255 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4832,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1912,(R Z5694 u93 93),Z1912,Z1912⟩,⟨Z2686,(R Z6793 u88 88),Z2686,Z2686⟩,⟨Z3593,(R Z7409 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R (R Z7647 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z979,Z5032,Z979,Z979⟩,⟨Z2135,Z6055,Z2135,Z2135⟩,⟨(R u113 Z2940 113),Z6997,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4174 u78 78),(R (R Z7809 u44 44) u108 108),(R u15 Z318 15)⟩,⟨(R Z1260 u26 26),(R Z5188 u78 78),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u38 Z2356 38),(R Z6379 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3128 63),(R Z7156 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4733 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u32 Z1623 32),(R Z5452 u93 93),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u49 Z2543 49),(R (R Z6680 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3392,(R (R (R Z7285 u44 44) u82 82) u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z746 79),Z4883,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1933 38),(R Z5831 u126 126),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2731 113),Z6825,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3642,(R (R Z7479 u44 44) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3886,(R (R Z7673 u44 44) u108 108),(R Z164 u36 36)⟩,⟨Z1016,Z5052,Z1016,Z1016⟩,⟨Z2169,Z6130,Z2169,Z2169⟩,⟨(R Z2989 u26 26),Z7031,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z365,(R Z4322 u93 93),(R (R Z7833 u44 44) u108 108),Z365⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5241,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R (R Z2397 u78 78) u126 126),Z6455,(R (R Z2397 u78 78) u126 126),(R (R Z2397 u78 78) u126 126)⟩,⟨(R u63 Z3235 63),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z565,(R (R Z4756 u78 78) u93 93),Z565,Z565⟩,⟨(R u100 Z1752 100),Z5499,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2594,(R (R Z6726 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3460,(R Z7319 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4900 u126 126),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u38 Z1950 38),(R Z5852 u126 126),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u86 Z2783 86),(R Z6865 u104 104),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3697,(R Z7508 u88 88),Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3707,(R (R Z7524 u88 88) u104 104),(R u1 Z8 1)⟩,⟨(R u79 Z793 79),(R Z4906 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1999,Z5857,Z1999,Z1999⟩,⟨(R u63 Z2811 63),Z6873,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u100 Z174 100),(R Z3978 u78 78),(R (R Z7681 u44 44) u108 108),(R u100 Z174 100)⟩,⟨(R Z1021 u88 88),(R Z5058 u78 78),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2180,Z6147,Z2180,Z2180⟩,⟨Z3005,(R (R Z7039 u82 82) u88 88),Z3005,Z3005⟩⟩,⟨⟨Z374,Z4354,Z7841,Z374⟩,⟨Z1355,(R Z5250 u93 93),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6486,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3244 63),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z586,(R Z4765 u78 78),Z586,Z586⟩,⟨(R Z1787 u36 36),Z5506,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2610 49),Z6732,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3488,Z7341,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R (R Z7548 u88 88) u104 104),(R u65 Z32 65)⟩,⟨Z922,Z4934,Z922,Z922⟩,⟨Z2039,Z5915,Z2039,Z2039⟩,⟨(R u127 Z2852 127),(R Z6909 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4030,(R (R Z7754 u44 44) u108 108),(R u1 Z200 1)⟩,⟨Z1132,(R Z5099 u78 78),Z1132,Z1132⟩,⟨(R Z2236 u108 108),(R (R (R Z6214 u44 44) u82 82) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3061 127),(R Z7083 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4498 u93 93),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1394,(R Z5297 u126 126),Z1394,Z1394⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z6582 u44 44) u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3266 63),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4805,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5640,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R Z2670 u36 36),(R Z6760 u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3546,(R Z7380 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,(R Z7566 u88 88),(R u65 Z68 65)⟩,⟨Z967,Z4988,Z967,Z967⟩,⟨Z2115,(R (R Z6011 u44 44) u108 108),Z2115,Z2115⟩,⟨Z2896,(R Z6958 u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u38 Z262 38),Z4110,(R Z7780 u104 104),(R u38 Z262 38)⟩,⟨(R u32 Z1191 32),(R Z5175 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2343,Z6310,Z2343,Z2343⟩,⟨Z3115,(R (R Z7132 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨Z472,Z4680,Z472,Z472⟩,⟨Z1430,(R Z5431 u93 93),Z1430,Z1430⟩,⟨(R u113 Z2532 113),(R (R (R Z6636 u44 44) u104 104) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,(R Z7268 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z730 15),(R Z4841 u93 93),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1920 u102 102),Z5820,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2691,(R (R (R Z6801 u44 44) u88 88) u108 108),Z2691,Z2691⟩,⟨Z3615,Z7444,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R (R Z7655 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z984,Z5038,Z984,Z984⟩,⟨Z2144,Z6071,Z2144,Z2144⟩,⟨(R u113 Z2953 113),Z7012,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4206 u93 93),(R (R (R Z7818 u44 44) u104 104) u108 108),(R u79 Z335 79)⟩,⟨(R Z1287 u93 93),(R Z5210 u93 93),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨Z2361,(R Z6390 u88 88),Z2361,Z2361⟩,⟨(R (R Z3175 u93 93) u126 126),(R (R Z7164 u44 44) u108 108),(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨(R u15 Z531 15),Z4743,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5485,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u49 Z2548 49),(R (R Z6687 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3417,(R Z7292 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z752 79),(R Z4888 u126 126),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1938 38),(R Z5836 u126 126),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2743 113),(R Z6841 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3661,(R Z7491 u88 88),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3721,(R Z7529 u88 88),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4915 u78 78),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2016,(R Z5861 u126 126),Z2016,Z2016⟩,⟨(R u63 Z2821 63),(R (R Z6877 u44 44) u108 108),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z178,Z3983,(R Z7734 u104 104),Z178⟩,⟨(R u86 Z1052 86),(R Z5067 u78 78),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2184 u108 108),Z6158,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3012 u126 126),(R (R (R Z7048 u44 44) u82 82) u108 108),(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨Z378,Z4360,(R (R Z7846 u44 44) u108 108),Z378⟩,⟨Z1369,(R Z5256 u93 93),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6539,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3250 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z599,Z4771,Z599,Z599⟩,⟨(R u100 Z1797 100),(R Z5593 u93 93),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2624 113),Z6742,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3495,(R (R Z7357 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,(R (R (R Z7552 u44 44) u88 88) u108 108),(R u1 Z37 1)⟩,⟨Z941,(R Z4954 u93 93),Z941,Z941⟩,⟨(R u38 Z2046 38),Z5954,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2870,(R Z6918 u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z221 65),Z4042,(R (R Z7760 u44 44) u108 108),(R u65 Z221 65)⟩,⟨(R Z1155 u31 31),(R Z5124 u78 78),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2241,(R Z6222 u82 82),Z2241,Z2241⟩,⟨Z3071,(R Z7091 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z434 65),Z4626,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,Z5301,Z1402,Z1402⟩,⟨(R u49 Z2509 49),Z6598,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3270 63),(R Z7237 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),Z4809,(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z5650,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨Z2678,Z6767,Z2678,Z2678⟩,⟨Z3561,(R (R Z7389 u44 44) u108 108),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3842,(R (R (R Z7613 u44 44) u104 104) u108 108),(R u1 Z89 1)⟩,⟨Z972,(R Z4998 u93 93),Z972,Z972⟩,⟨Z2122,Z6026,Z2122,Z2122⟩,⟨(R (R Z2909 u88 88) u104 104),Z6974,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4130 u78 78),Z7794,(R (R Z295 u78 78) u102 102)⟩,⟨Z1201,(R Z5179 u78 78),Z1201,Z1201⟩,⟨Z2348,(R Z6350 u88 88),Z2348,Z2348⟩,⟨(R Z3121 u108 108),Z7136,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u90 Z488 90),Z4696,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1440,Z5441,Z1440,Z1440⟩,⟨(R u113 Z2536 113),Z6666,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,(R (R Z7274 u82 82) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z735 15),Z4876,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1926 38),Z5824,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2700,(R Z6805 u88 88),Z2700,Z2700⟩,⟨Z3619,Z7450,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z139,Z3878,Z7665,Z139⟩,⟨Z988,Z5043,Z988,Z988⟩,⟨Z2154,Z6087,Z2154,Z2154⟩,⟨Z2961,(R Z7019 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z344 79),Z4232,(R (R (R Z7824 u44 44) u104 104) u108 108),(R u79 Z344 79)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5218,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u38 Z2365 38),Z6414,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3198,Z7169,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z545 79),Z4747,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5490,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2568 113),Z6706,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3434,(R Z7310 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z759 15),Z4892,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1942 38),Z5841,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2753,Z6845,Z2753,Z2753⟩,⟨Z3677,(R Z7498 u88 88),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R (R (R Z7534 u44 44) u88 88) u108 108),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4919 u78 78),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2025 u104 104),(R Z5865 u126 126),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2834 127),Z6882,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u100 Z182 100),Z3998,(R (R Z7743 u44 44) u108 108),(R u100 Z182 100)⟩,⟨(R Z1075 u93 93),(R Z5071 u78 78),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2188 u108 108),(R (R Z6178 u82 82) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3036 63),Z7062,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4368 u126 126),Z7850,(R Z400 u88 88)⟩,⟨Z1376,Z5287,Z1376,Z1376⟩,⟨Z2454,Z6555,Z2454,Z2454⟩,⟨(R u127 Z3256 127),(R (R Z7212 u82 82) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z612,Z4778,Z612,Z612⟩,⟨(R u100 Z1801 100),Z5628,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2635 113),Z6747,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3501,Z7362,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R (R (R Z7558 u44 44) u88 88) u108 108),(R u1 Z41 1)⟩,⟨Z951,Z4963,Z951,Z951⟩,⟨Z2086,Z5982,Z2086,Z2086⟩,⟨Z2878,(R (R Z6941 u44 44) u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z232 65),(R Z4047 u126 126),Z7764,(R u65 Z232 65)⟩,⟨(R Z1177 u88 88),(R Z5167 u78 78),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2326,Z6255,Z2326,Z2326⟩,⟨(R Z3092 u44 44),Z7108,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),Z4638,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1413 32),Z5305,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u49 Z2524 49),(R (R Z6611 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z693,(R Z4826 u93 93),Z693,Z693⟩,⟨(R u38 Z1875 38),(R Z5685 u93 93),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u100 Z2683 100),Z6775,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3585,(R (R Z7404 u88 88) u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3858,Z7644,(R u1 Z102 1)⟩,⟨Z976,Z5029,Z976,Z976⟩,⟨Z2131,Z6042,Z2131,Z2131⟩,⟨(R u49 Z2920 49),Z6993,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4158 u78 78),(R Z7801 u104 104),(R u15 Z308 15)⟩,⟨Z1247,(R Z5183 u78 78),Z1247,Z1247⟩,⟨Z2352,(R (R Z6374 u88 88) u104 104),Z2352,Z2352⟩,⟨(R u63 Z3125 63),Z7150,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z500,Z4722,Z500,Z500⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z5448 u93 93),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u113 Z2540 113),(R (R Z6676 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3353,(R (R (R Z7278 u44 44) u82 82) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z743 79),Z4880,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1930 38),Z5828,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2713 49),Z6817,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3637,Z7466,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z152,Z3882,(R Z7670 u104 104),Z152⟩,⟨Z1004,Z5047,Z1004,Z1004⟩,⟨(R Z2162 u44 44),(R Z6102 u82 82),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2976,(R (R Z7028 u44 44) u108 108),Z2976,Z2976⟩⟩,⟨⟨Z356,(R Z4250 u126 126),(R Z7829 u104 104),Z356⟩,⟨(R u94 (R u90 Z1327 90) 94),(R Z5235 u93 93),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2375,Z6438,Z2375,Z2375⟩,⟨(R Z3203 u30 30),(R Z7176 u82 82),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4751 u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5495,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2573 113),Z6719,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3454,(R Z7316 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z763 15),(R Z4897 u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1946 38),(R Z5849 u126 126),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2764,(R (R Z6858 u44 44) u108 108),Z2764,Z2764⟩,⟨Z3690,(R (R Z7505 u88 88) u104 104),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R Z7542 u88 88),(R u65 Z28 65)⟩,⟨(R Z887 u22 22),(R Z4925 u93 93),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u38 Z2032 38),(R Z5871 u126 126),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2846 127),Z6897,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u100 Z186 100),Z4018,(R Z7750 u104 104),(R u100 Z186 100)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R Z5094 u78 78),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨(R Z2212 u44 44),(R Z6198 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3050 127),Z7072,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4458,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1389,(R Z5291 u126 126),Z1389,Z1389⟩,⟨Z2478,Z6563,Z2478,Z2478⟩,⟨(R u127 Z3261 127),(R Z7225 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z616 u108 108),Z4782,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u100 Z1848 100),Z5636,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2652,(R Z6754 u82 82),Z2652,Z2652⟩,⟨Z3519,(R Z7370 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,(R Z7562 u88 88),(R u65 Z62 65)⟩,⟨Z963,Z4983,Z963,Z963⟩,⟨Z2109,Z5998,Z2109,Z2109⟩,⟨Z2883,(R (R (R Z6954 u44 44) u88 88) u108 108),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z239 65),Z4062,Z7768,(R u65 Z239 65)⟩,⟨(R u32 Z1187 32),(R (R Z5171 u78 78) u126 126),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2330,(R (R Z6276 u44 44) u108 108),Z2330,Z2330⟩,⟨Z3099,Z7128,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z452 65),Z4650,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1423 90),(R Z5309 u126 126),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2528 113),Z6622,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R (R Z3316 u96 96) u126 126),(R Z7256 u82 82),(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨(R Z697 u30 30),Z4834,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1913,(R Z5705 u93 93),Z1913,Z1913⟩,⟨(R u100 Z2687 100),(R Z6794 u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3595,Z7424,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3863,Z7648,(R u65 Z116 65)⟩,⟨Z980,Z5033,Z980,Z980⟩,⟨Z2136,Z6062,Z2136,Z2136⟩,⟨(R u113 Z2943 113),Z6998,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4178 u78 78),(R (R Z7810 u44 44) u108 108),(R u15 Z320 15)⟩,⟨(R u90 Z1264 90),(R (R Z5189 u78 78) u126 126),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u38 Z2357 38),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3139 63),(R (R Z7158 u44 44) u108 108),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z512,Z4734,Z512,Z512⟩,⟨(R u32 Z1624 32),(R (R Z5453 u93 93) u126 126),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u49 Z2544 49),(R (R Z6682 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3395,(R (R (R Z7286 u44 44) u82 82) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z747 79),Z4884,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1934 38),Z5832,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2732 113),Z6826,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3644,(R (R Z7480 u44 44) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3895,Z7677,(R Z165 u36 36)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5053 u126 126),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2170,Z6131,Z2170,Z2170⟩,⟨(R Z2990 u26 26),Z7032,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z366,Z4338,(R (R Z7834 u44 44) u108 108),Z366⟩,⟨Z1341,Z5243,Z1341,Z1341⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),Z6458,(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3237 63),(R Z7184 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z568,(R Z4760 u78 78),Z568,Z568⟩,⟨(R u100 Z1753 100),Z5500,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2595 49),Z6727,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3462,Z7333,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z767 15),Z4901,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1977,Z5853,Z1977,Z1977⟩,⟨(R u86 Z2792 86),(R Z6866 u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3699,(R Z7509 u88 88),Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3708,(R (R (R Z7526 u44 44) u88 88) u108 108),(R u1 Z9 1)⟩,⟨(R (R Z810 u78 78) u96 96),(R Z4908 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z2001,Z5858,Z2001,Z2001⟩,⟨(R u63 Z2814 63),(R (R Z6874 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z175,(R Z3980 u78 78),Z7682,Z175⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5060 u78 78),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2181,(R (R Z6150 u44 44) u108 108),Z2181,Z2181⟩,⟨(R u90 Z3006 90),(R Z7043 u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z375,Z4357,(R (R Z7843 u44 44) u108 108),Z375⟩,⟨Z1361,(R Z5251 u93 93),Z1361,Z1361⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6487,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7200 u82 82),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4766 u78 78),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1788 u36 36),(R Z5507 u126 126),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2621 113),(R Z6734 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3489,Z7354,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R (R Z7549 u88 88) u104 104),(R u65 Z34 65)⟩,⟨Z926,Z4935,Z926,Z926⟩,⟨Z2040,Z5931,Z2040,Z2040⟩,⟨Z2855,(R (R Z6910 u82 82) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z201 1),Z4034,Z7755,(R u1 Z201 1)⟩,⟨Z1133,(R Z5100 u78 78),Z1133,Z1133⟩,⟨(R Z2237 u108 108),(R (R (R Z6215 u44 44) u82 82) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3062 127),(R Z7085 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4502 u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1399 32),Z5298,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2503 u108 108),(R (R Z6583 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3267 63),(R Z7234 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4806,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5642 u126 126),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R Z2671 u36 36),(R Z6761 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3547,(R Z7381 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R (R Z7573 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z969,Z4989,Z969,Z969⟩,⟨Z2116,Z6014,Z2116,Z2116⟩,⟨(R Z2906 u104 104),(R (R Z6966 u44 44) u108 108),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u38 Z265 38),(R Z4118 u126 126),(R (R Z7787 u44 44) u108 108),(R u38 Z265 38)⟩,⟨Z1192,(R Z5176 u78 78),Z1192,Z1192⟩,⟨Z2344,Z6318,Z2344,Z2344⟩,⟨(R Z3118 u108 108),Z7133,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z480 u26 26),Z4682,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1434 90),Z5436,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u113 Z2533 113),(R (R Z6654 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3322,(R Z7270 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z731 15),(R Z4845 u93 93),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1922 u102 102),Z5821,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u100 Z2692 100),(R Z6802 u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3616,Z7445,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,Z7658,(R u65 Z128 65)⟩,⟨Z985,Z5039,Z985,Z985⟩,⟨Z2145,(R (R Z6082 u44 44) u108 108),Z2145,Z2145⟩,⟨(R u113 Z2955 113),Z7014,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4208 u93 93),(R Z7819 u104 104),(R u79 Z340 79)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z5214,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u38 Z2362 38),(R Z6395 u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3182,(R (R Z7165 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z539 79),Z4744,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5486,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),Z6694,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3418,Z7297,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z754 79),Z4889,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1939 38),(R Z5837 u126 126),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2744 113),Z6842,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3665,(R (R Z7494 u88 88) u104 104),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R Z7530 u88 88),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4916 u78 78),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2019,(R Z5862 u126 126),Z2019,Z2019⟩,⟨(R u63 Z2824 63),Z6879,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z179,Z3984,(R (R Z7736 u44 44) u108 108),Z179⟩,⟨(R u86 Z1053 86),(R Z5068 u78 78),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2185 u108 108),Z6162,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3018,(R Z7051 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z379,Z4362,(R (R Z7847 u44 44) u108 108),Z379⟩,⟨Z1370,(R (R Z5257 u93 93) u126 126),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6547,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z602,(R Z4772 u93 93),Z602,Z602⟩,⟨(R u100 Z1798 100),(R Z5596 u93 93),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2632 113),(R (R Z6743 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3496,Z7359,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R Z7553 u88 88),(R u1 Z38 1)⟩,⟨Z948,Z4958,Z948,Z948⟩,⟨Z2050,(R Z5962 u82 82),Z2050,Z2050⟩,⟨Z2871,Z6922,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z225 65),Z4044,(R (R Z7761 u44 44) u108 108),(R u65 Z225 65)⟩,⟨Z1167,(R Z5125 u78 78),Z1167,Z1167⟩,⟨Z2295,(R Z6226 u82 82),Z2295,Z2295⟩,⟨Z3075,(R Z7092 u88 88),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z437 65),Z4630,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1404,(R Z5302 u126 126),Z1404,Z1404⟩,⟨(R u49 Z2510 49),(R Z6602 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7248 u82 82),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z676,Z4810,Z676,Z676⟩,⟨Z1871,(R Z5651 u126 126),Z1871,Z1871⟩,⟨(R u100 Z2679 100),Z6769,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3572,(R (R Z7390 u44 44) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3847,(R (R Z7618 u44 44) u108 108),(R u1 Z90 1)⟩,⟨Z973,(R Z4999 u93 93),Z973,Z973⟩,⟨Z2125,Z6030,Z2125,Z2125⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6975 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z300,(R Z4132 u78 78),(R (R (R Z7798 u44 44) u104 104) u108 108),Z300⟩,⟨(R u32 Z1202 32),(R Z5180 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2349,(R Z6354 u88 88),Z2349,Z2349⟩,⟨(R Z3122 u108 108),Z7143,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z489,Z4710,Z489,Z489⟩,⟨(R Z1445 u96 96),(R Z5442 u126 126),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u113 Z2537 113),Z6667,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3328,(R (R Z7275 u82 82) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z737 15),Z4877,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z1927 38),Z5825,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2701 49),(R Z6811 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3620,Z7451,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,Z3879,(R Z7667 u104 104),Z141⟩,⟨Z989,Z5044,Z989,Z989⟩,⟨Z2155,Z6090,Z2155,Z2155⟩,⟨Z2965,(R Z7020 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z346 79),Z4238,(R (R (R Z7825 u44 44) u104 104) u108 108),(R u79 Z346 79)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z5219,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u38 Z2366 38),Z6418,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R Z3199 u30 30),Z7170,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z550 79),Z4748,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5491,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2569 113),Z6710,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3437,(R Z7311 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z760 15),(R Z4893 u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1943 38),(R Z5842 u126 126),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2755,Z6846,Z2755,Z2755⟩,⟨Z3680,(R Z7502 u88 88),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R Z7537 u88 88),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4920 u78 78) u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2027 u104 104),(R Z5868 u126 126),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2837 127),(R Z6884 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u100 Z183 100),Z4000,Z7745,(R u100 Z183 100)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R (R Z5072 u78 78) u126 126),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2203,(R (R Z6179 u82 82) u88 88),Z2203,Z2203⟩,⟨(R u63 Z3037 63),(R (R Z7063 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4422 u93 93),Z7852,(R Z401 u104 104)⟩,⟨Z1381,Z5288,Z1381,Z1381⟩,⟨(R Z2475 u44 44),Z6558,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3257 127),(R (R Z7213 u82 82) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4779,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1808,Z5629,Z1808,Z1808⟩,⟨(R u113 Z2636 113),(R Z6748 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3505,(R Z7363 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R (R (R Z7559 u44 44) u88 88) u108 108),(R u1 Z43 1)⟩,⟨Z952,Z4964,Z952,Z952⟩,⟨Z2104,Z5990,Z2104,Z2104⟩,⟨Z2880,(R Z6947 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z233 65),(R Z4048 u126 126),Z7765,(R u65 Z233 65)⟩,⟨(R Z1179 u88 88),(R Z5168 u78 78),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2327,(R Z6268 u104 104),Z2327,Z2327⟩,⟨Z3093,Z7112,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z447 65),Z4642,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1414,(R Z5306 u126 126),Z1414,Z1414⟩,⟨(R u113 Z2525 113),(R (R Z6612 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3295 127),(R Z7253 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4830,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1897,(R Z5689 u93 93),Z1897,Z1897⟩,⟨Z2684,Z6776,Z2684,Z2684⟩,⟨Z3589,(R (R (R Z7406 u44 44) u88 88) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3859,(R Z7645 u104 104),(R u1 Z103 1)⟩,⟨Z977,Z5030,Z977,Z977⟩,⟨Z2133,(R Z6046 u88 88),Z2133,Z2133⟩,⟨(R u49 Z2921 49),(R Z6994 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4160 u78 78),(R (R Z7803 u44 44) u108 108),(R u15 Z309 15)⟩,⟨Z1248,(R (R Z5186 u78 78) u126 126),Z1248,Z1248⟩,⟨(R u38 Z2353 38),(R (R Z6375 u88 88) u104 104),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3126 63),(R (R (R Z7153 u44 44) u104 104) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4726 u126 126),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5450 u93 93),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,(R (R Z6678 u44 44) u108 108),Z2541,Z2541⟩,⟨Z3357,(R (R (R Z7283 u44 44) u82 82) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z744 79),Z4881,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1931 38),Z5829,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2719 49),(R Z6822 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3639,(R (R (R Z7469 u44 44) u104 104) u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z158,Z3883,(R Z7671 u104 104),Z158⟩,⟨Z1005,(R Z5050 u126 126),Z1005,Z1005⟩,⟨Z2167,(R Z6103 u82 82),Z2167,Z2167⟩,⟨Z2977,(R (R Z7029 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨Z359,(R Z4252 u126 126),(R Z7830 u104 104),Z359⟩,⟨(R u90 Z1330 90),Z5239,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R Z2395 u102 102) u126 126),Z6442,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u63 Z3233 63),(R Z7178 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4753 u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1712,Z5496,Z1712,Z1712⟩,⟨(R u113 Z2575 113),Z6721,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3456,(R Z7317 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4898,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u38 Z1947 38),Z5850,(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u38 Z2767 38),Z6861,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3691,(R Z7506 u88 88),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3759,(R Z7544 u88 88),(R u65 Z29 65)⟩,⟨(R Z888 u26 26),Z4929,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u38 Z2033 38),(R Z5872 u126 126),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2847 127),(R (R Z6903 u82 82) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u100 Z187 100),Z4020,(R Z7751 u104 104),(R u100 Z187 100)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5095 u78 78),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R Z2214 u44 44),(R Z6202 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3051 127),Z7074,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4466 u126 126),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1390,Z5294,Z1390,Z1390⟩,⟨(R Z2479 u44 44),Z6566,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3263 127),(R Z7228 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4783 u126 126),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u100 Z1854 100),(R Z5637 u126 126),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2658,(R Z6756 u82 82),Z2658,Z2658⟩,⟨Z3524,(R (R Z7372 u44 44) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3820,(R Z7563 u88 88),(R u65 Z63 65)⟩,⟨Z964,Z4984,Z964,Z964⟩,⟨Z2110,Z5999,Z2110,Z2110⟩,⟨Z2884,(R Z6955 u88 88),Z2884,Z2884⟩⟩,⟨⟨Z244,(R Z4074 u93 93),(R (R Z7771 u44 44) u108 108),Z244⟩,⟨Z1188,(R Z5172 u78 78),Z1188,Z1188⟩,⟨Z2338,Z6283,Z2338,Z2338⟩,⟨Z3106,Z7129,Z3106,Z3106⟩⟩,⟨⟨Z455,Z4658,Z455,Z455⟩,⟨(R u90 Z1424 90),Z5310,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2529 113),Z6623,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,(R Z7257 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z726 15),Z4835,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1917,Z5817,Z1917,Z1917⟩,⟨Z2688,(R Z6796 u88 88),Z2688,Z2688⟩,⟨Z3596,Z7426,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3864,Z7650,(R u65 Z117 65)⟩,⟨Z981,Z5034,Z981,Z981⟩,⟨Z2141,Z6063,Z2141,Z2141⟩,⟨(R u113 Z2946 113),Z6999,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4186 u78 78) u126 126),(R (R Z7811 u44 44) u108 108),(R u79 Z328 79)⟩,⟨(R u90 Z1265 90),(R Z5190 u78 78),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2358,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2358,Z2358⟩,⟨(R u63 Z3140 63),Z7159,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4736,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 (R (R Z1627 u30 30) u31 31) 32),Z5481,(R u32 (R (R Z1627 u30 30) u31 31) 32),(R u32 (R (R Z1627 u30 30) u31 31) 32)⟩,⟨(R u49 Z2545 49),(R (R Z6683 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3397,(R Z7288 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z748 79),Z4885,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1935 38),Z5833,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2733 113),Z6827,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3645,(R (R Z7481 u44 44) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3915,(R (R Z7678 u44 44) u108 108),(R Z166 u36 36)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5054,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2171,Z6134,Z2171,Z2171⟩,⟨Z2994,Z7033,Z2994,Z2994⟩⟩,⟨⟨Z369,Z4340,(R (R Z7835 u44 44) u108 108),Z369⟩,⟨Z1343,Z5244,Z1343,Z1343⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R Z6474 u44 44) u108 108),(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3238 63),(R Z7185 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z573,(R Z4761 u78 78),Z573,Z573⟩,⟨(R Z1763 u102 102),Z5503,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2596 49),Z6729,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3463,(R Z7336 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4902 u126 126),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1978,Z5854,Z1978,Z1978⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z6867 u104 104),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3703,(R Z7510 u88 88),Z3703,Z3703⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37344 ok37344)
