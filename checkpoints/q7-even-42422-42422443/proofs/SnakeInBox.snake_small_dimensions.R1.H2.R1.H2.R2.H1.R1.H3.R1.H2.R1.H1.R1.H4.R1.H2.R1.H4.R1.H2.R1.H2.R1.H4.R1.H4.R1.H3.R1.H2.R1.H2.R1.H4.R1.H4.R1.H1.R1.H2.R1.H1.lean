import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s33805 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 7969741118750436147220) (lf 57349)) (node (lf 1237135) (lf 105564055797824) (lf 1237135) (lf 1237135)) (node (lf 15503909063) (lf 963856088607408156) (lf 15503909063) (lf 15503909063)) (node (lf 7584211023) (lf 1004384090159480844) (lf 7584211023) (lf 7584211023))) (node (node (lf 1188963496839159814) (lf 3244397) (lf 1099005860212703268) (lf 1188963496839159814)) (node (lf 90068884478223274941366282) (lf 95668786282512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307530389) (lf 819749697698054188) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147447) (lf 129755190755364) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570207763) (lf 136352529055760) (lf 1044950569250865220) (lf 5570207763)) (node (lf 133602945163411) (lf 1117012562409111568) (lf 133602945163411) (lf 133602945163411)) (node (lf 1567320846489067610) (lf 954868686333149238) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727329366109) (lf 127558314950724) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 48930482233353) (lf 878304193461829676) (lf 48930482233353) (lf 48930482233353)) (node (lf 67623924949019) (lf 864774698855563288) (lf 67623924949019) (lf 67623924949019)) (node (lf 1892455) (lf 1117010369560117334) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 891787497708224520) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204359) (lf 3162443) (lf 972868784883023908) (lf 1204359)) (node (lf 10805813401) (lf 119860996104282) (lf 10805813401) (lf 10805813401)) (node (lf 58829979607051) (lf 94569275195436) (lf 58829979607051) (lf 58829979607051)) (node (lf 8657969257) (lf 1044957718492545036) (lf 8657969257) (lf 8657969257))) (node (node (lf 5033385995) (lf 3539321) (lf 8707691958588081111082) (lf 5033385995)) (node (lf 59926403964965) (lf 94563234840592) (lf 59926403964965) (lf 59926403964965)) (node (lf 47834326425623) (lf 1116987273641574444) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440393817) (lf 1099000915765919782) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 15944596496403) (lf 981891931351760920) (lf 9002984000946279481426) (lf 15944596496403)) (node (lf 30239992635415) (lf 9150287705672744402968) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827035) (lf 100063075106870) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 1062972120894373958) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6789122479188201341064) (lf 94565516730412) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2072763) (lf 9298122867041077215256) (lf 2072763) (lf 2072763)) (node (lf 13282196226605860044900) (lf 1117010363385905238) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375389) (lf 76970377641996) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 972875381952888868) (lf 4630683653)) (node (lf 1368103) (lf 1135026965952036954) (lf 1368103) (lf 1368103)) (node (lf 1941645) (lf 1135012670488936512) (lf 1941645) (lf 1941645)) (node (lf 16846315699) (lf 1004413777510744084) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887652997286160605194) (lf 107212852977692) (lf 828760192534904882) (lf 9887652997286160605194)) (node (lf 7449468967) (lf 837769590141796368) (lf 7449468967) (lf 7449468967)) (node (lf 1549304248486510616) (lf 1135001672419639340) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 141303956283625) (lf 122607492431922) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14295474325) (lf 981891931620196380) (lf 14295474325) (lf 14295474325)) (node (lf 35737953558553) (lf 954857689203441688) (lf 35737953558553) (lf 35737953558553)) (node (lf 106994141370981130044981282) (lf 105560633098304) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 1062968266563772504) (lf 2105473) (lf 2105473))) (node (node (lf 14698373275) (lf 963877534318641198) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 6715389547731715719196) (lf 516143) (lf 516143)) (node (lf 7315742795) (lf 14965833791) (lf 7315742795) (lf 7315742795)) (node (lf 3162407) (lf 7748434228663000907788) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 120952453627940) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 116558433288208) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133605092925651) (lf 138549740404848) (lf 133605092925651) (lf 133605092925651)) (node (lf 16443662549) (lf 108864469516324) (lf 16443662549) (lf 16443662549))) (node (node (lf 5301723143) (lf 107214597963792) (lf 7969885253729721565240) (lf 5301723143)) (node (lf 4362444817) (lf 105560632983568) (lf 4362444817) (lf 4362444817)) (node (lf 67626072694859) (lf 9150449847353957941294) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615675) (lf 108864469516356) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 14228676776) (lf 12282159251) (lf 12282159251)) (node (lf 136901614297257) (lf 7896026202248525037592) (lf 136901614297257) (lf 136901614297257)) (node (lf 8929278100447367282850) (lf 1116998268757999680) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 765686706262540296) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 963877534855512118) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 954863187030097948) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 1004403881100640264) (lf 1941613) (lf 1941613)) (node (lf 3277107) (lf 8560181039900245147660) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 548869) (lf 3522881) (lf 7305712375291212873748) (lf 548869)) (node (lf 8191210140627507527822) (lf 1116998271643877440) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1908935) (lf 1116978477548699676) (lf 1908935) (lf 1908935)) (node (lf 7449927727) (lf 860280996711710732) (lf 7449927727) (lf 7449927727))) (node (node (lf 11342520455) (lf 3457393) (lf 891803990382641190) (lf 11342520455)) (node (lf 129204227498123) (lf 11274928144) (lf 129204227498123) (lf 129204227498123)) (node (lf 134705007239381) (lf 837764095133827116) (lf 134705007239381) (lf 134705007239381)) (node (lf 16712130803) (lf 134148203995172) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570453523) (lf 774708756306296856) (lf 1098997064119550020) (lf 5570453523)) (node (lf 16443187379) (lf 136347495825424) (lf 16443187379) (lf 16443187379)) (node (lf 121510733455517) (lf 9150449851752004452406) (lf 121510733455517) (lf 121510733455517)) (node (lf 14020102025499227553884) (lf 129757338239044) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 84628054144109948558278664) (lf 107213927071788) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12550824107) (lf 83569326800920) (lf 12550824107) (lf 12550824107)) (node (lf 7047274535) (lf 1117012568583372890) (lf 7047274535) (lf 7047274535)) (node (lf 3375377) (lf 1044909887320522760) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597579) (lf 3342667) (lf 93463052107812) (lf 1597579)) (node (lf 303139) (lf 136353670520952) (lf 303139) (lf 303139)) (node (lf 12175328519691862294538) (lf 95668786823214) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679251) (lf 1099000914021089292) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476770955) (lf 3391869) (lf 1044928579018194986) (lf 11476770955)) (node (lf 7315234829) (lf 94565516541968) (lf 7315234829) (lf 7315234829)) (node (lf 118211661586583) (lf 116559776186412) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306077785) (lf 105014769516586) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1243008891927830546) (lf 1116999920173121560) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 101717107957927) (lf 819747501359153176) (lf 101717107957927) (lf 101717107957927)) (node (lf 12986944728738600517664) (lf 1135007169977909302) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105567) (lf 1004421477716131914) (lf 2105567) (lf 2105567))) (node (node (lf 7969822190145161576584) (lf 1116987273641484332) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2072769) (lf 9298140881439586730008) (lf 2072769) (lf 2072769)) (node (lf 1621361844068098150) (lf 119854284406874) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3522845) (lf 1062926485121433612) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 1098976173398310948) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 138551552344160) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 43435743043599) (lf 119860995883098) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867123) (lf 1062972117538930708) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11610988683) (lf 107212584452112) (lf 972875381953036338) (lf 11610988683)) (node (lf 131403384971407) (lf 100063074762768) (lf 131403384971407) (lf 131403384971407)) (node (lf 14564384921) (lf 7084369475098456277038) (lf 14564384921) (lf 14564384921)) (node (lf 141303956185305) (lf 1004421476105519154) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1677910035) (lf 1135014318951071772) (lf 1677910035) (lf 1677910035)) (node (lf 1405158271937331224) (lf 774702706307989528) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1876163) (lf 116561118232640) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 1062970465587028060) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129237069837) (lf 95665028186147) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564847) (lf 954857689471877148) (lf 1564847) (lf 1564847)) (node (lf 7181262891) (lf 122609640030271) (lf 7181262891) (lf 7181262891)) (node (lf 3309863) (lf 7969822179145682452492) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3228003) (lf 972886377069330468) (lf 11208351879)) (node (lf 128104447402121) (lf 1116976278524854288) (lf 128104447402121) (lf 128104447402121)) (node (lf 133604958691475) (lf 954858790057263148) (lf 133604958691475) (lf 133604958691475)) (node (lf 136905641205973) (lf 115461539381284) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 95667109314694) (lf 105564055535632) (lf 9002983986652628320312) (lf 95667109314694)) (node (lf 1369129474180087824) (lf 136347495546896) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 104576584825608357357895706) (lf 963865985285799982) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 111057050353732) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429905047) (lf 11275206691) (lf 14429905047) (lf 14429905047)) (node (lf 16711688377) (lf 9150404799263056248856) (lf 16711688377) (lf 16711688377)) (node (lf 7047258181) (lf 9298276011418640646208) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 972852292208590856) (lf 3285391) (lf 3285391))) (node (node (lf 14832345229) (lf 1116999922186387510) (lf 14832345229) (lf 14832345229)) (node (lf 178127595151426) (lf 954868684588318748) (lf 178127595151426) (lf 178127595151426)) (node (lf 13429734148749317144620) (lf 122604673859592) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3424567) (lf 8707908114877520871436) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 909808493555908628) (lf 286739)) (node (lf 4362346525) (lf 117660831105102) (lf 4362346525) (lf 4362346525)) (node (lf 15637995657) (lf 819749701456150572) (lf 15637995657) (lf 15637995657)) (node (lf 16040911023) (lf 105012756250636) (lf 16040911023) (lf 16040911023))) (node (node (lf 11342651529) (lf 3277173) (lf 1062940778772856870) (lf 11342651529)) (node (lf 8633859947400709554314) (lf 11275075600) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1098999269854716114) (lf 954868685662060588) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16577880279) (lf 105014501081126) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161191059) (lf 878301993096364056) (lf 1062977062656868420) (lf 14161191059)) (node (lf 1515669) (lf 6420169582758764707864) (lf 1515669) (lf 1515669)) (node (lf 14832803997) (lf 116560447275062) (lf 14832803997) (lf 14832803997)) (node (lf 16980599021) (lf 909835982755938374) (lf 16980599021) (lf 16980599021))) (node (node (lf 119307280507029) (lf 116561320181804) (lf 119307280507029) (lf 119307280507029)) (node (lf 138001260044443) (lf 981901277200597016) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638257831) (lf 138552693194848) (lf 15638257831) (lf 15638257831)) (node (lf 3227925) (lf 9003001974662858768392) (lf 3227925) (lf 3227925)))) (node (node (node (lf 872488965) (lf 3490127) (lf 1044928579017981988) (lf 872488965)) (node (lf 1368227) (lf 117658683834454) (lf 1368227) (lf 1368227)) (node (lf 1053962173196812426) (lf 864793394311331898) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255332403) (lf 1004393986301149204) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624500363) (lf 3359103) (lf 8707755008982864412714) (lf 13624500363)) (node (lf 130303739125901) (lf 837765192095219728) (lf 130303739125901) (lf 130303739125901)) (node (lf 9076798002144061472918) (lf 963864885774172204) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66527500640313) (lf 1004421475568648234) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10268876947) (lf 783715955829489692) (lf 10268876947) (lf 10268876947)) (node (lf 135801968418983) (lf 92369178066968) (lf 135801968418983) (lf 135801968418983)) (node (lf 843877) (lf 864793390553235514) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 1098989367538212938) (lf 2056415) (lf 2056415))) (node (node (lf 6107144219) (lf 837765199141748782) (lf 6107144219) (lf 6107144219)) (node (lf 1417373) (lf 1116976278525575192) (lf 1417373) (lf 1417373)) (node (lf 15638257833) (lf 138546787516512) (lf 15638257833) (lf 15638257833)) (node (lf 3490079) (lf 6789167508031340363788) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543577607) (lf 3178845) (lf 945857082320945188) (lf 1543577607)) (node (lf 127005338443943) (lf 1135043458626453624) (lf 127005338443943) (lf 127005338443943)) (node (lf 12322920488879339913230) (lf 138552693555324) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1675405039932162148) (lf 105014769303588) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 774704907278172292) (lf 13087604752) (lf 9002902918560800620594) (lf 774704907278172292)) (node (lf 1071961176664260750) (lf 102261024309264) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16711884953) (lf 7084387489496965791790) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302812360888) (lf 105015709040696) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3691175955) (lf 107213927809068) (lf 3691175955) (lf 3691175955)) (node (lf 12953526455) (lf 7895990173451506008088) (lf 12953526455) (lf 12953526455)) (node (lf 1892547) (lf 963875879816708160) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 1099008059235991647) (lf 8657969249) (lf 8657969249))) (node (node (lf 10477894764999764770828) (lf 1116988376039227438) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11806492703664705568800) (lf 774704905331245084) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906726091) (lf 1004384089891045384) (lf 15906726091) (lf 15906726091)) (node (lf 3244331) (lf 9002839847275296391180) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13356032135) (lf 3178857) (lf 972892974139195428) (lf 13356032135)) (node (lf 127554691580040) (lf 783712100156669968) (lf 127554691580040) (lf 127554691580040)) (node (lf 133605361344659) (lf 9297942734051098345516) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980549861) (lf 118753631862820) (lf 16980549861) (lf 16980549861))) (node (node (lf 18143082815497) (lf 14228676624) (lf 1044943972181000260) (lf 18143082815497)) (node (lf 63225878470707) (lf 14227996688) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029675162) (lf 1116988373153349678) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 118753161936959) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759301653) (lf 136352529449080) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288604825) (lf 837753100017549336) (lf 106115288604825) (lf 106115288604825)) (node (lf 7315693605) (lf 1117010363385823310) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 1098953083654012936) (lf 3350935) (lf 3350935))) (node (node (lf 1319067) (lf 981891933633462330) (lf 1319067) (lf 1319067)) (node (lf 1459221259480481796) (lf 9150449837458353291292) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16980484331) (lf 1004418174752014344) (lf 16980484331) (lf 16980484331)) (node (lf 3211577) (lf 801722100888141844) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1062930883168206868) (lf 1204357)) (node (lf 6509830169) (lf 13087146062) (lf 6509830169) (lf 6509830169)) (node (lf 15638143113) (lf 116559776645164) (lf 15638143113) (lf 15638143113)) (node (lf 7584211049) (lf 1004418175020449804) (lf 7584211049) (lf 7584211049))) (node (node (lf 2885787659) (lf 3375481) (lf 8117540261217354580006) (lf 2885787659)) (node (lf 3020251173) (lf 783720896249823248) (lf 3020251173) (lf 3020251173)) (node (lf 1098999269854716052) (lf 864785693971841068) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16577650871) (lf 1004421475300212774) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 107212584894488) (lf 9002983994349209714758) (lf 14161240211)) (node (lf 134152768077972) (lf 7895909108658213191704) (lf 134152768077972) (lf 134152768077972)) (node (lf 794719) (lf 963870383332311094) (lf 794719) (lf 794719)) (node (lf 16980549869) (lf 990900776048754758) (lf 16980549869) (lf 16980549869))) (node (node (lf 119307280490633) (lf 94568939520044) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953542813) (lf 8043744270026546003992) (lf 12953542813) (lf 12953542813)) (node (lf 9076870068535266164902) (lf 981902372954128470) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375385) (lf 747674506507878412) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409392645) (lf 3277139) (lf 97861098684452) (lf 1409392645)) (node (lf 1315106069726666786) (lf 119859854442586) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 14832722061) (lf 981890283158061120) (lf 14832722061) (lf 14832722061)) (node (lf 16443662547) (lf 1004403881905946644) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944059559941) (lf 3473791) (lf 8707836073776157229098) (lf 15944059559941)) (node (lf 3154468903) (lf 95663954444304) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348761) (lf 9150566939844758159404) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955258445145505848) (lf 1062972119015325738) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 117108525703317) (lf 878307490923020316) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651925142) (lf 6715389545532692463640) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942183) (lf 981886980865081402) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 1062972121699680338) (lf 2023615) (lf 2023615))) (node (node (lf 10537361547) (lf 878307492130979886) (lf 10537361547) (lf 10537361547)) (node (lf 1564735) (lf 864783497901375516) (lf 1564735) (lf 1564735)) (node (lf 16712016041) (lf 122605479125012) (lf 16712016041) (lf 16712016041)) (node (lf 3227941) (lf 9002776796880513089548) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764852231) (lf 3375457) (lf 1062950674377408548) (lf 4764852231)) (node (lf 127005875364007) (lf 783709901133381648) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470512453668972421186) (lf 119858042634330) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 136905641320661) (lf 105015708942372) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5301739535) (lf 107213926793232) (lf 990893079265837112) (lf 5301739535)) (node (lf 7583686701) (lf 116561117970448) (lf 7583686701) (lf 7583686701)) (node (lf 51133398278171) (lf 7896071250339426730030) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445854496202495295672) (lf 1004418177973239864) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10268893331) (lf 105564391891008) (lf 10268893331) (lf 10268893331)) (node (lf 106115288719529) (lf 6863008534118911098904) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925283) (lf 981890278326222912) (lf 1925283) (lf 1925283)) (node (lf 17249050817) (lf 8707493781512778776584) (lf 17249050817) (lf 17249050817))) (node (node (lf 10478164982626875768844) (lf 864791194952532022) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1597507) (lf 783712103512260636) (lf 1597507) (lf 1597507)) (node (lf 16846250187) (lf 1004393985495842824) (lf 16846250187) (lf 16846250187)) (node (lf 3211569) (lf 990868890010025996) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13745036271621) (lf 3342697) (lf 1098997064119549988) (lf 13745036271621)) (node (lf 1400875) (lf 85768349646864) (lf 1400875) (lf 1400875)) (node (lf 8929206032956583854226) (lf 954863188103839788) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2023543) (lf 122610311200804) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 10939531280) (lf 1044946171204288580) (lf 1204243)) (node (lf 12282388627) (lf 117655261069328) (lf 12282388627) (lf 12282388627)) (node (lf 68725987057755) (lf 7084387493895012302902) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084845) (lf 120952655151172) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 31337759285257) (lf 783720897659125804) (lf 31337759285257) (lf 31337759285257)) (node (lf 9150449853405433495704) (lf 954868684319883288) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 15906709733) (lf 136347495825486) (lf 15906709733) (lf 15906709733)) (node (lf 3260681) (lf 801715505026449416) (lf 3260681) (lf 3260681))) (node (node (lf 1826977) (lf 107215269249088) (lf 1826977) (lf 1826977)) (node (lf 12027736550504854511682) (lf 116558702313500) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16980484269) (lf 1062954524547579912) (lf 16980484269) (lf 16980484269)) (node (lf 3440955) (lf 1044916484390027284) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90117) (lf 3408193) (lf 765693305077186580) (lf 90117)) (node (lf 1564823) (lf 107215269396544) (lf 1564823) (lf 1564823)) (node (lf 14430036103) (lf 9150548916650155622428) (lf 14430036103) (lf 14430036103)) (node (lf 7584210991) (lf 105012755988492) (lf 7584210991) (lf 7584210991))) (node (node (lf 1188963496839159812) (lf 3342701) (lf 1099008059235991588) (lf 1188963496839159812)) (node (lf 102816082665643) (lf 100066832859152) (lf 102816082665643) (lf 102816082665643)) (node (lf 134705007206611) (lf 9150404810258172526636) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986896951) (lf 129749620613156) (lf 7986896951) (lf 7986896951))) (node (node (lf 5570224147) (lf 138549404860432) (lf 990910671452045380) (lf 5570224147)) (node (lf 8929061901273685835922) (lf 7516979216) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1567305453124927516) (lf 8043645207327418089526) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 114852675792889672658419804) (lf 129749620391999) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 48932092911641) (lf 864785697394393132) (lf 48932092911641) (lf 48932092911641)) (node (lf 11584834533905444192282) (lf 9150449835259330035736) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7449944167) (lf 1135024768069632086) (lf 7449944167) (lf 7449944167)) (node (lf 3244301) (lf 909801896486141960) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597575) (lf 3244363) (lf 1062940778772611108) (lf 1597575)) (node (lf 12953329821) (lf 14228676704) (lf 12953329821) (lf 12953329821)) (node (lf 12175328519692063694914) (lf 1116987276863143980) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13577380161132323242088) (lf 1062926485121654796) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033517067) (lf 3187075) (lf 909820588183814186) (lf 5033517067)) (node (lf 59926403964941) (lf 116559775629328) (lf 59926403964941) (lf 59926403964941)) (node (lf 103367511432038939215151174) (lf 963886880033259564) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528440393785) (lf 860285396771553322) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 15944596496389) (lf 107212585041944) (lf 9003002018643323879512) (lf 15944596496389)) (node (lf 65424633258023) (lf 9297861658262689251352) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827031) (lf 1116992771199860790) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 1099000917913403462) (lf 2105595) (lf 2105595))) (node (node (lf 7969714099905612644488) (lf 107213927350316) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16980074653) (lf 981868288093667352) (lf 16980074653) (lf 16980074653)) (node (lf 13282196226605860044900) (lf 1135024762163822678) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391773) (lf 972854491231846412) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3490135) (lf 990889780730806308) (lf 4630814725)) (node (lf 56628540137479) (lf 10939662432) (lf 56628540137479) (lf 56628540137479)) (node (lf 15906611341) (lf 117659019165774) (lf 15906611341) (lf 15906611341)) (node (lf 16309182643) (lf 1004418175557320724) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887652997285959254020) (lf 119859854393379) (lf 7305739413381651562546) (lf 9887652997285959254020)) (node (lf 61026049777679) (lf 864791188308672528) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564384981) (lf 1116987273641852972) (lf 14564384981) (lf 14564384981)) (node (lf 136905641238745) (lf 1004411580500721714) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14295408773) (lf 107212853477404) (lf 14295408773) (lf 14295408773)) (node (lf 66524816023607) (lf 7895981166252251250712) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892581) (lf 1116998268757852224) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 1062972122102333528) (lf 8658067577) (lf 8658067577))) (node (node (lf 8043618171440365453450) (lf 981891932828155950) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581247) (lf 6862963500321660567580) (lf 1581247) (lf 1581247)) (node (lf 7315742763) (lf 12818571332) (lf 7315742763) (lf 7315742763)) (node (lf 3211559) (lf 7969795157547918180364) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 127550328700964) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 963853888912556048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118211795902611) (lf 6715398563727063498796) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028069) (lf 122608834625572) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5301985295) (lf 102265520603152) (lf 7969939296925250109496) (lf 5301985295)) (node (lf 7583834157) (lf 1116998268757737488) (lf 7583834157) (lf 7583834157)) (node (lf 67626072694811) (lf 9298023799943902789678) (lf 67626072694811) (lf 67626072694811)) (node (lf 8255266907) (lf 108858027065412) (lf 8255266907) (lf 8255266907))) (node (node (lf 14429642899) (lf 117660831776854) (lf 14429642899) (lf 14429642899)) (node (lf 136901614297241) (lf 8043600154838469885976) (lf 136901614297241) (lf 136901614297241)) (node (lf 1876069) (lf 1135012667535917120) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 801715503818375176) (lf 3195139) (lf 3195139))) (node (node (lf 10805813389) (lf 107214598307894) (lf 10805813389) (lf 10805813389)) (node (lf 1630403) (lf 819740900531290140) (lf 1630403) (lf 1630403)) (node (lf 68727060930667) (lf 74771354607624) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309875) (lf 8707754992490189996044) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 90119) (lf 3547567) (lf 828743699860488212) (lf 90119)) (node (lf 1318945) (lf 1116999922857476160) (lf 1318945) (lf 1318945)) (node (lf 1630345) (lf 1116978477548830748) (lf 1630345) (lf 1630345)) (node (lf 7449731119) (lf 1004400582834143244) (lf 7449731119) (lf 7449731119))) (node (node (lf 92919001325701) (lf 3482023) (lf 972868784883269670) (lf 92919001325701)) (node (lf 129204361715851) (lf 14228455440) (lf 129204361715851) (lf 129204361715851)) (node (lf 121510599237781) (lf 837764096207568940) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130791) (lf 134155384815652) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 878296495538143256) (lf 1044956066809086020) (lf 10134659219)) (node (lf 1466517) (lf 138546787516432) (lf 1466517) (lf 1466517)) (node (lf 16980353243) (lf 9298023804341949300790) (lf 16980353243) (lf 16980353243)) (node (lf 14020102025498824900700) (lf 134153237332036) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 84628054252200188107210772) (lf 116559775629347) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16845856947) (lf 83570400542744) (lf 16845856947) (lf 16845856947)) (node (lf 6912794663) (lf 1135026967092887642) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 1062924286098440200) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597587) (lf 3359055) (lf 891806189405683748) (lf 1597587)) (node (lf 319523) (lf 138552693776508) (lf 319523) (lf 319523)) (node (lf 15772377291) (lf 864791195288076342) (lf 15772377291) (lf 15772377291)) (node (lf 7852679219) (lf 105013292859412) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624254603) (lf 3416479) (lf 1062942977796112426) (lf 13624254603)) (node (lf 59926403915789) (lf 1116987273641295888) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076798002144061571270) (lf 1117009267364134956) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306077753) (lf 122606955561002) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1243006692703223812) (lf 1135014318682636312) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 135802102669491) (lf 864783497632940056) (lf 135802102669491) (lf 135802102669491)) (node (lf 106390194929471084095537184) (lf 9298276005921082507318) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105535) (lf 990902975072010314) (lf 2105535) (lf 2105535))) (node (node (lf 7969822190145161560200) (lf 1116999921515298860) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953428125) (lf 83570400690200) (lf 12953428125) (lf 12953428125)) (node (lf 1621361844068098148) (lf 1117012562409160794) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3359007) (lf 1098955282677268492) (lf 3359007) (lf 3359007)))) (node (node (node (lf 81373256810629) (lf 3391835) (lf 101159633616932) (lf 81373256810629)) (node (lf 10847144912192639614982) (lf 136347495825443) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 61028197523471) (lf 14228455520) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727597867109) (lf 1099000914557960212) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 95118293049477) (lf 89620666875920) (lf 1044932977064706098) (lf 95118293049477)) (node (lf 131403384938639) (lf 1116992771199516688) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711885013) (lf 954863188238057518) (lf 16711885013) (lf 16711885013)) (node (lf 141303956185273) (lf 1004423675128807474) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1677910023) (lf 94569274638371) (lf 1677910023) (lf 1677910023)) (node (lf 1405189058732695606) (lf 9150359763266782461976) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1876131) (lf 116561118363712) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 1062972122370768988) (lf 8658034801) (lf 8658034801))) (node (node (lf 18143888187405) (lf 95668451278894) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 7895981168451274506268) (lf 1581121) (lf 1581121)) (node (lf 109412288176133265261412394) (lf 860264503768612872) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3326247) (lf 8117396131735627300876) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3260771) (lf 1062958370958917668) (lf 13355835527)) (node (lf 128105521160329) (lf 1134990677302771728) (lf 128105521160329) (lf 128105521160329)) (node (lf 133605361377491) (lf 783720899605282860) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114405) (lf 122609640030244) (lf 16712114405) (lf 16712114405))) (node (node (lf 9346855575561) (lf 105557613084688) (lf 8707908139066776682552) (lf 9346855575561)) (node (lf 1369155863667130412) (lf 117661971955728) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 138003407790235) (lf 9150548926545760272430) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599003) (lf 122609103093828) (lf 16980599003) (lf 16980599003))) (node (node (lf 7896026202252887867526) (lf 11275624560) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416524441) (lf 9297978751853001097240) (lf 12416524441) (lf 12416524441)) (node (lf 7047258149) (lf 117661971955790) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 990866690986508296) (lf 3293443) (lf 3293443))) (node (node (lf 8117288054694580748428) (lf 1135014320695902262) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 178125514752004) (lf 7896071240443822080028) (lf 178125514752004) (lf 178125514752004)) (node (lf 13429788193594314407980) (lf 891817738707189768) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3506487) (lf 9003056020057410568204) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 972858889278619668) (lf 77978150488493595035746308)) (node (lf 6509830173) (lf 10939531342) (lf 6509830173) (lf 6509830173)) (node (lf 1908953) (lf 837764099965665324) (lf 1908953) (lf 1908953)) (node (lf 131407344877742) (lf 76972189843468) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 756688309476966532) (lf 3309941) (lf 1098969576328691750) (lf 756688309476966532)) (node (lf 8633913990596238000266) (lf 11275206672) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 990910679573217428) (lf 7896071249239915102252) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16577880247) (lf 122606687125542) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 878304192119652376) (lf 1099005860212703300) (lf 12013723795)) (node (lf 2007225) (lf 6715317487938654404632) (lf 2007225) (lf 2007225)) (node (lf 139103053717661) (lf 1117009268035223606) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719085) (lf 1004413780866187334) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 119307280507017) (lf 963864889196724268) (lf 119307280507017) (lf 119307280507017)) (node (lf 9224227823600260169882) (lf 116558433878040) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911015) (lf 136353669906544) (lf 16040911015) (lf 16040911015)) (node (lf 3277077) (lf 666609713080860684) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3539279) (lf 1062942977795899428) (lf 1409359877)) (node (lf 1400995) (lf 117660831318102) (lf 1400995) (lf 1400995)) (node (lf 1810635) (lf 981886984623177786) (lf 1810635) (lf 1810635)) (node (lf 7718199347) (lf 1004396185324437524) (lf 7718199347) (lf 7718199347))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 7969939289228668715050) (lf 7453250302387237781643)) (node (lf 15906218125) (lf 864786790262095888) (lf 15906218125) (lf 15906218125)) (node (lf 9076798001593970114710) (lf 9150548925446248644652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943320) (lf 1004423674591936554) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 117108525670547) (lf 878297595318222876) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 92369178198040) (lf 135801968320663) (lf 135801968320663)) (node (lf 876645) (lf 9150449853951027707962) (lf 876645) (lf 876645)) (node (lf 2056383) (lf 1099000918181838922) (lf 2056383) (lf 2056383))) (node (node (lf 3959644171) (lf 864786790262095907) (lf 3959644171) (lf 3959644171)) (node (lf 2072749) (lf 1134990677303492632) (lf 2072749) (lf 2072749)) (node (lf 16712016101) (lf 1135043453861691488) (lf 16712016101) (lf 16712016101)) (node (lf 3522847) (lf 765688907030675468) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3244381) (lf 972878680487821348) (lf 2617319431)) (node (lf 100616656707719) (lf 702645106632753168) (lf 100616656707719) (lf 100616656707719)) (node (lf 1728595) (lf 117659019247702) (lf 1728595) (lf 1728595)) (node (lf 1675407238955417700) (lf 122606955348004) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1171471) (lf 94560953065488) (lf 891813885987291192) (lf 1171471)) (node (lf 1071961176664227982) (lf 102262098051088) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1117012018962530456) (lf 837765195719196718) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 9445854497302812229816) (lf 122607895085112) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5838659603) (lf 95668787241006) (lf 5838659603) (lf 5838659603)) (node (lf 12416639145) (lf 783709904489005080) (lf 12416639145) (lf 12416639145)) (node (lf 1892515) (lf 963875880890449984) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 1099008066416705644) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127537679366701088780) (lf 1116999921649516590) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12953526433) (lf 9150359765465805717532) (lf 12953526433) (lf 12953526433)) (node (lf 15906726059) (lf 105012487553032) (lf 15906726059) (lf 15906726059)) (node (lf 3260715) (lf 891789696731480076) (lf 3260715) (lf 3260715)))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 990910671452045348) (lf 7305658333200028598407)) (node (lf 1044936279962468488) (lf 819740897712504848) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8929206034056162730178) (lf 6863008545114027376684) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980549845) (lf 122610042732580) (lf 16980549845) (lf 16980549845))) (node (node (lf 1140957193) (lf 117660831105040) (lf 1062958370958917700) (lf 1140957193)) (node (lf 11289920813158002606098) (lf 136353669906448) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029609626) (lf 1116988373153480750) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 118760074313796) (lf 16846119099) (lf 16846119099))) (node (node (lf 48929945346069) (lf 138551552704636) (lf 48929945346069) (lf 48929945346069)) (node (lf 136902151184553) (lf 837753101091291160) (lf 136902151184553) (lf 136902151184553)) (node (lf 7852564549) (lf 119853210615886) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 765686708007419912) (lf 3178761) (lf 3178761))) (node (node (lf 1319063) (lf 107214866874426) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 963856087936253980) (lf 1630279) (lf 1630279)) (node (lf 15906726061) (lf 1004423672310235144) (lf 15906726061) (lf 15906726061)) (node (lf 3277113) (lf 828743699055018004) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 1098959680724041748) (lf 1335429)) (node (lf 4362346513) (lf 136352529055822) (lf 4362346513) (lf 4362346513)) (node (lf 127557845958792) (lf 963864889532268588) (lf 127557845958792) (lf 127557845958792)) (node (lf 70926084186217) (lf 1004421473555382284) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5033271307) (lf 3424633) (lf 9002983976757023670310) (lf 5033271307)) (node (lf 3020251149) (lf 819749693805658128) (lf 3020251149) (lf 3020251149)) (node (lf 1761367) (lf 9150449846254446313516) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 1004423674323501094) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161436819) (lf 116561320017944) (lf 8117540281008563880010) (lf 14161436819)) (node (lf 1499191) (lf 8043483061248158040088) (lf 1499191) (lf 1499191)) (node (lf 778331) (lf 9150548930943806783542) (lf 778331) (lf 778331)) (node (lf 16980549853) (lf 1004423676470984774) (lf 16980549853) (lf 16980549853))) (node (node (lf 119309428007061) (lf 107213927219244) (lf 119309428007061) (lf 119309428007061)) (node (lf 16980123835) (lf 963853889584152600) (lf 16980123835) (lf 16980123835)) (node (lf 1908841) (lf 981902374027870294) (lf 1908841) (lf 1908841)) (node (lf 3424537) (lf 765688905285795852) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483134469) (lf 3293523) (lf 891810587452260388) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 119857707090010) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15906463885) (lf 105564391342144) (lf 15906463885) (lf 15906463885)) (node (lf 16577880275) (lf 105013293121556) (lf 16577880275) (lf 16577880275))) (node (node (lf 24740957921293) (lf 3506559) (lf 9002983978956046925866) (lf 24740957921293)) (node (lf 3154468879) (lf 95665028186128) (lf 3154468879) (lf 3154468879)) (node (lf 66526426882073) (lf 9298140892434703007788) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775554793) (lf 1099000916034355242) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10268876933) (lf 107212853329948) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651826838) (lf 6862963498122637312024) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942187) (lf 102262098362426) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 1099000918718709842) (lf 1958111) (lf 1958111))) (node (node (lf 14698127515) (lf 107214061289518) (lf 14698127515) (lf 14698127515)) (node (lf 532543) (lf 116559508111388) (lf 532543) (lf 532543)) (node (lf 1117020816129425576) (lf 14965792804) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3260709) (lf 6789203536828359393292) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617434119) (lf 3408225) (lf 1098979471933243428) (lf 2617434119)) (node (lf 6715398561535624495238) (lf 819738698689216528) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12470512451469747699730) (lf 11275206752) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712114419) (lf 122607894986788) (lf 16712114419) (lf 16712114419))) (node (node (lf 3154239499) (lf 95668450738192) (lf 1044936275599589432) (lf 3154239499)) (node (lf 4362461201) (lf 963875879145439248) (lf 4362461201) (lf 4362461201)) (node (lf 67626206978123) (lf 8043645202929371578414) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056315) (lf 972882535221231672) (lf 2056315) (lf 2056315))) (node (node (lf 10268893319) (lf 105564391104576) (lf 10268893319) (lf 10268893319)) (node (lf 106115288719513) (lf 7084369463003828371480) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990851) (lf 981890279399964736) (lf 1990851) (lf 1990851)) (node (lf 17249018049) (lf 666607514057605128) (lf 17249018049) (lf 17249018049))) (node (node (lf 86322065875085) (lf 878307492667850806) (lf 86322065875085) (lf 86322065875085)) (node (lf 565315) (lf 783712104586002460) (lf 565315) (lf 565315)) (node (lf 16846250155) (lf 860285394489851912) (lf 16846250155) (lf 16846250155)) (node (lf 3244337) (lf 1044912086343778316) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9739988966106397196292) (lf 3506539) (lf 1044956066809085988) (lf 9739988966106397196292)) (node (lf 32438747504683) (lf 85769423388688) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929206034056095482002) (lf 7896026213243641315372) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147507) (lf 127556167467044) (lf 8121147507) (lf 8121147507))) (node (node (lf 1543675923) (lf 13087014928) (lf 1062960569982206020) (lf 1543675923)) (node (lf 16308953267) (lf 1117010363385823248) (lf 16308953267) (lf 16308953267)) (node (lf 53332555816989) (lf 837769593765707830) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732084829) (lf 122610311200836) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 48929945329673) (lf 878297596391964716) (lf 48929945329673) (lf 48929945329673)) (node (lf 1531963) (lf 7896071238244798824472) (lf 1531963) (lf 1531963)) (node (lf 16443580645) (lf 981902380738756694) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 828737102790721544) (lf 3293449) (lf 3293449))) (node (node (lf 1269911) (lf 116561320345664) (lf 1269911) (lf 1269911)) (node (lf 12027664488512300269574) (lf 116558702444572) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1135037413930598572) (lf 1062924286098661384) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3506491) (lf 1062930883167944724) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 8707628896098669903892) (lf 155653)) (node (lf 1826967) (lf 105564055928896) (lf 1826967) (lf 1826967)) (node (lf 1035945575395639430) (lf 9150566931048665137180) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449960527) (lf 76972189581324) (lf 7449960527) (lf 7449960527))) (node (node (lf 92919001325703) (lf 3211631) (lf 7969759143044550311974) (lf 92919001325703)) (node (lf 96218878664843) (lf 102265856147472) (lf 96218878664843) (lf 96218878664843)) (node (lf 121510330785941) (lf 9297978762848117375020) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986798647) (lf 129757338239012) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422773267) (lf 138551552344080) (lf 1044953867785797700) (lf 3422773267)) (node (lf 1515699) (lf 136347495694352) (lf 1515699) (lf 1515699)) (node (lf 14832853205) (lf 864791190456238134) (lf 14832853205) (lf 14832853205)) (node (lf 14020102025499227619436) (lf 129755190755396) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 48932092846089) (lf 878307491996762156) (lf 48932092846089) (lf 48932092846089)) (node (lf 11585104751532957909018) (lf 9298023787849274884120) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7986815079) (lf 119860995293274) (lf 7986815079) (lf 7986815079)) (node (lf 3293453) (lf 972852292208853000) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3260747) (lf 801734195516096548) (lf 1204363)) (node (lf 12953329817) (lf 14227996707) (lf 12953329817) (lf 12953329817)) (node (lf 12175256455500754599946) (lf 1135001675372658732) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1990771) (lf 1062926485121916940) (lf 1990771) (lf 1990771))) (node (node (lf 9597722763) (lf 3219847) (lf 972870983906525226) (lf 9597722763)) (node (lf 3020201997) (lf 963864884028997648) (lf 3020201997) (lf 3020201997)) (node (lf 103367511432038939215151126) (lf 981901278542774316) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440295481) (lf 1004400584847409194) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10182728842672787832836) (lf 89620399128600) (lf 8707908156658962727000) (lf 10182728842672787832836)) (node (lf 93696104730989123407855638) (lf 774711505085366296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 70925010313249) (lf 1135007169977778230) (lf 70925010313249) (lf 70925010313249)) (node (lf 2105591) (lf 1004418179181199434) (lf 2105591) (lf 2105591))) (node (node (lf 7969822190145161576596) (lf 1116987273641295907) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1581229) (lf 981868289167409176) (lf 1581229) (lf 1581229)) (node (lf 1621357445551800420) (lf 1117010363386036310) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3440925) (lf 990868890009763852) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9463472261) (lf 3539287) (lf 1044932977064558628) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 13087146080) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129757137682572) (lf 11275206734) (lf 129757137682572) (lf 129757137682572)) (node (lf 9224480056519836713138) (lf 1004421474092253204) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887652997286160605188) (lf 136352529055779) (lf 891810587452407858) (lf 9887652997286160605188)) (node (lf 96218744414351) (lf 116560446799888) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441764505) (lf 1135001672419770412) (lf 119311441764505) (lf 119311441764505)) (node (lf 136905641238713) (lf 1004413779524010034) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7822122132367603810436) (lf 107212853608476) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 66524279136281) (lf 8043555118842196099096) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925349) (lf 963886881375436864) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 1099000919121363032) (lf 8658067569) (lf 8658067569))) (node (node (lf 1286173) (lf 95668451147822) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 7084324429206577840156) (lf 1564859) (lf 1564859)) (node (lf 7449960523) (lf 122608834625599) (lf 7449960523) (lf 7449960523)) (node (lf 3227943) (lf 8707664920497642422284) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 129749620391972) (lf 11208302727)) (node (lf 101716168335497) (lf 83569326358544) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605361361107) (lf 6862972516317008347180) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028053) (lf 111063492804644) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 11745222795) (lf 107214866432016) (lf 8560262128882793775160) (lf 11745222795)) (node (lf 7583670289) (lf 1135012667535654928) (lf 7583670289) (lf 7583670289)) (node (lf 67626072629275) (lf 116559910404142) (lf 67626072629275) (lf 67626072629275)) (node (lf 8255135803) (lf 122608834625604) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 119859855032410) (lf 12282159239) (lf 12282159239)) (node (lf 12953526441) (lf 819738701508034584) (lf 12953526441) (lf 12953526441)) (node (lf 7315726437) (lf 1116998268758130752) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 828737101985251336) (lf 3219847) (lf 3219847))) (node (node (lf 10537312397) (lf 100066497790006) (lf 10537312397) (lf 10537312397)) (node (lf 1663171) (lf 819740901605031964) (lf 1663171) (lf 1663171)) (node (lf 68727060930661) (lf 105012487815176) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326259) (lf 8707836057283482812428) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 155655) (lf 3178821) (lf 8707691946493453205524) (lf 155655)) (node (lf 2214830105) (lf 1135014321366990912) (lf 2214830105) (lf 2214830105)) (node (lf 15638143175) (lf 9298275991627431346204) (lf 15638143175) (lf 15638143175)) (node (lf 110620845065368920025317422) (lf 860288693293219852) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10268778629) (lf 3178869) (lf 990883183661187110) (lf 10268778629)) (node (lf 6862972516324592599178) (lf 117659019165712) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 134704738771093) (lf 9150422824656682041388) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712130775) (lf 1004400584578973734) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 783715955561054232) (lf 1062970465587003460) (lf 10403094675)) (node (lf 2007219) (lf 1135043453861691408) (lf 2007219) (lf 2007219)) (node (lf 14832853149) (lf 1116992771199713334) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245805) (lf 134148203995204) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84628054252200188107210760) (lf 116559776604204) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12550758555) (lf 1116976278525296664) (lf 12550758555) (lf 12550758555)) (node (lf 16040927463) (lf 14227996768) (lf 16040927463) (lf 16040927463)) (node (lf 3178773) (lf 1098953083654275080) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3440975) (lf 909820588183601188) (lf 7158066364012550996100)) (node (lf 352291) (lf 981902379597906006) (lf 352291) (lf 352291)) (node (lf 14698504331) (lf 100066833334326) (lf 14698504331) (lf 14698504331)) (node (lf 7986896979) (lf 81370236092436) (lf 7986896979) (lf 7986896979))) (node (node (lf 11476787339) (lf 3506557) (lf 1098971775351947306) (lf 11476787339)) (node (lf 11611234445) (lf 1135001672419213328) (lf 11611234445) (lf 11611234445)) (node (lf 8191327264458147414166) (lf 1135023665873649708) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528305946681) (lf 1004413778987139114) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1243008891726479364) (lf 107213659275292) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 101717107859607) (lf 116559508078616) (lf 101717107859607) (lf 101717107859607)) (node (lf 12987084341976450695200) (lf 954868686601584698) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056439) (lf 1004423676739420234) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 1135014320024813612) (lf 1269787) (lf 1269787)) (node (lf 16980123821) (lf 1116976278525444120) (lf 16980123821) (lf 16980123821)) (node (lf 16712016103) (lf 9298276025712291807322) (lf 16712016103) (lf 16712016103)) (node (lf 3408159) (lf 8560036924712169029644) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1105927) (lf 3440987) (lf 891813885987192868) (lf 1105927)) (node (lf 100617059377319) (lf 136352529055856) (lf 100617059377319) (lf 100617059377319)) (node (lf 12322920488879339946054) (lf 14228455536) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13724936103172250681444) (lf 105014500835364) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11610988677) (lf 107212852920336) (lf 1062947375842623538) (lf 11610988677)) (node (lf 855780147877691534) (lf 1135007169977434128) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14564368537) (lf 819750797209681966) (lf 14564368537) (lf 14564368537)) (node (lf 136904835801273) (lf 1062954527366152242) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3691192343) (lf 94569275613228) (lf 3691192343) (lf 3691192343)) (node (lf 1405189058262908952) (lf 9297933715856727310360) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1925351) (lf 1117009268706312256) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 1099000919389798492) (lf 8658034785) (lf 8658034785))) (node (node (lf 51129505521677) (lf 95665028358190) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362543137) (lf 8043555121041219354652) (lf 4362543137) (lf 4362543137)) (node (lf 16040960235) (lf 1004379691844468744) (lf 16040960235) (lf 16040960235)) (node (lf 3162411) (lf 8560117989505461846028) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 1098987168514752548) (lf 11208417415)) (node (lf 101166412513416) (lf 92369445945360) (lf 101166412513416) (lf 101166412513416)) (node (lf 120410953375891) (lf 783720900679024684) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712114389) (lf 118753161895972) (lf 16712114389) (lf 16712114389))) (node (node (lf 1140973581) (lf 107215269134352) (lf 9003074058645175894072) (lf 1140973581)) (node (lf 1369155862459154448) (lf 119860995244048) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 9224371956933029675210) (lf 981880382721572910) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 115461539381316) (lf 16846315739) (lf 16846315739))) (node (node (lf 1253401) (lf 11275206723) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 7084387477402337886232) (lf 16711622825) (lf 16711622825)) (node (lf 7852630117) (lf 14227865678) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 1044909887320260616) (lf 3318163) (lf 3318163))) (node (node (lf 221199) (lf 878307492936286266) (lf 221199) (lf 221199)) (node (lf 1459221259480481796) (lf 864776896805077020) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788191944845590572) (lf 1004411577682149384) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3522871) (lf 9003074034455920082956) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 990873288056537108) (lf 1106053)) (node (lf 2214797329) (lf 13087014990) (lf 2214797329) (lf 2214797329)) (node (lf 1777801) (lf 864785697729937452) (lf 1777801) (lf 1777801)) (node (lf 62129856946281) (lf 122604942295052) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1138699) (lf 3342709) (lf 7969885243834116915238) (lf 1138699)) (node (lf 8633913991695749628042) (lf 136350717116432) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1098997070630109332) (lf 8043645201829859950636) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577781975) (lf 1004413778718703654) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 864780748853870616) (lf 1099008059235991620) (lf 14161207443)) (node (lf 16443187349) (lf 7084252369413516525592) (lf 16443187349) (lf 16443187349)) (node (lf 1135028616763703452) (lf 1135023666544738358) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050869) (lf 1004418178912763974) (lf 17249050869) (lf 17249050869))) (node (node (lf 88520954912905) (lf 963877534184423468) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581243) (lf 116558434009112) (lf 1581243) (lf 1581243)) (node (lf 16577781927) (lf 138552693194864) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 666609715228344332) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483101701) (lf 3162451) (lf 1098971775351734308) (lf 2483101701)) (node (lf 1466531) (lf 1117010368419266646) (lf 1466531) (lf 1466531)) (node (lf 1941707) (lf 102265856589882) (lf 1941707) (lf 1941707)) (node (lf 16577896691) (lf 1004400583371014164) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155085) (lf 3408255) (lf 8117540263416377835562) (lf 1155085)) (node (lf 129753983303820) (lf 116559909863440) (lf 129753983303820) (lf 129753983303820)) (node (lf 1777753) (lf 981879283209945132) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950943288) (lf 1044940128319766570) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14295408787) (lf 878301993364799516) (lf 14295408787) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 1116985076766146584) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942181) (lf 963872581281824826) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 1004421478253002834) (lf 2023663) (lf 2023663))) (node (node (lf 6107389979) (lf 864786796906020910) (lf 6107389979) (lf 6107389979)) (node (lf 2072733) (lf 9298275989428408090648) (lf 2072733) (lf 2072733)) (node (lf 136904835899561) (lf 1135043453861691504) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178789) (lf 7969759128750899150860) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764803079) (lf 3277149) (lf 990893079265738788) (lf 4764803079)) (node (lf 127005875314855) (lf 92369177477136) (lf 127005875314855) (lf 127005875314855)) (node (lf 63228026216531) (lf 117659019378774) (lf 63228026216531) (lf 63228026216531)) (node (lf 1675407239156768868) (lf 105015306240036) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 1140973575) (lf 94568939094032) (lf 945857082321043512) (lf 1140973575)) (node (lf 4362461229) (lf 1116994970222805008) (lf 4362461229) (lf 4362461229)) (node (lf 1794139) (lf 864786791201767470) (lf 1794139) (lf 1794139)) (node (lf 9187586568371679461560) (lf 891817741928415288) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5838659591) (lf 107214062026798) (lf 5838659591) (lf 5838659591)) (node (lf 12416639129) (lf 783709905562746904) (lf 12416639129) (lf 12416639129)) (node (lf 1990891) (lf 9150548936441364922432) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 630578717038575624) (lf 8657838145) (lf 8657838145))) (node (node (lf 10478164982626875818004) (lf 1135002774548742190) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 17248559265) (lf 9297933718055750565916) (lf 17248559265) (lf 17248559265)) (node (lf 16040943819) (lf 74773166325768) (lf 16040943819) (lf 16040943819)) (node (lf 3309867) (lf 909804095509397516) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3260777) (lf 1044953867785797668) (lf 1122313)) (node (lf 1044936279962468488) (lf 864776894657298448) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8043744303020015894674) (lf 7084369473998944649260) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443547861) (lf 120959097602084) (lf 16443547861) (lf 16443547861))) (node (node (lf 2214731785) (lf 119857706909712) (lf 972888576092618820) (lf 2214731785)) (node (lf 11289920815357025861650) (lf 138552693194768) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956382669815962) (lf 1135002771931398190) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 122610042732612) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759301641) (lf 783720896249823267) (lf 31337759301641) (lf 31337759301641)) (node (lf 136902151184537) (lf 9150422813661565763608) (lf 136902151184537) (lf 136902151184537)) (node (lf 7852564517) (lf 7516979278) (lf 7852564517) (lf 7852564517)) (node (lf 3211529) (lf 8560054936911655288840) (lf 3211529) (lf 3211529))) (node (node (lf 1319055) (lf 1116999922454822970) (lf 1319055) (lf 1319055)) (node (lf 47834057990151) (lf 1116978477548552220) (lf 47834057990151) (lf 47834057990151)) (node (lf 16980484325) (lf 1044909887320481800) (lf 16980484325) (lf 16980484325)) (node (lf 3359035) (lf 81368424153108) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 8707836061681529323540) (lf 1597573)) (node (lf 6509830161) (lf 138551552344142) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 981879288041783340) (lf 1663051) (lf 1663051)) (node (lf 7584194665) (lf 990868890211549196) (lf 7584194665) (lf 7584194665))) (node (node (lf 2885804043) (lf 3449251) (lf 7969822195638356869162) (lf 2885804043)) (node (lf 7315234859) (lf 837764092583575568) (lf 7315234859) (lf 7315234859)) (node (lf 48934106587207) (lf 94564443078700) (lf 48934106587207) (lf 48934106587207)) (node (lf 2039929) (lf 1044957720237375526) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 963859940656201752) (lf 9002983996548232970314) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 702645111196188696) (lf 31339772796967) (lf 31339772796967)) (node (lf 778327) (lf 981884780768084022) (lf 778327) (lf 778327)) (node (lf 16980484317) (lf 1044943972181205062) (lf 16980484317) (lf 16980484317))) (node (node (lf 119307817394313) (lf 94565516541987) (lf 119307817394313) (lf 119307817394313)) (node (lf 1532077) (lf 963853890657894424) (lf 1532077) (lf 1532077)) (node (lf 66528037642343) (lf 9150566962934502342742) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490073) (lf 801717702841630732) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630618117) (lf 3342675) (lf 909824986230177828) (lf 4630618117)) (node (lf 1315106069256880132) (lf 119859854573658) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1941725) (lf 105564391473216) (lf 1941725) (lf 1941725)) (node (lf 16577880243) (lf 122605479165972) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887580933094851559428) (lf 3539327) (lf 9003001993354556440618) (lf 9887580933094851559428)) (node (lf 7449468971) (lf 1116988373152940048) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769369) (lf 94565516967980) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905775456473) (lf 1004403883919212594) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14295441557) (lf 116561320050716) (lf 14295441557) (lf 14295441557)) (node (lf 9076653868811560468630) (lf 7084324427007554584600) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876611) (lf 1116994970223247418) (lf 876611) (lf 876611)) (node (lf 1958079) (lf 990910671653404760) (lf 1958079) (lf 1958079))) (node (node (lf 14698111123) (lf 116559910821934) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 92369446633500) (lf 516155) (lf 516155)) (node (lf 1925227) (lf 12818571300) (lf 1925227) (lf 1925227)) (node (lf 3309861) (lf 801717704049704972) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764917767) (lf 3440993) (lf 108856349327396) (lf 4764917767)) (node (lf 8486322024707362447522) (lf 837753097467133968) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12470512453668770955282) (lf 136350717116512) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139104664576213) (lf 12818350116) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5301723147) (lf 107214061027344) (lf 1062950674377506872) (lf 5301723147)) (node (lf 7583834159) (lf 981890277923356688) (lf 7583834159) (lf 7583834159)) (node (lf 51133398212635) (lf 864786792409727022) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615731) (lf 1004421476508172344) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282175639) (lf 107215269986368) (lf 12282175639) (lf 12282175639)) (node (lf 136902151184567) (lf 819738700300075032) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990819) (lf 9150566950839874437184) (lf 1990819) (lf 1990819)) (node (lf 141304157634752) (lf 666607516205088776) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 10537361557) (lf 107214598160438) (lf 10537361557) (lf 10537361557)) (node (lf 581699) (lf 9150368772665060474908) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 1004400582565707784) (lf 15772246187) (lf 15772246187)) (node (lf 3162419) (lf 1062926485121695756) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1188959098322862084) (lf 3178861) (lf 1062970465587003428) (lf 1188959098322862084)) (node (lf 32438747488267) (lf 1116978477548142608) (lf 32438747488267) (lf 32438747488267)) (node (lf 121510599237843) (lf 8043600165833586163756) (lf 121510599237843) (lf 121510599237843)) (node (lf 8121147495) (lf 127558314950692) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 10939662352) (lf 1098989367538040900) (lf 1812111379)) (node (lf 12550824083) (lf 119853210615824) (lf 12550824083) (lf 12550824083)) (node (lf 68725718605853) (lf 9150422830154240180278) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889558125) (lf 127556167467076) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 48932092846101) (lf 819749701120606252) (lf 48932092846101) (lf 48932092846101)) (node (lf 32439015923739) (lf 8043645190834743672856) (lf 32439015923739) (lf 32439015923739)) (node (lf 16443613413) (lf 117661972037718) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 7969822176946659196936) (lf 3326217) (lf 3326217))) (node (node (lf 1269903) (lf 963877535526600768) (lf 1269903) (lf 1269903)) (node (lf 12027736546106338197510) (lf 1117009266290393116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 1062972116733624328) (lf 1957999) (lf 1957999)) (node (lf 3522875) (lf 1098959680723779604) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 286725) (lf 3506497) (lf 801722102096216084) (lf 286725)) (node (lf 1826959) (lf 107215269527616) (lf 1826959) (lf 1826959)) (node (lf 1777863) (lf 85769423945756) (lf 1777863) (lf 1777863)) (node (lf 7449960495) (lf 122604942032908) (lf 7449960495) (lf 7449960495))) (node (node (lf 10268778631) (lf 3285391) (lf 8707628905994274553894) (lf 10268778631)) (node (lf 129204361732267) (lf 105564391079952) (lf 129204361732267) (lf 129204361732267)) (node (lf 134704470319253) (lf 954865387127128108) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986667575) (lf 134153237332004) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570256915) (lf 878287699444989976) (lf 1062968266563715140) (lf 5570256915)) (node (lf 12416606357) (lf 138546787385360) (lf 12416606357) (lf 12416606357)) (node (lf 139103053766869) (lf 864791191529979958) (lf 139103053766869) (lf 139103053766869)) (node (lf 14020102025499227619420) (lf 129749620613188) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 84626873552489231146975240) (lf 94568939372588) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11585104751532957843482) (lf 963853888912998424) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7047274567) (lf 119860995424346) (lf 7047274567) (lf 7047274567)) (node (lf 3326221) (lf 990866690986770440) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3293515) (lf 828755793682972708) (lf 1335435)) (node (lf 105563922071704) (lf 14228676720) (lf 105563922071704) (lf 105563922071704)) (node (lf 12175328513094792527882) (lf 864786797241565230) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255348851) (lf 1098955282677751820) (lf 8255348851) (lf 8255348851))) (node (node (lf 10403029131) (lf 3375485) (lf 990885382684442666) (lf 10403029131)) (node (lf 7315234853) (lf 94564442800144) (lf 7315234853) (lf 7315234853)) (node (lf 103367511432038939215052822) (lf 116559776055340) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 70926621122665) (lf 860288695306485802) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182728842672787832836) (lf 107212585173016) (lf 9003074085033454960744) (lf 10182728842672787832836)) (node (lf 93696104730989123407757334) (lf 783718704340123672) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12987084341976450695256) (lf 1116992771199991862) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105583) (lf 972888576562495562) (lf 2105583) (lf 2105583))) (node (node (lf 7969822186296669536392) (lf 1116987276527599660) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581213) (lf 9150566928849641881624) (lf 1581213) (lf 1581213)) (node (lf 1621361843598311524) (lf 9298276023513268551766) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3490077) (lf 1044912086343516172) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3277145) (lf 1062947375842476068) (lf 10000343173)) (node (lf 10847144912193109418018) (lf 136352529055840) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 61028197556295) (lf 117661972627542) (lf 61028197556295) (lf 61028197556295)) (node (lf 2007157) (lf 1004423673115541524) (lf 2007157) (lf 2007157))) (node (node (lf 95118293049483) (lf 138551552344099) (lf 945853783786160178) (lf 95118293049483)) (node (lf 131403384971431) (lf 100062001020944) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711885015) (lf 9298276000423524368428) (lf 16711885015) (lf 16711885015)) (node (lf 136905641107641) (lf 1004418177570586674) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1237015) (lf 1116999920441557020) (lf 1237015) (lf 1237015)) (node (lf 66524816023577) (lf 774702705234247704) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990885) (lf 981901279884951616) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 1044956066809110620) (lf 8658067553) (lf 8658067553))) (node (node (lf 15944730714125) (lf 107214061436974) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564855) (lf 774704903049543708) (lf 1564855) (lf 1564855)) (node (lf 8255266891) (lf 122609103093823) (lf 8255266891) (lf 8255266891)) (node (lf 3260711) (lf 828739301813977100) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 134148203773988) (lf 13355786375)) (node (lf 128105521160359) (lf 83570400100368) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410819158163) (lf 7084333445201925619756) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980582645) (lf 122609103093796) (lf 16980582645) (lf 16980582645))) (node (node (lf 11745222791) (lf 105557411520528) (lf 8707836081472738623544) (lf 11745222791)) (node (lf 7583834129) (lf 6443089936) (lf 7583834129) (lf 7583834129)) (node (lf 104576584825608357357961242) (lf 963865984212058158) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 111063492804676) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642887) (lf 13087604832) (lf 14429642887) (lf 14429642887)) (node (lf 12953526425) (lf 819738702581776408) (lf 12953526425) (lf 12953526425)) (node (lf 7852597349) (lf 1135012667536048192) (lf 7852597349) (lf 7852597349)) (node (lf 3260675) (lf 74771354386440) (lf 3260675) (lf 3260675))) (node (node (lf 14832345237) (lf 107214598438966) (lf 14832345237) (lf 14832345237)) (node (lf 1728707) (lf 9150404801462079504412) (lf 1728707) (lf 1728707)) (node (lf 68727060930605) (lf 74773166587912) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359031) (lf 9003001976861882023948) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3195205) (lf 891794094777991188) (lf 155659)) (node (lf 2214830097) (lf 14228676686) (lf 2214830097) (lf 2214830097)) (node (lf 14564253833) (lf 783720904437121068) (lf 14564253833) (lf 14564253833)) (node (lf 16040943791) (lf 76970377863180) (lf 16040943791) (lf 16040943791))) (node (node (lf 11342520453) (lf 3195253) (lf 1044926379994939430) (lf 11342520453)) (node (lf 8633913991695816810658) (lf 119858042454032) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 134705007206549) (lf 864785691690139692) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130743) (lf 1004403883113906214) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 878297595049787416) (lf 1098999263142838340) (lf 12013707411)) (node (lf 16443138197) (lf 6346382606463792283672) (lf 16443138197) (lf 16443138197)) (node (lf 16980353237) (lf 116560447143990) (lf 16980353237) (lf 16980353237)) (node (lf 16980599029) (lf 134155384815684) (lf 16980599029) (lf 16980599029))) (node (node (lf 84122774184073) (lf 116559775817772) (lf 84122774184073) (lf 84122774184073)) (node (lf 16845856939) (lf 963886878691082264) (lf 16845856939) (lf 16845856939)) (node (lf 16577798375) (lf 136353669906528) (lf 16577798375) (lf 16577798375)) (node (lf 3195157) (lf 8707836055084459556872) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3457359) (lf 972870983906312228) (lf 1089541)) (node (lf 417827) (lf 117660831187030) (lf 417827) (lf 417827)) (node (lf 129207314768011) (lf 1116992774421282870) (lf 129207314768011) (lf 129207314768011)) (node (lf 8255332435) (lf 122605478903828) (lf 8255332435) (lf 8255332435))) (node (node (lf 11476885643) (lf 3539325) (lf 7969885246033140170794) (lf 11476885643)) (node (lf 15906218155) (lf 819750793317302288) (lf 15906218155) (lf 15906218155)) (node (lf 9076798002144061571222) (lf 963864884700430380) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926621024313) (lf 1004418177033715754) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1243008891927830532) (lf 878296495806578716) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 100617327796375) (lf 963862689435271192) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450662432) (lf 8043645209526441345082) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2056431) (lf 1044946171204460618) (lf 2056431) (lf 2056431))) (node (node (lf 3959660571) (lf 819750800632234030) (lf 3959660571) (lf 3959660571)) (node (lf 16980123805) (lf 1134990677303361560) (lf 16980123805) (lf 16980123805)) (node (lf 136904835915945) (lf 136347495825504) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440927) (lf 8707610877302113878028) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006706695) (lf 3539291) (lf 909828284765110308) (lf 1006706695)) (node (lf 96218610196615) (lf 138551552344176) (lf 96218610196615) (lf 96218610196615)) (node (lf 12322920488879339945998) (lf 136353670299768) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1675407239156768882) (lf 122606686879780) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 11611119757) (lf 11275624464) (lf 1098976173398458418) (lf 11611119757)) (node (lf 1071961176664260774) (lf 864793387331960848) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 136903762026649) (lf 9150404811357684154414) (lf 136903762026649) (lf 136903762026649)) (node (lf 9445854497302812360920) (lf 1099000916571226162) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5838675991) (lf 94569274826796) (lf 5838675991) (lf 5838675991)) (node (lf 1405189058732695576) (lf 7084333434206809341976) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1990887) (lf 1135023667215827008) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 1062977062656868447) (lf 8658034753) (lf 8658034753))) (node (node (lf 51129237020685) (lf 107214061568046) (lf 51129237020685) (lf 51129237020685)) (node (lf 8657575993) (lf 774704904257503260) (lf 8657575993) (lf 8657575993)) (node (lf 16846266603) (lf 860268901815189512) (lf 16846266603) (lf 16846266603)) (node (lf 3195179) (lf 8707691942095406694412) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355901063) (lf 3342691) (lf 972888576092618788) (lf 13355901063)) (node (lf 127555698237606) (lf 774704900767711248) (lf 127555698237606) (lf 127555698237606)) (node (lf 133605092909203) (lf 9150368781461153497132) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664461525) (lf 118760074313764) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1140973577) (lf 13086867472) (lf 972886377069330500) (lf 1140973577)) (node (lf 1466419) (lf 14227865616) (lf 1466419) (lf 1466419)) (node (lf 8191345281055680184474) (lf 95665028595758) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 122609640030276) (lf 16846250203) (lf 16846250203))) (node (node (lf 13745439023113) (lf 13087604848) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622809) (lf 7896044216647034552344) (lf 16711622809) (lf 16711622809)) (node (lf 7315693637) (lf 117654187327566) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 1062924286098178056) (lf 3326211) (lf 3326211))) (node (node (lf 86441664369572614215221262) (lf 116561320296506) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459221259480481796) (lf 864776897878818844) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788193594314358828) (lf 1004413776705437704) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3178809) (lf 765693303332306964) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1044916484390289428) (lf 1138821)) (node (lf 4362346521) (lf 10939662414) (lf 4362346521) (lf 4362346521)) (node (lf 1908873) (lf 94569274916908) (lf 1908873) (lf 1908873)) (node (lf 7584211053) (lf 909804096918732812) (lf 7584211053) (lf 7584211053))) (node (node (lf 1006739467) (lf 3252619) (lf 7969939287029645459494) (lf 1006739467)) (node (lf 1417261) (lf 138549740404752) (lf 1417261) (lf 1417261)) (node (lf 1098999269653364884) (lf 864785692898099244) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781943) (lf 1004418176765280294) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 878307490654584856) (lf 7969939304621831503942) (lf 12013756563)) (node (lf 2007189) (lf 954848893110288408) (lf 2007189) (lf 2007189)) (node (lf 1826911) (lf 963870382258569270) (lf 1826911) (lf 1826911)) (node (lf 17249050861) (lf 1004421477447696454) (lf 17249050861) (lf 17249050861))) (node (node (lf 101715094446217) (lf 981891932693938220) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953542829) (lf 1117009266021957656) (lf 12953542829) (lf 12953542829)) (node (lf 15503777959) (lf 1135043459767304312) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 8707529812508821061644) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630585349) (lf 3227987) (lf 828760191729549348) (lf 4630585349)) (node (lf 1315075282931302404) (lf 1135024766928781398) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1663117) (lf 116561118822464) (lf 1663117) (lf 1663117)) (node (lf 16846332147) (lf 860288693830090772) (lf 16846332147) (lf 16846332147))) (node (node (lf 15944059559947) (lf 3441023) (lf 8560262121186212380714) (lf 15944059559947)) (node (lf 1433647) (lf 963865983540641808) (lf 1433647) (lf 1433647)) (node (lf 66526963769431) (lf 981879284283686956) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950812216) (lf 1062954526829281322) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537345173) (lf 878304192388087836) (lf 10537345173) (lf 10537345173)) (node (lf 9076653869361651925158) (lf 6420241640352802766872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876647) (lf 9150548933142830039098) (lf 876647) (lf 876647)) (node (lf 2023647) (lf 1004423677276291154) (lf 2023647) (lf 2023647))) (node (node (lf 10537361555) (lf 864786790463569966) (lf 10537361555) (lf 10537361555)) (node (lf 1135012671697289372) (lf 774711505353801756) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 15638241449) (lf 122604673818632) (lf 15638241449) (lf 15638241449)) (node (lf 3195173) (lf 8707628891700623392780) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 1044936275599491108) (lf 2617368583)) (node (lf 100617059360903) (lf 774702701744422928) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033618214931) (lf 1117010366607327318) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104933028083) (lf 122607492284452) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3154255887) (lf 94562496643088) (lf 972878680487919672) (lf 3154255887)) (node (lf 3154485265) (lf 105558351282192) (lf 3154485265) (lf 3154485265)) (node (lf 51133398278219) (lf 954868685796278318) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302006923448) (lf 1004411580903374904) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 5838921751) (lf 107214867333178) (lf 5838921751) (lf 5838921751)) (node (lf 16711622839) (lf 9150368770466037219352) (lf 16711622839) (lf 16711622839)) (node (lf 1925315) (lf 9298122889031309770816) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 630578719186059272) (lf 17249050873) (lf 17249050873))) (node (node (lf 10478164982626875817996) (lf 1135014320159031342) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1153027620231119008) (lf 7084333436405832597532) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943787) (lf 122604673597448) (lf 16040943787) (lf 16040943787)) (node (lf 3326251) (lf 972854491232108556) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13745036271623) (lf 3309929) (lf 1062968266563715108) (lf 13745036271623)) (node (lf 127555698237576) (lf 116558701756432) (lf 127555698237576) (lf 127555698237576)) (node (lf 8929188018558074372242) (lf 819749695416352812) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618513108) (lf 120952655151140) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10035172900632860393480) (lf 119859854393360) (lf 990902974870536260) (lf 10035172900632860393480)) (node (lf 12550856883) (lf 117654187327504) (lf 12550856883) (lf 12550856883)) (node (lf 1810525) (lf 9298276001523035996206) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 120959097602116) (lf 2072701) (lf 2072701))) (node (node (lf 18143619751945) (lf 783720904101576748) (lf 18143619751945) (lf 18143619751945)) (node (lf 136901614182553) (lf 864774696573861912) (lf 136901614182553) (lf 136901614182553)) (node (lf 6778560549) (lf 136347495694414) (lf 6778560549) (lf 6778560549)) (node (lf 3227913) (lf 8707628889501600137224) (lf 3227913) (lf 3227913))) (node (node (lf 1564833) (lf 1135014320964337722) (lf 1564833) (lf 1564833)) (node (lf 56630687883271) (lf 981901277469032476) (lf 56630687883271) (lf 56630687883271)) (node (lf 15906676909) (lf 1044909887320743944) (lf 15906676909) (lf 15906676909)) (node (lf 3391803) (lf 972858889278357524) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 801731996492808228) (lf 1138823)) (node (lf 6510092321) (lf 117661972848726) (lf 6510092321) (lf 6510092321)) (node (lf 58829979639883) (lf 94569275064364) (lf 58829979639883) (lf 58829979639883)) (node (lf 8657969261) (lf 1004423672578670604) (lf 8657969261) (lf 8657969261))) (node (node (lf 5033287691) (lf 3506553) (lf 8117396148228301717546) (lf 5033287691)) (node (lf 24741897609229) (lf 864785690750451728) (lf 24741897609229) (lf 24741897609229)) (node (lf 65426781003847) (lf 94565516820524) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393833) (lf 1062972118746890278) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1220629) (lf 963877532842246168) (lf 8560262143176444936274) (lf 1220629)) (node (lf 31339772796951) (lf 702645112269930520) (lf 31339772796951) (lf 31339772796951)) (node (lf 778319) (lf 9150566945342316298294) (lf 778319) (lf 778319)) (node (lf 9445872513900345131228) (lf 1062958370959122502) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 119309428007049) (lf 94568939651116) (lf 119309428007049) (lf 119309428007049)) (node (lf 1532061) (lf 9150548914451132366872) (lf 1532061) (lf 1532061)) (node (lf 66528037642341) (lf 117655261151318) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522841) (lf 828739301008506892) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 945853783786012708) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 1117012567442522202) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1810573) (lf 1116998271979421760) (lf 1810573) (lf 1810573)) (node (lf 16846315731) (lf 1004411578487455764) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887652990688889487364) (lf 107212584542232) (lf 8707908131370195288106) (lf 9887652990688889487364)) (node (lf 3154436111) (lf 1135002771930857488) (lf 3154436111) (lf 3154436111)) (node (lf 1549304248956297302) (lf 1116987273641721900) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 136905775456441) (lf 105015306387506) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 117108525670533) (lf 963877533110681628) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515577) (lf 774702704026288152) (lf 1515577) (lf 1515577)) (node (lf 876579) (lf 105559559356480) (lf 876579) (lf 876579)) (node (lf 9445859000902036996286) (lf 1004423677678944344) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111115) (lf 116561320198190) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 6420241642551826022428) (lf 516151) (lf 516151)) (node (lf 7449976939) (lf 122606687084582) (lf 7449976939) (lf 7449976939)) (node (lf 3326245) (lf 7305712370893166362636) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 118753161936932) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 864774695634010128) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120410953392339) (lf 136350717116528) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980549875) (lf 14965833764) (lf 16980549875) (lf 16980549875))) (node (node (lf 3154239495) (lf 100066497314832) (lf 1098979471933341752) (lf 3154239495)) (node (lf 7583686673) (lf 105559559241744) (lf 7583686673) (lf 7583686673)) (node (lf 67626206978075) (lf 864786793483468846) (lf 67626206978075) (lf 67626206978075)) (node (lf 8389615707) (lf 1099000916973879352) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429659287) (lf 13087604814) (lf 14429659287) (lf 14429659287)) (node (lf 101717107875993) (lf 954863186761662488) (lf 101717107875993) (lf 101717107875993)) (node (lf 1597603) (lf 105560633245760) (lf 1597603) (lf 1597603)) (node (lf 3162371) (lf 8707529810309797806088) (lf 3162371) (lf 3162371))) (node (node (lf 10537361549) (lf 116561320263734) (lf 10537361549) (lf 10537361549)) (node (lf 614467) (lf 7084369465202851627036) (lf 614467) (lf 614467)) (node (lf 9224444023324234301610) (lf 860288693024784392) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195187) (lf 1098955282677530636) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1188963496369373188) (lf 3195245) (lf 1062977062656868388) (lf 1188963496369373188)) (node (lf 90068884532267570048622626) (lf 94569274638352) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 134704738771155) (lf 819749696624312364) (lf 134704738771155) (lf 134704738771155)) (node (lf 8121147479) (lf 129749620351012) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422724115) (lf 13087146000) (lf 972892974139195460) (lf 3422724115)) (node (lf 16308920467) (lf 119854284357648) (lf 16308920467) (lf 16308920467)) (node (lf 68725987057693) (lf 864791189248278582) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889558109) (lf 127550328922180) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 31338296188937) (lf 878301994438541356) (lf 31338296188937) (lf 31338296188937)) (node (lf 67623924949035) (lf 864774697781821464) (lf 67623924949035) (lf 67623924949035)) (node (lf 134156258181349) (lf 117661972168790) (lf 134156258181349) (lf 134156258181349)) (node (lf 3178765) (lf 8707691939896383438856) (lf 3178765) (lf 3178765))) (node (node (lf 1826971) (lf 981891934036115520) (lf 1826971) (lf 1826971)) (node (lf 12027736550504384708614) (lf 1135023664799907868) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211047) (lf 1099000913752653832) (lf 7584211047) (lf 7584211047)) (node (lf 3350935) (lf 747678906567671828) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p33805 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1292253c51d094d113628f844c88a3147c228442587be1092214c3df0851108e1ef842288bb0f8422e452b8a3214aa293c5190a4d14a628c8528a423087c90851e38462478a8e5c523239547b61f391eca42708748de51ab8c8646aa8b7c3db22dd483e2b8823ea32b0f748ca51a18a424682167c3c9059d0a36119828c852308cc148428f84660a3a276c52109d910c61f28430866f0f1c19b433b878e0cea19ec3c706790e4e1e2839284c308c413042638462098a149c233052511ee1f3847a88eb0f9c23a425b8462096a259c523096512c629184b0895f148c2574335878e0cd219cc3c706710c0e11a8302852b08cc14a447987ce11e2255c523095512b629184ac89eb148427a44f18a4213c2277c52109dd13ce29084f2880b0f8c202436386c6484a8f9c4c9241d11ce1f38472a3b308cc8ec455f8abe47ca8b4c52322d145c61e391708bdf08c42f751b385e646cc096522d911a1942915c18b245321743cdc89d0f350b4612d82610b260b423d6c7ad03dd489e02083f0a44b04b48e183f0a44704041f7484390c6210a3f4c89d0fd14886328921f87e2487640a8892a43703fc1f752198f2a224a36cc0650db1101603885970809485e07380e5005948562a8802304bd484e1e3868f02ba0ce2908c5190eaa14aa907c15f23ed4836108920b835e0752904c21310ca07543d4c80b0f51481e9038a7f05c62a4a903c2e105ce3082297c5190a5d48161e3815d0669480e0db802ca403217444dc89d113530ae6158b2b06862ca2615c347068a30aa8ffc5910b7547f60328047012547ee3ee880c87df0f6c020812b23860fba617cc2f166947e61f38494a3ef148c34a8401096147d6291913d23c61a5425851f38aa2008c13051f183e207ec0d0486f8b8602642a0828110de1f5e3ff87d6985f30fc1a08c2ea3df07e410281a0a3db044423c51eb803a008c04951e9a3c2478a8f3c0210125479629184d2a3c7019413044738a42148c23951e18b2a164c39f42f3845e0bca110c2210341477e16f8ce088ef0f9c0888476a3bb0f9c23b51db90ee1dee42b877a84bb08c42c8825ca3b31774058829285a70f2416951d78ad2169a8eac2cf23a718443078560a3a315a41f751cf8e5a1c8c36b51cd8e8a1c1a8e5c15f095d0fb601e83ec902b215c40a51c983e207ec0d451c7a2c604aa3cac8570f2947161ed81cf22de465c8e1c8170f2f1ffc3cb51c18a9a153c37a513d8b2e44f28dfc74907a146f628c87510a5946ee1ed83ed8ade0fb28dcc5710b8608b404c823f050246de3e687b4a36b15e483251b38fba1e328d8c3e30a461012365c18502f6402a35fc6bf0d961cfa8d7c17b025546b605182808fbb228c3ee41ab835615d42b89114835741942b69066834f069c0f981aaa357046c23d4325877e0c9203dc03707da01ec8d4c775101d469e01b83eca34b216c3d1c8ab0f453d66112815f03511ba625e8f588dcf1ba4373856084bf08c412f513d846244f21ebc3c30eb60d741eb51a387860f5a274c1b109d14686376846509e1467e403886190c621828cec049021a00b28cdc15d044a0d6c0d45199899616b436751838a82460c2f6519781fe04b211ec56b047946562c5805f07fd464e898919180fa463e3db8775914a1dd236cc07108351b5636c87250da9463644087b8a31708a411e51898e0217b28c3c7611019461614c913087d30f6c1f4518390fa228c43351818c3a17a28bfc7010ca51db63b690d6847f08a401d823ea2fb17042f4476da0a6010c114856307e220543b687bd04790fc61ed83f0a2f7170c15185e8a2f308840d241db81a2076c0f08208a2ef0fb42f691759022220644b888083bf077c06841e383c6034284ec299213945ce30e85a48ed31da44488652847f0aac11f51718d3205a419c48219042228c4064f7d81e63df211dc03d045a0a7c2bb823aa2df15cc02083f0a2db0404096516b8aea08fa8b4c69902d212ba8b3c21303de14ac3d588b310b1459609691638f761e4e4438792a2c32084451877ea2bf1aec360873ea2bb073c062515b829e19fc0c686b90f3a218c44f515983ea07cc169873506753d661df814d0d020c9c35c87e7116622627aacf55054e0a947ac4f559eaa0aa47b746c98152034235ec6bd0d921cfa2f7c59104ce0cb403682608bd717bc29985eaa2ab17042f651538a72169a8a8c007000a4552086c10d021608223e0c58922a6169c8a887c0a2af0f2416851558c560bca3e5c15d06aa06823b8c7710f95207642b881c9033228c41047618ec220628a9c007000216241245151914621c2816c5c30b8240b23e6c8a30f99453e00380030b860a02851c5c30b82428a41cc769107145362c383fc90e7169c3b2c76510e5452e2d385390c991f863b487e0a293208c44b88368f871f0c45287dea28f22943e142cd87920b32413c76d104d1f3e3e188a50f9d451645187c08fa3225c3e851438b12169a3c5c88b0f15059e0b18167005945060b28161005944fe0ad8159005944f60388260a2771fd445988a69f6f0a9c15282991f6d44e683b82a91f4544de84182a91f5544d611880230aa2098a898c229047526e68988a0711da0b7c4dc5131a262273c16d88fea2670b741738ab0a2630b7417388dca25f1cac394912d80d201b4104512b85ba0b9c55e43eb87b60faa894c21f07a1) (ReplayFast.packedGroup 6 0x467298bc4fd1b214c5610981b109f648f691e852aa563084c9584119868a04628bfc6e1035e45fa989cc8126230d140a68681064d4c3e15482a71f4d4c3615482a71f3d4c2e7e782a520b143b683f82a51fd143ae87690eb0d5a449a876c6a90d6243b265dc4bb1af92f365e68cbb09f62f525e6c4f909fe2f32984d1d9046613d405781bd0526155c0165139a2720a9c1528fe4a60f0ef437093058c0221a2981c5e70e154c060b484b2a45308649144b2389f22c8a97fc6df249d4bf610c818ca5f719fc35b52f9829a053c63d4119829a4bba08ac119022a082297bcc3518c249dc5de52f588be12aa979d25b02ba0c2c0d252f1808e0512977c74d043212f49144d398dc21b7c69c52ed86ce0682975c1bb085613ca974c7510bce1b7c27c8708a57b055c95e52e78fee200a972c0a925c94a6e94d83f0a5cb174c14852e3833209ca958c1af0dca13ec1c392b103ad4b86073825705a54b7e02280d0a5bb117c25751c58a3212e40a791c50a5d1e960d783bd041e1e940e880ed01e61eac3cd81868f4b1e943d0879b0ede03bc0c352db80a6092a233c46709254b66166820106794b5e2ed8292a5ab4ac40ea52d3889e4b46417885ea59f05a425852cd82be12c2965c2e518454b2629592c7a3aa1c1a962c7ed1109493e3a3924ea587485c16952c187ce0f9427752bf8bfa07b295ec68706494aee21681bf09e54ae63d78832a56f0d648d192b58e4a1c9c95252b3915e075a958c7a70ff5495e0d786e124ae075a957c0490d914ab602480d0a5570a148ab52a9877a1fd43b78385028e0bbc19c52a7899a069a951c24d059e0b3439a92a2a54b093416992a384020cea950c787102d4a7e40b83f0a53b1dac3ea529b8b4e4a663b2880ea52f01d412092958b3609d28dcd1b901254a4e8ea852aa5231e8c0eb528f90822172946c84b10b54a2e3d388068ecf498c1f8414b907e216429741498296052417987e10ecd06e613c9276836f06dc0dc802ca5131a4439f52878c7a1cfa942c5a725071d943db5281900e49fe430852ea4fb117c278872d095d49ee3af87b5226149e627f87470a5949de0d786e1070d49d62e9828ea4e71c24938c8911005490e4358841094d07b606981ed248548a62979229031947a63a891e9242549be03a926d848209c2935c2cd05a6183c14952698aee499e021926587d2462c931c7bf102d498610081a0a46b0f4491a818ca4bf1bcc27a525d844a0dc48d146098dc206bc1de84ff0e8e084c28c885910b61fd43d18891070e0e140ea81d70e121c1c8b580990b8618ac07f85e910fa1f343ee87b305020bcc342860910d1496e0ae8338a4b31f743d982f30d0a17fc43452578e1222be3d488aea4ab09e415a525383ea08040d1525180ca097a927d1e90a5949362c8825ea497180422752498ae20aac9079247a31a17b291fc213247d49160e086f309e5490e1c3827922ad49062fa866f0e3d48fe909923da34a075a91dd19f0a5948e60d781d6a46f48741f452358f3a201a919c839102548c636f84e6a45f03643b751f5840206a28f4c70923ab224442d51d187e220543d851c58ede21628dfc223234546e60308063041146be2bc85baa35b08948d151a783de21b28ccc01f0125465e2b99220a32715e48ff44e98dbe13a28c4c747230b13fc295517f870e45de3fe8864a2d71c1c2b6870883b701240ed486f845a21ba8b3c51922cd45761ed9176a297159c8a542d184620b428adc3c923a9456611891e880f70f6c03d514d806a464a894c4bb22b530be11891f4985700cc8d748bd8072457245dc56d22fd22e62b691888dd30d1437448b7806e474245acc2b185d22ce1dd91be91630aac8dc48ab87b6469a454c041238922962e491ac89d3146c27448a383ee456244ec3dd2299225e01f916a847b08a411e41e3808a078a445c041232d218e345919890af15ac8c24237845208da13fc22d04fd0a0611682808a5b146429643f987ba0fe21ffc3dd07fd0c9e1df8326849708ac12542478456091a124c22b049109161158244884f0f7c2134239845208e217ac22f05e920c61dd912887a30eec1e8480b80820faa22dc3e108b50fee1ee83fa87fb0f741fe445987c21162227c51f089d1ebe40587ae9013202c40447fd90161ff23f6c80b0fd91e7e405879e83df218c0f747a790c61e9a3ffc86310611e76431879c80271ffc00947bf8ffe1efa3c3c7ff0f0d1df63ff877c8fcb1ffc3f2476b90ae1daa3c2c8570f0920ee42b883a9113222c444482f911620ba420c89d1081224645588a8909722ac42547f791561fda434c8b310d11dbe459876e909322cc424483f916620fa415c8b310551fd645987f48fcf22cc3f34887910e224242ac88710a9211e44388468fe7221c3f94853912e214a411c89710451f6e44b87da8f07225c3c1460d914a18323f8c8a50fe11f6645287d88f67228c3d9475f91461d7a41ac8a310691c8645c8720910b22f4390487b916a1c82436c8bb0e4121ae45b872090d322c4390460d910a18322e5c87b0b951506435854090cf21a42a047b390ce15023d8c86d0a8107be3d881ee8f5f1ecc0f747ab8f5e07ba3b7c7ab03dd004e3b780128ed71dac00947678ece004a3b1c76300251d7e3af801287070ef41c14385877a0e121c3c3bd070d139e28d84e68947147425144a58a3a)) (q (ReplayFast.packedGroup 6 0x15ac89893af1bd7377c6e7856b0f7a20541f887b70eca39346e78deb1bbe15ac6f293c71da210547798eb58d62169a3b3d3af1bbe373c2b593e70ece3ad29fdcdcf1bbe15ac75ad1310f7222042208eb48ecf4f9c9d78ddf1b9e15ac8988ddf1b9e15ac3b353718ad64dc29f3d3af277a377c6e7856b07e2205c3df93af1bbe08f46e753bd9c9a4f9c6ef53afa75e377c02193bca75f4ebc6ef803b0086110470853af9b9e377c2b593af04714f5e6ef8035008637929d7cddf00861ee44408eb59bbe373c2b58f052302170c2e093ae9b9f3ad46ef8dcf00863bf275aceb51b9e377c11b87bd102a4f5c9fd4eb59b9e39346ef829705324e4475a53d79b9e4f5a9fecddf006a0fc29fdc3f11df94fb607980be9bbf4fb46ef93e91cb94fb672e8e4d27da373c73d861d0aca0f1c1e4806504c616049fcc5a527ef21dc40a83e8a7eb10e473253ed9d0211046ef8e03007a39726e5cdcb006e00c47084dcb9bca00f46e553e585ae0b8466f47818f021dd403e53d18c3a0aa42f453b78b0e16929d3d3b710fd4e1e6f280551dc1377e72e8dcf1c9a377c9eb8e7b07e2203c3b293c727a23962816c2df05ce2d3a6efcdcf1c9a4e4c9eb8e7b1cc2374c2c380551156205c407877d0eca01f42d293870c3a11047404dcf9c9a0f1c1e4825d04ce40b46e78e5927ca39726e7d02d1c9a0f1c1e4825d04d2373c9d38577277a08dc6ef8e3aa77b4f9c7264ddf9c9a40b41e383c904ba4e9c6ef857704d2373c2c88263009a1ef46f2877b27794e9e1e38e4d07920974134902d1b9e4fb48c54dcf807e4e9c6e753eda05a39341e383c904ba09a43de881527da373c01f83f11bc94fce0be812aa7e318e48ee53ed8f7a20544558e4d205a4fb46ef53ef820204aa6efc3c7079209741338ddf1da14fb61e383c90b22098c02693cd1c7540b61e38e4d0792097413493ef205a15d49f893ed1bc94fc6816803527de15d472683c707921644131804d23161ef43dc877b102a220403e88ab27ce03cc7088441086e10fc7828ee71dee45563809154a05b4fbc72683c707921644131801f009a09741348e5d1ba615cc9f483f1102e1df403e938703ca4ab42208437087e0a5c1568e811cea40b4380915ca7df4fbc18b8f0aa7df4fac2bb83c71c9a0f2412e826927db4fa493253eb862e3a1a9f4c043006e374a9f3c29705324e4475453e5878e0f2412e8269272639846e98e2b006e05e49e787790f2604ac9f1c0ff020239549bf8e68a7c346a41f853df8132026c9d7cea9275e3b9a9c3c0f31c0538de01b83f1235201f26efc3c70792097413382691bbe396402185770b22098c0268e37270e1dec03f817b08263b6a9eec037102e203c3be876500fe0d148eb53db8efa01fa9ecc345068e31d29c8c3c5078e0f24147939105194f5e9eb856b0ad239729ebcefd0aee39ea9eac3c5078e043c18153d385ce0b7c66b53d1a72639849b186b1082a39ba9e2c043278a462a9e7c05500fd4f3601f8179267d4f2e079807ca79318e4088848723b94f1e132825a9d4744c442b829726ea3a8a9e2c7b727871d949b153c1a766462a9dfc055277b05e403f53bb81520a529dcc099017d4ede3b285a49bd74e4c1e383c90b02161c13180651bd54ed62a68262a7671ef440a88aaa7631efc11e53af878a0f249d6c5dd01620a529d5c84310d94ea601a823ca6b34d6445d53a7806a00cc715527fa4fe1faa9d2c2630a9e0c0a9d1c4bd1b314e562b39394a74320e440d52858ad64a1411e539f8aea462a9cec4bb097a2bda57dcafb14d212e4582539ba31e44c29ccc51f01c607ba9cbca5b0686297a9b4c0ff26d14e5631593848ed71dac3de5393878e0f242cbc59700e2098a9c8c54d1d23007c1314e4d9d2249a4726538f8f7e462a9c6c57726994e2e0c2807e87f3161c1fc53898146172421453878f7a462a9c2c6a90ca14e0e0e286f7076d4e0631c8676a6ff0f141e3811b8236190c1815255816a49529bec2370f071e0c05f537ba41e1ee444085710bd14de66b283451a0d4db61e283c926d94dde64d834119054dd61e283c924e9486631580ff24320bcc3f187dd0f2a223409583470ca148661a183410256486432853738aca46023c1c7830f714dc63b3823ca6df20541f8536d81520a329b5c1cf02594da6095916304794d9e01f93658256458c8c553638b0e475a9b0c09103514d7e319810908b54d76898935b8ca24d6644387baa6af18ac32853558c7247b29a9c36f027a069212dc3c70792019412d532989764ca29a8c3bd0dc221a29a7c7e710014d36021926387d2498c8985003808600fc801534b846608c4167528788de12ca320c641250d4d263708708a55700b490b92aaa68f00fc11b53458cba19bc8e95343a2ae0b4c14382510ac1150641c8540a5a7087406c92d30a5d4d0601a8575267f01fc99ed18f23154cee029803700fe4ce68d483eaa66f086499ac18b0f36217429746f383821bcc27852c98e8e4b22999c1af26631b841c2532f8e8e13e4296478b841e216442f876f0f16071c07b512f8e4e44bc169532d8d0e055c193531b86e64c6a13dc27b24ed4cae27f81d6a653053c33f84a4a64f1fa43fc53258fee21ea991c4ff18a14c8627f9256a63f15dc1f8531d86d24c6e3ad91a28fdb14bc98887ed10c94c668a0802d05f20ce28cec0a90466) (q (ReplayFast.packedGroup 6 0x2c7292cc35f0675491e94c85a49d6b15a475a5233a73a2bea90fc567270946ce1bd8292a2a3017c124514988b600341ff48298b92026414f842910521efc8984ef78dd613b2766c09b017d394604d8e509ceb161c02a83fc9ca3170421343298652098271dc58925b538ae1be91309b9f451c3b14dc38f2e04aa45dc69926010ee601d80351ead0dfe91983f086fb451c3db41f79cd207da190c57727750afe153913083ef07dc0f487671d7e384471d8dcf063a0c841918ed11d9a39447828e75007e07a475f80ff1c220bfc75482a122621ef43ca812d025608343dc87db0f76221c3da87dd0b86370c3b3822b07720f241e1862b05ea194c45d837d06fe1bf471581d7057e26dc3d0925905d5394607f82b306263c2c3158e509d9b15d473a4dcf807e03fc3b38dcf048d3a1e2ba862b23160bcc3e1c7dd0f69091e74387b5231614d429882f30f86091a743d1450fba3b3273ac3131e15373e17f8dce84ff09fc7544e51807e15d4728918a9cd349a40fb4e61a48e462a728c3c507861ef43dd8795110e04b49c186529c570bcc17a831d06fa075c94588b29bf304246fc4e0385424e326fcc63308b936f69cc886c9a274db47544d0982f601fa667c2df0491332e2bb8b2780860fc2449c5c30bd91f5e40488a085834fdc8eb42bf8ece0ee415f82c1234d09fe15c876683ef07a472e81f71cb239541e283c306220c4c7158e8701fe0104315827f0fae224c3ca812d038a332c1db47d78ae601041e283c30ca61bdc59383b684ff18ac2b9804107b6380c6de8767052e0acc1568e811ca2170c15c8d0911764a7c07f876707721e5c3eb87e500ae04b4095827f05e606bc106814d199d3426020921e999f1dbc3d081d699973a1c315857300821bdc90f865280af08ac04e805700252d7e2a2883b8aaa19da0fbce550ece0c7470181f70a6a15bc2b98e811d0e0f141e1871905660edc18b81c51c5603fc02091b283ef39543b3831d1c060f1c1e181f71c562d7c0b6883b1a020d1c18b8e550ece0c740248e870c5619440f2888d028a1f7407c82f2907739540fb8e2b16be1d9c18e833f0e561ce46658e87107639a42408e6f0da61ab41e183c71a120f2466782db159520ee3158767063a0f1c1e1810905e61f8c3ee883b111a117432986510d5a0d1c737814109162f7c27e8e7499971d9c18e84871cd204246894b5f9c561d9c18e833f0e560f1c39c8b5f021239a418b8e871996120473786d30d5a04f45b44ccb878e0f241e18ccb1a020b6c5624b5f9c56380c5af93eb0ece0c743158df896bf1d9c18e83c700024fa45af8d131d0e18ac8a887df0fba451c3f8888d0ca21ab412283491cde0ae416a81991ca20ab459c4d13890e39a431982f323f60fa25afc33f0e560f1c39c8b5f062e066474386d31cde1ab468941f79caa380c02080ff0ece0c740fb804507de39840be8e6f02da0cfc3b3824101263bb620c826e9cc301340338e610b16092c594d36f0f9107de3b3811f067e090410181f7078e374c0d0826d02f22ca2766c2470a720bca6fcc2f326de1f8a0f4cecd03d24e1a593c1c524490bfe156936c83d33b3472e93c71c0607a49ea8e2b00820f141e3830301f24dfc734862927ae19448b788170f2e04b40958305041a3bdc72c41e9a6fe39a431485551bf239440f48e8105fe110c21d8e751cca028c2e484d708ba452421441e983d20bfe9f182fe83d307a417fc30b1c5507a69bf8e690c523bb444986530dee047c2aa8df91ca20bfc2ad82350ece090410183c503ee0f241e187011cea0c140f48e59076e0a5c15c80c927ce01146e981a104da05e459353e78ece37e472882b900820f6c115802d009a4fd4051929d11494f5e7768892a797451412453c79d9a4f1c2b98e5ca78f3b349c3c30d1d0d3b3676685770aea4e1a766d2671d994ef640b87bf2777010c8c553a587e24e4e8ba85e8a67f014c99f538f87e248cc22d4ef78c8e4dfc17783c5078e0f0c1a2834719f234040d7849709ee075c3d087f5070a4ccc31386529ddb20548b74ecd8616384471d8ecd1dda0ab47544eed8ece00fc9bf8eed1d9a0a5c89887bb110e1ef43ca87b5106a1f34080822b0572229477393870c5245b4329845d09fa10e477b5387861a3c2a766c76707920f0c9b68ea905320ae4751ca9918ce0b9c6364e4da71e22526fcc3c507924eea6efc6ab0ca1376e31286509b9f0ae475447679bbe373c2b58767006a376c11e87bd102a4ff470893bd27f5376e6ef8767006a01d46e7856b1c9a4e4c11e87bd0ef620549fe9387279522e62e188b88ecf39341e383c90ece376c6fc93d50a9e098c03293d69bf3377c01f80431c7537ae04d84d70851376e6ef8dcf1bd608f23b3cddb0ece377c6e7856b1d9a3afc1f888170f7e44c442b8ea3054e37e2766c7671bbe010c75f4ddb8ece39341e283c7079215342aa8263004201941818dda9d6f00941814df98ece39341e283c707923b3475b8df9052a019401293a4a75f21e43df8238a31b08e48c685e89c131d948b947679bbe39343b393af052e4e449e382991c114f1e1528ddea75f1d9c9d78ddf1b9e15ac1148e4d27260ee49e3807522621ed43de87b70ec21dec40a876527fa370c7708e11270e0f742c393cf27be0ffc03e85a7042a053c3af80eb020a04243d7884526514f1e9d78ddf1b9e) (ReplayFast.packedGroup 6 0xfc422c8e8b102e1efc01e823c88b338cc6f9804d002200f473e93711c6637cc02680110a7600f473e856907e2203441a92211cfa1aac7578e57060e396a008d405096a39f47758f0f1dde159c3148585082a1e0400884591cbd004626b83df1bd6209441388390f62004422e47818a4616242c386ff9d26101477244599b8239f434f86a7007618a46f48459276220f222cc5c50a2e171c436884310c2135c04d852108b211740068153020e129c37f852f01c235ca37fc1cd01e21e0405e45859e1e501477786291cfa159c6e084b50a2e397c11485850a6e1bee3288873111d161626b86290ace0f7c6f58825104e221c41c87b10c9a116422e85830b0a161c37d86ff02a6490a026cdf31c6639f439487370d9e01347758f0f1dea1aa46b88d771d262e247498ef5040a148c39b85211b1236746d58a3f092212e48d58ba71d820cf40cb8d1f063a3b4a5c4c58904561aa42b383df09ae3bbc23a8eb3171218946ed4d779e1e3bd4354856707be148c29084051dca161c6bb84d71dde0f9c8d584751d663b045c48625045e376e3d9922c9aef081429187370a4236246ce8dab147e124425c91ab1d662e9c2a7819701220ce48f144dd89ba136c8d34d719cfa1cdc39486cf0a4637a40188d711d26101420d4d719dea3c3c35485670b12014c2d3887710ea1dec443807f281e376c248404d9c6637cc73e8569007a0fc440b87bf009a35c4354823d1ce535c601e856907e2203c3b28d7123ad2e8e2918e99080a3c5a026ce7d009a16242c38bf4809b39f47a2803d0ad20fc440688191e663a6c4078765102e1df43b083db0a4614848eb86b11dbe35dc759854f009a0f9c8d583f31d9e08bc3d98ba31d42333e20d819704ca47f25d1c3f30a424654a0684b70976107c5d18197083501368a28e7d17ea3c8c8d8840b009a333c6ff4d779e8a148c29084911e76135c6c284b71af535c62b485390b12161c5fa803d24412fd62918ea1080a3c8a5c4c523083e35dc6b884fb09722fd409c8b889d67148c29093849d37148c290853b0c4a37ac9c28f3a9bb7148c29081111bb611ea6f9ce331cfa148c2908f4d0ace3acc77d8df31e6e0f9c8d594051d963cfc31586a9244137ce7198e9b08a6124420a8e331d36114c24884071cfa38cc7a685671df637cc78d80551d8b03cc71b4e9b9d363ace01e8efa9d373d3473e8efb282a11d479b86291d36159c796809b07be14841f8880d102e1efc3d98eb31cf23b141528ca49d8b0a5c7624eb388ea3cdc1ef8523282e107c6b54e9b8a4616242c38e9b080a3c6a719ce331cfa0c5c759541788ae1d7ca0b8f1b093a015479f84151be5505e29184051d36102c0298df2a82b08a473c54138ba617ea2e5c44f0ffe172aa08c4bb0b4d3ace23980b503f207fc2908e471c8207ac72184d710522fdc7208e4708e6390c26b85211d4b02ec576482989ae148465284d7105239242b285c11bd6206443e9180905338bc2b588289c6739f47528eb3282120a601d82af105238caa08ce2f0ad600ec76287bd102a0fc471e4ec58ad600ec8984eb39d4a0a947174eaf89ae37e2756c7650b413a9673e8487091a50447528099045a3ab479f8f371e5a3bec1f085c90ad200f41f8880d102e20d41878ecb021218cc22d80130f661274026858123623c6a756ce7d090e1234a088ea5013208b47568f251e523bac2b4803d07e2203440b88351d5e14ec759830f1d893ace2438f2507c2123479485230212116c009849d1e26101474a8053081637ba757c83507c20264116830f1d8a0424319845b00261ecc24e804d0b0246c47894ead8b923ab477784d71bd6209441c8df9061e3b02756c5c90ad200f41f8880d102e20643df8deb10ae39aa752ceab1d5a3abc7598569007a135c1f8880d106a37e41878ea4a82302d422294098ba615f438c82af0bf54f5644d886a9e0320e49ea4e7d9e02502440b87bf1cfa010c780857723155026780940907d5503ea0785231b0212e46c7540f8a4632ee25e8cbaa81b017c2c583fca81712f46b85409808639f2a03c2190e9a14ac427d2010d712136314919680af18ac3cb857307b6222c07f86530ca208340d8863105ea0bcc27e84e7029a213442787e90ffa1ebc988805724ed50162408474a747148c29084bb2745500e3158652a803122c8f253ff904246ea9fec5c1106e20e441188130852000c8dd53fb81f20fba9fbc0530ebd4fd63b48812a7d70b9457648b9854622e26c8c56f07dd2ffe2908bff1b1613ec6c853e98ade45729f3c7850f7a44c22eec521016302c42ee8430a7c71c6c28a53d78f264f5640983ea89430c4c0d240e18942127c2248447234d037606e80e10ebd4f1e44d86b897132e2425b8b8c962f148458b53a58a4614849c34ba986720cec17d82550ac12c6e58d93a5174613fc5d453a589f613f45d74b1797222e4c27d8b16a73315cc1f74dc39016370c40b4127a386049a950d2a11d994e16088847aa6ff221c43a44758a46148423a4e21a6fe4e1471044738c7211ca23ac11108e94e1e1f391aaa70b15a41f888170f7e4e12667c5a5199e01f29c2d18b1c0d4e0e4078765102e1df42c380550b4a0b9403e537f8086381a385c7470e154dbe5ff930189f22fda94fc5c1251715bc9d246318c621b8417a4375844a0dd48d14b23846209ba58dcb1b1646)))) (q (q (ReplayFast.packedGroup 6 0x1a7e291852107ce46ac4138db91ae21e049d487bb110e00d468f8e870f6e1d943da87dd0c5615ac42181030a2e194432993690d4e1a7c98886310fd221ac30c85a49b7335c43c085230a420f9c8d5882727521eec443862b0ad6166c15f94050ca21aa45d146ff8a461bfa6c4c47f08e5347e08080ff1a3e209432188269aef458c4144d718816292a68fc5230a4203e4080847b10492fde0f292ac97e704049f94b898fba08bc3d982f50b7a46ca525ce630ad6499c7724a25a506462a45cd15704c5209e2918826908b01041f8880d0fba03fc179931107dd210e2918dc5080a36fa3c7c7750f1d20a601f812a904f3b0c2028e8c904b148c74b84051e29208618782be8f03148c6f684051bb1040e081882100861e02410c53123161ef440a87810a620fc23cfc04324411b8e13291e28b9745143b941038a46040a2e2c56b24cd11d62438474857f001c70082bf08823922055c521015610c215fce2f1cfa38f42b5804307e2205c3df82be8b0b390c9c38e3489b7001c22080119c423852003c007086a004226cc48308e500460088e2f09b2004400385dd1cfa394c2198e791cbe136c745803d0b860a8c04c85650a4245741f8880d102e20d43c3830f0186395c27e84ff1bf236142438e6a8a7b1ea44424525a532475a26dc3db117245d41f644d980223a12251c6291bbd1166314865081d7014c8a6405d89f632da008c007086a001c2ee8e7d00121ee444087bd102a0a9401d856b07e23c2475585c32301001e73e801100ba001c2b5803b087a00243de881501d60fc478440eb9cfa08a42b5803b054a00243db87650c3a116407585a488b3170404d81510946123c26c4009807615ac1529130800f004402e8459087a39f401e81511e123bbc2b2803d0012000c00385231dd61e042e0861d0552460443e88190f6610a431484551e1e123c6bf44598022116421e8e8488b301740088459039a3a2a22cc01100ba136c1548e671cfa15940a884590b820f7c73e856507e23bbc3c086290c3a460443e8a250f6511662e0809b0a42205c408878708b1136e73e801100ba122c29282a909b514962b285370a7a17047758f290c3a0fb435485039d5a203a26dc01100ba39f42b2815109b63c9477583e10c3a4e4c1f644db8e6e191c394801100ba122c3678e7d02a20f7c26d85651dde1e0477a86290d52460430e887d14961eca26dc61d253d13661ef87b50f7a20541f88eef1e1e1e0431487b2894714843de87b90f0a116644080c30bda107e0e286f70a290ff62c48053049108f62b59130839b079c290848f27c507261df868110d1054e2e9829282a3121423a41058b921eca081c5890b0e03c672784051cc502f60cd940080bb00447208e3d007a39f42b483f11022220421e8e490b824f42008c0b51cfa148c0fc81ff0a2e38cc0088e471c8236e40f58e4b07be026c2b38e3d007a0fc44068817101e451440c877d0f0e1d9405e84b502060174214853f0b8a171c0828e3f080a103c7188dd100a603c43af91d700fe092c0a8869f0d561a9c3cf818a820b392c7238e3d0ace00f41f8880d1032026c05a81f903fe07ac25a805d0852171c2e2853f0a761094081876107be11240a9810507fe015420a8dd0820b159c01e83f1101a0fd4082875e82a7391c05a81f903fe07ac2908453092e2fdc7528828820b054c2b3803d07e2204c42a88871b72148c28b85211c860f9c8d58e35020a072433f86508393129442288410f5e21ac0e685250a0501760818567007a0fc44098887101a1d841ef8db90a46145c29084d709b6390c1f391ab1c6a08bc31593570d3e1a9c3d985c5083e21b442181c90946129402e83fc8393148c6b784fb17e5040e29185890b0e38c42028e3e817b392c7238e7d0e521cdc2908e450d9e126435480519b12363c27d8bfc809b013435586a91db901367a286b11dbd00466f98e331cfa0134a02801107b615a401e8051017a3c94799862907e2203407587b30452399a075c5230b12161c74a84051e2502f601e8e7d0ad20f6ca0285230a2e026c0e48dc91e76040c45b80eb101a205c4078761228a20643be87870eca10a421380f109b602f478a84051d2e16240298e3b04924cec2d385a50d02180c0a686a709b902f62c38055088e02f41ff41c9807a37ac083c82107e1040ea02810680a337cc719804d002239f4a02853702063c9479d809b0b8a171c0288107882a37c2028d40501e6014205ec5a700fe1a7c35393ab26510146075803d0ad20fc440b878701e2203c3b28dc90a2e02f40e491d71c6e1a7c3538051234d03ae2b4804f01d5040e29d8df31c660134008803d1cfa15a428b83f1101a205c3b088350f0e08f46e38f33104a37bc22c845d001e0034081810709b21814078858501d703ac71b4585a572113a078c03d039a03c405e44d99cea209a22ccdc7007a15a41f8880f0eca20348a287610a6e148c28b86e309b2116473a8f13080a3a540298e3b04924cec2d38e370b4a1a04301814d0d4e03ac07891a688b31b8c01e856907e2203441a8761102e14fc1ed858508ae116406e80990b9516162c28827880e3c4a22cc52308ae11640098f1300a6101474a45cb816a172a412c4150099172e30284450bc2172a3cfc79f1109161629d85372291116622b83f50ebd08f66f98e33009a004401e8e7d0ad2) (ReplayFast.packedGroup 6 0x4b3e16d8c6ca5730b8c1728a86a55700dc2e5c05307fa172c03e529b80824a663159196a50f053c914528389961b3a93cc62b01fe0bd2923d24707e148862a285432441499600780c2a40f481c60a525981fe136a921c4ff183d4906184857ea45b226435b5221858e097c00f8290a3a30b1c14751c5987a2a1c1728c14a36f15a494d518d8ae246328d9d34b255546c68e99342a35708648e2486f854621ba74dc6911d35377e2b38ddea30313e497f5173807e4da28b2c569278943b698790eca2c71d14981515d84264caa8acc35525e5096e12d91589c6b163471a491f8426247a6e4c4fb1b91052e25b814aa29b00fc8c551498ad2489a75ac5891d6944be01e83f09e9b133c9a94f4589f64c5a79fc22525d93ce6073912e9e6f143c92046e98e9a1ba2765c2a31d9538ce0b28e32847b00d411e4f3382ba49621dcc04307713cb634892869e4b14349754f1b842649e21f6c3db07d9229611688a490631d544184f1785624b9278ac48726a93a7644b8e9c9e2715a44554ecb8132170c1404ead8ae60fc2752d26b05193a6e2ae855b02ce00b420184b09d3315a49dd4e958d324b3a743c58d0b1e1cfa73ac4ff23d139062848e409c8f1a041924e45815202948ab4e438a5a4b442284e4188be38fe0dd84f09c771bb40dd846b0a1a13c2218c5d5086138d62e685790ac101ae03582089c67094c19d4e3181fe36e2710c58904910c8619082391d520a847824e09842e062a48fc4fb0a55247648e891f0ac11a7e25b869e9c03036430084509bfb02a41494df98e4e1cbc38f4df38eae1b3a1bac75b06e937be2658deb8cda1b526e4c1b11b91376e10981d49bb308749974dc98426075a6e3c2e305ce2a9a410c0d901ba1dfc05f478186860d045d6469f8e9a4bea2a0cf330bba3aea26dc62b05e5052e3a6821902964ca20ccc19908e60f74081859b0d3e15a43c08007057e136c23a88210a82386c7398f431e6a3b2411480430c6647442de85c101563ca22a0c8210b361e0415f8475000e1a7c2b484730a82382c70c8e070c66042424e8043271d1506410859b0f020afc23a847309b61a7c2b48103086e499c1ee8e571cd63a14733822f093a18cc08485c10a81371641a845a9b8312749af4d1f83ca02a415692ac9043166c41087818f02347c34f85690332370490d8ec89b83347c34f81990ad24e949118f349b7f040407f8ec69ae30d6c0d247819a3e1a7c239856900820fc4406876102061e041ff800d07dd1e063c084d90d3e11cc2b4804107e2203c3b28103093a169430e843d1e711e0668f87810d3e15a46b880911b7e4fec6c44dbf8d3e01040cc856907e2203c3b2811f0926040c29191d71b37311c25b8c4a9ae3347c34f819908e615a402083f1101e1d9408f85231ae236242498b8f172612dc9b14d898a4614846bfc63908f535c668f869f0ad24fea68fc69f0ad201041f8880f0eca347c08185a49a3f066468f869f0ad201041f888170f7e18747a18e730882002470d4d1f8d3e11cc2b4804107e2203c3b28d1f09764d8a68fc8970f021a7c239856900820fc440988470a46347c25f8d9f0e52148c0fc8c5304ca468c9ce82e71aa1347e2b4804107e2203c3b284bd26c51e060cc847307e61e0234fc19908e60fcc2cd841b0d3e066429185211a3e3bbc31c847b1cbe03e400c856b007e4d9444b80651ae23bd268fc69f03323bd472f8d1f02fa0c4c7694d7182da05f404982651da5347e01f856b02024d9234fc1991dea11cc29185210b36001c15f84db1c2a11d47848eef093a1a7c2478efb086e3bac26b861d1b351a7e78485230c3a35fa0ccc59b03321a7c78484db03321a7c7848e5f0ad6362477781011a3e385438c8d711b7300fc8b2918a9ae314840e281cf1df6122428a4d1f83321a7c2208f088d3f066434f8e5e916f10546f4469f8206105434f8de8893f4dbc5fc4199893e066468f8415116d347e2b4859b006e347c00393c11c0d347e01b84730ad24f849df48b78ad2166c6e68dd7000e00e4932462f87120ce2271c8170f7e002224fc5c50332381c23981030ad2166c003803907e2203c3b285a70b4a1d2c40b877d101a20d43b088b7020212d432385171b7610546eb80551cea4f3c1ff8e370c0205bc0bb849f25f6036444c88a10f5e21a4271862f08b922de0cc85691b12166c70c800700720fc440b87bf001239aa0ccc473116e06640208d890ad20fc44078765020645cc2208f38833315a4291859b057e50142468e6b0086462c9e293b30d3a37c40cc84d2916f22dc23985691a3e15a4291859b057e136c2468e850086462c9e287bd0d3a1dec269816d03324f3c6fe4d1f80820fc44068817106a1efc68f843b0886462c7338e791d5e0c3472b4d1fa3163a125d1c74d262922de23985690206166c45b82bf00820fc4704880e916f15a4933848d116e00dc20a8dd6916f15a408183f1102e203c3be87650b4e1a748f2841502da4f3c6eb48979c9e15ac74992650086393a2a0c54108b5210e1148897236e2292413c5230d8e067c269482580664efa239c47301e11e062cd841a81e3148c07844739ae21e0401a856b231611cc41283e11ae21e043de8815116e1bfa34fc0350ad645cc15388790f7e08f2239cd710f0200d429185210b360f9c8d588270d3e2fd4239847508fe0afc9b4817b1745)) (q (ReplayFast.packedGroup 6 0x512ca2b85b7256250f42058415289e51142c386b10581518e6d78bb11b4b12e46d254618b6e09baa2dc61f075e01ec45585b728b5517e6c98d4b06863442a2ec2e305ca2b62a2dd3e50e4e1cd413782c72562515c20a86d7288a1ac4a24945985c60b945715457a0b2315614e9026915701ec1d7861f0e4e515c95c91a3044a3154455857b083216cc89b91390d5a50e2455d3031f36488445182b700ea1c9c39a88ab1666316c616811918be105436b52efa5de30eaa2bc07b075e187c39392b9286301148d182252332078a91ad1451c411f9e3f3932c9f331d3c91a407b875e187c2a285430e4e1cd403d9431234607cc7cc826d1f360b1c8e882910712007c19c8262a8a733cc16b8b089f3350c439391a3044a3e647aa8c5528ae514c599545785ca2954a29c185236b104c89c4f99a6060adc2b18f551f3643b49108f9907fa16248a288710b4a0b9430e91b4a8732a541728c5ea86350c495c46218c424e767e7829b2141315698690588c430aa414e8fb080f70ebc30f945328621c9c8d1822303e61cd4310857b087e16cc2048413096201ec05492ad09323154995c2e5151501ee2d9857b0ac650e4a1e944f288a015462a82e5152a4e7403d46218e4e468c111822503e202d42a285630e5e10fc21b84f328aa50e4958943d006e0fc440787650c42316c5998bbd18b24c4c2d5462185ca4cac3108a55152229b45478185262951561ca8dfca8a70ebca189452a7cb4f9417182e505b22acaa1fc06d04c13e6e7cd943e875f0ebc20b93e2a8a74ae430f5235842e48d2a28c05f1c4150f6a1e9064a89f40ac14e906aa89b33d416b8b0a83bf029c0ef544b9bfa0e64364544996120b846b25441a0ca0aa47d05437843246027ccd02305523e62455d0ed05ca510430e8a55244222aa981d43705ca0b6454052b9a5724c0aa23c39925bd50f614e9028a5574aac17182d9184d50ee9688d92a56350f483f52ab987a0b5461451b5a55641921d7c61f27c616dc2bd83af287616cc62acc5f0e6a316c20491b5097a12dc59992cd18a946d689c907720f210fc6fc90730e0231821d7c2e527c616dc1718a870b662a54a1d84090af61cbc3938a91288e46d4154829d0bce2a5c1d7839b0e3e142c5368a8525622a3aa23c7350bde48842588a8d096e511683b829d205d510e83a861d20ed46d62b191b51ede408c0298e36a88343b430e943fa0660a6c7d4543d853a40c2a1dc313082615fa9e2c0e5278950e67b78f61853a3d827cdc2a9053a3e6aa06c74f042e50323ebc3d10fae1ae268cc14f029a3462968cb95097a36326a0c2e11abe35046b2821d01b21d3422892d10a5d50de54982d7185150d653382d716a94f969f28ae105aa2aea981d303152550ce282845f0921172e01985caa8531dcc03e5313897a2e8a30fc7270c3e26844ce9429286630842db809104de2aa45a48215262632648d18cbd04462f447168cc30e9a12f49a7c3950752322c66284ff0c1214aa989c21505b631b41268c81068238b4661874f269e4c4aa19cc21286316dc13b542f897a32f2a16c681029a469aa15c06500c60cf2a14c61f27c616dc61054278e9a086425e852ea84b0cfc1b6835306d6330c6408b490e9e085c1e888050fd24c4412094238b6e09c2a10cb47096e2d0aa0fc6b12835507625e84bb195d506e5a58cbf097232ca3e7c7cf049150663e4881d23294fa653f82df181d4bfe01b93e8a543087c94048aba0fe408c2c4840b082a41ac832907700be38843e49145103a21c48ca84bb23ad187e393861f25fe0e541d483a72346082c11288ab0b6e4a82a0bca5705be2cdaa0acc6305be2a6a950c27726564a8430e84150afe41d418b86751ff205f45a0540f861a0ce2950d2a1280b295c59d8b4d161e39d45a352a1882a15fc83b831702fa3fea455cc25164a22ac20b87270e6a4cac82784150dae4b2a455cb250ac6503ca02857b11561cd482785b32595413e9e38c13176e307c53f86e1035e146478d84ff247e216407692a89157416c8258f650e0200dc82a843f1f3e03cc21988ab2542413aa07d4050c3a3db46098bb7183e29fc0d784ff01e648faa02cc13176e307c53f8e758dc239d297fc61f25fe16dca02540da6224d3e9a783d0a80b38b413b826f265602449a9938f278209349ec53fb86862ce2995d0590c3a415a716c7270e6a19ac2da86d08c3f0cfc189831126560d941ca83a706d20d441b38b250afe105c2cd93fb0c3e308c6098bb718221a040a68e2d280a046460f4e2d9c5a1e9453f5405841a05ec35c889f10c214bc60f53fb9ff63dbc0bd841320ed4cae99593e2a7e700cc7b353e3862615fa9f0c26105994f461c68292a763085c9d853c7868a30429e2c0a905994f0659e82e714ad4b2e9658aaaa77f305416e8c0ea62709041269312a767130c65853b1897a4a029d5caa305ce32428cfd211233e20c2940c755250220c28edd1db00f94e4e02a8e36a71f326c9b8c2e715554dbe555936985be31ba9b2cc7105be2ab29aac02501a14d4e9a982df05ba2a7a9a9cc6705ce2a62427c84f0a5d4d0e0b4824d06754cae2db92fe9e67093479953178f0a3b32987cc1f164a12e460d40c58d021ae2060c85d0d024f1a001c0c500060302981c2e118794bfe53f82e718294bce8d488aaa5db480429752eb90be222431152e59552) (q (ReplayFast.packedGroup 6 0x1cd440e91a303e62ca401d91310f7a2054205841509621b5c1f8911121ba507c8834b298e4e1cd47f48fcf0816105425886d7283e3f9240ec2b70b6e158c1328b29007644c43da914508164d34879881d22212ca62b18fe91f5e102c7f18fdd1c5651421d1c5450a860e8c309481da8a242423e2c5630f8a20741538fb7054a4f9416c82c71f5e16dc8768add88163f8c7ee945100862ca240ec7c5103a102c9a985b715ba158c01d91310f7a205415b8d5b1c5b44c43de88150f6a45147168f75269a44427bad45107e24242716c3f121e5356e048856304ca38b4647c3f121b92b7640e8563269a3f72550d131047e010c7ed47d9a7961ed23e2c7c51f6e4f9416394228f8b4d4c1d1c2b70b6e09c41638563269a0ee489887b50f7a1f3440a83a30c3a4f847658fda874742ac7ee8f8b01e64752175cc8f05ce2a8211ec32300f615142a1823d07462b7417582a70532184c2db85631eea0adc20587c485d72b7417585430e4e02242db87350afe0d9413791a304c607cca0742eb8796158c15b82eb0fb21edc11c4aff96922aa46408cc305d60854988814d0fb21fac3db879d226200d401f818687470c8c03d823d0a9215142a18add0112480c1d18613054e0a642db841508160b9416c87270e6a15fc3e28265058e1b5c85090bf21721ac433a8af28f8b01142a2944b210d0e8e56e85450a86184c2db872724ba15142b1872f0e6a0adc9a68d5b0c3a102c20a843f086e43c4882910b09e643e43e28265058e468c36b90a903e6088c1d184b10dee4aac58d47c5856e0114847858b00be0924a2587c515fe42a26adc5630e4e4d342db925d0a8a1cd42058415086e43ec88890f3220e356c13291a321ba1b5c0f986b10962506a6adc2b7008a424402f8e2128961f148558aff8fa2229256ec5b70f830d9413b43a38b8621f42f6423d8a921f0419180892406024456e823d27ca0adc03d8299054e16dc2a2872f229e4f1496f840b087e10dc27990871bfa0e8c6ad82e116062bfc58590b1843e46026adcae11abe2e046ad8d67042a4602843d087217e4efc858805f246a20328a7c5631eeb0b1c9df93bd21551f063e0832295bb08f403d83230f821524044920305ca0b8c0488a5f054e16dc397857f087e10dc56f84f304322b748c0867115c91f062db93e304ed08f619180b500f617f411e80750f823264554821b193e03647ba80f70f1220ac22785c123193dd60488b490b6e10542bf8563269a32f491f91068f831f0440ec61d082a102c9a982b701224f042db8563269a43c48828f75211e162c02f82490f9220748ca84b926493dd61328e2d21b51f069a982b701224f042db85630f823dd49a6840b082a444484890f3220e162402f8e210f92451440e8871282246527bad35304ca0b1c71690a08f834d4c15b8091278216dc2b1873504f23dd41668201269a4444848840b082a10dc2589107267a4aac898869d0f813dd69a982b701220994716856321ba010c21b933d226138b69a9824d26424f041a28e2d271d08f6191807b047a220e64c85b7284a09da43ec87d11061f343df914f226108f62db82710ac64d4c163823d0c3a4ee47ba803522621ef440a93e1999642a29dcc23d0c3a16dc9a982b70ac610dc9dc9131006a010c7c453b98f6a1ef43e68815114a332c87c423d8b6e4d4c13882c7277242fc7bb823d0f7a20549dfcccb21554ee69a982b70ac610dc99e9131008600d47c5533d8f6a1ef43e68815114a332c87d5203808a029c90192de9c57010c71551518b164542992cdc7192d4c8663a82e715354aaea0e941aa47f12f466186691951212e10888b29007212c4015207a5564efc61051d580764f9c9dc400380764f9c001504fa67a01f229ec03f22610d2628c853d22b90c8e03d8349075e1c9c19191a30416088c711c62f056e0ebc1ca83a9209e22ac71182a7054a0b945428a91152e1d449904e2394fe307c6098c2509fe3c6c0d786e110b248fc8f487f5116249da191d1d5075e17f41b3836906a20e541d48305064630846228bbd18c2317c6168c350532147c3a19277077e1a0499243238bfa22ac90382a705323edc15282e52872389471192211f8a2a5c5428a830e963ebc1919277264b1b84992520794fe305c6128c13164a308c608820f0a3e03643a283bd035e1b84a1651d5874e0eba1a4c34900f5458e27f8f1b23aa458a30fc7e91c8d076627f8f1b234a07621a4c62f075e15143938735240e468c1ca81f303ea37f430f8339061a0ebc393920723460e541d3820b07520d24827cc2118c230d45de8c5b054e400e37084ff249d0d261d78727240e468c0f987350c5e07d42a283951bfa187c19c830b06360e9c112820b075250c41e585630afe16cc1a447f3a71a3dea1a4d0030f7a1eec40a87f319960d241538c25164a4b2c60f904f097a104c86b4349a1ba3e2c80c81790691187e166873d0c3e00541685003a31608e414c9002a40f0c4c1d783510c5e187c024802f0a8a158c1ca8dfd23161ef440a8ccb240e308415382992155481e903857ea56303fc6155207887e104c24c932b183122ae53682e5176d18be98193e91841187e2a28543074e512c068801f01ca4f821d7d2b9240d01ee393861f075e01ec455945b234607cc9588f9b28c215142a1873500ca0b1c8e8862f04c54ac62a28563008a) (ReplayFast.packedGroup 6 0xdf403d857d0af21fb44a585cb160635d46d782150a3e036462d8365275e09bc6908241072a0e9c1df814d262234ec60387eb035e07ba2e5c37d00f615f42bc87ed1296178428c8219183a0d949d7827700ea0e541d483a71c4639d41df814d0b962c246bc8db51816036478d80bb0f1607622e5c07b0bc20df410c85790fda30749d7839507520e9c73a83450b9539d66948cfb20062f922e5c07b0afa15e43f6894b183a0d9413b8727234607cc13782c70b95388e64081191985307610c837d00f61fb42f0839507520e9c61a8c6120062ef21bec5450a86184c03d857d0af21fb44a58727183a0df4962836504ee09bc8d182c703e6172c6e782e5160a0d145634dcf997e0d1463f45cb82da1cd42e5494b8e4e1cd41b486d086fb30743f6807b0af217842fe894b067e0e541d483a71b9e09dc03a82191c460b941be8ad5161a400c53e437d868a12f45398acd06fa1aac8b14e239c4604645558c8d198e39d45e94e23953632146398e751781373e93f93c7068a0b94541494b983a0adc0b687ed00f615e42f087270bfa1cd4050836504ee09bc8d182c703e6172e20a840b08821db42588fb12555028610c875124fe12f4967837d01420b94541814d023238ac2e59334814308643a884bd0a5e2164415851914fe252c4a78c1125a6036470083bf029a0464715876f22a2017c99a807901fa02846e74c1d8fda01ec2bc857d0bc21cbc39385fd0e6a0d44843933d234649fc1d3820b03e207cc45188ab1c460ce491092c5061612f41be8c1d0d563ff483c841502f23dc260ec435087a110427990551f6213ec60e526fa4de04629dfc07504e13fae1528feaa77b482429653b9a8a6330a901d20319794ebe1ac936f849a09ba99ec7270e6a0d74368532da06a0a6c7d552cf95120b9460b52c595220b9460f527fa8724b2a91fd1a50a55315e25c8c56a4770e5491ac30306313ec691a8f9f05323ec291ac2a50536409a901cb0305ae33ba8eeca7b05ae2f6a8edc7270e6a0dcc36851d1a6de2af616c82e51579453ea0a90f185b20b9455750a9a1520b9416f8c6aa1532ae416c8aa69b8f50648a84c6d877e1a1c962932c8fdb0ebc6e387ed18da024485490bf94ce0b845c050a980f615e42be87270e6a42a463687ed27ca371c03d8579289243c485f82e127ca01d42bc914f029a421c564514f85c22c0c25e8f98a1e3371c63687ed00ea01ec2bc93e52892357c08c90871a0d42fe8438d19868e0d046934c6d9b8e1fb403d85790afa1c9c39a8c9901222aa45a482db18da346425a86cf285e330a68cc091169201d465e87270e6a1d5485f8cc30da20d8436784c7067e346491450bf8232421c640509189fe467a6e3cdc7075d0df610c837ca11f4f949a9447982c611e26e3c7ed00ea01ec2bc857d0e4e1cd46e382e305ca2b7c3a8908f28b21b441b086cf067e0ddc56184b51fd2297a847c2e505c62b7c03a908f0122297a847d3e505ca0b8c08c90871585371e3f6807b0af215f439387352122371c854809127824d4c03a908f271d424604893c100ea1c9c39a8c9721224e3c854c36d0da142469a9908f82324c84843c24d06a609ba7f4c14d24511fb63f683ae9fcb0534723476380fa1dd43b14fe3842648e2716c4f309da06f48ee47ed80f615e413b836d15ba38b43f68fe305c2512403d857904e209347f0824104ee0cfca06836b14cd3f8e71687ed15ba01ec2bc8271049a3f84120827706d63eb27f0cac905c2341a7e7c755247620c27d6cd651702357c7bac74d1c553a4633f84a69c5b01ec2bc827706da01ec56e857904e21fb417182e5049a2b0ca2c874b05ca0b8c2bc8271048209dc56f8e2b06d6297a715c21915fd356e3a8852e991f1d4429347ed80f61fb42bc8277284a32623f6c07b0af209dc1b68add00f615e4138824d26424e3c3f682e70e9615e4138824104ee2a9c10f8aff06d64f023f6cadd00f615e4138824d0af209c4120827706d6325c9c793c1097a325c59e8219167a325c63a8c9b0ea21fb257fd311097a49fa56ed3e526a62a865548a25a59e326203dc54b00f520762c392848f13476c9db43a38d020d1435c437d8ea24bac2974323897a32aa11fc6750afd08f637c886881ef0ae4452407b864601ec11e80f7054e0a941d185b721da3edc11f856308163f8c56e8a25276d08fe2a2854304e209dc16393e505220d6474840f7864601ec11e83a3155220740488b49042a01d42db85450a861c9c39a8613193e0adc57f841501ee09bc36b824d1986320408c8cbc81ef036403a85b70ac617f4132837d0f1203dc11f87b90f6e22043b28aa08f131e24415845116534ebc9db4aff856e02445a485b70ac61c9c39a840b082a2b748988e2d0f7a099412688150dae32046618345191d2b76021803b1fb9220e1b28c98903b01ec19185b704e2090413b823d074615142b185430e4e184c15b824d103a220a550c5a50a6e17a240ec33f079649741b98afe8f8b05a419d43a38a8a1f141d182a71f6e0a9416c881d072a474240ec5b721da158c1388add1f5d0e8e2db85450ac6150c30982b70746207430e837d058e2a8411f87b50f7a1f3440a8ecb27c12a869a68fda86fb158c1be823f0f6a4514205934d211e4544878437d8ac63eb42058fe115420df48a8481d874615142a186130b6e1c9c3e2925d0ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x11441f9899f1346474c39a940e92fb371c2284899859232a23f3c4651c7d12961a984a48c63226c95e864725f501ce1278072894b093425245c78e5e1cd423086610c890e061f383e3132a22ec4bf42c985920e0499244e588ca1912226c7e711310bae0248144859337e403d82c905d611341bb87270e6a1392226c60f0c22113448444e58b724f8a226c5b90e410bae1648381089a0baa252c2fb066d0bae6fc860f0c2201ec39a938f05d64f043188f332642129425b8c9305ce2a92252c6810ea21294173821f06862a946ad885d11364af432386b6894b0efc3a885190e5e17f454f8c93043a036496981571ab6107442e8859108221a43b784a5035a139422984f51929113616483810c1e184403d8735278218c426491cb27550b266fc807b0e4e1cd416485c7089a12d49a284b91326328c8e985b9280911361c082c90b8e1132390c7270e6a0db44be444d889a37e4307861100f61c9c39a93210b7218c4390833f12fb196c368472180f6184430786310432356c42e897d05ce1c84552497d99261c8632d92bc8c634b3c1738983130a15822e3c5c70591189e1f383e30955171e6fc836d0e4111366fc807b0e6a09341b08337067608d41008986859305b42e392ab05920e042ce844d2542326a226c16d0b8e4aac16492f907020adc2fe82191ab6217444d87e9108221643a8859d266a1464990844d077e38ac34080c51c8e052c97d84a710d2167ca2880ff0c521f1c44387e10c62194a2e3c2c907020adc2fe849b089916769ec9376889b4e3c990834504321d4428c938f05d64c843408119097a0efc0a68d5b1c564cd442e88590456371c0298033113620ac4348e01089a01f406286b70c4e171c46b87730b3e16743d942c99bf2093403d873512fa4a8c19b82330592261e17d82f723a600a4935497d86a637e2321c23507ce190c2b04381870237e403d83730c1e18442dc883323b6196c4c648a386e609da419c7270e6a16e4270c4cb0dad0e061c08df9105a1c9c92e84e1168e327463f8cbf25f22a9c3a58681077e147c393925d168e17f406c8215074e0ea41ca8bcf19823224417c6e1035e469a270c3811bf220b4393925d0bfa14643a884e119662d2c650941b1906053c10c83bf0d0e14bc42e8859108221a425284531556146439785fd01b24b4c3b7841d09ca06b427a8cb889c31d441c08df9105a1c9c92e84e10a321cbc2fe8b3f1672295c5a183bf02ae1a0410e80d9096e14bc969885d10b2107442088690ede129427281ad08a613d45a244e18ea20e046fc882d0e4e497495582190a5e217444d882f234607c4a1182190a5e218428c872f0bfa31dc63d8a9b029619fc9698453083a13d463e84e110da0ef41ca8c72905f0d946fc482d86b24adc12688a2870337e41c083730e431c9c39a84c70b721b5a1c0c3810e6a37e4393807b12fa32ac23084c3095e07cc26fc36523450e0634e8df90e6a4d0c393925d130e137c5a38c9d18fe373c5538681029a0efc28f874b0bfa036410a8e01105a20cc41787e90f5e1c847238381072a322226fc98700f637e44be8735268614643a5872724ba17f439a942508c2130c257814703f6269c59f8b3914ae0efc340821d01b238047218833105e13dc3d787212342137c5a249a7897a269aa12c3231682269e3a582190a5e217442c889b1056269c1b29423868a4a5e7158119252e03124d3ca9b1c0231da4c3c07b1bf225f439a83f3130e503c653498789360adc6fc8dc707e601ec4be8735281e261a191c3231681261e3a587351bf24d0c393925d168238ac63c497d8e6a4d0c24d872724ba183c30882b71336261c3a889a7121225f410c8dc70e1621644158e01259d2426484890b0ac1269e4d389ab0ac1261e4c389890ac1266e4cc899b0ac125f6a1191d312fa38ac4845423921638ac4bf534386b24d0a4c6c98d13221582a0fc2fb067150761a180c49bf337e41d752bd8d0e055c397873510821fa495e541985f6496aa0ac7270e6a196c1ab86d2a80b196436753e98c8612529a2c3e707c6266c25584b913294b2e0b384b0a57b129495e845305de19126fccdf90e4e458a8e5c461239537e696587270e6a30646fc84cb0cb20da43694df99832307c9f48df8a59701ec96552cf91b223542b052cb929a25448e94df9929a254496593450a1e37e2965d40504324b2c385885910561d3428c860f0c2201ec2fe8735129a30849678a7f12a23094700856107e6503c60d867f26a250461ca8c12a81f130c23084aaa80b30745a453e98c1e01ec9f3c3a90bf54b2e9658cc2a7c7134436b53e186d64f2e0488276a763084c53a4479896211e42554fb79f6e51121bec219029a0df29d7c7a31fc54cf636f81b10e0e22be45781d4a5271fdc3d6522b868e22ca910d293269146b6370886aa1730d1c9d84fb785320a9c85c4f9b80ea48a27bbc4c30929388e14c8f768fdb3edc7cd470b897a14a63a6852e86fb48ac2944349a5261c2a03dc7270fda458c711837d0fda01ec2bc857d1692252c5d885fd14ce50d459993af16ce0e541d483a717560efc3408b7317662c7c3a681af0dc202ec1a44e238fda1c9c711916386ce46b2711c37d0fda01ec2f08727183a0d948d1839507520e9c105940505ca299452e8a6b2006294a60ecb2505ca29522e5c15709490df62a285430c26) (ReplayFast.packedGroup 6 0x834473c2c919de33d455d874d097a13fc05d852b072a216c9d78cd2905f0d948e547e397b618bc111835923451c2e05091d12152423c1d484bd04320b2417282d9157e423c16482e505b21c2c1d38a708e170b242f3874b211e0b9416c84ff0a56216c448839526922ac2050c7e30e16028416487e79abe0b8458147e385920b94171870b01422b7a385c70b01422eac38580a105921e2e1728a648e1702843858daf05920b9438580a116091c2e1d383a90e1602842fe8c5b180e35d46d88b03105a083428f874301b234841df8681029a0e544178d3a8ee70a9c1528f968e170b2417280a10e1623e43b9470b8e1620b43a582c905ca028439385fd06ca468c5738ac703e2088c1d483950a3e1a0453c8b0715a24d442f386e1114e1c2427b84fd15de468457e477385920b94050807b11f6474a385c0a125890e0e10981af1ab645dc1c14631868a0d1c6834621a61a4c2a2e3c2a705324012235c4b716c10c9628487e681831f8c08c40a18a320b24393863101420304a248c5f1af22c245d891a3105a036410e82231a4e302c1df814d01760e541d48d3d1b6a06bc3a384ff03b23c6c8b3817b0f15030605086310c420b2439787270bfa1cd43a687730182299c5b38b8b05c21a045c091a303e207cc1118b1f01760c946fc92d31746217420e8ba5108213d4229846b0b962e72192c4b5096e4b4471f8b9c81831dcc3a680a10c420b2425e80c11fc20d14385814d0b8e2b82060c4bd0ee61d3405086310c42146416485fd01822b241df8681068a0534578839507520c9456991ad1615030639391a3044612f410c874d072a0ea4473834523960302473cbe51cea33ec6948df9053a45fa060c0c11889028631882c90e4e0b94050945914d2468c10c822314fa0e541d48ad511ce2c32050c2c905ca0b8c31887270142297c8d1820b0446294c1ca83a914ba239c53540a18ee60b2417282e30c62028495c8ac311d70d148e540a184321dcc16482e50c621c9c8d1822301420d141ca83a911d5028631887272346088c10c877305920b9405083950752472c475ca7315822b34473c5e720051dce16486210e6a1dcc25292b88ee718c431087270e6a264a318c2c912fa1dcc3188365289118c63b9898d067e1884164874d13b63f843858a6715c212f40a685c795e20c944028830864b1a043f48631064a171c57c470b8e9a0adc2fe82e1043a2e047d6870b097a21748a78d408ee725f4164877306ca51623b9c75105920b94171898d067e188415b85fd13b6297c56188e715ae23ac10c84bd029a04643858aff266a014c42e885900661fa4318882b00fa391c6e384510ee603fc06e49db86ca25f24c6c73512fa1294310497d867e1884550927f01422ccc6228a93018312f43a682b70bfa37e4060898d1859030625e874d1bf2036461688591c5620ac4be40a185922a843a682b70bfa0b9460e8a83043212f4050870b0c3a0302310c62125f5245e48b834513b51886164807b0e4e4c9499591d326864d14310932105ca279c1a28926a64323841a288c88c43007401482c926421c9c8d1822301a2183c03d839507520a4c6418620a68b0d949905343949a0b94480532b846608c416681f509be4cac47e82e114094cae17182e511d14c9639a882d259e474c990d321140e0b8447f532185c60b94476495d92de0b8c4ae52fb80f60b2497d83af059201ec00d8233004e0e9c1d480d119061fb297dd1d325f3234496cc2e512dd4b3e1198231046a4b6293fc351075d22ae4558bbc954349fc62f4a2598c20b9454b4899a6563132419c2fb02c90b269678aa111320b243178aa910660dcc51252cf913232a295ec091193d4ade09e81a2a54f04f41b581a6a52f04c40d05295846209b2941c355283149ae23586449bf308742974aa19bf22264164872722c62a82900c2db12f5059619c833702ca097a30fc61f0f55472e10c870b2402472a6fcc89915520b246fc88991449453e3188dc68b8f0bbc2e34df99132330c44c8cbd11322d2425e8df90e4e468c111820b0e9a22648a751dba4021c2a8e5c4bd0e9a4a5a8a7c99d13424d3c5e84e3f88c212ba6fcc365059218ba659c40709650c8e1918ca6994319b43694c9f86d6325609e92a68fc712f410c85190d0205341df874b09fe14ac42e88590f361fa49a888690316391c98886dd024200cc17a805300fa1dec3f14c838b9a17ea63fc231046a0cda63ed3510dc2229c3834c7b8b1a16ea5a1d333035e4b5244cc2c9211e18bc44c8b4306e620ca63bc54f0aaa184a5a1c2c923a21d2c393862f211e4974a0b87352152086425e852f10b21fd463b914f06b2468c0f9822306722d0c177908f07520e549b29333130d31de10c84bd0e9614bc42e889b0c5e423c1a28681023201d457f824106ca4a5435c4b43977e269e16f8a6e9327468c0f9941e91330b2444c498798ca260e16f8a9c913331a416f8aa285930b2403d899f1346474c6fc87270e6a22644c18b4924ba3ccc64c8c81130e32c44d38cc3197a2aa410d8992934f1c9c39a865906ee133c36949938eaa0d0c25b852f131b18c442e4987898a472a4c1ccbd133e268c8e987270e6a260c32c85b92505260e5548215133e268c8e9873519861d3425e870b10ba260c65884a519020d143184983993e2aa406c85fd042a330c38588591056)) (q (ReplayFast.packedGroup 6 0x3366050839d19922f64588807119b231dc0608a7499e706bc37083bd0bfa1cd4999927705de0aec8b8833915f2051c675c51d0cfe469a33ac73506a631fc999927705de09e419b8319056a095433a86610b9a158263bcbdd18ee13fc69d852b0bc2216415a87f5037133668998ace8fc71f8c93b484f81420e9466c8bd917ba339c427807c99b302842cd83a517b22f746738e330e9a12f403e834523b6031203ec07d1a8121e63cb887880e302841d2807117b92bde9e98af71a95332610b820d14e9327e67182db19e92bde16d8ce495af2b6457882dd1569132610f852e80e313240388af701421c9c92e8ad695ef0dac2644ae599b22b92264c0a1074a132403880a115af1cd46cf8ab784ee09bc0328ad68993028406784c880fb01f41738cf28993028403884c90766339c55b8353067e12f4427807d05ce33da55bc35319ce3504427c74d24de38aa264c0a1074a2f62226c74d0cfe12dc42740c185ba29c203eccc91a0d01c605083a5014201f4060809104da26e464f858d0b361cd45ee8d7904822f6439a826300e2132457c84b717b211347cb8af719ad11363a68ab7089a2b62110c137044111366758343089a5072801c11f06313e5e17382db04361f5c6664e7590d21be43594e4797de390e16f8bd699c7359c16f8ce28faf1a041a187d68183028403e8735137235e40608ce717b201f40508e43068e0d146648d189c87339c5ee84bd052e36962098d21a0a64e3486b40c197b226e4050807d0e6a35e45ee8ce71a4212f42cd85fd07660ec40604d9f937235e663f80c9019a388a6a0cac319d733ac5644acb95964e5c690c347068a2b0a565cae314d20d045654cc985be3322674c7471c8501f6209807c96231d3c3a58ae08183339c5888ce915c229d456180c115c933ce16d8ccc99d70b745574ce999b20b748488a7a80fb0284067807c99b32afc16e8b0a90870ae44214b1195662aec5578b110d021f5a03ec07d0b1a17343094af999b22ade57c8ab697bb33a45ee4cd999b20b7c16d8d5280fb01f41b28d2099d333cc1738cea99b333641738ce897bb2f745814af995b60b7457c4cf39abe0b6c6774bd997b235046b282db19e5350689591de97b32f645844d2186d6339a676d39b00fd339e673902d14be0b7452c4ceb85be3372673cb8114ce0b6c5aa4ce18a0a11ec24a4c7798ee0b9c16f8cdd097a338263bcbd9097a2f7655c82dd15bd2f668958ae280fb01f405080c9019a1cd42048d211a4d01f6135807c96db12e46754acd897a12ec673477782da48ca3bac111092101f60b683650eea2b9c03e47759a821b64138407d86ca0d4c050833f016a05b414b8267073a0ecc156831106262f742cd872f081210fc21b8c77093239d47cb8e2d02ee00cc3bb807d0eea2b345b68bd8959b4a045668af785be352a3bacd7920e6446c8918843216901f603e877521721f5c33f8af696db3d1457e8da905be33b2589cb1506862c4a5accb6d06862d6269ec91706862442505ca0b068227a269dc4ff24412f765ee8e469a43154c2ac861299ab1d3c1e84ba5822205125ced463174a2e745d54ba5897a12ec6cf4ae799aa2e945738d3b173b12dc5ce4ba599aa2e946d28d3c99ab33545738d3b096e2dec16e8b5095cf12f425d8ae699ab2e9469e84b919a933de6838d2917ca42446904bdd974a38cc5d28bdd0ea233dc6b490031a65391e7238d64a00b1d343a78d5e8faf1d3c3eb4b1185ba085c1088b10a00706bc4be4fe396ce0d0c5c04d199a324de27f0c035232208da7d6c56f272539d6809901d1cea3fda7cbcf691f1e3e1473ac57126991dde02a805321291dd63bb87750fb61edc1748237205e0ae48104e47974a2f748488db499ef0b748488cf69c67087c7194e3f9abe50346904e338426086458a4e239c664c626bcd0b5057242626bac5d705292f665ec8bec9a7b34f45d84d4184e209dc1a98ad697bb2f745f84d3d97060b745ab4d3b97562dfc16e8b529a4f189c9654cfb96fe08345f64cdb84660ad266acceb05ba3552573cae719cd31162c6859304e1076610981d897bb2f7416e8c0a97b3301c16e8bd8985b1a0468b4c1d8e5e1cd42ad864508d200b256bc73d0e5e1cec3938ad6974b36bc6b082dd19e12b9e6cf82dd1aa1029e05380a50411028657380a105921c9c8b192b89747388c7b74b8b8bae0a42278c47109e12bfe057820895cf0b240508ae705c20b8c0488c9f15e12b9e05082c90e4e49745738091193e5172573c0a10e4e49740488c9f1a95132626492cc95af47841314ad1a27e4a5c0164acd8e9a2acc66a8cc917ae336466d80d9077e12dc0ab88e6958f12dc5c74ac187ce1242539c26304dd276e0b486430679264e0128144931b12f46a4470b8a0a13b2050c0a10e160b2416b82d914cd09ee27f827b131a1fec15487a71fc50286050870b059229641728b54931b09ec3f1d13b26911c2e050870b131a1f8c9dc498da7ca0b223f1c3a90fc61c2c05092028fc70b2438580a10fc60e9c8ee47e38fc61c2c25e874d04320b2416b8b0b09fe14ac42c83950fea09ec56948e789f606c48b346f387ce1bcc52047e387521f8a417cfef053a3fea3f1c70b01420b2439387e3067e468c11191dd0e4e468c10588e68fc71c2c05087e3105d25f627f923f22b920be677862f105e33323f1c7270fc6) (q (ReplayFast.packedGroup 6 0x243da87cd050214ec3b3803b0f9e017c77087bb110e0c4c785921f081e3bca02dd34500ea4d3c9a6827f07920f0c754829b18ce4f7c9a28efd0ece090472e826f0076002419f83130f9e1ed43dd8f0b00b61f3444382810a76487c1b5836d166e3e64637534f8ece09040fb831104dd4d361579374a68b0f241e18a80a6871f3c02f926388223b823e7cea90ece09fc3e74b1387962c4a7a5c21704362992385c6670e153bee1f4921d1bbd39e611680990ebd387e70f8e788f1303cc3c44e1f9df615dc02192631e960a9470f4f4b88820a9c7a543498e8e0d226f9c6651be54cb6314845ca657010c0208ff0a64b02643e747d9837a04723e7c7d90a6614c43e782808fb344c43ec87b50a6e1f3414047d98fb244c2990c4ff04264b22986c1f323454c2e34684aa8cb319a432c856089430c5c250523d842648f297dc30d22e106fe0df92faa5674acc3834b63a6160d1c1a18b62a6172df41a28d02a4e31c1c9388cd4a38f4d1c01f80ff238d10961f2857d08494bee0de802ca4e70dbc0d3470b8eae0dbc369442f88be45fc97a84ad0e5a1a540fd81670ac210bc27a442b88561c2a92fd27307a107060e0925ea5d7142c27652db8dda1bbc2b04993802e264a96bc58f0d221582212c5d10ac1041e01e810708494b5628f851b0a3235ca428d2cb10a21402969c02102894b46356927ea59b147c28e85191add109628f851b0849140628d85190e021402965c51f0a36170421143f98a3e14741fc442581361092428c81910a14b16088802c87f701541fd42f38c660bca955c5c108514a662bb9130a51f1624029880d27ba451496d44a79ab64a3c2534fcf843e3f3a30fc0fd01f603fc30f5297878e1a3c39f4fb9a65a0a9414c8fb8a25b44b413152838d2a12c2940c38f25ad49fe2ba935ca4df06bc96a9276a37f0b3c8ab80e704c118ee31f863b0e7d18de2c882608c6b18dc31a873e9dbb083c05d81d6826704cc09f92169db73b7476d82088d171a2c3448560a2c316e41b682769d231d6c1b491be9ca33b348b08e5090f321e40964c29829e12ec7484c278ea237e2238c68d0961020e23884f48103020c000808095032a046148a9305b630f256bcaf715ad2a0661382e705ba2a02613cc2705be2a1a91fd34b005a485c03282d2987f30fc54a82e718bd01ce0428072a4670f942224d7f893235fc249520382ba068241dc57d107617ea8efd20323be488617382e11951480e9018ad896132c241708cc2a4072bc41718aa2a3bf3244a2e8d4a9acb326ca2c8d64a3bb150c2a685faa3b7173c2fd51d5823e48328e8c1991cf904be2bb810126cd04a6097800502511dae3b582368f13015430e85650f11472e8e5875305ce2a5c9a48a84a39731046188745269146b608080ff218d40b6163902ca3431d443a38d66a32300cc1f8508f8aee423a67dc5e119f5332610a8cc8a00b1d2c80251858d26507a252c69309493f961a28fe4a2ff1a44a0751778d264a0a192c6ed06491f1634c87c49e5b058c7964f258dde3c9226ec51b09b9038628f80e09043025c4104149829a05228bad41b255650828b4c74d0a55458e8ba83e8972f2e5c6c7514f9682329c25c8ca293b7276c8b44c5398ba314c25d8b30a27735245f484fb1a8d40b6032902c90a7214c4084cbb807a4a6262bcc1f164a12f46114b3599763582597cc57166a12dc5974c57897a315a895c75125d614b2893cc1518460d0c6085123982a2c941a38c22a237304460f8b250232308a85ac21f04262ee284cc56b224d42560108260a11f15bc2b4907ea09f15ac2b88577222140b62c9825e9f2f00dc8cb4e478c52194a71ac31503452d761a18b5c9c5715c42b2907497170b1c5c54d9f9fee05e48294d81806a413a6bcd01302f2435a6a0d13f035134f602091969a57026414f937c9a4700fc7ae4cff8ae2462a67dc56f035519c6338857e963b1fb41644a0b963a282a2cec59d16792dd61a28cfe962716749fd8b4a922f245c5ba498d9a9a26345bc4a0b9c6633ea48bc34716251e063c08a0b068e2d92309c9170c2533f60d884fb1bb533de339849099e715ac6794cbb9aa212ec5bf4c2d8cfe30b248bcd3d068e245a5cbcd8109722e5a5c9c6670da52b1e65d8ac717252ea61a98c7f175133ce14f91d497cf0f8c20d4b1d9c66085c1088b1c976b1b840d788af915e1c225bacbe706822c8255bc1110c89282e3c08d228ceb2dd41a08cfc8c27282c494458d976a0d0469540718e4e19d492e858d0e6a0d7c63f89b900e2506471a93e08b1b19d403885cd156e16343094ab786d62ada671c74d096e4bb434f4cdf83f60804059913e99b3141c38f4c9f812209b263bd2770ff6218478d4c458c123c6a588cce305b60b9c67a407180e2028415a85d70cea184c0488c4495b7052c56d484f836246aa125c05f049503162cd80c48ceb02841d880a1074a02841d98ce71622213c5ec807101420d4c1ce8c77193e19d47238d3117b208543a18cdf19e61fec4308bdd0f4b1d0c25e91848ceb0d4c1ce821513721cd41a382db17b6334c67288b310021fd4999867505de047c3d24c7785ce338c72380a100e22f643a58215073a0b9c16f8c7719a11e968b8833915f2051c28e87a4962302841d98ce7109e2b946648bd9162202841a9839d19b22b8453d8abb15a60d1c45992e719e5) (ReplayFast.packedGroup 6 0xefc4cd8f1b10b221944c08ea90ede242c0a3815724ba265439284b293030f941f381b1035e265c0e089809bb325444f9d2e909ee0b9405d83e507ce293c6ec8a3d038227cc52286e112d60a7463b4dd9841e06c40eb87a310b63764522543f875223b2a1ec3ad11d950e61f183e7029a053c4f19431917628ba974c8fb11fe0e9c466821309ee1d44296885b11220e9446c943911ca0f9c1f281c111ee4ba4a1854398ea213dca179431920a143c478542f8bce4d22a12c3ad12094e7646681bb11ed281e47683a7140d492e9258a470ea22932925c74b0e9a29127c8c3e70282124a77bc5e72739281e50388ec99d333a45244df587ce19b42484a078052007450383a501a1372649a88bb127d33a627d8a40941b0f941f38ef6940f0e942a4855727ce48ca501ca0309fa13fc51c4a03928613e44a049ff927a13fc51149fd9fce03cc7c849fb82be12b24fcc4c713db1a34313498584f231da49cc141092d23b6476942f140e0b944c283b3140624e410e8a0705ca261450684ff1e36216c3d189f9016a48e41ce89ec93f327e450380d9140624e45068f1b10b220ac925885b11221e8c424860109fe087467494250ea20f9422289fb13fe14540d886df230233f46e484e7239a187408f80f30c8e47e420a8413098637d407089fc93f714144fd5425843a281c172898507ca0f9c2f085f9087a283427f91e923021b6ca12542f940e0b941d889849583199456052eb87ca0f9c37592eaa84b13b44ff542391a20b6c4aa41bb83764b02900d20111b20b5446e520185c24802a10c601141d507e25e84b9283e28a43468a1ea83f12d425c8627143d506e4fd941b11e10bfe17b82fea8370b9c513541993be22ec50f5417819e26421aec35d0d1e0ce40f983d6a5cf49dc973884aa81f2a44a02c2e718754fee2878496a7c715f49cb53df8cd61b5294fd29f1cc94f761ad9204a7b3084c927c4fb277925ae27f8213249d0e3e2ed838f0529233e467896a8b9f17342e7873ea7a712f40a6834525f94ee68488a6c919f256417388ce93b7100434c89daa75f17dc2f98560a2b30d548ac822527371c948d15397a3a615842e99156a7272cb425e8c4ea71f19ac2bf538b94f60b6c5ed537d81920ad2595ca5516560b9c599504f8e6a1c9c36b4663a09e423c832856520c5195e32b86630ac14de683a86ab20f14dde72292dea6eb04c40d253718eb62c4a6b2d42f16912c266b28b0928b24dc29b2c2e7186d314e2318494965f2cbc629535d8a1e12629a9c07b19054d3e29c8650851f174c147521b8ae6486a944c55525114d161f1840102c64d129a6c62b05e94d16257846f0ac133866708498a687415c354905a96f341e418b8ff68a6739745bc40fb82e603ec414428f82a60a3c05682d2850300f404c80bf0efe1e1c3e68817050214cc1f85225808248928acc22522b13bce36f81b11de54c5e10984fb0a594b962c892c48a53087429452c582ba50fa292c5251e254a3611292028de31bc41c95289850e456a931c185279d487e029938a893703e424d847a8f1300c43c44f0b84c2097403491569e0b09341694efd89a207a2779c21309f646f494684e69dcf2a5c1738c409cdf016c9348e6e8b7b0d1c2de44db8e361112121c7dd045618ac07f87b30ebe090c26d4ee18a464a22768ced1170629a41738bb09da329a41d28b4b05ca2ec2342c64106051a0e3fa84ff0dc206bc93b9351269245ac8ae86830d0a21ba75fcd1917613ade02392c49d530efc0a687ae8e07192c2f287029d471a4c17d833c9cbb2e5470883a5168138461728a609bcb47748d74aff851a02b457f4dcb86a21f12689c36918df199c36a4b1386ba1a3c36b42f382120bca2dac56b047116be2d785b50ac116f61a28d008b3b2c4c2ce45538aee15ac86d454d8a9a15142dd43218aa6152c2dd42ff8d1e0ce213fc2f9066907a604881a680b731bc0fb831100b63c1472e85710b7a0bfc63781f703d23afc75485c304fe0a5c3b38ed1063a0c843da83170f9a1f747858281001e136a637c2ff0b7a016c05a82b485ff397417f8e1118de03cc6f28d1307920f149d68ee700b63c142e085bd052e1d9c907937b0f6a18748a28efd22a2498a689c3c9078a4eb4773805b1e0a0bfc70885c10b7a0a5c63782df26f63972637c2ff1c220f241e293ad1dce16f414b805b1e0a3974458d20f00761f3e98b87bc8b7b016c78285bd05520a746898e108b7b16f476887cf07920f0c9a992e48f9f1d9c1e283c707920f0c6338c7504fe0c74147828d1d7e155475b45bd878a016c78287cf26da38444588c6f05ba0f2414782a90b7a463472e4c6f80b63c143e7936d1c220aa41e483c326a60f0c02d8f050f9e4db470882a9193122c61e4805b1e0a1f3c9b68e1105520f148ec844509ee0f0c633833f1f9e31aa3e7c05b1d5209fc1888f051cba22c40fb424784da105c1374245848e1ed400691450489016e3b3934d1d5209fc02d8de500a61f3c14b82b31c22372c9928e5c8f9f4d3475487cf053239723e7c76700b63794029934d04fe3aa43e78e5d006a0c4499281f68f9f0f249a6827f0ece016c607824104d9016e9a6827f1d520f241e1805b0f9e397414c8ea28f9f4d343b382970566384472e93df00764d0a02dc76704823bf49a2805b04de0acc70893df269a09fc14b8ea91cba)))) (q (q (ReplayFast.packedGroup 6 0x4e009869d05620a5c1af83170145041602185770489028e2ad854900520f9c2498677076a1c6496f9232802708bc158829706be00a41ec855107c60f941f3834b025e0d34009905f20de41c48349079021215cc3f286510636223437190210b161ecc5c485c9205d004e1f3834b069a04bc11782b1052e0d7c014855707b215441f183e5002643bc87a90ff221204242ba8651111a1f7417982f506360dec3718293211642942c58104802715dc02183e7069a04bc11782b1052e0d7c014855707b215441f183e5014643bc87a90ff22120424328888d112a1f7417982f506360dec37182932116004c85240a387ce0d341f8880d102e1f74051434d8c6618ac89040a3825e08bc158829706be00a42ab83d90aa20f8c1f283e7232e4474890911902120bcc17a831b06f61b8c149909b2176004e02f80a3002504be09783e720a6435c87190e9008618cc8cb434b862604bc16ad05324d2435a122c37f1d5d04be15882970052155c1f3812f048a242c1a582910fde1f741799071053242ca122c12f0abe0ac41af83cb05c60b5412285ed069a168c134895c869b157c09782b105aa09142f6835f07c60f9c838906905e61f7c3b287f126c60d3483a816d04d247aa122c3e307ce0914838895720d109162bb8043048a4eea2f6c3e72042425c2bb82f30f864eea097c2b106360c742f6890b05c204bc46845ed85620a5c0148557226a0a448108299210904be18e855f0bda0ac41af83e706820b8c43882692136408484b812f062e4002438c3e70b4641c483a81090ad20fbc5bc45a385620a5c014855707ce15dc14c93bb0f6a1edc3ee87650b46447c85b81090c6621c22d1c2b1052e00a42ab83e307ce4d8c2d19117215e14e4084887185260dec17a455f85620a5c1af802300520f642a883e307ce43bc87f905f021218cc4b8831b063a422c2af826304d2242c882829905c6161c2b590a50b462e244384971a0be0f9c87f83e321de0ac41af82f30fbe451c3b287f104960d2c84583cb106e09a488285870ad60b8c2d1483792ba0ac23f2c5730c560bcc3f288950ca117b641b8647067e25c42f686d49b8f1a3c19b4837906e0d7c1f183e71b8e43bc87f910504d2422c18e895792ae0bca6e3c8370c560d7c2b98dc70ca2223444a87dd0f7e0bcc18e93bb204209a483a4dc786be0f8c1f3911720e2447c02182692316425c3da831d1373451412548378c56191c19f859b0daa20dc1f18dc71372377c83488950f7e3a626e3c2b1052e0d7c014905f054a3f5c0f292de93734d8c9bf8dde9347242c4df49578fbe451c1254837a3f228a2411c0392431204609e84948bdb105c1af45a5a46e194226bc2290076026c93d43cf86ea23b2194c74711cd0ac62d289571f460f9483783cf065217b400280411fee10fc83984d7102220dc9fe882320ee4e24158902e8bdb16944ab8fa3079e0ca42f6843f20e6135c1f2906f07d6203440c883510224e24007902f25560ac483b481187ce41c41f2906f09ae3abc9969041061e41e22f6c35f0b4a255c7d183e720e20f9483783291fee04041f5881710221e5c440812d038a110421f841720ee423c83984930b8227fc2f6495787c6169483483e520de0f3c194835f007a026c1f58817101e1e1c3b280bf074a105c47690750ad20b9c9db45a5a71a0ca21e7c8d9079e268a194c35f07c643bc82f8329082e44142c3856b04721edc46c87650b4a0f3e17382df121625ea194d05f13720e941f390ff07ca43d41f190ef1de223b419483cd079e4bcc1d983b1073a0adc4b9892d12ae257c37081af01c2371c4b1908b1176157a194d0d707ce43fc1f190ef06be008c2a892f3056e105c882856b04721ed48a287dd22a2422c371832906360bcc86452f3a84623b24dcd05f07c643bc1af89b921ae0994135836521164414476858b0ad608e43da87b7228a1d948a882dd0b4926e682f83e521ea0e9447689b9056e4bcc7eb803b046e1ed43de87cd0f0a229473a90a5055e441a979c2b706be024419f83e505660ab488390a521464a8c2b8887d26e6184c2dc91049ceb00ec2e0937b05ce3b326fcc03b2649135e1f283e720de135c8384ce9854a4e324e7c74712f925563008a1a86bf0f8c20d89550b72166c1f3924b06be291447f8a4d1bf2087442e889b139e50744f388bb146611341a38927254e289a4e7c8ff1113242c47689cf05ae0e944d1435f86be2552311d2f300fd0d7e1f1841b0b72492c2cd835f1372188c42fc8fb05be271a311c62305be0b941d2897a8c471464477890111ba18041e082d911b233a43118c8f140e5092311c85d10b2217c44d88890c4639d4a124ce98cf219fc31388f286bf0f8c1f3890b05ce240447d821f1ab6217444d941d11c222ec1af88f319d223224aac8d112de0b7c4aa939d85ce242a9cdc72d0e461b4a5c9c75717254ba626b93888497162c1254dd9917628d2674c34708990d7e1af824d04d92f9e4f588bb146d281e27b84ff09f24e72501c389132924be5018ce91291242e4768a0712164ba41d38945074a0b9449749f3874e24d24d6c2232635242e4768a07287e242a4cdc0b52471265e2dc8be692170e944854995844a0d6c0ae939b0671262628c851f1429260639a82ce92174ba4107855b0a92155c2a883e307ce27cc4c489ad0a3e03646ec882d12fe) (ReplayFast.packedGroup 6 0x191c01585490052155c4a483d109ee122429582b110ba0a5c44d84c9068e242c14885fb0fc90f463a682190a3200ac1f183e707a2242c4eb83c10e36227c264834513d622ec51b814f284e216440888e701ae2412408c3c114824b040d687df920a035c3b7471b90c2509a264c74d00560f8c1f384c887a31d3410c802b07c60f9c1a383d109931adc34f868117cd0f46450880907a10426323802b0e8e1c6c408810912161f7c438890712220d1c35b889f10c21322438c02b07ca0f9c84884ff069a0d1c36d86df09da24823efc3e507ce251c27f834d0db61b7c2768a3e82131c6c408864700560f941f3890f09da24bc43888ed1c66484442d8865112220243ef88b302120d1c49048718c8e21c248dc9d3149a0b7c48048ef89862782071c0e311dd24667c3938d1ed5243e32386db121e4b04497834c92230f8c1f3867f0d023722487c6db0e5a1d1c28c83e307ce06b40fd84b3121e13fc4838947126624fc49d8219078222560a7867f1129243e36d8647069922563058dbc90e30f941f3834d0db61b8436f84ed109b0e544f848118c8e00ac27b84890562004c408821f06920c341539040902313dc4768505069a0e541b147e580563edc158471b8c8e14440dd871b09f228fc49090b9037613e448589c3140e0b7c51e471b8e8e00ac38d852b043a0864464471b83761d1c42d88651122202438d82190abe48ac3efc109147d1c6e0dd89210dbe1c1a371c3470abf0e9c476434d80564c849648219120d00ae1f384b500561b8c2af834d0e3621321a6c02b07ce12d4371855f12460d3438dc491062e124a371c4b50e361f9437187df14451f9638d8811005612d41f3885e8fbf1f7c38d802b096a0f9c25b87e510be28a23f2c7e50e3612d443886e3127921c6438802b07ce12d448784910c8e124c08f891109f606c46ed87a310b6225410991bd149d244627d82130e8e4cf2487c71b096a243a44ac71b096a2254487c63312c1225601584b5158121c6438871b005612d41f283e709222884276836f273521c638d802b096a1b8c51092c103e207ec250485f827a124a3f2c71b076a1f940158a230376288451584f90dbe289c42f91e911e1217e1f285e10bce505c2224811943e204451147e5805612d41f3813909251c6e3f28a2f005612d44388df50e351f9601584b50fca22546fa885e912b00ac25a87e50ab615242ab8551123a12f46fa8a3490e3248c25d8a4690bf12dc25c8928805710fc015484da83e246a408c4b714511f9638d8a1e8c6702444cb437f86ee3bf21b1c6e10dbe27c2015c37f0055079e1dd83c11216271a015c1e70a3a00ac1778a45096e12e45138a4d124e143c288850506c6293c4a28a3d13ce06c41df815704263c6c47f8a19245e21621bfc37f10be0dfc9ce88fa8c4f180450a437f83ce00ac17784b709720dfc2d1c2e705be242c476890f06ea274a1bfc4b9096e1474464890111e20d8c28785110a0a238448288cd11ee0efc34386df11de09163a886010c65079e25a87df13da157c0f3824506fe241c288891a86ff12f41a685111285091652389290b46251a0f3c3e3096a189c1f283e7095a07ec39684f5048a0efc33c855f13da079c3f2924b06fe291c51f8a51149a255428c86df0c6718cc436437f841a0efc25e8345147228545228a490a3606c430086df285a21a4071880106fe271a3f2c9231252248448c898912561d3436f87e48fdf180489547e5a62e249c98288588bdb0b9c16f85ec8fbf287c2ad85490aae15443ef8a35145e12f448e92bd12c51f7e25a83e70cda125418886d50b72258a3e1c5110a1e252238dca230972246a371c3e70cda2042319c861262d17b648589c08b9306c49ec41e78a1e079a2d1c511283d0dfe66a890a848b12d41f183e70abe27b445d891113d212f44f141e7896a157c2d141098dbe1d24383402b82120dfc185802b0147412493490ce805704241bf81e7048a172401585570aa204f42a4855b123a17b418583e7014640e47de90c7007618a4152927e814715cc05186290ca2465c44680051b8917b625e8a2e8b930dfc08481e7005612d427b813d06220c2c08f89ed0b92251c48384bd1285172625a89ed07c60f9c45d85ed0b923eec67490368b93184c1ca83a90b921ab493490488bdb12d44f683e307ce22ec86090cf0c261ab41ca83a90b9324a452889f5041a2d0a122c30b062217241f180a3093a40ec86190d100861ab442640a387ce028a015c4b5005600741f183e7028a24f4185855f143e172447885ed093a40fc1228fc08bdb40ec1228fbe8b930f8c1f390c7093a43122afc3e307ce27ea1bfc109096a47e41bf83190abe168e1a6891a8abf0dac4b0437f896a47e40148557069a246c2af83b307420a4c1bf455f860a156c01583e507ce157c18181c1073e14522afc4b502ba0694112941a86ff0ecc38e87ed13210d36a0f8a2282130c5c084434b82fa0fba122c0bb27190426189830d07ce0424122849d069640e47de9007218200ec8d68bf302fa1e3441a845b0a6a4d9a1a5c10926560d2c9348ff0869704041a5903727ae2fca1a5c577271a0fbc0be82a51f7509161f190c520764024861932b0aee489c8e18bf282130f9c86380a3a4d240fa009c01305620a5c2a48557014617ec084412f85320a947da4109856210fc89c40a38e36)) (q (ReplayFast.packedGroup 6 0x217a00ec0130212062c491802b0366248448381d510b61e8c10984fb036219cc1f388c9003a079c0e9401d8ab615242ab855107ca02d405d89090a1e00720eac74d123d062e0848013036600ac1f3814f0ce607544a0820d04921e6442c82a3092e047c13e818a854706cc01584f722d228e2124c013036604240ea8941107e4ca40d98a390dee00ac124827d868e50fa124c74d041a053c99a8ce3089a04849968567106a223472341d583aa004c12487990f3a227c41f932908aa30a4015867f0dee09f43a783470d6e1ae42b38653111e1d949db82e711f509260ea8013029e092413ec90b11f6271c16f8a44849319cc01583e7068e38240f3c11f27f50756084801304321d340a7851d03ce047ca1381d50362493a0f3c67307ce4fea0eac859119a07540f3876f01b224ea0f3c1b5074224da0eac3bb0782242c49941b38a0e2832084c01301bf144c1f38673127100762fc84448027037c95e897301be0424496801301be04f426684ff042600ac014855707ca0f9c1588495052e191c96483490dbe17843f2829303822592009c0df027a0f9c0d981d5092a00ac00982b1052e250c014801d11f6034405d830d1f85075626680de8367037c084c511099a3e4206fc0df0212250c28880df0212250c0a08a450c4e2924523874303ce248c01583e71f2206ec24b84c31472191c51781550dbe19fc435889b0dc61ada0aac51d0a3628b2084c0df1492037c4918a4711f604240aa8627148906261a3884a82ab1d0c106943903ce0f8c1f283e702aa28e428292c109da06b40fd872d0db612cc6758a2e82ab1d0c106943903ce0f8c1f3851b0dbe06c40f7942d10da278c33f94308213036450a40df82aa037c0c481090366092448588ed005613fc3a382130a5621643fa81c50a320f640ea88c313860f041518123072a0d8c4f8933324ee06bc1a6862b04fa05243b780d711ed0a8e01584ff0e8e084c295885b0f46482c42641d5805613fc3a382130a56216c3d183e70a0a125c960811f035a0752124c02b09fe1d1c109852b10b61e8c1f283e721220d1c51f81c10a0a27d48ea8496836700ac27f8747042614ac42d889110b221241ec86df036213a41248121024606cc47683bb212225f43848347055223141c0882101da39420d9c1b1005613fc3a382130a56216c3d183cb12160e541d282a31dba06ca151c8d909fe1d1c01582130a56216c44886df0e1206c44be88590fea0a8c93b88e487eb035c06c89ba87a30f8c1f389dd117628421c0c02b042614ac432851907c60f9c8b38ea9029e37644f44249805613fc3a382130a56216c3d18cfc836700ac109852b10ca14644bd83c101ae459c754814f0701055601580df031213fc3a382130a56216c3d18109125206cc4908155119106ce1f283e7038214144898497035e047c0ea4155805613fc3a382130a56216c3d1885910921b7c0d884e91dba139c0d980b9016e33f445f802b09fe1d1c109852b10b622440e283d9020204ac1a6870922d61e343c886490b8220d43d9875f1102116c33e815507ee129c8be41b380561d1c98a418982120f9c0c48249120d062608483e7031209244a3418983121e6c42e94268313037c08483e307ce062445d83d1049208643a3802b07b20f9c4608911127e053c97e818b023e00cc24b84f70a56217442c8841113620ac614932903661adc35c858700aa0404325916d0f1a1d8441a87b30ebe2274996842101ba181422743d1868e242c47683a7119a24cc16f8944831306241a289f30c25062610c874700560f9c1e8849709ee14ac42e889b03124f4c288893487a300ac08f81410316053449a418984321d1c28c802b07b20f9c3f4818903660fd40a686811fca0e8c988818b0d6e08bc07f85670b12014c08f803322da125c3c684f7228a1f743d9852b1c420f4442c860726a10fd61f38935049305042888496836718b432486b683131fa4420802b00ea0d7c10c93290312062c0a688ee831300ac03a835f04321d1c28c83e7023e00cc24b84f70a562164432824901fa04b43c687dd036606240da88ef07a31a047f2934d0d6d06ce1ec83e507ce07042848937118224d40d993f72621092642484f7006600ac1f283e7246206240e08509126e244449a93510d723f9475493110586160c07f804f049204b43ca87c8831300ac03a835f098628b206fc0df0f860f941f38189036206bc52081c113ed0626015892b043229443a680df09ee14ac42e88410f3621640848189023e048409191f9098624ac3798a510432231c28c802b07b228dc61483d113ae242c50e83bb068e0fd43b792fd01b20374a1443d187821f7a0c4c02b04321d3427b92090a55037e49586f314a21d3410c88c70212146401583d907c60f9c24b811f02822524a13885d10b61e6c42087a307a2112c0e984c9031606241a383450062242c4f589d711760f0451b88e72652036c06b80df08ae1d8a379c3e307ce053c0a68be689930f441f183e507ce290437992c109da27dc0fd872d0db60ef490684b3121628dc50e889513ad112e4a483d1284e217442088590e9a14641f183e507ce13ec49786f3258213b44fb81fb0e5a1b6c1de84b3146e287433f8c292356112c43443d1835a06c49608a408213191c084892b14a20f44a13885d11361b8c26443d1821229443a6892b0432) (q (ReplayFast.packedGroup 6 0x9b4591809100ea245408c85b914110316118833f06d60db448a80c51411075e9a5823304620b340fa872709bd031625e8119284e01d442e8271113603120abc0d9043a08c4119934b059a1cd42fe872f03fa080496789e502ae0cfc1a0826d012224920abc755077620c47e792a1100e13dc25a87ff08a2113c1f9841d096213cc5188a3b0d0e055c26e41d58a22050424c41d383a626d44e582e711b5074e0e983a512ed074e0ea890d03ae27441d483a713aa24c410681d310b61e944e241d383ae27441d489d50e860e544d886e1074e24c40e987f7112249dc14e870483cf3f94993933283af236c11889cb052e075c4d782350a96009c2ac801b03ce0ea474889d50bf624c406885e701763ebc18e8fc483cf254c4e58373052e152c01385590466006c1d48e9113aa17ec0688ef683af0d4411a8231066e0cd4392930c83ab08d411881d527ba26ba0eac375074a0d9c1d38931072a26c41d489d50dc227444e5874b03a6152c2ac823112ee17ec2f38705114e1fd499981d520460c7482c41d593a2272c3a581d3072a26c41d489d50dc225dc2f38705114e1fd41d38977072a26c4498829924ed074e0e983a71261074e0e983a913a9074e1ca89b103a6079c486820d0422047c1d2897703aa482c3d388ad03ae272a108c64706d208d418c41e786ea074a0ebc745285d074e3238235137a074c486813d06ce0c620e9c1d303ab13fc4e241d3841a27443a1839513621b840d7823512a60d9418c83a5023e25dc45785e71395074654a8a8d096e2a420ddc59104d2478a093c041024d06d639a87270d9d049e09383f0831b084c108820f15bd00ae27f87088053312c5dd8c3721223142011cc4d003b4d945454013803a06ec01581b511da00a41738753031a0ac400984d100462324479814f11a23e6c8b041bb91f606d447682e7005106d6015818d0562004c26583a51321063601482d905ca0b8c48588dc805325bc00985b9005200ac00e80130d3a0f8c1b6905321ae43848b290e48053004c2688a45124e23fc444802913ce25bc00e801300561d547f4807522c100a60098357005225ba084c2ad250100a6084892707c60f9c45d8a33029e00a400e802b03a201d45228755245100a600988ed0eb6242c0149215261a06d2014c0290b72004a014c277002623b43ad80290d1e1064368830d06b900a600e802b0052155c1589053052e0634485829121390636084892707c60f9c45d8a33029e00ac1af8075003a004c3478217031a1e6c4028b931166293a084c1d3002600ac1e5810909a2024441b4109802600ac084401d803a06ea0e9c3cf00250076009801d09a218ca0e8d161002506ee009802b003a134497c82b0803b0074009869d1192168c493410989a20d7a011c9f900250076011801d002600ac14b82b1099645844b040238056007414b84150561007600e816d067e00a42ab8293021247ac0dd801302da04248f585b9067e4804476841500261d6c0118551162629ca084c33f002604240e0c5b904ed06ee48592a306822384170897e8213234496c895081c71fc43db401d803a0d0407189e705ce2382071c33f003a038c0dd801305fe051c1d083bb06f623ec084839f119906ee00980e3003a0cfc0dd82ff05ee0e840a38dc7049a25cc4b3874907ce0f940e08965077600ac473839f125906ee00e82db05c20e744bd40e3803a0d0419f801301c606ec06c89dd12be093417b8dc6837700741a088e101c60cfc00982f71b8e093446840e387ea038c46e4109805624141948108836b1a3c19d40df8ede1e840e8401d872a23b2009c01d0742037c00989ee82ab00dc311410987ca0f9c47b81c111c900760098a0f0026288c015801d14560f9c1f280df13de070451084f902aa146c3a188590dbe04240da88690c02289a0dac3bb0782268a0aac74d0a4d037e06f81d3002624f206fc013144606d40dd80df003a004c0158a2109f205544ef81d50abd06d627b801d01be1d0c37083bd002600ac28681550212288c4ef8519036907561a1919e836b283c0eb880710da182c4df81d51215055600e80df0e861b841de801300560f8c1f388bb02aa04245118a21036a283c0eb87fb100e21b430589bf121620c41c3833f12c209e495141d790c2149a06fc0df002628aa0eac3431061074e00980df1456071400989ff0026074c1098a2283a726240098a0f021200743a181d3137e242c0ea86010026289a0eac7430dc206bc1de888518fa1ea440487fd0c96075c905884b10464cca0e9c6e1077a00ac305886d10c214ac51141b38fea4ccc177831881bf4bac06f4109803a004c1f183e70365037e0098a27002628840098a232496037c08441b38cfe1a04a0c4109802623c206fc1b50dca146c1de801d002600ac613885901be19fc08440df81be0072084d42110d1037e28d85ed0056309c4328859043a0f8c1f380df021221a433c84b3028e1ebc06c83d0821318041e840df8056309c42c868110d21804301939d13750076526891b12160b9c4804013803a240400989ab05ca2932009c013287a007450d801d1202036452383bb079600740848929002606cc51f802b07c60f9c3aa92a10c2622ec06f8a35109e251a0c5c83526bd007600e80130986143c1f38cf70025007600e8a330bda23ca00ec01d0213133400983e70a1e) (ReplayFast.packedGroup 6 0x204640885710aea3d4a413c05109ee125a408c03f023e195e02884f7092e4e94933918b1e1e3c2476087bb0e0218ac3b444578c4a18a47598e6a8843014427b84211d150a4673e87cf00a213dc39d820705a6204414880090843397c7038007023e22a424b8011a74a395a004c009104e3852004ce7d164e205c3df800900210a4673e82070e760b4c40887cf09ee1cc439484410e3e0a4472f8e850c3a1c04630842104e2105473942919cfa081c39d82d3102211043e781030522195c9c68f090c3a4e9c22b46578152081c39d82d3052e4c0c9f2828d288e09c2148c43708823a7473e82911d56195c75c429185320ae49c68f0921460a449b94827854a39f4003803b039e00243de8db90f0a4992408ce7d0f9e3a2c7878b270086205c3df800910ae0f947148ebb054e3c5c7a9480781e63852401c0ff1d9d1f7e266849880a31f7c41b8807104e014440148078fbe20dc02891d10482217c40392e3100e217c04891ee900f20dc3ef88070a46199c26947df8fbe014441b8803a3a249b442f47df906e213c02891d104821cec103885f05a61f7c291809100dd1f7e77a8e73271a1f7c15388111e2e3d0a028c4130a42200c39481f910e2468c89d886b00a121f62d884b290d716e442f405190e220dc10382050a4607e40ff8051094221ac03783471db50146401852100a121c6189883690db05ec0be8de090d7200c58b485f9006148442f48638a46366c627485f9776312c27d8c48909f20dc3338806909b39f48e8883fa51e3c4a41bc7290e6213dc40388370e3d201e401880717fd20de4018521100e2ffc2fc883717f62f2417183a9227520de401880717fe17e4290883709f632946c3852127d520de401880717fe17e46c68ca707520b8c6a4480790061484403930117f1201e29084ff09fa3612401c3a7100e148440188371a8e0b845764803874e0ed4403880315e920de1d3880709f22bbc1708d48906300fc9424823840a07e436191e5083206823cfc5730f3d2086043802c9023386c1528e72900f148440383b11949201e40383b5076232b2403c4f90762329a402cec7093a3b0a401c2e11a9d1ffe10281f90d861b140d241059ce63bd47648f35020a3ca23f8c14f266d1f9624c8eb3092111ce029805508e51f7e75882991ce51f3e2b3856b1d151f0e314862b0f533bbc3d3d3a51d811e9610b82110fae0534120859b277e0a8a3d0c31325f51e6627486068b971a1c2e547918be217d42af476b808a46e23b1c13d24e519ae335865b09651d569c98c4a8e0b1c145c684b7170d1c1625c940a8a1f143c03746f38202116a32cc5730e024fd48dd44218d520fa4409880f110e1d948a5415789fa1962062c157004e031416e802705b2108446a40c5818a055e47e802702ae0b5c1d2899e8dcf15e42fd406f958e2e5a035c06f00d51b8e2d985ad09651b6e23284908d731bac332875707ce218c2488f370be21194259468b861e0ce232cc1b12462200c4254657854e4e32325c2a501e600d43e7920e80030004006812a872317ac1c881c28c672f7c58a8bed11d62fc2318c48508ed16ae114876a8b531644118857b0d82457c31a85db096514c62d585310b5118b60198d088c4f02448b0401380264e5a311c01327c5184e00986568c17004c9d7460780264b0a302c013251117f60098eb68b5f004c2d745ed802619622f5c01325b510be009842e8b47004c96b41bf802606fa2b0c013247d04ce0098132836f004c0db455f80261a2a2adc0131a81155e0098cde8aa3004c5d445498026388a295c01315a1149e00991b28a27004c8d8450980264c62283c013233913a600991d289cf004c8ad44df80261b9a26ec01322811326009913e82cf004c0b3402d802600b2259c0130ac1129e55e9452889f113c89b44578e0217aa22ac2c7056a2c72228c2a5054e3f72227c2a5054e3fb2225c62b24fd10861d288e8883b08d411883571b8d0d36109834c87ef084c4e743f5807a0faa1f3c6eb19b101ce073807285230a8414843e580864a621f1c573225d0f661ad928c87a315ac8a6427f843e3d2a0dec16104fd020e0de8082879f1d548d04109815204221c2c013056e009c90b40578a36015a1c0c3bf28590d8e3188e3e86bf084c9de434d8e8e34ea1a4c55d183905261178148865300ec69542ff8796245a13dc74704f50ac628e8c6c85470d1c7cc42918ae221f213ec2ad2895092610687a484230d04a0641578422055c0134211804e23a416f8a0483a7105c136415785ba0b6c47e40c585be009e06281571402009c00d821103a60e9c0684211818a08cc0ab8a010a9615640e9899927ce1fb20e9c0c502ae0e945004157818a23e41738a42818b03140ab8959018a09220abc0c50796233a062c0c502ae0b9c0e9934b0e5e08cc11882cd03fa1cd496780d3018a055c46f823504660e4c471821f0422240c13e88cb05220a8c17188d48547033c66d42918bc210f421a918109e623d2108c2e3076623520ebc85307d103160ab875103a64d2c39a92cf03ae276410881d326961cd496780c513b1075e0eb81d282af074c118823311fa4d2c166872703ea055c26f8a0482af074c0ab8a1684fb1b8410f83bf0a3206bc78d84ff10b23f3c3fa876f063e0e12124c54b004e1564119801b074e0e941d480d1129a17ec3f642118462)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x92a004c24b015639f402887cf08b61204004830f1cbe39ac74586291df50c3e004824b08b6014424080ab1cfa1f3c08192671e1e3bbc3558629061d00260558e7d0f9e002472d92671da5116e00480ab1cfa013402884f708b6396c76f8ed30fca18943cf445b80a200240558e7d009a1f3c08184f70fca1894187c5a7015639f43e7887710ea205444383e91bbe3c3a125c45b061e02ac15f846b02f239f4081847504960d142a0840f0b4a17464188e5e8b4b02ac73e85692292499c40793c31cc515060558e7d1bd217146eb424b88ea02ac2358e7d061e0afc0bc824b229222da125c0ab23a220348a2824b082a101c6f6447588d602ac15f830f02fa39cc18780ab057e11ac0be8e7d0ad6499c77a446b815639f40048ed30ad2499c72d445b8012209c9d28318861f02ac18782bf08d601442908673027a050458d430f815611ac73e845b0ad645349b387bd01f21e546c4830e88d702ac73e845b0ad6014427b846b023e45cc24b92670f4d11ae05582bf015639f422d846b0e6e002439486d10ad6014429092671e1e1aac09e814116422e9c27d8bac88d702ac73e845b0ad6002476985411dbd116e72f845b008202ac73e856908d60fa222dc0ab1cfa15a41f8846b023e116c0048e5b015639f42b4805107e2203c3b288170f2e040c75a85a71ce61aac745847f035111ae0048e5b101e1d940558e7d0ad2040c02882bf08b63ad42d38e730d561234745445b8012396c4078765015639f408191d11d161aac8eb43f58fba0bca1f5c3eb008200dc6e843eb9c7a00cc6f440ab882602aa187c829061a36fa150c2a1112506a673593ef1c5d02ae20480aa820b061499d40ab81563b949348e62815706a4028800909ee081429181f90e6e148405593a5067204140d28d7f01f207fc1f58e3d1d8205f4187831d1d2606ec6f48e5f10521e3c41243eb83fe148c02884f70a4204146bf80f9035249a411d8e2e861f148c5b2865708d62da211dc17d0082370a082c10503ff3bd49348e72820b105c0ff823b01563acc3128475035211040828dff1ea6061401b91bb23524f3a0ffc23b01563acc3128475035207fc20b83f5007a205c3be92631bfe1ab48cb423b81561cdc004872908ea1b4c0d480511e1e1ab409e8141082e0c3c11d8e14861f13dc39887290a4237a422081850e3e2c6a11dc523082e2bec0798de883ff38a4082c6ad0ae61692055c1ff1ce63bd466588170f7e04142ee8eb1061e02ac11d8e1a861f177475885d11c063d0a082c05109ee1244249830f020907fe02884f70926124400482050e6e1a2c02884f7092612440d481ff07d60c3c0dd845b1cd6397c72b8dd71b8200dc780445b88b649a4777445b88b63b046f48dc1030a015401a93db1079116e0218ccb101a205c41a877d1b82498c6ee43eb9d2e393c749830f19963a3440688351b8107fe02884f70922124c1f9830f03fe46541f58291100a3bbc18e824b0f9220546658e6a87d7014427b849309220c3c77a8ec9063a0fac1f489b910190fae77a85771ce507fe02884f70922124c3b0880d03fe3bd46658e7283ff1d84406881b10720c3c1f981ff100a3b0476383e907d614d4002845a83ff207c3b8831d049506a60048207040a07e40ff8edb101620dc75e88571d1e06a43d88ed883530024769880708ea3b7c2b983e9101a451439b87290da6202c42b8e8f00be07fc103820503f23b6c2918417035237845ce915105be38da42bc009106e3af410287370672202c4038ed303fe081c0fc8edb0376378401b83eb101a205c41a87bf1b823b6423a8edf273e396a41bc80700a213dc2918521270e0c3c248480b8012102476b4807801201447698e391016205c3cb84f70a4614846bf80f90082105c00481ff040e08140fc8edb10da04aa3d8c49d05224e849af46578012014439487371941115e9348ef48013002402884f708430c4c114c3110931002602884cb0452090400491d104ce15ec8ff4009862210542098e7d0f9e0afc3d880330842110400444218cae3a2c72f80110cb23a12004ce7d0f9e00242104229862608a2148c49d232908a6148841708ae08a422087b100aa201c7458e5f1c0e15cc7624807906e15d493388071b0120de7878ce91c511ec66eb8de91bfe15d4933445788ae398c79185751dca150659388170f7e010c9cf445788120a42114c2910452115c2048f2288af08a4148845708123b9222bc2290522115c38084091e41115e22b857500a22c9c409888704520a4427b840d0a82104c2484541a74a1024761440d8aea500a114c457052210342a084130451162e09a802c84530f7402884f70fca1894114858b1d3e3a4c0218658845315d411487b1164e3c24329888d0f6617042e188119dd6177475547b18aea4fd22a0c29108ae0f74114805109ee3a847a98f0f0b1633ec593880d08261f943128540881b10343d883111c951ec62068701062239222a0c7b30b82170c2a04457881a0a447458e4f1d0a38bc2b68457045620dc4088e6710ae0f7c3d8881507d2397a408ce8b1d0a1c0422b856d0bba394c427883704560f742c5829d23051036148811f10223a2c7278e850ada08ac41b8011081a398c1ee858b0f6220548b78e5e881b014427b840d09310046314862b002239aa42bc58b109f102473148378b82170c73385dd1ca5) (ReplayFast.packedGroup 6 0x145c29084bd1b3a35540d883511d52346a070c009040a148c28b87370a4236845cd8d991b46300436f8743036208341c08d1701c20ce419f83511aa20eec0c4927110021a8443440e1841a148c2908d990362002428b82ef05ee34d41de8b43266605cc949404d82da01441f984b50022105c73e81030ad20fa4406881710261d843cb8847232a0ffc2608199112e000402686a9199e392a03bc4b5020a038425a80110e52148c39b80f1171e35f410c80770a4635f400486470cce360c99787470dbe4b1a078c0110e521cdc0784105896a004439485230e6e14846bd80f18cda01da070c0091c3e08140fc87370a423d34385836f0a2a04dc0d240578a46015c6b7405180a23bd4061c415002102ae907803b0f0501de20b86ce80a3004420b805080af148c382405180a23c3c3e18e7d0206159c35486fa80a3002470f8051087e3852028c011082e014418780091c3e123c71e8e7d02060c4c76986b10ba10146028800700a7105c008405180a23bd40048e1f09b23bbc0088523023e014c2088ee5093a015c36287ff1da605f45c7405780a23bd4291820503f2128403740539dea0044291805300de024443140539cfa040c34e85d080a3015c02880070072014a02bc09b01322042029c0091c3e136477781010022103c772805123a2017c73e822b07c21d7c3da83d11cbd014620c801180a20a44008405180ee014402b80110012387c93480ab091638f4787817900a502ae008926900a200d40048e1f0a423c3c2ba918b0f7a1e1421f843d086638547848eeb05560a8404d841f018501de008845700ae0144008818524d23c3c029c01124d215d49a0879f00aa1bfa028c01100a2115c0048e1f087e015c029811f082621340038e1480a7004493480510022015c19f8ef51c7a02ac0bc805280a301dc00880570012387c26c803524d23bbc0288e3d0ef21e4c5f940778012073470f4051a43e498c37f40118012387c0288e2f039a01dc6eb8e7300ae3a2c00886ad1f2e397a028c0771bae39cc0048e1f023e014426c93a50f623a2a028cdd700ae01dc73981851cbe00cc08f8e6b0352040491181050f1a14d40288dc4817b004469e40778f1e375c02b81030b36397c292884d0d563a2a02bc0771cbe01dc6eb80570ee202f434e86c71d1600447cb40bd80ee375c02b87710cae381c3c780bd1c5e0f6c0188dbb0012387c29184730ad207fc0b6817709a6122423e83f11d1639ac4068817102600440808819106a1e5c4438d3d0de61174329812d1cf21a9c0d886df1ca61774733809b0ebe14fc115842701c203c203bd269052200d402b87710012387c03b81251cfa0afc081819b040e5002092c6cd017a38f203bc65700ae1dc4148868b1c2a3c2401a80091c3e148c90782ab0f7a1e543c28077038a1444061800f024a05b4269869d0d9a39f4081928480ef483c3de87850f2a15c415580350012387c29082a10dee145423e8eef07c204041848eeb09ae3b3403b812a861300242198e1e8543483c3dc88810ae20a849248eab0b82177477542919bd2195c6748dcc840f1a7494241ff8012387c72f8569244639ac26c93a51d16486c72b40bd801202f470f405780ae07fa0c5c7b70eca4eda02bc7710316081c6ff80570522375c34e86c51cfa040c94280431bd10a46102852303f238d4037420780ae375c102852303f20c446e881a3007e2b1c103862b0c521502103c7c91bad015e10383111bae191c6f48043263e204c443880d0fba205c6db8dd1092a114c2a0862b2436169402b93a2840f0c4c6ff418b8ee216140c5852300de0dac431418b8ee211d40c583110b0a1cc4291820707de2e7a103c5850e62002470f83eb040e3a2c7178e5f09b20c240bd8290840f081c1f7c17b0f51062e3b884750b0a062c25d846b0e62002470f83eb040e3a2c7178e5f09b20c24148cdbf1cd601440d483ef0f1a15a43b082911cf9081e291873b040e014a235c0091c3e054418a8f3b093a11aa0c5c7310a46062c5cd817b06221ea61898e4a831712f40048e1f06220fac3d48e8b09b20c2473581a91cae062c3c647a986261cee7878e4b092a15dc1f793a510051cc610281f9256d11d63b8831108e9081e59785230e76081c1b282670e6111d63d486470b0a081429181f9034611d23d8c7cf1cad1ea60048e1f02a21ea43d887cf9c5e397c0bd921a8f631ea40048e1f02a21ec40bd87ce8f631ec43e7d2691c791ec62ba80ff26cd1ea69d284531cae49a43d445bb8a8e16ea2c2c7290e6e0d5c1b687b10c8e1f3c36785350c4a004431586290b5a1f942c2817b0f3e20141828ec6900b148c29093a508f6425474645858a4614842c247e58012387c0a883071d8d1ec640287e5062a1ec2402c36d06de05ec40286c50f631ec474548058e521cdc367866d16591f9615f86c51c951f3e34e8f971cbe00d43e4c5751c9a19423d8d2691e1d1e9e01a92848f3f00d499f40539cfa474402993a88f1f104c73e47719cb649a4769473185a62b9a345c009087a387a32bc009087e387a2d2cde9232e37fa2a0c5230a4237749c38df088eb1254037446b9e1e37fc99d8bf488b70aac9c64053a31e014a187c0091c3e122477a4053806a014c03f42918522213a055c0090156387a125ca6514c612dc53440ab8912208a028ce6b093a03c2004c009062e)) (q (ReplayFast.packedGroup 6 0x93414b8b0900ea024428382e10bda4c443f5879d27a60b8a288c297098e02849bb84c7052e0c4c20a81d523bd131e13b836d04e209dc14b8b09049a09041b5850708ff0b842f68f7505c71f9c17185d088a31144a204429887e12621c9c7731f260aa47fd436397560a961b18dae8537198c83f906b1ede144483241e18d36015a0c1c28f059d05062e984b280231614220801106da09bc1268251052e0adc01384c7012237bc0a0931b135a0ea41ca81f522ae174c33581e08283060c38c8140830f00940b54183852e0adc01381410afa196c18683172826004c8ed81fd03ea0e4c1db843d03d5050620a86d48023173c2c2807501120244220826f04a209340a0808f056e009c14b83a707520e5430980110afa096c1868317282607f41008385023a3ec407c847f030e02540c18ed1054a0a6c8148fef205e15a41a542a59f4605f47c9418785320a949348fb28307025435885fc80230a5c05082b7004e00448ab80e5070a112409a843d092d0256818829b1f4d004614b82792826054c8ec85630a8e025401283030632047c20a81871da2177431681830b4e0a949348fbd1faa3f6c7ef862b26ae0f74008888d05ca14dc40c8b0d14fa2b5421484fd24dd169e2b186290b4e4204833803d236e161c205906c8b4f18a420585a720c640e482e862b0b0e00422d3c3e9007a203c8cb87650a7218ac2d390448c533eac7d08fa70c523e72316c62d054a49a47e3462da096416c7cf8cbb206d17762b1876d0bba41e482f9075208218a63158efa830f18a40c386b10d5a3fac84046298eda17749bc4613872a0ea414b80a1107607848ab81f50402468c392841503fe01bc097c12f0bfb3e8c14d902e889317f422441e1a826054c2a38025132648d20a0c29701420adc01383c90a0e138c7d885d3058a07840a04187a6860a947e686a91fa10506120829716120b842f693110fd61e740a680a123be050418c800902a6046c012849703321c743ae4141823e050466481868bdb2b0c1728d068b9f0d942e745dd854a49a47eb45d185ca2b7a2e7c58506220c4c21e829723be128620a849885c30b8417184a08b9b04741c2458584ee0d942c245c581e63e8a122c2e515aa2ba45808b0514fa0ef437282448b532b245338f751605169615b802707921c5c2f885f5031212ca2c2c297087a09dc1b5836d16120c4c1888271049a161414b843d0932477a2c2c507096a152414b91df092e130c229858505ca357c0a58d528b0b2b6c56f454985c20b8c3d28ac88a830d145bf453f83ea08041c481a08a4b02b40744523a01a3dfc0bd90e68a430d949f2427b94f62b4c5818b0b04f62aea263c611098d145e6858345170914469c18f128a0f141c17190be8a1f06140bc901c8a0f297c1728b8089c7111c1728aca822b09043b3811506620724259407b80f6028439084e889b300842b044d782f646440938817001a1df4316410d8152043495644c78e6a1c9c03d80a10b9a320c30986d0897f010423e41e1879215f4311849d0bf50436054810303c201b408644a184222b2224ec71302e511f62b4924688eb043c0164473818a0344264917888d735dc9a341258e22049222ec5eb09d9115e089816a8893046c18c44479a323f8c75f442b9a860d0468644278aea453220fc16709590ffe42384be87df0aac45840ab855602aa1f5c5ed001d0f862f584f287bb1aac6ef888f07a31d94298403180624fb21ddc1f524c10e26098813b070908861aa8220861f12dc25e8b988613117c21542bf80da01a402940598ae600f431583dd01fe45bc90d8291101a204c1069197038e1f74443925905ea194c0a686e10e861c243f188911cf201643d642a18ace450a148c88b23863ab212dc6610c4508ae057805284131b84990420786a61522102c68d098e1b5a0ffc40b082a12c20fcc1f903fe06140bd8ff283ff3d940be8f5a83f3367c7b4406b8ae208e2003c00700d5076e003876a839b001c2d441c9800e173a0d4c0070d79066e0038afe8333001c34240a7800e029a0c4c0070c7505ce003863482a3001c896412d800e4a5a092c0071d0d04560038640821b001c2834105800e0452081c00703b503c600391e081c3001c12d40c3800e1afa05ec0070219015e003873e80a7001c1044051835e1b84959404d965a312c25c8c46801f157c3694005801e001405f40118ace1bea004c38905ee22e2003c0070022030c20b8e7d00ae39ca003c011082e002470f843f00a6013424e80091c3e014415f800702a23862028c05100a6013424e80f11cfa4524409888701c2040c74586a90179040e02884e3229103c673e80091c3e136402b8e6a81c3002470f8e1909b24e9471493951c15014e02980110816292c73e40578b8a0142026c057009a0c2402892691ccd01de03282692499015e25a87290a461cdc02b8d6b0cda1b4c1b68c4280af148c00880570122310a026c0091c3e148c28b85210892111c03b804d00de143c28880e1020a1d1c09280f11e36216443287f5025a2e7c5cc86df02060814291873706720bbc17b933316dd04b610982050a46145c39b8521097a36740d88ea91a360ce417782f7266634da092cc03097a2c62082cda7097a2e82078c33f0a46145c29087471e3621644328809109603c45cf8b9916f61b7c1a8810383922d82078c2130a46) (q (ReplayFast.packedGroup 6 0x2b743148f550c420614154c3a704f70a5c56e83950752164c154827a85af0a5c56e83650d4109ee31a829715ba0e9c1ca859305b2179c13d82d707ee06bc5ed46a18d421af620980108d430a5c56e83c300221a8431482252336472434b46a1852e0a9c5fb80a9012a0e640c28fb68d2f143c13641259bca1c5c1d783c302491a4e23184ac824b04946f245df9d364d1479641df8af2077a092c125235d168e5a98acd19e1161602481a68aef00441498399073e05f420c8fb687ef33bc67a83f717b514ae3a687431b61148e2b9857719f6420a290c4951cb9143e2c88150897f04ec29541b1836234ba21dce111729103e08480a9171606a2153c1f9054e143c29142f785ee0eda1eec2c704d90e7e04a839902f20a4a08ec3050622047214ec7350e4e1b4a101c739040612c214dc5df0b45077e0e485fa8023004414b862f00224f941d4829d0022077c21d93e501220a6c1ee429d852e10ec0ef801127ca26b496f808f051a0dcc04886291bde0e544c980110c6a0a6c21d8399052605f42c98fb7054e0a742f3840f205240c425f902a83bf004414b862f03be0e7a1ccc39921420a6482c4399854e3152146c6c901520e64146439f80221484253839f08760a6c34b90ec873f0a5c21d8011011e0e7c29084a701220a6c13782410b0a1a4c3d08511082a3eda349c01127ca0e541d3829b0d2643ac2c94693854e0a7481890270d5640d22c2c0110b091486008852085371a4c0efc3a90535076e02281df03b512fe2c384be8d2710ec008829727ca47749818089082a1a841b986928d43004414b843b081610549818091011247749f285e1074e0e541b285930a223a545394693a6e229ca333c75b040915662ac854b0bf50e7e36480a9073e0a320c3c01f030d0b6616c8ad305ae334a16cc2e505b22ac22d4d0f10b5118d6a2682e505b22afa314d43505ca0b6452c45a995920b5c66645858b0a129a2c9c59304f60b5c6778cf517b60d34669459385ca0b645388abf15620d3455c45858b0a16a416b8cef199a3dd45aa458585ca0b6455c8a591eea2aba221c36504e910ee14d80110f824c0a1ecc01503be0afa14dc01127c902565d182a71ec1004631483a9052e18d431480110b260282008c635053618a400882970b0a1fb2008c011052e18d414d862922ae07d435083d71542039410084d9056e009c1d3835126ee468c7d887250a120ce4046830d1f721a4c355829901290a6e31483a90c520a6c31a82970876110c4ca837507b202840879157070a01243f644438c5218d42c9843b0c6a0a5c050915703ea07f4008829b0c520e9c1a891a30e46199c3f6443b853618d414b935322ae1af4008829726a60a6c31a915703ea039410081fd144a4b843208011052e0a6c31483d71542178415b8027072a0e9c1a888ab23461c94391850906720c2c025862d016a110c21d9313097a0d342798c328d7b07d41c487ca8d4f01ec02b429b852e004414d86350c520dd4050915701ca080435387ed17ee3cfa353c2970d421d6438883c9059e455c034863a8d4347749a991be8d3701a4130429b8c6a18a414d8593856e009c98e81f5059a455c2c9860f0cd6252a14dc297002218d431480a1059e455c03483a904c247743f68629074e18d414b80a122ae03940088629059e01a413083a923ba2a8489e80d1005e004431a8693053a0a6a34bc6210d621a5a26cc01f09b10f761b483dc8d2f105489c46938c8218b451282971156092442c87f5072a49dc97b82e51509199e14b8aa10c8202d4455843f086e13cc316866726260b94547468b86760c1419e46858cd606d2333cb3318b22ef49898c5e8caf4bd48e0464194aa0b94599463b81e2098231ac62904f200441d3839507520a5c4558a250c5a31dc54282e5186918b654882e518b518a600892b8865b089c1bc832d00a50a6e14d829924d242aa29fc36b0a7d136600a84d8833b3b8434a84b2801300240ce45178a2e35a2309ca7715b22bbc8488af48b3310042cc45cb9a16172c6ab45fd95b22bcc1a18ac48a8334142a08d608bbb10f424c45d995be2b0c5718f7514bd174657684f915e9173e10c8a5e8b8f132c36a408181e60202287c50f1ebe05f47c745a78bd649aa23fc507052e11fc58444db9a962e541a08d10848b363c6cb84ff17f9064e5308af3097a2bba03dc6970d2612ca008c4db04ee064c008809100f609141eec6211bde105436a9139062e0e4c0be8e5c848b136c137801100f61fb4162827908aa188487682770122023c127825103260adc01383c9074e0ea41ca841522721ac4768817d07260c5c122844f047e04d42b0828b096618941ee82e514fa2b545828c771619091614b87ed072a0c5c5d28993028a113c94080bd0d564c241ea80570cf2105489c943b25aa091203dc4db04ee064c15b8027052e169c4d6807a8b4f0a5c0508585874e4dda288cb9d05ca092e3bb824a89b70d940c944c78bd606fc27942e18f162eaa149c5c7105d067614985550605064e0c9819d052e37bc8ef41b78bb2015a03dc07b26ed06761b68193898e004415b802707920a5c58482e121da1fb4288826f0c42093412782c509c61aac358808b089e44e40c9819d00a60e340db83b723b2136a288c29700220b848768b090a2244e43548313089d144620a84c685c3131c288826f0482) (ReplayFast.packedGroup 6 0x30fc1d883b30be617dc157839d0eba15dc597802322fe182c228859501e24bd437a4577801234841a38399188215265dc834d1861151600c91e68a830c4c295c311087a14a624c80228a27359466145118b820aa2284d075271a44121fbc887272901de03b83f6821b4e44086450789721fc2009c0c50025140e0628622853f0a7c6fc44e780123f8216cc72505b10a460208290897f4d2c30344a78a8a181223fc00926e511ce062851288a3031427342e980120ba2176c00905d9113e3a5852a8613084c8c442218dde0c220adc15d044101ce0ad807281071bb4041443b811e022420cc0c5005903c612080f088230efc30f402b8e8e00aa207c9db1d290a6614c884287b31d2c38143d398fe1422164c00905910eee00b9198873f45d48bf832285e72c6c1794399987631741a38b30872713d431883e086e30d1c1a18b6a86b71e042a0428985120ad208bc11700a50bce5d78b7f16e21b843a4925e85c7059c25742e1892604146bf419d833a015a16cc2310e5a01ec070429b8e5a0a6a153ccab054e329a16bc13b026200b2154c56f22c617a20cdc19b00b503c63b380f0854f12dc6514293837e13ba146d323177509f60fd80b309b909ee2be86768477460461c41d38ad2140c1f441a380823e4a0b1c1630d2506868bf84b30d2a16620cdd2691cb104be05e8105092904962a1854f0ced04262c2855a81a347ec17940a1880600b2008c4bd280d002614b80110012028495c812506d2034405082970022002409292b926061d6c8d181f522ae0ea49a940d181420a5c008800903464ae2050c011082e00440048579052e0284068810924ba1c9c3ac94130a7e455a084c0a1052e4af48ef40d18142004414b8add06e209b406883f6814300440048579052e16e4050819b021204bc13382cf03060e6ca09412f8336042414b80110b7202840e9915703ea468c39281a1052e02848ab82010d7a004409780510a21074e14b80110012068e2bc83a9282504260cd8365052e00240088579021216e42538629033606847d883450b520e9c13d85110d5a1e847dc41a188820022084c1092825066e14b80110b7202849f2819b05b20b3a0cdd3e5052e00442dc80a1001215e4a09819b04ce0e840c1419b802216e49f282d904d9042693a839b15b9034625a82a8815f01ec92d4095808a466408440098022104c004809525720d9c057819b2272002414b809525720dd4550823b0c4102be14b80110012025495c83750a9a066c3f680af01424c0c0628367044a468c0d381a51e7202340ac815d01a1066e0088009012a4ae41ba854d052e028411293031c8a2fdc0cd841906ce074c0d092e505a5066e7228bf7044a066c1ad81e3034601140dd827d059d078e10085ef05a502be05793d083a710641dd419b88e601140d3409583a6066c1b4809481a318dc30340958022104c0e9819b0eb6468c0fa80090022034404a86210c82031489c818502fa3d541c9889923fa16cc2d683eb0c1e0b4a0cdc0110826025400482972272190455084bd0c590256004809503360da495c419b81a20f2404a8297002200240e9875b234607d432081e317ee04240cd839f081e0e5475241e38012025406881d30eb6468c32081f50792007c05493c50aee0b440edc30b06b9066e00480d10c820f2414b8bf702120a9a04ac2970022002405081d30786034404a83d303360b3c1ec83510c6d025614b80a101a239145fb80110012025420c819b073e19020cdc0110012078c0e94095852e0284004819b03a60f0c1e981db01a239145fb8641051a02547db817b05250a3600881e38a9a0a5ca2a41d3852e00241d7419b852e028400480d1079239145fb8109054e1902084c1e303b5034614b862f001300442dc800906d600241b2829700122c241718507200a0d4c25e80110b3615242f683a30e36227a004c2970142066c062801103a60024068826905a607d407284112346023c20c80910e4a349c288913881a3074c06882250012042211dc3170d5a113a084c0110b6e066c136824f0b2211442098f550c421fb40629139034e0c5c25f844f05161ab425986251f2d03460048011236a00442db80090fda18840cd826d049e16447aa80c5030a3b44356844f08760c5c33084b305160e4c0628451009600b407c823a801300240488009052e02840cd8e4517ee0e3400840098022105c008841304da074c14b80a1033639145fb8011054e00248ab8fb703ea080428891a30e4a014620484b080130b840cd8ed103a620b4146868100220e542db8297014239141d380d100320ea4127859117ee02d408482c51bfa00242aa83190c8e19dc13c8ed10e9a0e64288830916360b5c172821d163e2ecc0288b7287331d3413c80110b361acc44f88610a520b5a0e9c1d30122074c0088413052e4a9c8ef438d8826069a0e9c19b0022074c16cc241049a11fa16bca6b14a6299463b8a5c851b2d9c1728a5a833700442dc8011033609ac134828d0c420244253829715ba18a41a285a91b960e9c288827a851b0a5c008819b04d609a456e8045051a0e64048829715ba011414684a7002218a420c83451f6e16a46e5851083370a5c56e836505ae0a5c56e83c300220b64112826d0fda0fdc2c981910336280c1c6850e8b2747c4901850e87ef08941e1919b2392143a16cc2d7052e)))) (q (q (ReplayFast.packedGroup 6 0x13f46d48d5905ce2bf2359c44f0e8e1d446da44af8d0a12ba353c0b302cd1a866a78d9505ce2bd2146c28d18951a4e39286928563358c69f8d051abe0ac46a84695802a4b4a349c72d0e6a0672345c36f00891a1639687350e72067233bcd491a1e0d0c6c7466f9e4a38ec259465d8e9a4bb43a686b28caf31e46558343192108ae056822a8cab00649aa464f868a33e2320cf7d1f9118ee0798f868c6b3e140798fd68c632a445368a97069a2a12316ca8725422a4230cca8715224ee454b45d194ae2aac55388eb15350bfe17f8bdf162a0d145f8427d840209f20f5c5d115dd04ce0fa813303d5182610e821314a5181e27e8daa8c0b436493490548bdb197433784b28bd3033402545358cc211847bb434f804214d2071c34f01c6462a2ebc5db0de916ee18b86d48b4304f40d345998372069c09b81b90b320dd41d74599875e06e40d38f59023e002460f8c2318422edc60d8a7f096e309c42d87a30b320ea46124599842613fc90594108ab708942ad458b82be3a549418260820708cc02480a926da132408143f383ea47d20dcc0090372166400483f3224616821f9c0091846002459285a1278e308453f8c1f0b16309c42c882b07e63a5460d867f10b61e8c3fa8395182608643a88519129e06e41d383a9176e179c61284ff1c5648e4104927726a219242ff860310dd0fce1f98e01182d168616a858b837200242c585998daa19b460c45958c120c220dcc4090b2a166c0048c1f164a08646108d5b10b21fd442e889b0ea2146453f82df181e166461182c9075e0e9c1d4931d176e30941ca81f5182606e48ab45998fea0e8c1738c11182a3a541d383a9072a306c5db8c251826053c33f81af0dc20ef49a892bf0edd16562ca858b081211c40f9931d075d162e0048c568ac3295454a8347150d153e2c88f0a8a8b44f420d4535803e070c15f433780f60cda0b2c16504b90ffe40986a907fd13d61078a648977195429a864e87ef050c2c543bb8aaa17a216cd10b271a41ea12dcaeb14c212ec57941bf850e01ea08bcd451a9a12ec2994113979e06bc6444095828e44c2049cb7b096e2e0a031c1bf09e9011620b841501260e94022806280b319b424c4045818a0164022860515021844307868481270ebc02c83c30129019e089811680c7018c02c854507760e9402283f680c7153c03188b500b201140498065075e002420a8067018a11046908a81094e0b62031c059008a024c032806304b60cea2a7c059008a0de422085612482153a0e4c57d03921c342fd459580124c3a2c4c61d220d0ac63a28601056106de2ea81b68b0b4e3488944678a0a119a180c30106791586049806500c603141bc8ea30c0d051e02181468407080c0ce44d9878e1a9a225d343271a436c35490de84b71cd4302419b8d1e0f4a02cc41500b1038659985951879016602c819b082e096c827875b263a0e949b891cf01c207d4169862e87ef0b242b0862e84b70fdc0cd8417081600241d4825b00ea0e946118b251842307c88d8c250e9a1464a1383951d2a21646098c1b077a1b8433f88690c2e186489243f78336102c03a83a5001245d474a911a8337112c0cd825b00b2105c164840b209e1cd416a82b5116a40b474a81bd066e0c3418583f70045112e02c819b082e413c06282c90816096c15a832d0bae40b416cc755047e16120cdc059082e066c0d0cdef0045066e1d7825b03360e645958c3f068e0e741d882b507662ee461889851881066e02c82d5082e0ebc062840b00b2096c15a83b303360cb41ce84d9050e1d7459780231d2a08fc0d091e30c760b6432b43f786324fa467042f785ee0c62154c3cf191e216442482a91fd22e149188b7c8553342c9188d0280b31054189831100b1068e01e81a283a743f4219910e828f00ec01f8f9480b3105c0a3825b06d20cb418283570d3a06d426c8663081600240498023093200bc27b805903a60aa49348ff921024a6c82242a9a0c6432c225911283a7102c004861d03a614dc2c085890b0e0aa48f1908883a74a140e985a120ce417c81c83f710e901660048059271a43cc40e911080b3419473f906b208e3a0c8418fa900b23fea2a7c54f1501051e0a3832c872345d40b18322865b18bc151c3a51501051e0a38351074a16620a3c40b0a8a0eec0628313067e096c03a8c3f06f20ebc59583b107660ad41438417082a15fc74a875d00f62cbc196868b028e0a8c977432d86f20f2422a8259058a015c1c8832c8a9f15141dd80930ac21cd4a1545038a9e16ea12dc25b0bda105c6f785030c530e9401146238a0a1b6c30545ed84b60da42f6861f8cda008a303ca8109d218161dd85450ac22a022f6c4150bda011c12d8369077615145408561082e06d22f6c25b06d21284011450384b6105420b83af06d24c7468986d503ea4774317865b0a0517a62a385fa8aef440c9c6907284b715dc1d285770752178412d800906460e541d385e78bce22aa12dc577075247742a283bb0c5e0b242b0804704b61284a0482ce8bcf307c612834d1825096e2058435082a10f42a280c523fa01948f1825f0942124c74a857d0cc2096c23d81fd07c1128621e84a08b532ef46308c5b069a30d22ccc00900ea446a2cac34718bd164e97085268aef10542bb4585965e1d548bf84e9034115de06285410bc2102c1d78a811656) (ReplayFast.packedGroup 6 0x1340d081a7062e04ec18583a5055e03142f985f7015d06861d8839d074a01342f084b5099a18c42d494050b521acc85a852f051a216c44891ca809b0ec4165819705660a5c06281a1056237bc32d860b08362a2c200804d0b890ac60d082cb062e031421e841b07321d541588b2e8597065c0d086d5018a0e6421e82ca83430e9429381970341149e25a8399873a0e941d985e10b5218c4293839905ce15247734527873a0e941d981970bc210f431686050b52149c1738ee709fe30ea341c0f104c509462d8825104dd190e047826c8c27046c12a864285532bcc1548a60815f02bc3098a808503427c86c82811f9514961628524871307d41008389034913862af84cb09c216b41f5400d8ef6003403f450ba71a3e8a253c5b90da910ae37a842a86af132c285419b86ae066a23ac0c5094d08d611a8474828308cc0a045eb8e8e1a0a1c9c5eb0725177e2a385de85371cd414d4115846a0452285c50b0d710aae1558e74885f130c21741e18776476c3ae81e08e07330465a84fd179d1b3635386cc8dff110405946fb8b3a19042e845518af221f20ffc3231a4101460ff805104ed0bce1798c09181a13e4602407b80f6154237ac34716e91bce30491688ddf32fc1a68c8c8ddb0d942e646e5801231c455682df19891a9e0fd82010d4d18ee31d8fd88db732041738c7489c7138c2ce4013a3ba0eec00946d39dda09b2368cbbf134e2f42179c2f309fe13ec6d646cf80122efc16f8bd080a7090412a825100a51b1e13e83388d8b2f145e882e714dd1af65538cbd05ce325a304c2190c111ade12687c485431aac150468b870a13a48ab455184fa1542342c2df159d18fe04688208c331c943424503a3fe140c22846138792043c1c491ff0db20b42308c21d27610cee19d92a326de4ad439687350ba616dc26c45d997c22ff41a18be889bb02cc1fb433ba5460934142826d0676023c26e45cd882a163e20982768a530b9c72145278c322ef4237c2e71771103e7738c608603093c1804349849e149a0dac111083d065e0148417074a0c4c0cb8a8100520d240cb8415036a01c20cbc029081e065c2fb8349018a13a423786390122067c21e8493004511be014840f0122067c21e81970a51103e189840f0b4600a2207c43d0052011413285f708de0d2406284e9081e17e4014804504ca163c04780890bee03143088415086a1764263806f052e0ec43638576869300a420a8348858315a416044a18c7e12aa1a4c31300520c442508349012218a21a4c0290b4617cc2fb8075067e01141328365055e0b3c1a445a386da1a2a230c4610929163e047843b0a570a141e744a993262e9417142a5854a092c16f8b9c88df102c014440f811e12a4796828508750d265ee8bd919ce0d243a684bd1fd2103c03e434997b2339c5ee8af915ce1d34943433d8a3e4c1a183c4910bb211ea17ccb1115c900a62208028854b168c17c82a516ad0be62d18acd16d900a61d2802883c701bc2e240e78a661732014c0290826078c01486c501ce14aa0f1c02901ce15e463d919303c62a04169838924a5078e0738029235e15e42c78c7b23260de454081e3067a0c1c17c804b097d039e18980290b7217e4157802904ce15e414b833f06d60ec4188830501ce177456b40e780960b3c16684510b9a0f3c07280e7069211bc03785c50c25181e5ee8bd9097a339a2ecc7750931172e7c680f31fbd00a61d280288b8b18d49c685c51ed114ce2288469079d12a62288f2d079f0e141664301858e149a179c6071b650ac61588492859712d43aa8b2f08361244158c4a90d990aa65628f7515dd0a9625b84bd16a109663a686b684772e5453082e70a6506b66da8d6905ce2c320b5caf31a9a0b9c6c941579fee4e3480940cb806e01047ad4029855e00a2063c0c7019600b2014c4410622012c1d98029087a008c1b5815704e1014e5ee8ce700a62f620abcad7018a1784128824f0bee10d426382d8805703cc7d54029862600a426584cd00562f745408ce717b209c41a9824100a73dd403e402b8bee0ec401484cd044e0ecc265875d09860c44025839d018a12d42f0833f07920c04120843d086a125c229823b06a60944127860b098e062423482cb02d6014c0d6802b02ae1b3c5f64157a5422c545f5814b17e100ae505802b04b20aa415282e7160e055c57e42a98562356436f8d6284b3282c179402b879e4a8429785d910ba216c42087a31122172c8ae802b0d7a03cc1548d388477282c062833f06f2096412b84c70c3216a41738ee7047630ea180c27106020de2366d1f708c2182a2e6c2cd03fa08042e6430193020c02014c3b10051165e36c82628a8b29ac5c282e717650b66350854505b235246c682e715dd0b66a1b82d88a8b2bb46a382e71b0d0b6629990b1172100a6014831306da06d416c8541859e2a0216cc36d0a8900a636886d30bf20cfc16c82710eaa00a216cc6d10da60c442fc854106260d4c2cb8251049e031415b85f700960a5c21a843d098e1b1c16c85770d9a2634a1d86a905ce2bca369c311062617722a2c3570a891b461b5831124a60d542a282cd1501043e1678451059a1cd43978385021e2ada367ca7905ce301a366c9fd217a3f9c140910e8d8f1a8489d81eb0d7a0b9c5fd46bf870a455a2cbc59708350c0622882cd04020c041c246bd89fe)) (q (ReplayFast.packedGroup 6 0x141e0808cad09fe329a281c6690b66171a27ec57d005217ea27ad01b24d23ff2271c0551b0106260c28188818706a40618598827304e40f44115a2e204543e244ab84020ce434d44a99306322a19bd1ff0a9a0cda250c0c5010e0b5a11ac0c90469125e5f7852914e9118e9c6805a88a7016c05a8e68852b4ed414a41df8e7a1c9c39a81de830f061c115444b8d2612aa224c575006a462a1b0c2ad22ad062e2b5818b0a790c0e370896a816302c422241e189d235d2050cd2703c2028217bc1a307e109ce42983f0840b09bc02241d5803e17d41b081d50afa15e436a8aa083ab15e40ea8091029507561b08435087a125c2be85790daa07542a585470bc20c0c10283b70896491412682f7037a0c1c9788272840b1b541ca8205001245d2102c009040a0402181c6d50d6e112c0a5840b0112023c1ca8449004a0c0c18c89930922117c2298009020232e42318cc288970edc92282f309c618121b0c57d0af200241b0844b089a1ac4356858488933a54224841e892f15f42bc86d50a86052c205849724a2165c0488e9503c60024152836083c7078c0048aaa892f09bc3174463997e3bcc66342cb96360bcc25e8345059511369a186b10d5a42020eac01f0af2052c1d383af01220e9c00485790afa2b7436a81d506461db4843859c86c31db428493790d5649a488442058dde331a0a5c2770b31022e0458384820304045878bc9257a2eda080c2c9115604045e9814b06c21a3c95286d082972f445378bc102960b9c5e2414b915604045e985b9179e2f442318bd50e8e086428c875b06e608145e584b90d0e356c42c839517864c1c5e34101979e2f4453788ab05ce2f141b2810111d62f02080c8ab17a229bc1738bc5105a1b3a03cc747097a0864297885d108230a444d814b250e1134283869f00f2159c9db810110f1118e1d486c488bb129c0dc41a3828e068a157c2af282510866e78b46833b41549c690d8831300d467640e98312067423d406180c203a20a0c1410d4d0e661cc8cbc880b32cc2694399a5423262114c7170e2208a217ec02505fa054a176c61d05d905660ac93748677442c30e910c861f1a5c13b41ab8a4606aa17dc58922090b8e282842d08890b660cb82b485a315cc9fa41c98e5a1c8c0e442cb9a4a2f8c27e8d1c85670acc83f856d21010ace2b585670aca420a13fcbcd0e0508f630a823c840709fc101429384fe0a4c10a8ade8563490c61242a9841a13d2149c27f04062dfa146c7470a5d0a06841904724363fea0f0c02508c60b8a00fc029003e0d948ef843d03c21054210427b85923c1456e42298be206720f5c2c915ba0f2402b41e380124da466141e183c2078c00f865f0e1a1c4c2be80c50be2154425980f104e1078e00f81e306ca00a48ef41e3803e0dac1b281e106da0c441a9935d00521c7424b8453098612d40f541e180520eec00f836d06ca110421e82290afa0c5413d94131906012c0f084c303c6118c35f8adc845300a421e801f06ca0a0411491de85030a3400f8029096a130c1b6836b06a60d9400493ab05010a360f080290591078601491dd003e0db41a9836b06ca0a3403784d31cde07842bc841b080a09c2146c43d08420c441898029003e10f425a849708a60db41b2836b06a607ae0048b09050207ac1738c971926052c59e428180122c2464c8c810f4a2d22101c21d0b9d07ae5528aab14ae052c55341e389260c54248412595362aac52b8f75154d01361e183c915b9007e00f83690099014e6388bbf18ca0d34635401f803e013601483ae803f0c4c1b38029074e0e5418883a9003e178421e84990eaa00242f3401f888200a41d783a900520ebc01482c9009a00a48ee841506220e541a8804b0306098400f802102a61afa026c62f005317e402680530b72065c06285f300521b5409282510cd50496029804d0b7217dc2f98197005203142af86d70eb637bc56b407b96ba2dda029c125062e0abc0268029024a065c1238053074a0acc062843500f602448e483f3026204ec059802d049e2b5a03dc43d0bee17cc092830b07620abc0268029032e091c02983a504821d9c1598297018a089c03d806f287626348b886930952014402381fb04ee15442d8850f0b4e0adc1738acb03d60a0203dc43d07620134014819700a60e9414b80c51a4215dc1228ad706760d6c17f85bd09fe1512029c125028604f41d883a5009a065c123811f00520acc15780c50be617dc21a843d00f6124436681e3173a092c062805305ce188c3198b350d6617241878d5c83c70a5c0628d210aee014c1ad82ff0c4613ec5b182f2824b00a402685e1018a0e940cb81e903c615f41018125087a4e0421a845d05b1080e0f18661009a00a40cb81e9048e0e9406280530c15078e10181970632013401481e9048e09041ce83a505660a5c2f080c50be617dc21a843d0c260a342a88409082e0bec31e82a90956078a146c247018a09dc36c808f05260b62101c5dd0053013420a80290b99068630c84a1040502be28292ba809b013414685ad0342065c15783a50af203142f9860b0abe19ac14e8541015e153c8ab820123090a360268579055e140c15141a188260132057c83304b901361d2804d082a01140438197055e03142fb8a8107920e248ab82cd09d245dc168404d8bf201340cb80af09a216ec0d340af832e) (q (ReplayFast.packedGroup 6 0x9b2013c2b7004e13a2032c26f04ee01943414093966a024c25c84bd1aa9037e08380de891b041c2784487820e148a019c1070065118e083852c838f041c0e3423d820e08f222fc107234d1046083841088a7041c9a8444d820e4aa2225c1070f55112608387ac83df041c0f74443820e1dba216c1070f5d108e08388848807041c43443ff8e2a1c3c02b43fb80121bea056c0ad02a50afe15f826087f316642dc814a864f295c25e83f9064e21741fd83a915590fee18483a702010c9e1fc8681068a05343a684bd0f361fa444d92fd064e0e8c03a82410b36110c53f43f9a1722a7a1a7c69d0ba100c6004803084e715ec0b984b2820f146c28c851f1ae6041c2828272820f4b34083851f0a320fe46b684c30925041e08382738a32147c6b64107a5aa09cc083848f090e123427684ef0e5a07ec96e92cc84e7146428f8d6d086a041c243848d259a147c28d85191ae6284c11083fb04e60d3a1fdc1070af608fa139c5190a3e4b3428d8d73085a284c20183f683af0d3c9858b5e820f0fec08381d7006e09cc211857307e2205c3df844884e711342118e7704e63a0a083c3fb020e11341ff842283af0fec083844d0846075c1ffce131e0e3be442884371dd1075e22f83fb089a075c7a48e770086112c22941d783ae0ffc73884151ba90ffe2268423008609cc6fd84151e81075e226842303ae37ec741804307fe105c7a741d7884615cc0eb445f884615cc1fd8107089a389470e81d783ae1402229c4371e5509ce2b982730a01112e9ff92ca87f7041c226843f086638947098e17259620644068ccb1c090fe628f8519259a117c6b64107889a041c2258413080e10547838ee31dfe1e246f3410787f6118c211803d089a041c2298f1e820f15cc083803d23762034409876110aa0fe478884330a023c621fdc463007a11342258413082a3c747a78df72376461c1fd444b8a3e146c28c8d7308964b32231c4230ae6041c01e844d0812101c756846310263d3c79788550a0210cc7a34463884615cc083803d089a3ab41ff88131e823c9c42a850108663cf21ffc51d0a320ffa22dc5731d5a465c407853910e5114e756918707f10ffe1ff8eac8847108c7a8844d8a3e146400480291939112ea198d6c88473a242118e2708b63c321fdc51f0a3a0fea211cf0d084610dc79844238a3e146c2e0842310322034665442b8e02103220ec62108120fb62a083c901e60fb4825904d1f5a41621f6d38d21ba434c1e7c57109c50f267bd938d1ec9030e2dc80c2878f0f1c66b8ce505ce2ad20d9c4ff03650f1e00483a518d10f1663c834116810f0e2f081b2870315c473041878592455c56e417581e622f206fc17502f2037a026c04d030d08ae026822a869f01342254229809a08a2074c04d01d10c3e026830e869301341a7412f809a04ba033c04d00cd072602681c8836f01340db42e1809a0b8219ec04d0a1d0b1e026849c857f013415f4007809a001a0d4c04d035106660268198814f01340534173809a05ca0a8c04d02a104160268104817b013405e4057809a015a0e6c04d058e073218ec49f1e8a362c27f8d8485ef13fc1098f1b234a48e2061c04d01850b4600b80250419090e00b824285870d1c66a42b988da1f6214fc681067906ce42d87a310b21fd40d992388273133409c4243804a14aa106c349097d07de799824d0e6a09b4045c2d3037a022a0f5c4ff1f9d06ce92a9276832f4d245da88a7023e06ca0b2cffb0c3a3fe204dc44d26f2414a03dc24f079d017e59d8c73068a3232006c5750019016e215807b17190136229805b009a166c3b3824107920f0c1378a8080b701341e483c500be4eb4004805b07862b740cb83110346090c9c6861d1d01017e02f804d0ece166c12083c907860cfc137920700520ad202fc05f02ca3a9a02fc7670572059404d8e0d1cb2102c14f805f1da90596399872b0e720f0c16c81ea813701342cd876704820f241e18275150101360b2820d009a00a402681f7016a0f141e483c3056a4eb4540809b0ece09041898246813707dc05a800900b606ac17b938d102e399420b8787013600c46e94243a71a4a7c740420d86220c2c3b383c707920f0c1068e551cb20c7403e420d8012118a0b2c05b24d239ea06ec59102c900ce2b6862b00660b448b78d3d0dfa1be44068817101e1e5c06e41c780820f6c31580ff083a0fb49cc92250dfa1be44068813041a071c3ee888724b249e49ab814d24ee1a043fc87fb0fee1fa40f7887b064e025c2df8242845f010416840dd8522486c10687dd24f206bc92c862b01fe08bc02083db185603741c385c30f660274278858307010276027809d0ebd037634083bf029a03fc117804107b61fe43fd87f70fd2226c0f7887b108a0e8c06e85830c2a16fc161860c8a5b06bc9a492570fc622b473c804f03dd149621f910a89e33aa445083a288631acc29642d185a23ab220ec56d0ca648741f6438987120b4a149c72f087213c4218400d807e109c9b3800d0f7908ce2aa8544840f107410341e184660782101c20305250aa610982a880d301a4292454d843e18422a5c5190bd5152663f86c6872312d41c845458aba177a2a1c0c50d1515067cf938d1f8d081e34782068a7b13fc297cf1b060631dc42d85e104f21e8c4cd82b48a4f166c13b4523a7aa1ad2284c5b710f9) (ReplayFast.packedGroup 6 0x7d48ab8153002e00240238049003600541fb832303e7104c0f3c4090661054e1c3815307360aba0a3c3650259015e3ab879100ad00e60a38fa100723fd2038c0710f65072e315803d07b622a407f822f22de0a4494d921b101a072c3a1816f0fba118c93c4161825a0d9408cc12d02320db45844119801205840b5812d06d60d4c1018191097a06dc3d28c991ab63dd408c885d048201d444d82710b360e8a0dbc0090db62a6a0c8c00927822d220b5c0090d7905863a7874b193105761e1830882a30f4443f414182fa4d9a086c6ab103903462a6818d17d901c633d86dd0c921d0c201922c80db104c03681bb081207e48258f6503da01048269339279d01b60048413037607b407c846b00cf34840f681f902f61fca017c1f300e200bc2f7820100da019c18c406d80da05840fd81f3067a04340a0815101a201c42f7802f04020904118815d018e0d8418c82ef073a0ecc11d816b036e08440c88d10836f34046968be903ce353a0c8c21105ce2b120b0c32f00e200bc2f7831881a301c4017806d0bde16442dc80d082a301c4017806d0bde16440a880d181a209820a8c071028200bc086806d0bde0544126831908ae0e7408d8f7682a301c42f7802f03e607ec2c880d102a101c60a085ef005e08c4038816903760f9c06485e902cd01c603680710c6e05042bd820103f607cc19e84730cc2104c2f781f300da01c431b81fb067a05042bd820108e6155408682970b2208c4335806f1a4101c62bd81fb0b2208c40b08191036e17bc0f98727234615ec2c8823100e207fc335860f15ad07fe2bd80710d861c9c2f78591046207fc1f54071a3fe093403841ff805e01b42f785910c1e097c0ff84890a0201c20ffc4930d8601c20dbc63927e2120c23d84b30baa0f820c8c3330322050436083ff074a1d720aec10d02ba05042f783e683230ccc02b8591046209cc2ed81b702c205040368191005a032413e4191828200bc0c882690bd1064611885910666015c13985db00da080427741418bde104c0a08191094e064413485ef08260504017810d0452002420e843d03fd08a6004843f03ff12640ff41918bde104c08681b88283104c2f7810d02820fe40aec269008905062bd91ff04d2104c2f7802f03da043411884090012191c2cd82d5079205ec1cf91750a260c8c5a58b3f0a1205a43a582210ce6180459c8b45169a0efc34086df090d03461978318805f17bc036810d02821644130832f02d208c40ae8017005e104c068833706ba050c01140d1a3fa16642a38563052e098418d823101a20fdc23b40d18322412c828903701a20fc20c8d131271a1ed486083f521a905762098231021601b401685ef021a05048fe924d0b320a140ae857926f9057692691fd0b3208c40168285070505060a084130b72042c086806d0bde164420480091a4208c4024802d0192002411882c9065645d20a0c4130b7216dc0048269021a17bc2c8823107ce10740ae8641064645d4204917f028610d40a0415d94ae2aac55384bd1a4104361c6819107f617bc2c892c503f607cc134815d061e08041649157021a0b242dc822908390e362f78591258a09a41c643fb8bde16449628269071a164496282690bde0f9c0c885ef0b224b140f982690462032408443ed8c420fb21f3c02908390d868d1872706c1009e013915683ef517c6a58d93189a0cfc1a38b9503ee2bdc57840cb8086032a020c041007e4fca1ebc15f098a49f21d7c75707cd0b1e3a787491b69027e9ac8426809f013c04f85aa845300a42cc80c503aa174ca0983af08361544163802903aa03141d7841b0b3216c426f85f1087a08a438b85a509b212442cc83d724ba477a1ebc599088201bc1d483fa875f00a4205840902950e2e04891c8870f15e413b424b8a3e1472049c093173a0b9c125429b8536349a1c1c637249a164c2a1941518f50d460d781ef0ff60e1a099c1fd02650ac6014812c83db402c004938d1fe504b60048c1f06a20ebc0f6875b0a560b2400482b118220f5c1ae812d0c5e07d411182ef0716455c0808c1304f20e0a158c009075e07b41ba8b25029a0ebc00483a928220ef41d781ed001230941ba8b25043214ac3a883511d22040418481af056229fc42c923d01da110a1a8c3af03da0dd402284b506d216620f6c00914fe307c10e852b15421d2c31783af0592148c61388590fea14b41a883a9072a0e9c6128c130bce04041de86e103da185c0d7844d0cf2100a296c00915423044340852b001229fc60f8523184e2164550874b075e0ea41d38c25072a304c2f3861708a5148e0048c1f154218bc1d782c9096a12dc25e8c1b164a30640af9159027a148c79f452b80123082291c15f081630bc0468163097d147e5ac83470c9d147633a8d328a37105413b451986da129a224d2910891070604881c0875b00243ac83ad24ba3062287c22502ba35c20bac00902e914063938735194113c622a807088f34c2c31c847889df455c926425784ae066a276d0f5114a4292144c0c905110c9e5558a9b064e2a9a274c17b238d06862aa81a089c71eec29d8768893f1894259449d806a348a1e7c0f31f490bae32a82ea87270e4c9c24331a2720cc47d18f6920be41dc83480f31f590cc69c68f85220e18d41e790ee8657012474a82631c8a06d401640c18a520302083c32b0662))))) (q (q (q (ReplayFast.packedGroup 6 0x3e014800f0b31019600a8395075200a48d183bb23ba1c9c062806503d2069c28781a502b2478c046923b051e1094220855680cb0e9c1d48029002a468c1dd91dd0eb61c9406281b9001e01942be800d28121094186843d014300a40dc808f018a022426382050882102c2a482630012150c13f83910aed01962ee8029074e00548d1875b075210f40ab40158052089400a8065062e1172032c3a903ea089401481b9001e0054044822303e2031421e8441086a0754a0984dd02ad00560628015005208940dc800f087a12642498639075215f400691dd084a07c40fa80132826023c044826f0b2e019439286ff07a5019600a8029044a06e421e84990afa00341d4826f03ea004c8ee859726e2320c2f08115054a07fa00ac029044a06e40fa83a9002a00342be883b0392004c3ad937100c9005601482250372003c0fa85e108ba0024164832307aa0e5418c81ff082e4dbc8ab82fd0331003e1d48029001e10f4139819d002a1264006814a802b003c1d4843d088210d40148273033a0e1c8ed91dd07764a541368277048200342048491002a07c411184f307263a54004827f024a04ec934863a802b003c1d4843d086a00a4139819d070e09dc0068491081209b48ed91dd07764a542f091a30e4a08840fd81fd0616014419c8013060e098c0578015001202840ff4221a3ba0e1c94a839309623a54100822084e70e1c11283f32392466c110c013061d067601483a702af002428383230aed003e1c39295001e17cc1fc400f82ae003400741578eb609ca007c75b001d019e0048100801b110401485b9003e15ec2098417062e1c6415781e9001a0e9c00480572782019c56e92a30b39003600f8029087a105c18b87190b7220ec27e8413081217842cd800903d2015c08082a9001a45d474a822104fe24640ce818505861082006c1570aee073c285800c85871fbc59f400d9fae3d5c7d0817b001a3f7c1868fbd001213a2144c3a5011509f6045827d07622ef213ec08b052e09146308c5b12da25a413e8c45186909f61ce808a848b0ecc09641b38366091432b41b387620ecc0d94245852e477a0d9c5fd0366195c172945e836717642fe8029073a517c33b81b309fe09146a783431a2906ce107921305ce353c0d98d2c8183030424b41ff8012015c56e83a9074e0e54372810100a642a41818982818303049c541c3a266334c16d8ad2837f4a940df92a283770f749514139835e02ee370845e815b1874045c00900ad01e68419269222901762b89098800f070c0034057997a0b246548057020202ec1d38c9900ba022c66180ad19020d0456e8b49042e133c03c40ad8116330c02b8101025a0e9c05d82c90159022e02b8101025a0e9c64c805d01760b241a3813906862d24640824d0116056a05dc12d067e0174441405780ae2aa203ccdeb03760e2202bc05705122d2202bcca9025a05b402b84b50a2612e4658868d0b7237cc66284ff00f237ba02bcca9017613fc27d8cc5196e07fc64c805700b907fe05d84ff0752331205dc16d042607144d0899d04fa330c379885b10ca1e8c40481ff19320ea466280bb072a322a13ec12d00f232a409682298b7237ba056c68f254a2b7203cc33f06e609f464c40578a0a0b2406286eb00f2330c02b822880f31bac19f83cb025a0d0c6408add0ce609ec1d092b5254602b438f405d84fa0f2c03c810109f632dc0b084ff198a32a409680c506ae0e6466184b500ba144a09cc3cb15b901e665483b5198a13e465b83251e4a0ed466281c5025a03142848aa902c204e45a480791986132c16a91cf0972390465840799692359403c93b305a9017627b82d5071607a425b8137196232a408083d700b907060e0812c84fb467c1618ca904fa144a161d19f096a04b4161809106ee0fe2161d19f1952144c25a866d0a3204b2144cca904fb4af409642738abe1b5a05dc4ff0b2a02ec91c4261916a0de416a40a1a2ea028419141b5804a06d212fc091025908f60f282b4846700b412784be846317cc144407b802a01ea0d1c691046500e60d18038845f1d4c16342298cca0eba021c0430939085e267876283ff085c16140518b9a01420edc56927f106861908336832f186c11e40698a06138202fc0c50f31006e55083a5187d005e02380490036005c00a805f05ae0fdc18883a50766065c13682770b721d7413b85b9005213c415a85b70b9a1024198806900de2b5c0d08472832f005400d801707ee18a402f415397722ef41738a6c828f2a1461882e71869050e275844482770f3c7b5405f8276017c08c413b808e04b4136824104ee166c02f8add02d609340db85b916121ba409d819080bf04ec0a38047025a017c0ed815304da1784126800902860c8c1d4883b03c61b9422783a7072a040428380530552065c254415380be076c0968047028e09dc2e684090012011c0248e9522ea0cc202fc047025a051c13b85b9002a011c096814704da09dc2c882630012006c00b811f02a61d043ac81ff070e1b9ca09801303fa0c2c37883a707ee04041918507045210841af81af00bd08a60048da483ff054c3ac8741002a011c096814704da09dc12080090092006c00b811f072a0e9c1fb81010a0e0aa420e842108620d7c42e81af0fd22cec63993111919054e00a8047025a051c13682770b22098c16480172346) (ReplayFast.packedGroup 6 0xac4022406d826a008a022c12d056a0a1403684a1008901b60968317002e0e940368023026a12fc265829c814f134414e406d825a0c5c15a828507620e7400b83a504ae01b410b8022810711bc536406d8c6e115409682b5050e1a5411386370b220afc1a4806d2736037434484e480db06a42458142805f05ac0148bdd0b6e16e4004802f0626099c13582b504860b34167845103fa080406680cf021e0e1414980830826494c0d1811d0766024c299831d0a2a15da017c41317ba4a8c0b580290b6e16e40e6811106b60b5404981f703f6093c134806d005e10740638227014e033420c41fb8486114432181a283ef16e416a8093005216dc00b810f049e09a4017841d047a089c0538419081206d2088c1cd17ba05ac01485b70b7202440d383f3002e11cc1669157049e1cd439784f103ee191408880c9083107de0b58017046907360e68091062e069a0e6cbdd254605ac2db85b906b60b5404981cd04020c5c0f681f70c721144120826902ba05ec1b18b7f05ce29920fbc4090959073623982cd22ae155431c802f0e4e07320fac3c101ae10b2065c2c508e5010e10d8a788083032c021804083e72f945f78b1f0422302a0f8d38d202d0316062863e80c7031403141eb818a156a0dac0c50369077e0628232837f03140df41dd818a0a6a063c0c5018d075e06281d683ab031428441cf818a0b5a074c0c501d101a60628068839b03142574173818a18620b3c0c507ed055e062866e827f03142f64133818a107a093c0c509b103c6062866a81bb031437140c3818a10ba059c0c51a4d028e0628166810b03142594071877a0732013c0710b22009a038c15701b900f62f18070807717fc437402d87ca08dc2da803b1fb500360169045001a105c7b1400d805a4114209802d208a00a42bc803d23b6077c03a80c3001a028c00f903720821ab4014800f16110036016800d208900f60169045007a003600682b0807b028c37b802d208a007c81b903908823e741f18813110e12ec3568413208100b681c802d0bea17e42f880c5007a1c4c042801f206e02cc3589041005a00f4389870d01e2407c41f84151ec502ce0598581058102ce016803d0e2603142fa85f90be2021625982c902e500f60628569003e00b42fa85f10dee40dc05186ab0e2e1c441f48813101e221c3b2864d093e03c4150901e805b00a481c802d087a410a016c085003e0c6421a84f7010a028c00f90370ace0eec2208f9d007a0fc440787650542407c406881923ba1564355859b207a049c81f8111039e40949c484d523da4e142e3848122e20bcc36c826303ba04fc01681330165073e2cd801f2826075428d812c824f021422080a30ace3e7401e83f11026221c00f84a3206d02162be801f206e10f421a84412072410c81e8f9d0ad200f401483bb07e2504c40688171026409440c877d108e4e2497484d5207e3c547f881cf010a40ec4128f63082a4104358817d0982126c09340858ad2102c2038f6309ae410202ec57500b901ee0108085041a0f7403d41e98fd2112a0e6c1af03dd07261b68dea8343068419141c38d1a11e20d2c56726b616d20bfc61d04f9009e35d865b039a12ac013409981324a7476540df82fe037a0d0c471229d018e28a843300c506767ed861d1fb9049610981248313070c6688685038634c20aac56b269e1e9a09ec319072a046a09bc00900e7015c85481e3069e0b7c59b88eb18c5015602a80c5082e0c4c20981a702aa012409b80c90ab601cc084c13d004501ce09b84130626105c02a8155081215ec2cd85b90b62069c0248437018a4724323843f01920f8408484c90ab63c5410584ad00e62f6457c819d17b901ce062807305ad04de2098313082e01540d38155026e0fcc2cc92ad255e09b416481871c8a01da0aac413082e0c4c20481550b32003419841558052105c0f94055882e1024209831302aa16e402a81a50b3200a414b82d5271a062202ac3130826105c0aa85b90b3200a420482d50c8e01520aac4170812104c18982d50c8e06840f481c900ab3da4834905f20ee01540aa41c9834207240f4c00d232507262098313082e0b54204926903123e120d2d2691f090626004910721de15c402a8317031105562b7815502f22de20d0c413082e0c4c0d28417062615ec136830d034106960d2826d04c106961d2826d037106260c493cd2025067633f865c833305ec0f6404180823fd20aec0090791055e347825c80cf019c0ab83a5194d055e0ab82e500c9019e033808d874a04b2033c15700ca3a441d2806705be0f1c41683a9072a0b94643808d1959019e1d2806682af00241d28aa2811b1b840d78f1b001225ac17b8c7710b2216c4c5898f18f2178c2f28ecb0fea1e8c448854b0fa24cc42ff82f110cd019613e808b00ca0e946a54065811a055c1e58af1172a136c0328af6811b055c313808c82af055c1d98d9482af1bdc6c68d9502ae07ac5fd4159814e08ac15a4157874e352c57883b12441052e340834504b104ee0d7835124aa1122092c15d069904562dc93de814316e41b98666811b0f2c0fb4065818a0cfc1a3827d1b26421c95184a5050e16ba00aca6d152213fc54b400f803e003c20b800f002a468c3ad83a900ca023418583a70e4a00a41dd91dd087a10d40ea9413014102be6468cc7060632fa046c02904bd)) (q (ReplayFast.packedGroup 6 0x874029cadd09fe14bc1ce81888077002410e86f703ea0e940f18057166e25e412484bd072a216442d8c6500a61e8c448803a83eb0e9403641db801231aa0eac21d0432052a0dfc5b9004106ee0dd81be833329ec5698b0b25ce2b820c2c185033107360e781a6838f113c11786b31ac1034620980d1038e04b408c851a838f0344376812c81a30e9418885cd01a106a60a58b5b05ce2d9a068c1090256053c0688b2b21722a42039c2c900da002420c81df04a601ca009c3c50025056e19f81c7049a09d2070c15b02560384173856082b7056c1d8825e82b700240ad83b1224d04ce20c846d026504ae61d91c5073a09f4543821d0352256c61883b3076231045dc83031e36216442d87a311220b7c01dc4ff0bca00ec63b812b05ed02660d7874509fe02620e3c277116900ce1898311060a42047fc8033208904fe09f935c832f00241d38101075201243648655072a015c02480b505921afc04190a905ee1b920a5c14b032e0ecc535419794ca065c3048a53073a14f452e419780120ec452b414b8012295a090c215225203bc2464099813204841af412b8cfa19ec43740b9a426216c44887a310b21fd410e87510dc248e49a4920b18ee4ccc8b591cd017203fc76582f10faa1f4c3ca8887025619440a58f748133484c42d87a3043a0264091920a80771fd43a892390dc24ccc9a4845318ee0f648e6862b0075052e34083bf2426216c448885d11361fa43cd88590ea212f41a28fe527a60df40a583a30c5603fc2cf83fd0f8e221c3f0865305ea065c9a441c18dc20ef421181390ffa0c7c99941b5a0ee4e3488341b18322057209cc20f027105967d492691fb9017628b83710b1900fe20a86d50322003c01f809b00ba510c0b2817d0352024476841a9825a0e94068405d882a00fc04d86d50322006c04881a8807f003c02e8009032208e43db87650f76221c934819b007e444c0d6c415001e064402e800904721eec44387b70eca49a40cd86ad220900fe0c88415001e017400482390f76221c3db876524d2066c36a801b012206a417d81f1007e05f407182e714d106a60458bb1074a34649b78bd88337066c35591531bbd066e20a800f00f2187429886b12211064603a80d524d201d406a81910816105c82690570b0e18740ed419180ea0354007926920b10636004859d210e2b720abc1572515061e06481ce82a3054423f409f8e0200fc04f853b070102a66b381ad17661e9469440a5815203240528186830703fc1a5415fa666482c177900282af14dc23e414f85ce09f20a4c33f0b420e9401081b2828709f43a284ff1e3601b442d88910e0e1b841ce8146800f001c20c41278b461b5208ece2d0639040e0818c6e822706bc0d84111801201b42ce410fa7923c545d281570a1a100495d805881ab057420b815d21b6003c86e861d209600242a990db08162ca486940b382e602ca046c701011902de1bf8020813313fc909885b11221e8c42c87f510ca1d1c1de9349266606bc91c86e118ee02dc383862b029207d422180d50131040e1d983a90996477a06ec36d0041006600c81b481b301b40c840d1804230fa006c00d208d013e01a804e818f0f9c13b40bb8ada071a04ec22d013902be0bc9366814f09ec096408d8ae2483c271924880db04b41b5806c80ef0a2c042406d80da4f2c096406d825a01b4209808d00ee327a046c08d025a01b4209800f06ea0b24004820102be455c1698269034e040c95382a703cd0236209806d025a08949b040838012261a036c083082601b2041c12d15ba097c29f406d825a061c56e82c905a609a40d3810304f606dc00481c1001e2c2420e8343254e3242034c213041e2a9a021c18d0a9a010c068401380ce3242007c0830562004c014801f059210f42f88069001e2b74128813f0b4a1242034c0830be2007c2fa80290012015c164806d0562004c26686d304821c5c3888127064e0b9c1d480688107004c15892bd00520eec036801f01062c2456e816b032223ac0db90872546174c0ea40838106002401483a70202003c25a80570bc242a4372834d072a2a7416f805281070e5400982b1257a01b40048029105a0c9c1d381010552003c26184b500ae0b242f080af0306113c1208083011a32bc64e8b471912044c616814f01b218041de80ba811b00241a68b3b1eea31ca041c00919822d347ba8c8480db0ac4009801f045101a6004816b0322326c7ba81b6802700a40048057025a007c8ef8aa3194e019c16f8cab078e20b463c88eb047602441d683870a7e004a02fc58f034d016634680b2808b002419d938d20fa187483d4025857a49da010c12d054604b41d88021025a011400f82b5011a0914096828304f20094207404580be0234022843f00b2008a02fc3110043008433686290259008601086d5008b1344013c27d011a04b41d9840f073a0ec40a38083141609f4096853d281d00860968027055a0084186812d004e104c14e8e45059e153c0668256804f04b41d283b3081e0ec41ce8029056a09e409683a5004b09f4041812d074a051c63b8a91025a0e94a02827c804304b41d280210c3e0c62010c12d074a005c010857b0cb6009c036805e8043011400b8d1f004204c405386be804304b40228d1f0762005c03480250042066c31b85b3021d01a600b86bf028a1c9c3078068808b) (q (ReplayFast.packedGroup 6 0x15c480b8f9504ce03cc0758ffe809b00740208cff0f7a2054026801d008246ea026c04d003a166c13882410626010467f87b50fba0d4c1b5836d06ca007c0308f5d008e3de47c680ad0c3a13dc93c83b1076602a40f9812506c5013600e804119fe1ef440a8f1306ca02042cd8313003a010467f87b91102007c02680770b9602b430e8cf3010d01de1b2811906ca00740208cff00121ee4440859b0102007c189804d013e1f6c1d883b3073a024415b807681230d940214089801215c400f801d0676015c8bd863b010f0e74081404d801215c40ce804d22fa10cc7ea40819f2a02b430e80f305b20e7413c810280ef03cc176407581ae036c05f40738d520552030c30b061a0c14004938d00e600740d3806100b2009c03b80d90a4201d40414077804e0ab41ce83a500ee4a8c67340778236125411d4075905a04f202cc05902ba3e140be8f5c80e70c14037c5cd025a173401383a5099a008a031d08d013e424a030c30524d2003c0308009035602543de877b003a0104209801d04ee018c13e8027033a05b40404063803a05747c68f89021a101c7c0406183560074020800922621ef43ca81a700c201640a5863501e603d42e580ef02ca3e547078fc7013e02bc09480fb01fa1122030c1ab003a010400491310f7a1e140ae8f571f163d747c680471f0a1ab4219817d01c60aac7c140598d9635e2026cfdf013e3f62023c01d1eae3e2c7c6808d1f0d00b6358861d02a10076016806d003a00b40ca8131031e003c0ac80c4805b003c02c800900ae00740688027008e0224934804d07520e9c1b28197005a051408584170816068417d402d80ea49a406a800f0012015c00e816705c609fc20b8663005a0cec3dd87b7091e121444387650336444c88081ad08b10136013808900b200740268061014a059a026d26900120164013801d008e01d4031811901aa091c134802d08161edc3b2818d001e034400480270d3a31bc22e8115239e013408781d7229d018e934802700b200740688075082e07240318265031a0352031c02702c2091a030c1e505d5016600e8311004e00a41d89269011200740688297008e008420b82470816198c11c87b70eca01640a2801900de43bc17d93b72209016601483b102ce0ecc09a839d01920e9415a82e3060203c4058402181a20c5c253401d80b201b4010801f00b20dac2d1832d010e0d9c095800904fa067c19f8417076249a420580f9029e503c0e88fcf23e6162c00a801d08ea04fa02cc02102c2009c0478089082a0084004841706ca09942d1801f076249a420580f900b2032421f843b0c0e11d40498163026602cca1d8671063a0cea02cc417082a008400f8027001249a420580f906ca0ec413285a3056a0ecc189839d00b20a1430340598afe0ad4113840b004e023c04484150876016423a80b301250166030838f275a04140978062804300840368027011e49a40108415001e105c02c8009040a102c08e917507220c8c1cf80731d2a08fc09b825100ee150a02cc02724d2008420a84171bde0024205811d229e02848ef404da20a0bec2984021882e00fc3238075009a02441d2827d004206c407083b3281e054c0a1840e809b0a5c20b9269007e1054026840b023a01641d2802700ea06c42238acb01860b9c4c640c386b6003c1d882ff0126080c047823f0ce6030c02e82cb0a5e0e741254059882e105414b9269009a102c08e8e9500b201ba08ec00f01f3441480990ef05f6062a02cc027082a003c1d883a5044e105c01f840b1d2a4dbc1028255073a08fc3398661010a08c421d806108ce03c4170404d804e10541d88417011e00fc6f783b3074a413c8e7840b009a070c02c92bb073a0b44078c4f70085013620b803f004e023c10280f1082a0a5c00783b1074a089c32d91cf271e0ecc6f780890cc649a403a81b1009a032421f84370876047407c857702824052026c2b5073a032c026829481e3081c12a823101e1057e01d800900ae42a456e86e505be0e9c1ca8a9d020231dc19482f68087010c5ee82f9018214bc0c4406380c61112081c33f07660ec40cc408b837e37ba041c1f5074a022c0a582df0075014e16a817b036100ee029803b03fa040c0f1839d010500ee1ca803a81070024041410383b6014c66e83970075014e0af80530205057e0af84cb078d057e19685b903920f1a081c3cb17b9020e01d82f9020607ec04181f702be27244e68c4517b5057e01d854d01061b8419681ff05ce26cc4db8bd7013213fc78d8b4f10b2216c1bb87f50f4622440af8647239907fe01d854d010614f453841f78762040e56e803b80760024081837500120ea40fd820a82070e9459b403b80760024105403b83ee0cb41b985b9020600ec00483a518e100ee00481ff00760eac635403b84460cb498d803a83ff07fc1d2810083ff020c14481ff04170e9463541ff874a25e44ba80991531020e6698189074a020a0fec1fd075207fa0fec3cb07662b72029c1f703f607f402981ff8766078a029c2e700a507f61d9808a83f707dc01d82f883ef0e941d4803b001231c2029c03b157e00241d98a98807700ec02980091531014e01d8053076229c2029c03b03ee0e9402941f78426087c53883ab1565078e0048c66807700ec0f183b115b9078e1d3803b8076078c1d286ce83c714a45ed403b8076) (ReplayFast.packedGroup 6 0x1240508415003a013a01cc005005208fc15a83b3073a03a413c8039060a0a5c0358415003e18740818157012203cc046401f803e02ca035c095015a01ac04b807f01760182074c4b5092a1264282875d012604942308c53017e02f40f085d701d100161d88004819f064404480cf04ee05fa002c02927c20014044817f019d00169f08005062610fc18887df0045001601482b5076609e40024083856e020a01dc15b007505060dd803a80030004140413f856e0cb2065c0cb007501ee03d803a82770adc0c4413783be00ea015c001005504ce106803a8137000404d412f848600ea060c2b7018104a600082b2824b0adc303411f8a8600ea08ec2b715cd039e073803a822b0adc17c410f860200ea086c00103f1042e843803a8213115401d40fd856e2b7207dc475007501f615b807c81f30adc56b40f7856e339a07ac2b717b903c615b8bd881df20b401d40ed8002510a075ce4500750396239803a81c74a9401d40db81ca00ea06ac0012095033e0009056818b093c01d40c3858a00ea05fc287007502f6142803a8167000483140b180023fea057c00120fd02b60008e6c8157000483240a1800239fa04fc00120e9025e0008ff6812b000482f409180023d9a046c0011f4102260009058810f00047f7408180023da203fc001208101de000902e80e70004819406b80023e8a031c00120dd0186000907880b300047b840538002416a027c0011edd01360008ff8801b00040064049800241da023c24d0075010e0009060806f00048334035800241dc006906503063fea019c05303d900c601b86590e0214ec97f401f800200cc7b6401d80023ea47fd9083001a072c832401b86ca0d9c0134001801e000400d8027003e034400b812d003a00c406481eb021100c600e801f01a2000400d8027002e0cb409682b5050a07ac2d08022803f000400d827d004e04b4030801d0632069c32384b507620e941ce83b302a6051c7738209281d006e000812d0002009c19f801f019e0ecc1d2839d06aa0dbc00d827d02561d4c2078153028e053c4258a8315120a7c400401f80020cfc15a827907660ec41d28005873a000e095840f02a64b9c0a34001801e000c00e827708260024002800102ba01849348f8b1ef23e142b8806b0f6a1ee440c88810062007c7ae80ff028100c600483a5055a3dcc4498437087e3e0c0178f8709f24e2200fc00517ee065c0524005801e00142048030800b00c4209801d0772002411b87bd102a00041988ccb000a3e3418b80610062000400e8f790006104c0048059238e3d72002c001003a01847bc83b90006057431592d08003003c0028001006a000c00e800901a209dc11b87bd0ef649a40da90dd24c61024879400b95ba093408840058006007413b80430812000400581970796007c15b9269000a00d467f87b90fb61ef43bd8003003a0fb419882e924c603cc7e940438016000c00e826d003e0934001801d04da090413b80d9036e06fc5848f7502d5007e0058add0752057a005c003003a002c136801f049e0adc13b82ad0002012400283a5052e00d467f87b50f9a49a40df85b70192073421b840909da0774049401f80160ab400083b1074a0a5c08f803b016a00d4934843721460e048c680c105be0b740ec8ade801700141d883a50002000c00e826d002e0ad4005824f058a0a1418081cd044e02f2005c2b5073a4eb422284f707660e741d883a500850016068800180060014005801f006a002411b87bd0ef61e54000807e803f06140bc82d480170014005801e8063000c00e8276803f00d4001801d001208dc3de877b03e249a402c93cf0812403a005c003003a149a002c5cd000749a4188801f0006001400e8f8b006a002411b87bd0f2a0184866901901fe30ac2099106800b000c00f801d1f1600d400482370f76221c888800520320c54068911500e6441a002c003003e001400e8f8b001210dc87d83df04e20904888866300c2433407f804f00160c4c88a400b803e00740018f8b006a002411b87b50fba3c0c03090cd0c5649e492c9173034a38c40d79311029a05dc0f440058006007c00e8f8b1fba03cc01a8009046e1ef43c280310016139a001c311003a010467f87bd102a332c0018047062600241338005003a010467f87b50f9a0d9421f843700c601341568118809b013404f90a7053243da026d0fd01ee42b2023c00500060c4c00480472226027c2924047800600740208cff0f72220421b80ad08fe0ab48514005862613d40018009003a010467f87b9110215c421f8437202a45548084003a4d20134189801d008233fc3dd88870f7a1e543da87dd0ae20dac1b2801f00c2000c7ae80471bc63de47ab8f8d09ee49e4718840d01f60dec0e282a90dee1be41db813b01da025c0554003809a00740208cff0f7a1e541b58061000605ec0a580f325623ef2001c009009a0c4c00e804119fe1eec44387bd0f0a1ed43ee857106d6018427a90071f2a10ac079862b081a052c002800306520bd40c0926e809b00249c6804d003a020403b84131f11020600e804119fe1ef43ca8061202643247eb863501fe4dac1f79103086643d203bc077009a0c4c00e804119fe1ef43c28081010e192c0ba81d2810f104c00e804119fe0134040808d0f7222041b280890c9610cc87c408188263f6a03bc04d0012)))) (q (q (ReplayFast.packedGroup 5 0x325400b8029056a03e4087400d80063254003801701f2008c03d8187018d001e0008003037e0ec41ce83b3000e104c0d3810d165603dc768826d008e06a411d86810296282c000857b000606fc014866101ca034c00682ff088e0174125805b0e8a18040e0400d83da022406a84111b21001e0008003000e09b402f84130632043411d80f7092a011c08d4007804e001664a80228007006c000841706220ec400084130002000c2db85b10b72099c19f859b06d60d4c1ce83b31416001403280f9047604bc07d86a1010a1d142f481a3000e2fa46968d4d15b2340408b8d45035e0482003c06505ce2bcc562825b0fad0016000831300060d4c1b585b9067e166c24c84f7000a03c407b807d0d02004407a400580020c4c24a802900060c141ce836b0b6e16c42dc8267025e03ec042853508d211942f482270126039c00382ad0661000e000841300460cfc1d9831309320e7421f82d904f2000a000c3a5001a000400280dd0042009a002c001002a37bc00680050052033c331938f004e458420a81270cb60c3401a8019055a00740268097010e170c016401d847601940be80ec803300a415a80f90195005606e8000801b0004268800d0daa0c5c05b8000801b0dbc000c001067e005400680d101e20c5c04d400d80020054006833f027e00a413b8415007e03dc0788347073a04ec00c80ed012e027c57081710d5e1a941d880d70782282c06081af03de03e43fd8673022a009409c401982fa1ac4026401580020cfc014801501a2005c0068005004e042c01d83b11596111c17380ed081600740a28019022d00760148027018a005c09a816702660294084401580020034013810b03660004006833f000a009c01d80290216111c205841501da00fc047823f0cc2032c08f81630125003600093e1025603840a783cd02a62a4c1d9839d1dce0054542852f152100060148001019d0016137802680030c441898001000a00a41d883b3060a008c07c800d082a09c411384d3018a15fc00e80cd0192106405182b9087e0c740228064803b105413880c509a600a415a804b017e02f40618419014605cc0828404801b0004002802900ca03b4032898d05ce064a000c313000a0a5c014801d0072018c1018415008202d40948305055a009c1388241003e01e405780b1015601cc006804f07b600048b7845b01fe18ac148816f101a21143ee809d0fd601c417a401f800a0ec41d9802704e209041a981c7073a0a5c00f861d02ae02a401b870103e60d8c021923d2122141408940638932025407680490a2210e40314039803a12d4214401d805208fc00282b507660c141ce80e90072) (ReplayFast.packedGroup 4 0x10e000845c808300040dc403f8002015a01dc001025900e60008100806f0004210403580020c8a018c00122e900be00088d6805b0004469402980022ab2012c0011671008e0008aa680430004660401f8002321200ec001198d006e0008b4a80330004646401780022aaa00ac0011351004e00089a48023000459d400d80022a72005c0011699001e0008cbe800b00045a34003800201b400081190002000c003800501b203f4164800b0322003c01991df002e04d409b80eb0839002e00082c901fa044400580a7037a038c10080db066a10ec08340078826000a002c1bf0007003c0678001031a022c00480050216000a002c00101f9000e0098001874a000c20b80008007001c068800306160044006800504da48140a4401187660e741d88001037e282c0088027002a0ab400c82ff00ba092c29e802e8033005415680b50002004401385b7000e0c2c1ce83b101a2000c0df814122e20f0407b80c1027604740d7808100ee0aec06f401580220ecc1ce83b1000206fc01482b504f2005417f805d049631dc1ad40158052000401385b7000e0c2c0688003037e05048b8811d03cd00460038317000600a414b81b10112035402980310c0a009c21f80c6800b000c64a8005002203e40018007002e01ec05281ce8023000c00380050262)) (q (ReplayFast.packedGroup 3 0x3c0378019062e006c01887a1000a00cc25e8036800b0024001803f074e00e41ca80050022009404184ff0171006e01f805501d90066004800300de0e541d38039002a001c023800f0136006401880350036105c013804f083a1ab40158058804f000c09e84948037010434c816900a1006601f8003001201043a2800f05aa0124056806105be1a8c30b86f901de100c01b88590519005600183690027000c01380430cda019a003c009007e004c00a8019000e026400d40278006104c0138415114500fe004803e8007000c01d400180023092027c001032d01360008160809700040364047800201a2022c001064d) (q (ReplayFast.packedGroup 2 0x7543a8802d005e0e9c1d48395007200a4006824909fe1b840d7834d0412216442d8403247a17943d186790cfa1a8c905844d007a048c3bf80748003012c00180090752001400383650001001e01f800900060ea400280210016004c00e800111d60b7c077801e800b01340018009072a0e9c01c8015000e) (ReplayFast.packedGroup 0 0x12c01d8003007e00240008015008a03bc30183c106b2052c0118017097a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33805 : (runProg 6 (evenMask 217) (s33805,get4 s33805 0) p33805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h42 h82 h88 h90 h94 h98 h100 h102 h104
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33805 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,Z7063,(R u1 Z3 1)⟩,⟨(R u79 Z751 79),(R Z4538 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1799 100),(R Z5179 u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2814 63),Z6032,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3813,(R Z7291 u82 82),(R (R Z166 u20 20) u36 36)⟩,⟨Z1046,(R (R Z4769 u20 20) u72 72),Z1046,Z1046⟩,⟨Z2166,(R Z5349 u120 120),Z2166,Z2166⟩,⟨(R u63 Z3025 63),(R Z6226 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4044 u72 72),(R Z7756 u98 98),(R u1 Z415 1)⟩,⟨Z1277,(R Z4896 u72 72),Z1277,Z1277⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5601 u42 42),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3194,(R Z6560 u98 98),Z3194,Z3194⟩⟩,⟨⟨Z583,Z4268,Z583,Z583⟩,⟨Z1466,(R Z5009 u120 120),Z1466,Z1466⟩,⟨Z2594,(R Z5841 u42 42),Z2594,Z2594⟩,⟨Z3373,(R Z6839 u98 98),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3661,(R Z7183 u82 82),(R u65 Z25 65)⟩,⟨(R u79 Z785 79),(R Z4656 u42 42),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1891,(R (R Z5205 u20 20) u120 120),Z1891,Z1891⟩,⟨(R u24 Z2877 24),Z6092,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u1 Z212 1),Z3864,Z7432,(R u1 Z212 1)⟩,⟨Z1083,(R (R Z4791 u72 72) u103 103),Z1083,Z1083⟩,⟨Z2204,(R Z5395 u103 103),Z2204,Z2204⟩,⟨Z3074,Z6292,Z3074,Z3074⟩⟩,⟨⟨Z460,Z4104,Z7836,Z460⟩,⟨Z1355,Z4919,Z1355,Z1355⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5647 u112 112) u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),Z6596,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z612,(R Z4303 u120 120),Z612,Z612⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5046,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R Z2668 u36 36),(R Z5858 u112 112),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3451,(R (R Z6907 u82 82) u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R Z7222 u82 82),(R u1 Z44 1)⟩,⟨Z917,Z4708,Z917,Z917⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5267 u20 20),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2956 113),Z6140,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3902,(R Z7568 u98 98),(R Z271 u38 38)⟩,⟨(R u24 Z1136 24),(R Z4826 u72 72),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5414 u112 112),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3108,(R Z6412 u98 98),Z3108,Z3108⟩⟩,⟨⟨(R u90 Z504 90),Z4172,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1400,(R Z4945 u42 42),Z1400,Z1400⟩,⟨(R u49 Z2524 49),(R (R Z5729 u103 103) u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,Z6683,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z660 79),Z4348,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5075,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2706 49),(R Z5914 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3498,Z6965,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R (R Z7253 u82 82) u98 98),(R u65 Z115 65)⟩,⟨Z967,(R (R Z4744 u42 42) u72 72),Z967,Z967⟩,⟨Z2112,(R (R Z5311 u20 20) u120 120),Z2112,Z2112⟩,⟨(R u90 Z3001 90),(R Z6198 u82 82),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4000 u72 72),Z7655,(R u15 Z318 15)⟩,⟨(R u24 Z1196 24),(R (R Z4856 u72 72) u120 120),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2312,Z5462,Z2312,Z2312⟩,⟨(R u63 Z3128 63),(R Z6534 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4228 u20 20) u42 42),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1429,Z4985,Z1429,Z1429⟩,⟨(R u113 Z2540 113),(R Z5748 u112 112),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,(R Z6749 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z708,Z4448,Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5120 u42 42),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2753,Z5984,Z2753,Z2753⟩,⟨Z3559,Z7006,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3619,Z7098,(R u1 Z7 1)⟩,⟨(R u79 Z757 79),Z4546,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5188 u112 112),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u63 Z2824 63),Z6042,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u100 Z177 100),Z3829,(R Z7353 u98 98),(R u100 Z177 100)⟩,⟨Z1059,(R (R (R Z4776 u20 20) u72 72) u103 103),Z1059,Z1059⟩,⟨Z2174,(R Z5359 u112 112),Z2174,Z2174⟩,⟨(R u127 Z3045 127),(R Z6231 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4058,(R Z7762 u98 98),(R u1 Z426 1)⟩,⟨(R u90 Z1318 90),(R (R Z4901 u72 72) u120 120),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2381,Z5606,Z2381,Z2381⟩,⟨(R Z3201 u30 30),(R Z6564 u98 98),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z587,(R Z4284 u103 103),Z587,Z587⟩,⟨(R u94 Z1478 94),(R (R Z5032 u103 103) u112 112),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2598 49),(R Z5845 u42 42),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3392,(R Z6845 u98 98),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,(R (R Z7192 u82 82) u98 98),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4668 u42 42),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1896 u38 38),(R (R Z5219 u20 20) u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2920 49),Z6100,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3874,(R Z7450 u98 98),(R u65 Z226 65)⟩,⟨(R u24 Z1092 24),(R (R Z4796 u72 72) u120 120),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2230,(R (R Z5400 u42 42) u120 120),Z2230,Z2230⟩,⟨Z3085,(R Z6310 u98 98),Z3085,Z3085⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4116,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1369,(R Z4924 u20 20),Z1369,Z1369⟩,⟨(R Z2476 u40 40),(R Z5651 u120 120),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3251 127),Z6612,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z616,Z4307,Z616,Z616⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5050,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z5863 u112 112) u120 120),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3458,(R Z6915 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R Z7226 u82 82),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),(R Z4720 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1990,(R (R Z5293 u20 20) u42 42),Z1990,Z1990⟩,⟨Z2966,Z6164,Z2966,Z2966⟩⟩,⟨⟨(R u102 Z283 102),(R Z3976 u72 72),(R Z7592 u98 98),(R u102 Z283 102)⟩,⟨Z1171,(R (R Z4835 u72 72) u120 120),Z1171,Z1171⟩,⟨(R u100 Z2277 100),Z5432,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3114,Z6432,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z513 15),Z4188,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z4949 u120 120),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2528 113),(R (R Z5734 u42 42) u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),Z6695,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z680,(R Z4357 u120 120),Z680,Z680⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5081 u42 42),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2719 49),Z5930,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3505,Z6977,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3769,(R Z7260 u82 82),(R u65 Z126 65)⟩,⟨Z1006,(R Z4749 u72 72),Z1006,Z1006⟩,⟨Z2119,(R Z5320 u42 42),Z2119,Z2119⟩,⟨Z3005,(R Z6210 u82 82),Z3005,Z3005⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4006 u72 72),Z7681,(R (R Z349 u72 72) u103 103)⟩,⟨(R u24 (R Z1203 u20 20) 24),(R (R Z4881 u72 72) u103 103),(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨Z2319,(R Z5496 u120 120),Z2319,Z2319⟩,⟨(R u127 Z3152 127),(R Z6539 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4241 u20 20) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1433 90),Z4989,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2544 49),Z5752,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3324,(R Z6759 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u94 Z717 94),Z4464,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5141 u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2776 u38 38),(R Z5992 u98 98),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3575,Z7034,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R Z7129 u98 98),(R u1 Z15 1)⟩,⟨(R u15 Z761 15),(R Z4628 u103 103),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1854 100),(R Z5195 u20 20),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2850 127),(R Z6062 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u100 Z187 100),Z3847,(R Z7360 u98 98),(R u100 Z187 100)⟩,⟨Z1072,(R (R (R Z4780 u20 20) u72 72) u112 112),Z1072,Z1072⟩,⟨(R Z2183 u98 98),(R Z5366 u42 42),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u127 Z3056 127),(R Z6254 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4072,(R Z7766 u98 98),(R u65 Z441 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z4906,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u102 Z2392 102),(R (R Z5635 u42 42) u120 120),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u94 Z3212 94),Z6571,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z595,(R Z4288 u42 42),Z595,Z595⟩,⟨Z1493,(R Z5037 u42 42),Z1493,Z1493⟩,⟨(R u113 Z2624 113),(R (R Z5849 u42 42) u112 112),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3415,Z6880,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3686,(R Z7199 u82 82),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4682 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1923 u103 103),(R Z5247 u20 20),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u49 Z2930 49),Z6108,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3880,Z7459,(R u65 Z239 65)⟩,⟨Z1112,(R Z4801 u72 72),Z1112,Z1112⟩,⟨Z2240,(R Z5405 u120 120),Z2240,Z2240⟩,⟨Z3091,Z6332,Z3091,Z3091⟩⟩,⟨⟨(R u90 Z488 90),Z4130,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1382,(R (R Z4933 u20 20) u112 112),Z1382,Z1382⟩,⟨(R u49 Z2509 49),(R Z5660 u120 120),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),Z6627,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4322,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 (R u90 Z1543 90) 94),(R Z5054 u120 120),(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u100 Z2683 100),(R (R Z5870 u112 112) u120 120),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3465,Z6934,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3742,(R Z7232 u82 82),(R u1 Z90 1)⟩,⟨Z950,Z4732,Z950,Z950⟩,⟨(R Z2002 u40 40),(R (R Z5297 u20 20) u42 42),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6174 u82 82),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z3984 u20 20) u72 72),Z7604,(R Z294 u72 72)⟩,⟨(R Z1179 u88 88),(R (R Z4845 u72 72) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u100 Z2288 100),Z5443,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3119,(R Z6454 u98 98),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z524 15),(R Z4192 u20 20),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u90 Z1421 90),Z4960,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2532 113),(R Z5739 u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),Z6711,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4362,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1629 u30 30),(R Z5085 u120 120),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2732 113),Z5960,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3521,Z6981,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R Z7278 u82 82),(R u65 Z130 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4753 u72 72),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2128,Z5326,Z2128,Z2128⟩,⟨(R u90 Z3009 90),(R Z6215 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z364,(R (R Z4024 u42 42) u72 72),(R Z7738 u98 98),Z364⟩,⟨Z1248,(R (R (R Z4886 u42 42) u72 72) u120 120),Z1248,Z1248⟩,⟨Z2344,(R Z5504 u112 112),Z2344,Z2344⟩,⟨(R u127 Z3165 127),(R Z6549 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z568,(R Z4248 u20 20),Z568,Z568⟩,⟨Z1437,(R Z4998 u112 112),Z1437,Z1437⟩,⟨(R u49 Z2548 49),(R Z5826 u103 103),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3328,(R Z6763 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z742 79),Z4496,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5146,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u102 Z2787 102),Z6008,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3582,(R Z7040 u82 82),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R Z7135 u98 98),(R u65 Z21 65)⟩,⟨(R u15 Z765 15),(R (R Z4640 u103 103) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1864 100),(R (R Z5201 u20 20) u42 42),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u24 Z2866 24),Z6080,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u1 Z200 1),Z3858,Z7388,(R u1 Z200 1)⟩,⟨(R u24 Z1077 24),(R Z4784 u72 72),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2188 u98 98),(R Z5370 u120 120),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u127 Z3063 127),Z6276,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4092 u103 103),Z7790,(R u65 Z450 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z4915,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5640 u120 120),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3221 94),Z6587,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z606,(R Z4298 u112 112),Z606,Z606⟩,⟨(R u94 Z1529 94),Z5042,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2645,(R Z5853 u112 112),Z2645,Z2645⟩,⟨Z3432,(R Z6901 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3703,(R (R Z7217 u82 82) u98 98),(R u1 Z40 1)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z4696 u112 112),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u102 Z1959 102),(R Z5263 u20 20),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2946 113),Z6124,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z258,Z3884,Z7481,Z258⟩,⟨(R u24 Z1130 24),(R (R Z4809 u72 72) u112 112),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2249,Z5410,Z2249,Z2249⟩,⟨Z3096,Z6344,Z3096,Z3096⟩⟩,⟨⟨Z498,Z4148,Z498,Z498⟩,⟨Z1390,Z4939,Z1390,Z1390⟩,⟨(R u49 Z2515 49),(R Z5699 u120 120),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),Z6668,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4328,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1553,(R Z5062 u20 20),Z1553,Z1553⟩,⟨(R u100 Z2693 100),Z5882,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3491,Z6945,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R Z7236 u82 82),(R u1 Z101 1)⟩,⟨Z961,(R Z4736 u72 72),Z961,Z961⟩,⟨(R Z2104 u42 42),(R (R Z5304 u20 20) u120 120),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2994,(R Z6186 u82 82),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z309 15),(R Z3988 u72 72),(R Z7648 u98 98),(R u15 Z309 15)⟩,⟨(R u24 Z1186 24),(R (R Z4852 u42 42) u72 72),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2302,Z5458,Z2302,Z2302⟩,⟨Z3123,Z6472,Z3123,Z3123⟩⟩,⟨⟨(R u79 Z539 79),(R Z4210 u20 20),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1425,Z4979,Z1425,Z1425⟩,⟨(R u113 Z2536 113),(R Z5743 u112 112),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3294 127),Z6729,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4426,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1659,(R Z5098 u112 112),Z1659,Z1659⟩,⟨(R u113 Z2743 113),Z5968,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3546,(R Z6997 u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z152,Z3800,(R Z7286 u82 82),Z152⟩,⟨Z1023,(R (R Z4764 u72 72) u112 112),Z1023,Z1023⟩,⟨Z2134,(R Z5345 u42 42),Z2134,Z2134⟩,⟨Z3018,(R Z6220 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z406,(R (R Z4034 u72 72) u112 112),(R Z7745 u98 98),Z406⟩,⟨(R u90 Z1264 90),(R (R Z4891 u72 72) u120 120),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2351,Z5587,Z2351,Z2351⟩,⟨Z3182,(R Z6555 u98 98),Z3182,Z3182⟩⟩,⟨⟨Z579,Z4255,Z579,Z579⟩,⟨Z1445,(R Z5005 u42 42),Z1445,Z1445⟩,⟨(R u113 Z2568 113),(R (R Z5835 u103 103) u120 120),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3355,(R Z6808 u98 98),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z746 79),(R Z4524 u103 103),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1786 u36 36),(R (R Z5174 u42 42) u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u102 Z2799 102),Z6022,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3593,(R Z7050 u82 82),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,(R Z7072 u98 98),(R u1 Z4 1)⟩,⟨(R u79 Z752 79),(R Z4540 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1800 100),Z5181,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z2815 63),(R Z6034 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3817,(R Z7292 u82 82),(R (R Z167 u20 20) u36 36)⟩,⟨Z1051,(R (R Z4771 u20 20) u72 72),Z1051,Z1051⟩,⟨Z2168,Z5350,Z2168,Z2168⟩,⟨(R u63 Z3031 63),(R Z6227 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4046 u72 72),(R Z7759 u98 98),(R u1 Z421 1)⟩,⟨Z1287,(R (R (R Z4898 u72 72) u112 112) u120 120),Z1287,Z1287⟩,⟨(R (R Z2370 u38 38) u42 42),Z5603,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3198,(R Z6561 u98 98),Z3198,Z3198⟩⟩,⟨⟨Z584,Z4270,Z584,Z584⟩,⟨(R Z1468 u30 30),Z5010,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2595 49),(R Z5842 u42 42),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3375,(R Z6840 u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3665,(R Z7186 u82 82),(R u65 Z27 65)⟩,⟨(R u79 Z787 79),(R (R Z4660 u42 42) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1892 u38 38),(R Z5206 u20 20),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2880 u40 40),Z6093,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z3866,(R Z7445 u98 98),(R u1 Z213 1)⟩,⟨Z1086,(R (R Z4792 u42 42) u72 72),Z1086,Z1086⟩,⟨Z2210,(R Z5397 u42 42),Z2210,Z2210⟩,⟨Z3075,Z6298,Z3075,Z3075⟩⟩,⟨⟨Z470,(R Z4108 u112 112),Z7845,Z470⟩,⟨Z1356,Z4920,Z1356,Z1356⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5648 u112 112),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),Z6600,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z613,(R Z4304 u120 120),Z613,Z613⟩,⟨(R u94 Z1536 94),(R Z5047 u112 112),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2669 u20 20),(R Z5859 u112 112),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3452,(R Z6912 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,(R Z7223 u82 82),(R u1 Z45 1)⟩,⟨Z937,(R (R Z4710 u112 112) u120 120),Z937,Z937⟩,⟨(R u102 Z1970 102),(R (R Z5286 u20 20) u103 103),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2958 113),Z6148,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3954,Z7569,(R Z272 u38 38)⟩,⟨Z1148,(R Z4827 u72 72),Z1148,Z1148⟩,⟨(R u100 Z2270 100),(R Z5415 u120 120),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3111,Z6416,Z3111,Z3111⟩⟩,⟨⟨(R u90 Z505 90),(R Z4176 u112 112),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1401,Z4946,Z1401,Z1401⟩,⟨(R u113 Z2525 113),(R Z5730 u103 103),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),Z6684,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z669,Z4352,Z669,Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5076,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2707 49),(R Z5915 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3500,Z6966,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R (R Z7254 u82 82) u98 98),(R u65 Z116 65)⟩,⟨Z969,(R Z4745 u72 72),Z969,Z969⟩,⟨Z2113,Z5314,Z2113,Z2113⟩,⟨Z3002,(R Z6200 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z320 15),(R Z4002 u72 72),Z7673,(R u15 Z320 15)⟩,⟨(R u24 Z1197 24),(R Z4857 u72 72),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2314,Z5463,Z2314,Z2314⟩,⟨(R u63 Z3138 63),(R Z6535 u98 98),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4232 u20 20),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1430,Z4986,Z1430,Z1430⟩,⟨Z2541,(R Z5749 u112 112),Z2541,Z2541⟩,⟨Z3319,(R Z6751 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u94 Z711 94),(R Z4456 u112 112),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5123 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2755,(R Z5989 u98 98),Z2755,Z2755⟩,⟨Z3560,Z7007,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R Z7108 u98 98),(R u1 Z8 1)⟩,⟨Z758,Z4548,Z758,Z758⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5190 u120 120),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u63 Z2826 63),Z6052,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z181,Z3830,(R Z7357 u98 98),Z181⟩,⟨Z1065,(R (R (R Z4777 u20 20) u42 42) u72 72),Z1065,Z1065⟩,⟨Z2175,(R Z5360 u120 120),Z2175,Z2175⟩,⟨(R u127 Z3049 127),(R Z6232 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4060,(R Z7763 u98 98),(R u65 Z434 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z4902 u72 72) u120 120),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u102 Z2382 102),Z5607,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3203 u30 30),(R Z6566 u98 98),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z588,(R Z4285 u42 42),Z588,Z588⟩,⟨(R u94 Z1480 94),(R (R Z5033 u103 103) u120 120),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2610 49),(R Z5846 u42 42),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,(R Z6846 u98 98),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,(R Z7193 u82 82),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4672 u42 42),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1905 102),(R Z5236 u20 20),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2921 49),(R Z6102 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3875,(R Z7451 u98 98),(R u65 Z227 65)⟩,⟨Z1095,(R Z4797 u72 72),Z1095,Z1095⟩,⟨Z2236,(R Z5401 u42 42),Z2236,Z2236⟩,⟨Z3086,(R Z6312 u98 98),Z3086,Z3086⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4120,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1371,(R Z4926 u20 20),Z1371,Z1371⟩,⟨Z2477,Z5652,Z2477,Z2477⟩,⟨(R u127 Z3252 127),Z6615,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z617,Z4308,Z617,Z617⟩,⟨(R u94 Z1540 94),(R (R Z5051 u112 112) u120 120),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z5864 u112 112),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3460,(R Z6916 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3735,(R (R Z7228 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R Z941 u20 20),(R Z4721 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1996,(R (R (R Z5294 u20 20) u42 42) u112 112),Z1996,Z1996⟩,⟨Z2976,Z6168,Z2976,Z2976⟩⟩,⟨⟨Z290,(R Z3978 u72 72),(R Z7594 u98 98),Z290⟩,⟨Z1174,(R Z4836 u72 72),Z1174,Z1174⟩,⟨(R u100 Z2282 100),(R Z5436 u42 42),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3115,Z6436,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z517 15),(R Z4189 u20 20),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1416 u20 20) u26 26),Z4950,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u113 Z2529 113),(R (R Z5735 u42 42) u120 120),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),Z6696,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z682,(R Z4358 u120 120),Z682,Z682⟩,⟨Z1606,Z5082,Z1606,Z1606⟩,⟨Z2724,Z5954,Z2724,Z2724⟩,⟨Z3506,Z6978,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3771,(R Z7263 u82 82),(R u65 Z127 65)⟩,⟨Z1016,(R Z4750 u72 72),Z1016,Z1016⟩,⟨Z2121,(R Z5323 u112 112),Z2121,Z2121⟩,⟨(R u90 Z3006 90),(R Z6212 u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z354,(R Z4007 u72 72),Z7685,Z354⟩,⟨(R u24 (R Z1204 u20 20) 24),(R (R Z4883 u42 42) u72 72),(R u24 (R Z1204 u20 20) 24),(R u24 (R Z1204 u20 20) 24)⟩,⟨Z2341,Z5497,Z2341,Z2341⟩,⟨(R u127 Z3153 127),(R Z6540 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z562,(R (R Z4242 u20 20) u120 120),Z562,Z562⟩,⟨(R u90 Z1434 90),Z4990,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2545 49),(R (R Z5817 u42 42) u103 103),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3325,(R Z6760 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z719,Z4468,Z719,Z719⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5142,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R Z2777 u38 38),Z5994,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3578,Z7035,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R Z7132 u98 98),(R u1 Z18 1)⟩,⟨(R u15 Z762 15),(R (R Z4634 u103 103) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5196 u20 20),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z6063 u98 98),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R Z188 u72 72),Z3848,(R Z7361 u98 98),(R Z188 u72 72)⟩,⟨Z1074,(R (R (R Z4781 u20 20) u72 72) u120 120),Z1074,Z1074⟩,⟨(R Z2184 u98 98),Z5367,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u127 Z3057 127),(R Z6256 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4076,(R Z7767 u98 98),(R u65 Z446 65)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z4908,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2393,(R Z5636 u42 42),Z2393,Z2393⟩,⟨Z3214,Z6572,Z3214,Z3214⟩⟩,⟨⟨Z600,Z4290,Z600,Z600⟩,⟨Z1499,(R (R Z5038 u42 42) u112 112),Z1499,Z1499⟩,⟨(R u113 Z2633 113),(R (R Z5850 u42 42) u120 120),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3417,(R Z6884 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3688,(R Z7200 u82 82),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4684 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5253 u20 20),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u49 Z2932 49),Z6112,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z244,Z3881,Z7474,Z244⟩,⟨(R u94 Z1122 94),(R Z4802 u72 72),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2241,Z5406,Z2241,Z2241⟩,⟨Z3092,Z6336,Z3092,Z3092⟩⟩,⟨⟨Z492,Z4132,Z492,Z492⟩,⟨Z1387,(R (R Z4934 u20 20) u120 120),Z1387,Z1387⟩,⟨(R u49 Z2510 49),Z5661,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3256 127),Z6628,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4325,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u94 (R u90 Z1544 90) 94),(R Z5055 u120 120),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u100 Z2687 100),(R Z5871 u112 112),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3467,(R Z6936 u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3745,(R Z7233 u82 82),(R u1 Z91 1)⟩,⟨Z951,(R Z4733 u72 72),Z951,Z951⟩,⟨Z2083,(R (R Z5299 u20 20) u112 112),Z2083,Z2083⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6176 u82 82),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z300,(R Z3985 u72 72),(R Z7643 u98 98),Z300⟩,⟨(R Z1180 u88 88),(R (R Z4846 u72 72) u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2291 u112 112),(R Z5451 u120 120),(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨Z3120,(R Z6456 u98 98),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z525 15),(R Z4194 u20 20),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u90 Z1422 90),(R Z4962 u112 112),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2533 113),(R Z5740 u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),Z6712,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z693,Z4364,Z693,Z693⟩,⟨(R u94 Z1644 94),Z5086,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2733 113),(R Z5962 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3522,(R Z6992 u98 98),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z139,Z3794,(R Z7283 u82 82),Z139⟩,⟨(R Z1020 u82 82),(R Z4755 u72 72),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2130,Z5340,Z2130,Z2130⟩,⟨(R u90 Z3010 90),(R Z6216 u82 82),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4028 u72 72),(R Z7739 u98 98),(R u24 Z365 24)⟩,⟨(R Z1259 u26 26),(R (R Z4887 u42 42) u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2345,(R Z5506 u120 120),Z2345,Z2345⟩,⟨(R u127 Z3166 127),(R Z6550 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z569,(R Z4252 u20 20),Z569,Z569⟩,⟨Z1438,(R Z4999 u120 120),Z1438,Z1438⟩,⟨(R u49 Z2549 49),(R (R Z5828 u103 103) u112 112),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3351,(R Z6783 u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z743 79),(R Z4504 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,(R Z5166 u103 103),Z1765,Z1765⟩,⟨(R u102 Z2789 102),Z6016,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3585,(R Z7041 u82 82),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,(R Z7136 u98 98),(R u65 Z22 65)⟩,⟨(R u15 Z766 15),(R Z4644 u103 103),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 (R Z1868 u98 98) 100),(R Z5202 u20 20),(R u100 (R Z1868 u98 98) 100),(R u100 (R Z1868 u98 98) 100)⟩,⟨Z2870,Z6084,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z201 1),Z3860,Z7391,(R u1 Z201 1)⟩,⟨(R u24 Z1079 24),(R Z4786 u72 72),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2189,Z5371,Z2189,Z2189⟩,⟨Z3068,Z6280,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z452 65),(R Z4096 u42 42),Z7808,(R u65 Z452 65)⟩,⟨Z1341,Z4916,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5641,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3222 94),Z6588,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z607,(R Z4300 u112 112),Z607,Z607⟩,⟨(R u94 Z1530 94),(R Z5043 u112 112),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2647,(R Z5854 u120 120),Z2647,Z2647⟩,⟨Z3434,(R Z6902 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3704,(R Z7218 u82 82),(R u1 Z41 1)⟩,⟨(R Z887 u20 20),(R Z4698 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1960 102),(R (R Z5264 u20 20) u112 112),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2952 113),(R Z6130 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z261,Z3885,Z7482,Z261⟩,⟨(R u24 Z1132 24),(R (R Z4810 u72 72) u120 120),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2252,Z5411,Z2252,Z2252⟩,⟨Z3099,Z6348,Z3099,Z3099⟩⟩,⟨⟨(R u90 Z499 90),(R Z4160 u103 103),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1392,Z4940,Z1392,Z1392⟩,⟨(R u49 Z2518 49),(R (R Z5702 u112 112) u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),Z6672,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4340 u103 103),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5066 u20 20) u42 42),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2695 u120 120),(R Z5886 u82 82),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3493,Z6959,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,(R Z7237 u82 82),(R u1 Z102 1)⟩,⟨Z964,(R Z4738 u72 72),Z964,Z964⟩,⟨(R Z2107 u42 42),(R (R (R Z5307 u20 20) u112 112) u120 120),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u90 Z2995 90),(R Z6188 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z314 15),(R Z3990 u72 72),(R Z7649 u98 98),(R u15 Z314 15)⟩,⟨(R u24 Z1190 24),(R Z4853 u72 72),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2303,Z5459,Z2303,Z2303⟩,⟨Z3124,Z6474,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z543 79),(R Z4211 u20 20),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1426,Z4980,Z1426,Z1426⟩,⟨(R u113 Z2537 113),(R Z5744 u120 120),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3297 127),(R Z6731 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z702,Z4428,Z702,Z702⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5099 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2744 113),Z5978,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3547,(R Z6998 u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3808,(R Z7287 u82 82),(R Z163 u36 36)⟩,⟨Z1025,(R (R Z4765 u72 72) u120 120),Z1025,Z1025⟩,⟨Z2135,Z5346,Z2135,Z2135⟩,⟨(R u63 Z3019 63),(R Z6222 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4036 u72 72) u112 112),(R Z7746 u98 98),(R u1 Z408 1)⟩,⟨(R u90 Z1265 90),(R Z4892 u72 72),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2352,(R Z5595 u120 120),Z2352,Z2352⟩,⟨Z3183,(R Z6556 u98 98),Z3183,Z3183⟩⟩,⟨⟨Z580,Z4256,Z580,Z580⟩,⟨Z1447,Z5006,Z1447,Z1447⟩,⟨(R u113 Z2569 113),(R Z5838 u42 42),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3357,(R Z6819 u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z747 79),(R Z4528 u42 42),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1787 u36 36),(R (R Z5175 u42 42) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2801 u120 120),Z6023,(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3595,(R Z7051 u82 82),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,Z7080,(R u1 Z5 1)⟩,⟨(R u79 Z753 79),(R Z4542 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1817 u103 103),Z5185,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u63 Z2820 63),(R Z6035 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z175,Z3820,Z7302,Z175⟩,⟨Z1052,(R (R Z4772 u20 20) u72 72),Z1052,Z1052⟩,⟨Z2169,Z5351,Z2169,Z2169⟩,⟨(R u63 Z3036 63),(R Z6228 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4048 u72 72),(R Z7760 u98 98),(R u1 Z423 1)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z4899 u72 72) u112 112),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u102 Z2379 102),(R Z5604 u112 112),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R Z3199 u30 30),(R Z6562 u98 98),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z585,Z4272,Z585,Z585⟩,⟨(R Z1470 u30 30),Z5011,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2596 49),(R (R Z5843 u42 42) u112 112),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3378,(R Z6843 u98 98),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3666,(R Z7189 u82 82),(R u65 Z28 65)⟩,⟨(R u79 Z790 79),(R (R Z4661 u42 42) u120 120),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1893 u38 38),(R Z5207 u20 20),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2912,Z6095,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R Z7448 u98 98),(R u65 Z221 65)⟩,⟨(R u24 Z1088 24),(R Z4793 u72 72),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2212,(R Z5398 u42 42),Z2212,Z2212⟩,⟨Z3080,Z6300,Z3080,Z3080⟩⟩,⟨⟨(R Z480 u26 26),(R Z4110 u120 120),Z7846,(R Z480 u26 26)⟩,⟨Z1364,(R Z4921 u20 20),Z1364,Z1364⟩,⟨Z2470,(R Z5649 u112 112),Z2470,Z2470⟩,⟨(R u127 Z3249 127),Z6608,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z614,Z4305,Z614,Z614⟩,⟨(R u94 (R u90 Z1537 90) 94),(R Z5048 u120 120),(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z5860 u120 120),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3454,(R Z6913 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3724,(R Z7224 u82 82),(R u65 Z62 65)⟩,⟨(R Z938 u20 20),(R (R Z4712 u112 112) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R (R (R Z5289 u20 20) u103 103) u120 120),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨Z2961,Z6152,Z2961,Z2961⟩⟩,⟨⟨(R Z273 u38 38),Z3966,(R Z7588 u98 98),(R Z273 u38 38)⟩,⟨Z1167,(R (R Z4831 u42 42) u72 72),Z1167,Z1167⟩,⟨Z2272,(R Z5416 u120 120),Z2272,Z2272⟩,⟨Z3112,Z6420,Z3112,Z3112⟩⟩,⟨⟨Z507,(R Z4180 u120 120),Z507,Z507⟩,⟨Z1404,Z4947,Z1404,Z1404⟩,⟨(R u113 Z2526 113),(R Z5732 u42 42),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),Z6688,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z671,(R Z4354 u112 112),Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5077,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2712 49),Z5918,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3501,Z6969,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R (R Z7255 u82 82) u98 98),(R u65 Z117 65)⟩,⟨Z1004,(R (R Z4747 u72 72) u112 112),Z1004,Z1004⟩,⟨Z2115,Z5315,Z2115,Z2115⟩,⟨Z3003,(R Z6202 u82 82),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z340 79),(R Z4004 u72 72),Z7679,(R u79 Z340 79)⟩,⟨(R u24 Z1198 24),(R Z4858 u72 72),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2315,(R (R Z5491 u42 42) u120 120),Z2315,Z2315⟩,⟨(R u63 Z3140 63),(R Z6536 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4236 u20 20),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1431 90),(R Z4987 u112 112),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u49 Z2542 49),(R Z5750 u120 120),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,(R Z6752 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u94 Z714 94),(R Z4458 u120 120),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5124 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2764,(R Z5990 u98 98),Z2764,Z2764⟩,⟨Z3561,Z7029,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,Z7116,(R u1 Z9 1)⟩,⟨(R u15 Z759 15),Z4552,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1852 100),Z5192,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2829,Z6054,Z2829,Z2829⟩⟩,⟨⟨(R u100 Z182 100),Z3842,(R Z7358 u98 98),(R u100 Z182 100)⟩,⟨Z1070,(R (R Z4778 u20 20) u72 72),Z1070,Z1070⟩,⟨Z2178,Z5361,Z2178,Z2178⟩,⟨(R u127 Z3050 127),Z6244,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4062,(R Z7764 u98 98),(R u65 Z437 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z4903 u72 72),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u102 Z2383 102),(R Z5630 u103 103),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3208,(R Z6567 u98 98),Z3208,Z3208⟩⟩,⟨⟨Z590,(R Z4286 u42 42),Z590,Z590⟩,⟨(R u94 Z1481 94),(R Z5034 u103 103),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2621 113),(R (R (R Z5847 u42 42) u112 112) u120 120),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3412,(R Z6847 u98 98),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3683,(R Z7194 u82 82),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4676,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1906 102),(R (R Z5244 u20 20) u120 120),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2926 49),(R Z6103 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3878,(R Z7452 u98 98),(R u65 Z232 65)⟩,⟨(R u94 Z1110 94),(R Z4798 u72 72),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2237,(R Z5402 u42 42),Z2237,Z2237⟩,⟨Z3087,Z6320,Z3087,Z3087⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4124 u20 20),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1375,(R (R Z4930 u20 20) u42 42),Z1375,Z1375⟩,⟨(R Z2478 u40 40),(R Z5656 u42 42),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3253 127),Z6616,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z618,Z4312,Z618,Z618⟩,⟨(R u94 Z1541 94),(R Z5052 u112 112),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u100 Z2681 100),Z5868,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3462,Z6929,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z88,Z3737,(R Z7229 u82 82),Z88⟩,⟨Z948,(R Z4724 u120 120),Z948,Z948⟩,⟨(R Z1998 u40 40),(R (R (R Z5295 u20 20) u42 42) u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2986 u42 42),(R Z6170 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u102 Z292 102),(R Z3980 u72 72),(R Z7595 u98 98),(R u102 Z292 102)⟩,⟨(R Z1176 u88 88),(R Z4837 u72 72),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u100 Z2283 100),(R Z5440 u120 120),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3117,Z6442,Z3117,Z3117⟩⟩,⟨⟨(R u15 Z518 15),(R Z4190 u20 20),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1418 u20 20) u26 26),Z4951,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2530 113),(R Z5736 u42 42),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),Z6700,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z686,(R Z4359 u120 120),Z686,Z686⟩,⟨(R u24 Z1623 24),Z5083,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2727 113),Z5956,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3517,Z6979,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R Z7264 u82 82),(R u65 Z128 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4751 u20 20) u72 72),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2122,(R Z5324 u120 120),Z2122,Z2122⟩,⟨(R u90 Z3007 90),(R Z6213 u82 82),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4008 u72 72),Z7687,(R u24 Z356 24)⟩,⟨(R u24 (R Z1205 u20 20) 24),(R (R Z4884 u42 42) u72 72),(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨Z2342,(R Z5499 u112 112),Z2342,Z2342⟩,⟨(R u127 Z3162 127),(R Z6546 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z565,(R (R Z4243 u20 20) u120 120),Z565,Z565⟩,⟨(R u90 Z1435 90),Z4991,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2546 49),(R (R (R Z5819 u42 42) u103 103) u112 112),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,(R Z6761 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z732 15),Z4472,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5144 u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2778 u38 38),Z5996,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3579,Z7036,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R Z7133 u98 98),(R u65 Z19 65)⟩,⟨(R u15 Z763 15),(R (R Z4636 u103 103) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5197 u20 20),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2860,(R Z6064 u98 98),Z2860,Z2860⟩⟩,⟨⟨Z194,Z3849,Z7365,Z194⟩,⟨Z1075,(R (R Z4782 u20 20) u72 72),Z1075,Z1075⟩,⟨(R Z2186 u98 98),Z5368,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u127 Z3061 127),Z6264,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4078,(R Z7768 u98 98),(R u65 Z447 65)⟩,⟨(R u90 Z1330 90),Z4910,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2397 u112 112),(R Z5637 u42 42),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u94 Z3216 94),Z6580,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z602,Z4292,Z602,Z602⟩,⟨(R u94 (R u90 Z1527 90) 94),(R (R Z5039 u42 42) u120 120),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2635 113),(R (R Z5851 u42 42) u120 120),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,(R Z6891 u98 98),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3697,(R Z7201 u82 82),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4688,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5255 u20 20) u120 120),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2940 113),Z6120,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z247,Z3882,Z7479,Z247⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z4806 u42 42) u72 72),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2242,(R Z5408 u112 112),Z2242,Z2242⟩,⟨Z3093,Z6338,Z3093,Z3093⟩⟩,⟨⟨(R u90 Z495 90),Z4140,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1388,(R Z4935 u20 20),Z1388,Z1388⟩,⟨(R u49 Z2511 49),(R Z5694 u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),Z6656,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4326,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5056,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨Z2688,(R Z5872 u120 120),Z2688,Z2688⟩,⟨Z3488,Z6941,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3746,(R Z7234 u82 82),(R u1 Z92 1)⟩,⟨Z952,(R (R Z4734 u20 20) u72 72),Z952,Z952⟩,⟨Z2095,(R (R Z5300 u20 20) u120 120),Z2095,Z2095⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6182 u82 82),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z305 15),(R Z3986 u72 72),(R Z7646 u98 98),(R u15 Z305 15)⟩,⟨(R u24 Z1184 24),(R Z4847 u72 72),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2295,(R Z5456 u103 103),Z2295,Z2295⟩,⟨Z3121,Z6458,Z3121,Z3121⟩⟩,⟨⟨(R u15 Z530 15),(R Z4196 u20 20),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u90 Z1423 90),(R Z4963 u120 120),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2534 113),Z5741,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),(R Z6714 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4366,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u94 Z1648 94),Z5087,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u113 Z2738 113),(R Z5963 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3524,(R Z6993 u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3797,(R Z7284 u82 82),Z141⟩,⟨(R Z1021 u88 88),(R Z4757 u72 72),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2131,Z5341,Z2131,Z2131⟩,⟨(R u90 Z3011 90),(R Z6218 u82 82),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u24 Z370 24),(R Z4030 u72 72),(R Z7743 u98 98),(R u24 Z370 24)⟩,⟨(R Z1260 u26 26),(R (R Z4888 u42 42) u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2347,(R Z5507 u120 120),Z2347,Z2347⟩,⟨Z3175,(R Z6552 u98 98),Z3175,Z3175⟩⟩,⟨⟨Z573,Z4253,Z573,Z573⟩,⟨Z1439,Z5000,Z1439,Z1439⟩,⟨(R u49 Z2550 49),(R (R (R Z5832 u103 103) u112 112) u120 120),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3352,Z6790,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z744 79),Z4508,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1783,(R Z5170 u103 103),Z1783,Z1783⟩,⟨(R u102 Z2796 102),Z6017,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3589,(R (R Z7043 u82 82) u98 98),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,Z7165,(R u65 Z23 65)⟩,⟨(R u15 Z767 15),(R Z4648 u103 103),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,(R Z5203 u20 20),Z1871,Z1871⟩,⟨(R u24 Z2872 24),Z6087,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u1 Z206 1),Z3861,Z7429,(R u1 Z206 1)⟩,⟨(R u24 Z1080 24),(R Z4787 u72 72),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2191,(R (R Z5393 u103 103) u112 112),Z2191,Z2191⟩,⟨Z3071,Z6284,Z3071,Z3071⟩⟩,⟨⟨Z455,Z4098,Z7811,Z455⟩,⟨Z1343,(R Z4917 u112 112),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5643 u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u94 Z3223 94),Z6591,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z609,(R Z4301 u120 120),Z609,Z609⟩,⟨(R u94 (R u90 Z1531 90) 94),(R Z5044 u120 120),(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨Z2652,Z5855,Z2652,Z2652⟩,⟨Z3437,(R Z6904 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3706,(R Z7219 u82 82),(R u1 Z42 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4700 u120 120),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5265 u20 20) u120 120),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2953 113),(R Z6132 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3886,Z7485,(R Z269 u38 38)⟩,⟨(R u24 Z1133 24),(R Z4811 u72 72),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2261,(R (R Z5412 u112 112) u120 120),Z2261,Z2261⟩,⟨Z3105,Z6404,Z3105,Z3105⟩⟩,⟨⟨(R u90 Z501 90),(R Z4164 u42 42),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1393,Z4941,Z1393,Z1393⟩,⟨(R u49 Z2519 49),(R Z5705 u120 120),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3261 127),Z6675,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4342 u42 42),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5070 u20 20) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2700,(R Z5887 u82 82),Z2700,Z2700⟩,⟨Z3495,(R Z6961 u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3760,(R (R Z7248 u82 82) u98 98),(R u1 Z103 1)⟩,⟨Z965,(R Z4739 u72 72),Z965,Z965⟩,⟨(R Z2108 u42 42),(R (R Z5308 u20 20) u112 112),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2997,(R (R Z6194 u82 82) u98 98),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z315 15),(R Z3992 u72 72),(R Z7650 u98 98),(R u15 Z315 15)⟩,⟨(R u24 Z1191 24),(R Z4854 u72 72),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2304,(R Z5460 u112 112),Z2304,Z2304⟩,⟨(R u63 Z3125 63),Z6476,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4212 u20 20),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1427,(R Z4983 u103 103),Z1427,Z1427⟩,⟨(R u113 Z2538 113),Z5745,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z6738 u98 98),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4440 u103 103),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5100,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2745 113),Z5980,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3553,(R Z6999 u98 98),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3810,(R Z7288 u82 82),(R (R Z164 u20 20) u36 36)⟩,⟨Z1037,(R Z4766 u72 72),Z1037,Z1037⟩,⟨Z2163,Z5347,Z2163,Z2163⟩,⟨(R u63 Z3023 63),(R Z6224 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4038 u72 72) u120 120),(R Z7747 u98 98),(R u1 Z411 1)⟩,⟨(R u90 Z1267 90),(R (R Z4894 u72 72) u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2358,Z5596,Z2358,Z2358⟩,⟨Z3188,(R Z6558 u98 98),Z3188,Z3188⟩⟩,⟨⟨Z581,Z4262,Z581,Z581⟩,⟨Z1464,Z5007,Z1464,Z1464⟩,⟨(R u113 Z2572 113),(R (R Z5839 u42 42) u112 112),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3359,Z6824,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z748 79),Z4532,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1788 u36 36),(R Z5176 u42 42),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2806,Z6024,Z2806,Z2806⟩,⟨Z3596,(R Z7052 u82 82),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3618,(R Z7097 u98 98),(R u1 Z6 1)⟩,⟨(R u79 Z755 79),(R Z4544 u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R Z5187 u112 112) u120 120),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u63 Z2821 63),(R Z6036 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u100 Z176 100),Z3823,Z7305,(R u100 Z176 100)⟩,⟨Z1053,(R (R Z4773 u20 20) u72 72),Z1053,Z1053⟩,⟨Z2172,(R Z5356 u42 42),Z2172,Z2172⟩,⟨(R u63 Z3037 63),(R Z6230 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4052,(R Z7761 u98 98),(R u1 Z424 1)⟩,⟨(R u90 Z1317 90),(R (R Z4900 u72 72) u112 112),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2380,(R Z5605 u120 120),Z2380,Z2380⟩,⟨(R Z3200 u30 30),(R Z6563 u98 98),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z586,(R Z4282 u103 103),Z586,Z586⟩,⟨(R Z1471 u30 30),(R Z5030 u103 103),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2597 49),(R (R Z5844 u42 42) u120 120),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3380,(R Z6844 u98 98),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3668,(R Z7190 u82 82),(R u65 Z29 65)⟩,⟨(R (R Z810 u72 72) u112 112),(R (R Z4664 u42 42) u120 120),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R Z1894 u38 38),(R Z5211 u20 20),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2917 49),Z6099,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3873,(R Z7449 u98 98),(R u65 Z225 65)⟩,⟨(R u24 Z1089 24),(R (R Z4795 u72 72) u112 112),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2214,(R (R Z5399 u42 42) u112 112),Z2214,Z2214⟩,⟨Z3082,Z6302,Z3082,Z3082⟩⟩,⟨⟨(R Z481 u42 42),(R Z4112 u120 120),Z7852,(R Z481 u42 42)⟩,⟨Z1366,(R Z4922 u20 20),Z1366,Z1366⟩,⟨(R Z2475 u40 40),(R Z5650 u120 120),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3250 127),Z6611,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z615,Z4306,Z615,Z615⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5049,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R (R Z2671 u20 20) u36 36),Z5862,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3456,(R Z6914 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3729,(R Z7225 u82 82),(R u65 Z63 65)⟩,⟨(R Z939 u20 20),(R Z4716 u112 112),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1989,(R (R Z5292 u20 20) u42 42),Z1989,Z1989⟩,⟨Z2965,Z6156,Z2965,Z2965⟩⟩,⟨⟨Z281,Z3970,(R Z7591 u98 98),Z281⟩,⟨Z1168,(R (R Z4834 u72 72) u112 112),Z1168,Z1168⟩,⟨(R u100 Z2276 100),Z5417,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3113,Z6428,Z3113,Z3113⟩⟩,⟨⟨Z512,Z4184,Z512,Z512⟩,⟨Z1413,(R Z4948 u112 112),Z1413,Z1413⟩,⟨(R u113 Z2527 113),(R Z5733 u42 42),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),Z6691,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z676,(R Z4356 u112 112),Z676,Z676⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5080 u103 103),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2717 49),Z5922,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3503,(R Z6972 u98 98),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R (R Z7256 u82 82) u98 98),(R u65 Z118 65)⟩,⟨Z1005,(R (R Z4748 u72 72) u120 120),Z1005,Z1005⟩,⟨Z2116,Z5316,Z2116,Z2116⟩,⟨(R u90 Z3004 90),(R Z6204 u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4005 u72 72),Z7680,(R u79 Z343 79)⟩,⟨(R u24 Z1202 24),(R (R (R Z4879 u72 72) u103 103) u112 112),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2318,(R Z5495 u112 112),Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R Z6538 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4240 u20 20) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1432 90),(R Z4988 u120 120),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2543 49),(R Z5751 u120 120),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3323,(R (R Z6754 u82 82) u98 98),Z3323,Z3323⟩⟩,⟨⟨(R u94 Z716 94),(R Z4460 u120 120),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5125,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2768,(R Z5991 u98 98),Z2768,Z2768⟩,⟨Z3572,Z7033,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R Z7128 u98 98),(R u1 Z12 1)⟩,⟨(R u15 Z760 15),(R (R Z4624 u42 42) u103 103),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1853 100),(R Z5193 u20 20),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u127 Z2847 127),(R Z6061 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u100 Z183 100),Z3843,(R Z7359 u98 98),(R u100 Z183 100)⟩,⟨Z1071,(R (R Z4779 u20 20) u72 72),Z1071,Z1071⟩,⟨Z2181,(R Z5365 u103 103),Z2181,Z2181⟩,⟨(R u127 Z3051 127),Z6248,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4064,(R Z7765 u98 98),(R u65 Z440 65)⟩,⟨(R u90 Z1324 90),Z4905,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u102 Z2391 102),(R (R Z5634 u42 42) u112 112),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u94 Z3210 94),(R Z6568 u98 98),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z593,(R Z4287 u42 42),Z593,Z593⟩,⟨(R u94 Z1482 94),(R Z5036 u42 42),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2622 113),(R (R Z5848 u42 42) u112 112),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3413,Z6876,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3684,(R Z7197 u82 82),Z35⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4680 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1917,(R Z5245 u20 20),Z1917,Z1917⟩,⟨(R u49 Z2929 49),(R Z6104 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3879,Z7456,(R u65 Z237 65)⟩,⟨(R u94 Z1111 94),(R Z4800 u72 72),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2238,(R Z5404 u112 112),Z2238,Z2238⟩,⟨Z3089,Z6328,Z3089,Z3089⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4128,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1381,(R Z4931 u20 20),Z1381,Z1381⟩,⟨(R Z2479 u40 40),Z5658,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3254 127),Z6619,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4318,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1542 94),(R Z5053 u112 112),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2682,(R (R Z5869 u112 112) u120 120),Z2682,Z2682⟩,⟨Z3463,Z6930,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3741,(R Z7230 u82 82),(R u1 Z89 1)⟩,⟨Z949,(R Z4728 u120 120),Z949,Z949⟩,⟨(R Z2001 u40 40),(R (R Z5296 u20 20) u42 42),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6172 u82 82),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z3982 u20 20) u72 72),(R Z7596 u98 98),(R u102 Z293 102)⟩,⟨(R Z1177 u88 88),(R Z4838 u72 72),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2284,Z5441,Z2284,Z2284⟩,⟨Z3118,Z6448,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z519 15),(R Z4191 u20 20),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1420 u20 20) u26 26),Z4955,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u113 Z2531 113),(R Z5737 u42 42),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),Z6703,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z689,(R Z4360 u120 120),Z689,Z689⟩,⟨(R u24 Z1624 24),(R Z5084 u112 112),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2731 113),Z5958,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3519,Z6980,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R Z7267 u82 82),(R u65 Z129 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4752 u72 72),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2125,Z5325,Z2125,Z2125⟩,⟨Z3008,(R Z6214 u82 82),Z3008,Z3008⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4020 u72 72) u103 103),(R Z7736 u98 98),(R u24 Z359 24)⟩,⟨Z1235,(R (R (R Z4885 u42 42) u72 72) u112 112),Z1235,Z1235⟩,⟨Z2343,(R (R Z5503 u112 112) u120 120),Z2343,Z2343⟩,⟨(R u127 Z3164 127),(R Z6548 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z567,(R (R Z4244 u20 20) u120 120),Z567,Z567⟩,⟨(R u90 Z1436 90),Z4996,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2547 49),(R (R Z5824 u103 103) u112 112),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3327,(R Z6762 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z741 15),(R Z4488 u42 42),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5145 u120 120),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2779 u38 38),Z6000,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3581,(R Z7038 u82 82),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R Z7134 u98 98),(R u65 Z20 65)⟩,⟨(R u15 Z764 15),(R (R Z4638 u103 103) u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5200 u20 20) u103 103),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u24 Z2863 24),Z6071,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u1 Z195 1),Z3854,Z7383,(R u1 Z195 1)⟩,⟨Z1076,(R (R Z4783 u20 20) u72 72),Z1076,Z1076⟩,⟨(R Z2187 u98 98),(R Z5369 u112 112),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u127 Z3062 127),Z6272,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4080,Z7782,(R u65 Z449 65)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z4914 u42 42),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2401,(R Z5639 u112 112),Z2401,Z2401⟩,⟨(R u94 Z3218 94),Z6584,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z605,Z4296,Z605,Z605⟩,⟨(R u94 Z1528 94),(R Z5040 u42 42),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u113 Z2636 113),(R Z5852 u42 42),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,Z6899,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3701,(R Z7215 u82 82),(R u1 Z39 1)⟩,⟨(R (R Z885 u20 20) u26 26),Z4692,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5261 u20 20) u42 42),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2943 113),Z6122,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z249,Z3883,Z7480,Z249⟩,⟨Z1129,(R Z4807 u72 72),Z1129,Z1129⟩,⟨Z2248,(R Z5409 u120 120),Z2248,Z2248⟩,⟨Z3094,Z6342,Z3094,Z3094⟩⟩,⟨⟨(R u90 Z497 90),Z4144,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1389,Z4937,Z1389,Z1389⟩,⟨(R u49 Z2514 49),Z5696,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3258 127),Z6660,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4327,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1550 94),(R Z5057 u20 20),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u100 Z2689 100),Z5874,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3489,Z6944,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R Z7235 u82 82),(R u1 Z100 1)⟩,⟨Z960,(R Z4735 u72 72),Z960,Z960⟩,⟨Z2096,(R Z5301 u20 20),Z2096,Z2096⟩,⟨Z2992,(R Z6184 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z308 15),(R Z3987 u72 72),(R Z7647 u98 98),(R u15 Z308 15)⟩,⟨(R u24 Z1185 24),(R (R Z4851 u72 72) u103 103),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2300,(R Z5457 u42 42),Z2300,Z2300⟩,⟨Z3122,Z6460,Z3122,Z3122⟩⟩,⟨⟨(R u15 Z531 15),(R Z4208 u20 20),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1424 90),Z4964,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2535 113),Z5742,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),(R Z6721 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4368,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1657 u88 88),Z5091,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2739 113),(R Z5964 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3525,(R Z6996 u98 98),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z146,Z3799,(R Z7285 u82 82),Z146⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4761 u42 42) u72 72),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2133,(R Z5344 u103 103),Z2133,Z2133⟩,⟨Z3012,(R Z6219 u82 82),Z3012,Z3012⟩⟩,⟨⟨(R Z375 u40 40),(R Z4032 u72 72),(R Z7744 u98 98),(R Z375 u40 40)⟩,⟨(R u90 Z1262 90),(R (R Z4890 u72 72) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2348,Z5508,Z2348,Z2348⟩,⟨Z3177,(R Z6554 u98 98),Z3177,Z3177⟩⟩,⟨⟨Z576,Z4254,Z576,Z576⟩,⟨Z1440,(R Z5004 u103 103),Z1440,Z1440⟩,⟨(R u49 Z2551 49),(R (R Z5833 u103 103) u112 112),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3353,Z6791,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z745 79),Z4512,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1785,(R Z5173 u42 42),Z1785,Z1785⟩,⟨(R u102 Z2798 102),Z6019,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3591,(R Z7048 u82 82),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R Z7175 u82 82),(R u65 Z24 65)⟩,⟨(R u15 Z768 15),(R Z4652 u42 42),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1885,(R (R Z5204 u20 20) u112 112),Z1885,Z1885⟩,⟨(R u24 Z2874 24),Z6088,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u1 Z207 1),Z3863,Z7430,(R u1 Z207 1)⟩,⟨Z1082,(R Z4788 u72 72),Z1082,Z1082⟩,⟨Z2203,(R (R Z5394 u103 103) u120 120),Z2203,Z2203⟩,⟨Z3073,Z6288,Z3073,Z3073⟩⟩,⟨⟨Z459,Z4100,Z7834,Z459⟩,⟨Z1344,(R Z4918 u120 120),Z1344,Z1344⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5645,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3224,Z6595,Z3224,Z3224⟩⟩,⟨⟨Z611,(R Z4302 u120 120),Z611,Z611⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5045,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨Z2658,(R (R Z5857 u112 112) u120 120),Z2658,Z2658⟩,⟨Z3439,(R Z6905 u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R Z7221 u82 82),(R u1 Z43 1)⟩,⟨(R Z889 u26 26),Z4704,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5266 u20 20),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2955 113),Z6136,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3898,Z7486,(R Z270 u38 38)⟩,⟨(R u24 Z1135 24),(R Z4812 u72 72),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5413 u112 112),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3106,(R Z6410 u98 98),Z3106,Z3106⟩⟩,⟨⟨Z503,Z4168,Z503,Z503⟩,⟨Z1394,(R Z4944 u103 103),Z1394,Z1394⟩,⟨(R u49 Z2520 49),(R (R Z5728 u103 103) u112 112),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3263 127),Z6676,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4344 u42 42),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5073,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2701 49),Z5890,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3496,Z6962,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R (R Z7252 u82 82) u98 98),(R u1 Z104 1)⟩,⟨Z966,(R Z4740 u72 72),Z966,Z966⟩,⟨Z2110,(R (R Z5310 u20 20) u120 120),Z2110,Z2110⟩,⟨(R u90 Z2998 90),(R (R Z6196 u82 82) u98 98),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z317 15),(R Z3998 u72 72),(R Z7651 u98 98),(R u15 Z317 15)⟩,⟨(R u24 Z1192 24),(R (R Z4855 u72 72) u112 112),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2305,(R Z5461 u120 120),Z2305,Z2305⟩,⟨(R u63 Z3127 63),Z6492,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4224 u20 20) u103 103),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1428,(R Z4984 u42 42),Z1428,Z1428⟩,⟨(R u113 Z2539 113),(R (R Z5747 u112 112) u120 120),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3317,Z6746,Z3317,Z3317⟩⟩,⟨⟨(R u94 Z705 94),(R Z4444 u42 42),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5116,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2750,Z5982,Z2750,Z2750⟩,⟨Z3555,(R Z7000 u98 98),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3811,(R Z7290 u82 82),(R (R Z165 u20 20) u36 36)⟩,⟨Z1045,(R (R Z4768 u20 20) u72 72),Z1045,Z1045⟩,⟨Z2165,(R Z5348 u112 112),Z2165,Z2165⟩,⟨(R u63 Z3024 63),(R Z6225 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4040 u72 72) u120 120),(R Z7754 u98 98),(R u1 Z414 1)⟩,⟨(R u90 Z1271 90),(R (R Z4895 u72 72) u120 120),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2364,(R Z5600 u103 103),Z2364,Z2364⟩,⟨Z3189,(R Z6559 u98 98),Z3189,Z3189⟩⟩,⟨⟨Z582,Z4264,Z582,Z582⟩,⟨Z1465,(R Z5008 u112 112),Z1465,Z1465⟩,⟨(R (R Z2593 u82 82) u98 98),(R (R Z5840 u42 42) u120 120),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3372,Z6827,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z750 79),Z4536,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1789 u36 36),(R Z5177 u42 42),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2811 63),Z6028,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3613,(R Z7058 u98 98),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33805 ok33805)
