import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s15425 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008923970718318676) (lf 90117) (lf 90117)) (node (lf 1441222253865320508) (lf 1062930883168501780) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 16040911055) (lf 131952334995480)) (node (node (lf 11745222791) (lf 105013293416468) (lf 11745222791) (lf 11745222791)) (node (lf 14832672909) (lf 8117513256112264724548) (lf 14832672909) (lf 14832672909)) (lf 139105067180221) (lf 963883583041880142)) (node (node (lf 8117414157133615939732) (lf 990907379560972370) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8120967253) (lf 3293461) (lf 1008885489422041104)) (node (node (lf 1351139265865924620) (lf 801717702841630732) (lf 1351139265865924620) (lf 1351139265865924620)) (lf 106994141370981130044981282) (lf 3408225) (lf 1080949679992766492))) (node (node (node (lf 1089541) (lf 1135039055815180400) (lf 1089541) (lf 1089541)) (node (lf 11953940565910645915652) (lf 882808885621522468) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16846332147) (lf 1134996726765027356)) (node (node (lf 10403094675) (lf 120952655151140) (lf 10403094675) (lf 10403094675)) (lf 1974473) (lf 1056879) (lf 117660831383638)) (node (node (lf 1237135) (lf 76972793364488) (lf 1237135) (lf 1237135)) (lf 138003542139091) (lf 3309863) (lf 109955995140120)) (node (node (lf 1089973376418857106) (lf 765688909446594572) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 7852597349) (lf 3539313) (lf 109956800512064))) (node (node (node (lf 1543577607) (lf 76972189581324) (lf 1543577607) (lf 1543577607)) (node (lf 57729259987013) (lf 945863679390810150) (lf 57729259987013) (lf 57729259987013)) (lf 8121147447) (lf 13087211574)) (node (node (lf 14429642899) (lf 990885382885965866) (lf 14429642899) (lf 14429642899)) (lf 64327672045651) (lf 9445859000902036996286) (lf 138551552344184)) (node (node (lf 123156108116112) (lf 129749620129800) (lf 123156108116112) (lf 123156108116112)) (lf 68725718556701) (lf 3506497) (lf 117653516222488)) (node (node (lf 94905178124558541550600218) (lf 1062926485121990668) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16040911047) (lf 3539327) (lf 927851480038883400))) (node (node (node (lf 11476885643) (lf 1062926485121916940) (lf 11476885643) (lf 11476885643)) (node (lf 99740291233317385788735498) (lf 9003074050948594499626) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16846250203) (lf 123158389325888)) (node (node (lf 1286173) (lf 945863686705791044) (lf 1286173) (lf 1286173)) (lf 135804116066455) (lf 3219847) (lf 1008885487811166224)) (node (node (lf 837765199679471754) (lf 1098986069003108360) (lf 837765199679471754) (lf 837765199679471754)) (lf 778331) (lf 3195211) (lf 8855274910680699322396)) (node (node (lf 68723570860061) (lf 6936741465019331723284) (lf 68723570860061) (lf 68723570860061)) (lf 7584194661) (lf 89619862323216) (lf 9298167929425630068808)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135026961187029076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 565315) (lf 103358119854116) (lf 565315) (lf 565315)) (lf 1657386792662171752) (lf 138551552344088)) (node (node (lf 1224996691971784716) (lf 1098983322371915796) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12322920488879339945998) (lf 9003002007648207601732) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 141304224522429) (lf 113260637388878)) (node (node (lf 270363) (lf 1098999263142862940) (lf 270363) (lf 270363)) (lf 8120868889) (lf 3490077) (lf 85766202163224)) (node (node (lf 11142328850567594819598) (lf 76972793561100) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1876163) (lf 3195235) (lf 9298167905236374257692))) (node (node (node (lf 4630585349) (lf 81370235961352) (lf 4630585349) (lf 4630585349)) (node (lf 1630279) (lf 1098981670956531748) (lf 1630279) (lf 1630279)) (lf 16846315731) (lf 927837191689322542)) (node (node (lf 12013756563) (lf 129749620613156) (lf 12013756563) (lf 12013756563)) (lf 1974417) (lf 909407) (lf 1080983768276009050)) (node (node (lf 2214830105) (lf 846758097832804360) (lf 2214830105) (lf 2214830105)) (lf 9224371956933029609626) (lf 3408175) (lf 8053587992)) (node (node (lf 12685041813) (lf 801717706465624076) (lf 12685041813) (lf 12685041813)) (lf 7315693637) (lf 3309941) (lf 113255335444544))) (node (node (node (lf 13355835527) (lf 860290892316508172) (lf 13355835527) (lf 13355835527)) (node (lf 57729259986953) (lf 1099008059235991590) (lf 57729259986953) (lf 57729259986953)) (lf 8121131113) (lf 981886984287633466)) (node (node (lf 1269787) (lf 882810542271004722) (lf 1269787) (lf 1269787)) (lf 6241820741) (lf 8658067521) (lf 79170474541072)) (node (node (lf 417827) (lf 846770192460890120) (lf 417827) (lf 417827)) (lf 12839492374438441811996) (lf 3195205) (lf 138546787287064)) (node (node (lf 138001260109995) (lf 765693303332306964) (lf 138001260109995) (lf 138001260109995)) (lf 66528037642313) (lf 734172510832263184) (lf 927851482454802504))) (node (node (node (lf 1946296333) (lf 81370236092436) (lf 1946296333) (lf 1946296333)) (node (lf 8634058124478159274122) (lf 8117450201319434911804) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 68727329366109) (lf 13087211584)) (node (node (lf 51131384569877) (lf 107764958167108) (lf 51131384569877) (lf 51131384569877)) (lf 1108007568553853078) (lf 3350935) (lf 8265042144118633463824)) (node (node (lf 8633913991695749628042) (lf 1062970465587003400) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1827035) (lf 3359055) (lf 85767544635420)) (node (node (lf 8389107741) (lf 8707709960891962720276) (lf 8389107741) (lf 8389107741)) (lf 16980517101) (lf 13086670872) (lf 1008919572671791182)))) (node (node (node (node (lf 1335429) (lf 131949449314388) (lf 1335429) (lf 1335429)) (node (lf 1614019) (lf 882798990016725028) (lf 1614019) (lf 1614019)) (lf 16175194349) (lf 900809546141335580)) (node (node (lf 10805715085) (lf 105015977410596) (lf 10805715085) (lf 10805715085)) (node (lf 8781650092016033906830) (lf 9003074068540780544074) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 139104127525053) (lf 119857706909780)) (node (node (lf 86441664369572614215221262) (lf 1099008059235991647) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 8120770585) (lf 3490079) (lf 1080949679992307736)) (node (node (lf 1433745) (lf 846753699786440716) (lf 1433745) (lf 1433745)) (lf 1892515) (lf 3178857) (lf 927843783054721082))) (node (node (node (lf 2483200005) (lf 105015977410568) (lf 2483200005) (lf 2483200005)) (node (lf 118211393167559) (lf 129749620686884) (lf 118211393167559) (lf 118211393167559)) (lf 68727329415253) (lf 1080959579020197934)) (node (node (lf 10182981046451145187346) (lf 105015977410598) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 102158438020456222074355730) (lf 2105583) (lf 1080987068958376032)) (node (node (lf 2214797329) (lf 1098959680723648520) (lf 2214797329) (lf 2214797329)) (lf 68725987057755) (lf 3359035) (lf 1008916274136809496)) (node (node (lf 2007229) (lf 8707709956493916209164) (lf 2007229) (lf 2007229)) (lf 6778560549) (lf 3375485) (lf 119852807913536))) (node (node (node (lf 40133852274697) (lf 909804096918732812) (lf 40133852274697) (lf 40133852274697)) (node (lf 7047028745) (lf 7453331375972059414570) (lf 7047028745) (lf 7047028745)) (lf 8255332411) (lf 1135009371618508858)) (node (node (lf 3959644171) (lf 882808887433527356) (lf 3959644171) (lf 3959644171)) (lf 5704818709) (lf 8657969249) (lf 1134986279256260624)) (node (node (lf 30239724199943) (lf 882808885621522440) (lf 30239724199943) (lf 30239724199943)) (lf 16980353243) (lf 3342661) (lf 1080987063388209176)) (node (node (lf 9224227824150619963546) (lf 81370840072212) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7181262891) (lf 107212047908880) (lf 1080973869248577608))) (node (node (node (lf 702640716170477700) (lf 882810540257738772) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1663117) (lf 8707773033276978577468) (lf 1663117) (lf 1663117)) (lf 114852675792889672658419804) (lf 1008916278633300040)) (node (node (lf 85837127663781805736230924) (lf 1098986074036666436) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 5839167513) (lf 3326217) (lf 981863889644453904)) (node (node (lf 4093992973) (lf 666609713215078412) (lf 4093992973) (lf 4093992973)) (lf 12987084341976450695200) (lf 3277139) (lf 900805693018800156)) (node (node (lf 138551150198940) (lf 8707745989688981749780) (lf 138551150198940) (lf 138551150198940)) (lf 7584211051) (lf 109964249595928) (lf 8043744299713359953998)))) (node (node (node (node (lf 1204363) (lf 8855446081551400173658) (lf 1204363) (lf 1204363)) (node (lf 1613893) (lf 93465468026916) (lf 1613893) (lf 1613893)) (lf 7852679251) (lf 981874339434151964)) (node (node (lf 5570207763) (lf 111063492804644) (lf 5570207763) (lf 5570207763)) (lf 1695889) (lf 9445872513899808129212) (lf 13087211604)) (node (node (lf 1564833) (lf 765688905285599240) (lf 1564833) (lf 1564833)) (lf 51133398278219) (lf 3309861) (lf 927843783054671896)) (node (node (lf 32439284424723) (lf 1098955282677284876) (lf 32439284424723) (lf 32439284424723)) (lf 1990851) (lf 3375473) (lf 1135009369000771642))) (node (node (node (lf 13221601413) (lf 134148203995144) (lf 13221601413) (lf 13221601413)) (node (lf 8486430125394151096454) (lf 1062942977795899430) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16980549875) (lf 10939269174)) (node (node (lf 10537312403) (lf 129755190755366) (lf 10537312403) (lf 10537312403)) (lf 5704933445) (lf 2056383) (lf 131952335061104)) (node (node (lf 6509830161) (lf 103358119837704) (lf 6509830161) (lf 6509830161)) (lf 68725718605853) (lf 3350935) (lf 113255335444504)) (node (node (lf 30239992635415) (lf 9002893890470824935436) (lf 30239992635415) (lf 30239992635415)) (lf 134156258156740) (lf 3539325) (lf 1080987063388209216))) (node (node (node (lf 5033517067) (lf 990868890211549196) (lf 5033517067) (lf 5033517067)) (node (lf 12175328519692063694914) (lf 8707709972986590625834) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16980599019) (lf 113262784528448)) (node (node (lf 12550643867) (lf 1098983325056270396) (lf 12550643867) (lf 12550643867)) (lf 64327672045589) (lf 17248952545) (lf 837748699823554576)) (node (node (lf 3959808043) (lf 945863679390810120) (lf 3959808043) (lf 3959808043)) (lf 15101304989) (lf 3260743) (lf 1135039055815114776)) (node (node (lf 35738222026781) (lf 882786895388786708) (lf 35738222026781) (lf 35738222026781)) (lf 16040943787) (lf 963877532305375248) (lf 963880279473832008))) (node (node (node (lf 3154239499) (lf 945860935041040404) (lf 3154239499) (lf 3154239499)) (node (lf 1613965) (lf 1062952873401057340) (lf 1613965) (lf 1613965)) (lf 114852565098911132447113276) (lf 109959216431171)) (node (node (lf 103914386137229) (lf 111057654505546) (lf 103914386137229) (lf 103914386137229)) (lf 8120885321) (lf 3490065) (lf 1134986279256752144)) (node (node (lf 7315365925) (lf 8707529812508821061644) (lf 7315365925) (lf 7315365925)) (lf 1153045214564941984) (lf 3244381) (lf 927827290783072284)) (node (node (lf 516143) (lf 9002956945263654748180) (lf 516143) (lf 516143)) (lf 7449960495) (lf 117658683621400) (lf 1008919574282502222))))) (node (node (node (node (node (lf 155653) (lf 117655797940308) (lf 155653) (lf 155653)) (node (lf 11806492703664705601568) (lf 1098959680724336660) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16040911023) (lf 131954482479128)) (node (node (lf 13892968591) (lf 81370840555540) (lf 13892968591) (lf 13892968591)) (node (lf 15906414733) (lf 945863680867319876) (lf 15906414733) (lf 15906414733)) (lf 139105067049149) (lf 1008919577168183374)) (node (node (lf 8117414157133615939724) (lf 1062964973599031378) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 6510256153) (lf 3375389) (lf 9298167898639304491024)) (node (node (lf 1433647) (lf 846753699786424332) (lf 1433647) (lf 1433647)) (lf 1892581) (lf 3473761) (lf 1134992876326518812))) (node (node (node (lf 872488965) (lf 105012755791880) (lf 872488965) (lf 872488965)) (node (lf 15369576645) (lf 990895278289027108) (lf 15369576645) (lf 15369576645)) (lf 16443662547) (lf 837765199141748782)) (node (node (lf 12013707411) (lf 12818645028) (lf 12013707411) (lf 12013707411)) (lf 1646737) (lf 1056863) (lf 1135024766928781398)) (node (node (lf 1564823) (lf 1062926485121237000) (lf 1564823) (lf 1564823)) (lf 121510733439131) (lf 3326247) (lf 5637668888)) (node (node (lf 1548467) (lf 8707628891700623392780) (lf 1548467) (lf 1548467)) (lf 7047258181) (lf 3178869) (lf 1008916274136809536))) (node (node (node (lf 2617319431) (lf 105012756004876) (lf 2617319431) (lf 2617319431)) (node (lf 40136939708425) (lf 1062957271447273510) (lf 40136939708425) (lf 40136939708425)) (lf 16577880279) (lf 102265520652346)) (node (node (lf 14429642887) (lf 105014769811498) (lf 14429642887) (lf 14429642887)) (lf 64327135158341) (lf 8658067577) (lf 702640708586242064)) (node (node (lf 1335331) (lf 134148203511816) (lf 1335331) (lf 1335331)) (lf 12839492374438441861204) (lf 3522881) (lf 123151745450008)) (node (node (lf 103916399583387) (lf 1098955282677825548) (lf 103916399583387) (lf 103916399583387)) (lf 16577781959) (lf 89620667195420) (lf 7896134315027861192776))) (node (node (node (lf 13624500363) (lf 1098983321835044876) (lf 13624500363) (lf 13624500363)) (node (lf 14698537163) (lf 8707709977384637136946) (lf 14698537163) (lf 14698537163)) (lf 16846119099) (lf 131952334995520)) (node (node (lf 33537051025429) (lf 945863680263340100) (lf 33537051025429) (lf 33537051025429)) (lf 1108007568553951430) (lf 3285391) (lf 79172890787856)) (node (node (lf 1053944579064422562) (lf 108858631045128) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 778327) (lf 3244363) (lf 837755300651417628)) (node (node (lf 4362575901) (lf 8707628896098669903892) (lf 4362575901) (lf 4362575901)) (lf 8389533805) (lf 1134996725959720976) (lf 1080973869785677896)))) (node (node (node (node (lf 1106053) (lf 1080987063388209236) (lf 1106053) (lf 1106053)) (node (lf 581699) (lf 129749620146212) (lf 581699) (lf 581699)) (lf 1657395039200723052) (lf 783715955829489692)) (node (node (lf 1224996691971784712) (lf 12818104356) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12322920488879339913230) (lf 1062957271447568452) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 139104664527069) (lf 113262784872526)) (node (node (lf 270351) (lf 129755190755432) (lf 270351) (lf 270351)) (lf 8120967241) (lf 3522845) (lf 927827290380009496)) (node (node (lf 11745452175) (lf 1062926485121433612) (lf 11745452175) (lf 11745452175)) (lf 1876131) (lf 3228003) (lf 1134992876326813724))) (node (node (node (lf 1409392645) (lf 12818087944) (lf 1409392645) (lf 1409392645)) (node (lf 98531217821735768226848834) (lf 107759119400996) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16846315699) (lf 95668451049518)) (node (node (lf 14161436819) (lf 134153237332004) (lf 14161436819) (lf 14161436819)) (lf 16175079569) (lf 115457138689183988937637950) (lf 119859854639194)) (node (node (lf 2214830097) (lf 882786895388639240) (lf 2214830097) (lf 2214830097)) (lf 9224371956382669815962) (lf 3457327) (lf 138546787123224)) (node (node (lf 16443220147) (lf 8707664920497642422284) (lf 16443220147) (lf 16443220147)) (lf 7315693605) (lf 3252619) (lf 981897974504865856))) (node (node (node (lf 13355901063) (lf 882810539720867852) (lf 13355901063) (lf 13355901063)) (node (lf 7047028805) (lf 6936777505910978658346) (lf 7047028805) (lf 7047028805)) (lf 2056315) (lf 1008908582051905594)) (node (node (lf 3959660571) (lf 882803389875388466) (lf 3959660571) (lf 3959660571)) (lf 7852499029) (lf 8658034801) (lf 1008885487810838544)) (node (node (lf 1400995) (lf 1062942977795899400) (lf 1400995) (lf 1400995)) (lf 15101305051) (lf 3227973) (lf 1008923970718318616)) (node (node (lf 7010609527555859234970) (lf 846758097832935444) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 13282160193960349040712) (lf 783715955024183312) (lf 963880277192114248))) (node (node (node (lf 10537246859) (lf 860280997248581652) (lf 10537246859) (lf 10537246859)) (node (lf 1663173) (lf 882808888037507132) (lf 1663173) (lf 1663173)) (lf 68727329366077) (lf 138549404860480)) (node (node (lf 51131384569869) (lf 107759119622212) (lf 51131384569869) (lf 51131384569869)) (lf 6510272597) (lf 3178761) (lf 900799098364952592)) (node (node (lf 4093992997) (lf 129749620686856) (lf 4093992997) (lf 4093992997)) (lf 1827031) (lf 3490127) (lf 1080949679992602652)) (node (node (lf 16980091067) (lf 7748515297854340235284) (lf 16980091067) (lf 16980091067)) (lf 16980484325) (lf 102265520603160) (lf 1080977167783460942)))) (node (node (node (node (lf 1138823) (lf 1135039055815114836) (lf 1138823) (lf 1138823)) (node (lf 1630403) (lf 909820588183601188) (lf 1630403) (lf 1630403)) (lf 17248952557) (lf 927831143905607708)) (node (node (lf 1187981) (lf 107764957872164) (lf 1187981) (lf 1187981)) (node (lf 1695945) (lf 1098993765584797778) (lf 1695945) (lf 1695945)) (lf 9445872513900345131228) (lf 123156241842260)) (node (node (lf 1319067) (lf 666609712007053320) (lf 1319067) (lf 1319067)) (lf 12691900407449786155080) (lf 3178789) (lf 85769960259608)) (node (node (lf 1974447) (lf 882782497342275596) (lf 1974447) (lf 1974447)) (lf 1990891) (lf 3211625) (lf 102260219052090))) (node (node (node (lf 4630683653) (lf 107758515421192) (lf 4630683653) (lf 4630683653)) (node (lf 127008023060679) (lf 134148204068900) (lf 127008023060679) (lf 127008023060679)) (lf 68727597867093) (lf 107214061633582)) (node (node (lf 10182981044251920580612) (lf 107756703440934) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1089988771729391762) (lf 2105535) (lf 123158389522528)) (node (node (lf 4362346521) (lf 2550431752) (lf 4362346521) (lf 4362346521)) (lf 53332555816989) (lf 3391803) (lf 1080973869248479256)) (node (node (lf 2007189) (lf 9002857861673805905932) (lf 2007189) (lf 2007189)) (lf 16443613413) (lf 3391869) (lf 123151745450048))) (node (node (node (lf 9740205138888510980100) (lf 945860934504169484) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 13490512069) (lf 7748479281151949111338) (lf 13490512069) (lf 13490512069)) (lf 8255266875) (lf 109962102112320)) (node (node (lf 6107389979) (lf 909832140706365500) (lf 6107389979) (lf 6107389979)) (lf 7852433429) (lf 8657969217) (lf 702640711002193936)) (node (node (lf 10847144907794593103878) (lf 103361072824328) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14832853149) (lf 3162439) (lf 123153356161048)) (node (node (lf 9224227823600260169882) (lf 1062930883167944724) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040960235) (lf 900809545336029200) (lf 109959216529480))) (node (node (node (lf 1171471) (lf 882786897200971796) (lf 1171471) (lf 1171471)) (node (lf 15906463885) (lf 990895279094595644) (lf 15906463885) (lf 15906463885)) (lf 114852675792889672658419772) (lf 1008916280780783688)) (node (node (lf 86322065875085) (lf 1098986069003329604) (lf 86322065875085) (lf 86322065875085)) (lf 6510272585) (lf 3375377) (lf 1008885487811330064)) (node (node (lf 7315365931) (lf 6936642381429482881036) (lf 7315365931) (lf 7315365931)) (lf 17248821469) (lf 3211609) (lf 8265042150715703230492)) (node (node (lf 532543) (lf 9002893894868871446548) (lf 532543) (lf 532543)) (lf 7584211047) (lf 113260637044760) (lf 8265105228598277226574)))) (node (node (node (node (lf 1335435) (lf 9298167939321234718810) (lf 1335435) (lf 1335435)) (node (lf 11953940565910847266882) (lf 1062942977795899428) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 7852679219) (lf 1008895937198424092)) (node (node (lf 3422773267) (lf 111057050353700) (lf 3422773267) (lf 3422773267)) (lf 15101190345) (lf 9335178535360133824700) (lf 138549404860500)) (node (node (lf 1269911) (lf 801717702841434120) (lf 1269911) (lf 1269911)) (lf 67626206978123) (lf 3326245) (lf 1080966172666970136)) (node (node (lf 11289920813158002606098) (lf 6936741460621285212172) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1990819) (lf 3457393) (lf 9298086856935755857978))) (node (node (node (lf 13221666949) (lf 860268902083624972) (lf 13221666949) (lf 13221666949)) (node (lf 8486466157489704943750) (lf 882808885621522470) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16980549861) (lf 10939433014)) (node (node (lf 10537312389) (lf 860290894329774122) (lf 10537312389) (lf 10537312389)) (lf 7852433491) (lf 2023663) (lf 131954482544752)) (node (node (lf 6510092321) (lf 107756703219720) (lf 6510092321) (lf 6510092321)) (lf 68725987057749) (lf 3375425) (lf 1008919572671741976)) (node (node (lf 65424633258023) (lf 891789699013197836) (lf 65424633258023) (lf 65424633258023)) (lf 7047274567) (lf 3359103) (lf 123153356161088))) (node (node (node (lf 10403029131) (lf 105012756545548) (lf 10403029131) (lf 10403029131)) (node (lf 12175256455500754599946) (lf 8707746001783609655338) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16980599003) (lf 10939433024)) (node (node (lf 14698127515) (lf 1098981670956818492) (lf 14698127515) (lf 14698127515)) (lf 64327135043605) (lf 141304157569248) (lf 9297996761853464100880)) (node (node (lf 102816082649227) (lf 990899676335603720) (lf 102816082649227) (lf 102816082649227)) (lf 139103322218653) (lf 3293511) (lf 138546787581976)) (node (node (lf 68723839311931) (lf 945837291111497748) (lf 68723839311931) (lf 68723839311931)) (lf 16846250155) (lf 981874338628845584) (lf 8265123239698251857992))) (node (node (node (lf 3154239495) (lf 945837291984273428) (lf 3154239495) (lf 3154239495)) (node (lf 1941725) (lf 9003074060844199149628) (lf 1941725) (lf 1941725)) (lf 114852675792886373586534460) (lf 109964249989192)) (node (node (lf 121506572181645) (lf 1062960575552520266) (lf 121506572181645) (lf 121506572181645)) (lf 5839069209) (lf 3522833) (lf 8265123208911926280208)) (node (node (lf 7315169293) (lf 9002677717688710758412) (lf 7315169293) (lf 7315169293)) (lf 876645) (lf 3277149) (lf 8265069172313467502620)) (node (node (lf 1564859) (lf 990873288862040084) (lf 1564859) (lf 1564859)) (lf 7449731119) (lf 117660831105048) (lf 9298167932724164952142))))) (node (node (node (node (node (lf 155655) (lf 1008926169741606996) (lf 155655) (lf 155655)) (node (lf 11806492703664705601568) (lf 9003074038853966594068) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16040714415) (lf 13087211544)) (node (node (lf 1187857) (lf 1062954525352886292) (lf 1187857) (lf 1187857)) (node (lf 15906611341) (lf 9002956971651933814852) (lf 15906611341) (lf 15906611341)) (lf 141304224719085) (lf 1008919579315667022)) (node (node (lf 8117414155484147122316) (lf 1098993770618060882) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 8120868937) (lf 3391773) (lf 1080943083460100112)) (node (node (lf 61026049810471) (lf 882782497342259212) (lf 61026049810471) (lf 61026049810471)) (lf 1925349) (lf 3490145) (lf 8265123215508996046876))) (node (node (node (lf 1409359877) (lf 76972189384712) (lf 1409359877) (lf 1409359877)) (node (lf 13490495621) (lf 103361072824356) (lf 13490495621) (lf 13490495621)) (lf 16577880275) (lf 95668450885678)) (node (node (lf 14161191059) (lf 6980100132) (lf 14161191059) (lf 14161191059)) (lf 1974497) (lf 1007727) (lf 1008926174237950042)) (node (node (lf 8191210140627507527822) (lf 1098955282677071880) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 9224371956933029675210) (lf 3391789) (lf 123151745286168)) (node (node (lf 1466517) (lf 9002776796880513089548) (lf 1466517) (lf 1466517)) (lf 7047258149) (lf 3195253) (lf 109959216431168))) (node (node (node (lf 4764803079) (lf 860280996711710732) (lf 4764803079) (lf 4764803079)) (node (lf 7047028807) (lf 1098986069003108390) (lf 7047028807) (lf 7047028807)) (lf 16577781975) (lf 927843788759089210)) (node (node (lf 117657878806662) (lf 1098971775352168490) (lf 117657878806662) (lf 117657878806662)) (lf 46734814781461) (lf 8658067569) (lf 79169132363792)) (node (node (lf 303139) (lf 103358119854088) (lf 303139) (lf 303139)) (lf 12839366271999406669852) (lf 3547567) (lf 131948912214040)) (node (node (lf 138001394393259) (lf 9003074034455920082956) (lf 138001394393259) (lf 138001394393259)) (lf 135255904018630) (lf 123156241842243) (lf 8043708267617806041160))) (node (node (node (lf 1155085) (lf 1098955282677751820) (lf 1155085) (lf 1155085)) (node (lf 15772377291) (lf 882803390479368242) (lf 15772377291) (lf 15772377291)) (lf 2072701) (lf 131954482479168)) (node (node (lf 33537050976269) (lf 990899682979577924) (lf 33537050976269) (lf 33537050976269)) (lf 999917328870719638) (lf 3293443) (lf 1134986279256588304)) (node (node (lf 1053937981793255562) (lf 1062958370958917640) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 778319) (lf 3260747) (lf 9297996768450533867548)) (node (node (lf 8389140541) (lf 7231970434992514236436) (lf 8389140541) (lf 8389140541)) (lf 8389501029) (lf 107212852920344) (lf 1135017065582624840)))) (node (node (node (node (lf 1138821) (lf 123153356161108) (lf 1138821) (lf 1138821)) (node (lf 614467) (lf 801734195516096548) (lf 614467) (lf 614467)) (lf 1657395039200723048) (lf 837759151358033948)) (node (node (lf 1224996691971768328) (lf 105014769303588) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 13893198023) (lf 1098986069003403332) (lf 13893198023) (lf 13893198023)) (lf 139104664527037) (lf 1135020366734786638)) (node (node (lf 778273) (lf 129749620686943) (lf 778273) (lf 778273)) (lf 6510157849) (lf 3408159) (lf 85767544340504)) (node (node (lf 16040452267) (lf 1098955282677268492) (lf 16040452267) (lf 16040452267)) (lf 1925351) (lf 3260771) (lf 102258876825654))) (node (node (node (lf 2483134469) (lf 6375637000) (lf 2483134469) (lf 2483134469)) (node (lf 98530627489893313900199942) (lf 1062957271447273508) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16309182643) (lf 1008901984982138926)) (node (node (lf 1220629) (lf 134148203995172) (lf 1220629) (lf 1220629)) (lf 1080987069697294480) (lf 2105595) (lf 1135026963804553306)) (node (node (lf 4362346525) (lf 945837291111350280) (lf 4362346525) (lf 4362346525)) (lf 1810525) (lf 3506479) (lf 109956800512024)) (node (node (lf 16443138197) (lf 7231970430594467725324) (lf 16443138197) (lf 16443138197)) (lf 7852564549) (lf 3187075) (lf 1008919572671742016))) (node (node (node (lf 108861718642823) (lf 882782499154460684) (lf 108861718642823) (lf 108861718642823)) (node (lf 4899512329) (lf 7231970447087142141994) (lf 4899512329) (lf 4899512329)) (lf 8389615707) (lf 1080966176089964602)) (node (node (lf 6107144219) (lf 1062954527366152242) (lf 6107144219) (lf 6107144219)) (lf 6241820693) (lf 8658034785) (lf 1080943082922508304)) (node (node (lf 1466531) (lf 882803388063301640) (lf 1466531) (lf 1466531)) (lf 139103322218715) (lf 3260741) (lf 117655797940248)) (node (node (lf 9224227824150620029098) (lf 882786895388770324) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 13282196222757368004680) (lf 837759150552727568) (lf 981894675970031688))) (node (node (node (lf 10537279629) (lf 801722103908155412) (lf 10537279629) (lf 10537279629)) (node (lf 1810635) (lf 8707746011679214305340) (lf 1810635) (lf 1810635)) (lf 68727329235005) (lf 927851485340483656)) (node (node (lf 85837127663781805736280076) (lf 1062957277017636932) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 5839167561) (lf 3211529) (lf 8265069165716397735952)) (node (node (lf 2885984269) (lf 1099008059235991560) (lf 2885984269) (lf 2885984269)) (lf 1827023) (lf 3162451) (lf 85769960554524)) (node (node (lf 139100906021021) (lf 8117450179329202356244) (lf 139100906021021) (lf 139100906021021)) (lf 1135039063399416036) (lf 10939269144) (lf 113257751412814)))) (node (node (node (node (lf 1204359) (lf 138546787582036) (lf 1204359) (lf 1204359)) (node (lf 1663171) (lf 945849385739436068) (lf 1663171) (lf 1663171)) (lf 1974509) (lf 89620667334684)) (node (node (lf 1204243) (lf 107758515421220) (lf 1204243) (lf 1204243)) (node (lf 1843407) (lf 1098999263142936668) (lf 1843407) (lf 1843407)) (lf 9445872513900345131196) (lf 123158389325908)) (node (node (lf 1319063) (lf 76968229961736) (lf 1319063) (lf 1319063)) (lf 12691792315561036808216) (lf 3195173) (lf 1134992876326060056)) (node (node (lf 1974417) (lf 990868890009780236) (lf 1974417) (lf 1974417)) (lf 1925315) (lf 3309929) (lf 1080966172667019322))) (node (node (node (lf 4630814725) (lf 6980100104) (lf 4630814725) (lf 4630814725)) (node (lf 118210990497927) (lf 1099008059235991588) (lf 118210990497927) (lf 118210990497927)) (lf 13724918087124272316500) (lf 1135002774548742190)) (node (node (lf 10182981046450943836164) (lf 107764957872166) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1089990970752647314) (lf 2056439) (lf 1135030262339436640)) (node (node (lf 6509830169) (lf 93461307228168) (lf 6509830169) (lf 6509830169)) (lf 68725718605909) (lf 3473723) (lf 109959216431128)) (node (node (lf 16443220117) (lf 882782499758440460) (lf 16443220117) (lf 16443220117)) (lf 15906676933) (lf 3416479) (lf 8053751872))) (node (node (node (lf 9740205143286557491204) (lf 945832893937762316) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 13490503876) (lf 8117414162626811232298) (lf 13490503876) (lf 13490503876)) (lf 8255135803) (lf 109964249595968)) (node (node (lf 10537361555) (lf 105015977771068) (lf 10537361555) (lf 10537361555)) (lf 64327672045637) (lf 8657838145) (lf 702640712344371216)) (node (node (lf 10847144912192639614982) (lf 1062952873400696840) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 139103053766813) (lf 3211591) (lf 1135030259721961496)) (node (node (lf 1548349) (lf 1098959680723779604) (lf 1548349) (lf 1548349)) (lf 16846266603) (lf 927831143100301328) (lf 1135017065582329928))) (node (node (node (lf 3154255887) (lf 891794096455729172) (lf 3154255887) (lf 3154255887)) (node (lf 1810629) (lf 8707854098070271393852) (lf 1810629) (lf 1810629)) (lf 114852675792889672658288700) (lf 1080973872671359048)) (node (node (lf 103914386186381) (lf 1062958370959122502) (lf 103914386186381) (lf 103914386186381)) (lf 8120967255) (lf 3408145) (lf 1080943082922999824)) (node (node (lf 7315218445) (lf 7231790286609372577804) (lf 7315218445) (lf 7315218445)) (lf 15101304993) (lf 3277145) (lf 900805695434719260)) (node (node (lf 516155) (lf 8117513229723985657876) (lf 516155) (lf 516155)) (lf 7584211023) (lf 113262784528408) (lf 8265123242996786741326)))) (node (node (node (node (lf 1335443) (lf 1080987063925211232) (lf 1335443) (lf 1335443)) (node (lf 11953940559313576148996) (lf 1098971775351734308) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7718199347) (lf 1080953531236483100)) (node (node (lf 5570453523) (lf 115461539381284) (lf 5570453523) (lf 5570453523)) (lf 16174932113) (lf 9445872510601273245884) (lf 1008923977362178134)) (node (node (lf 1269903) (lf 846753699786227720) (lf 1269903) (lf 1269903)) (lf 51133398212635) (lf 3162407) (lf 102262634922008)) (node (node (lf 11289920815357025861650) (lf 7231889365801174908940) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 8929278100447367282850) (lf 3482023) (lf 1135009369000935482))) (node (node (node (lf 107762072780933) (lf 666609717040283660) (lf 107762072780933) (lf 107762072780933)) (node (lf 1646665) (lf 990895278289027110) (lf 1646665) (lf 1646665)) (lf 138554908754148) (lf 13086916662)) (node (node (lf 85771907383428) (lf 882810541734133802) (lf 85771907383428) (lf 85771907383428)) (lf 5704933397) (lf 2023615) (lf 1135039058432458864)) (node (node (lf 10805813393) (lf 120952453365768) (lf 10805813393) (lf 10805813393)) (lf 53332555767837) (lf 3408193) (lf 1080977167783411736)) (node (node (lf 65424633159703) (lf 990868890815528972) (lf 65424633159703) (lf 65424633159703)) (lf 7047274535) (lf 3383707) (lf 131949449314368))) (node (node (node (lf 11476770955) (lf 76972794044428) (lf 11476770955) (lf 11476770955)) (node (lf 12175328513094792527882) (lf 8707854088174666743850) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16980598971) (lf 119857706909760)) (node (node (lf 12550627467) (lf 891820484734795844) (lf 12550627467) (lf 12550627467)) (lf 7986667591) (lf 3162371) (lf 900799095143661584)) (node (node (lf 129205167055019) (lf 107759119400968) (lf 129205167055019) (lf 129205167055019)) (lf 16980353181) (lf 3342663) (lf 837755296893321244)) (node (node (lf 4094124061) (lf 1062930883167961108) (lf 4094124061) (lf 4094124061)) (lf 15772246187) (lf 1008895936393117712) (lf 981894677983346760))) (node (node (node (lf 5301985295) (lf 990896931314827284) (lf 5301985295) (lf 5301985295)) (node (lf 1810573) (lf 891820485338775620) (lf 1810573) (lf 1810573)) (lf 139105067245805) (lf 1135017068199903304)) (node (node (lf 121508719730829) (lf 1062960569982378058) (lf 121508719730829) (lf 121508719730829)) (lf 8120885273) (lf 3178773) (lf 9298140877041540218896)) (node (node (lf 7315365901) (lf 76968364376076) (lf 7315365901) (lf 7315365901)) (lf 942181) (lf 3318163) (lf 981870486714220572)) (node (node (lf 1564847) (lf 8707854076080038838292) (lf 1564847) (lf 1564847)) (lf 16040943823) (lf 119859854393368) (lf 1080977168320561230))))) (node (node (node (node (node (lf 155659) (lf 1080983764853276756) (lf 155659) (lf 155659)) (node (lf 1441222253865320480) (lf 93461307244580) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 1974385) (lf 138549404860440)) (node (node (lf 1224988445433233416) (lf 1062930883168428052) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1062970471896088716) (lf 990899677141106756) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 141304224653501) (lf 1080977171206242382)) (node (node (lf 8117414157133615890572) (lf 1062970465587028060) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 5704851481) (lf 3473693) (lf 1134986279257047056)) (node (node (lf 11142328850567594852366) (lf 990868890009763852) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1990885) (lf 3514795) (lf 9298140883638609985564))) (node (node (node (lf 2483101701) (lf 105013292728328) (lf 2483101701) (lf 2483101701)) (node (lf 1026930679425286276) (lf 1062952873400696868) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16577880243) (lf 900815593925050414)) (node (node (lf 12013723795) (lf 129755190755364) (lf 12013723795) (lf 12013723795)) (lf 1843345) (lf 1007711) (lf 1008926176385433690)) (node (node (lf 1318945) (lf 81366276538376) (lf 1318945) (lf 1318945)) (lf 9224371956933029675162) (lf 3359023) (lf 131948912050200)) (node (node (lf 2007219) (lf 6936777489418304241676) (lf 2007219) (lf 2007219)) (lf 7852630117) (lf 3277173) (lf 1135017065582231616))) (node (node (node (lf 4765048839) (lf 860285394758287372) (lf 4765048839) (lf 4765048839)) (node (lf 4899528713) (lf 1098993765584617510) (lf 4899528713) (lf 4899528713)) (lf 135805928259798) (lf 102265520816186)) (node (node (lf 1677893641) (lf 860290894866645042) (lf 1677893641) (lf 1677893641)) (lf 64327135158293) (lf 8658067553) (lf 927820693310210064)) (node (node (lf 319523) (lf 129749620146184) (lf 319523) (lf 319523)) (lf 12839492372788973043740) (lf 3178821) (lf 8053751832)) (node (node (lf 102816351084699) (lf 81366410887188) (lf 102816351084699) (lf 102816351084699)) (lf 66528037642341) (lf 89619861536784) (lf 8265069196502723313736))) (node (node (node (lf 1140957189) (lf 105013292859412) (lf 1140957189) (lf 1140957189)) (node (lf 129207314800843) (lf 1062947375842918450) (lf 129207314800843) (lf 129207314800843)) (lf 70926889492573) (lf 10939727936)) (node (node (lf 51129237020685) (lf 990899676537126980) (lf 51129237020685) (lf 51129237020685)) (lf 1108007568553951382) (lf 3326211) (lf 900799095949033488)) (node (node (lf 1053944578863022218) (lf 1098993765584617480) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1843423) (lf 3342667) (lf 900805692213428252)) (node (node (lf 68723839311901) (lf 846758100785922068) (lf 68723839311901) (lf 68723839311901)) (lf 16980484331) (lf 95668450738200) (lf 981897974504915022)))) (node (node (node (node (lf 1204357) (lf 1135030259721961556) (lf 1204357) (lf 1204357)) (node (lf 680003) (lf 846770192460890148) (lf 680003) (lf 680003)) (lf 1657395039200706664) (lf 89620667170844)) (node (node (lf 9731956877) (lf 105015306240036) (lf 9731956877) (lf 9731956877)) (node (lf 16040714439) (lf 1062958370959196230) (lf 16040714439) (lf 16040714439)) (lf 139104664395965) (lf 117660831105108)) (node (node (lf 221199) (lf 1099008064269221996) (lf 221199) (lf 221199)) (lf 8120967193) (lf 3473695) (lf 1008892084880637976)) (node (node (lf 1071961176664260750) (lf 765688905285812236) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1892547) (lf 3309923) (lf 131949449314358))) (node (node (node (lf 4630618117) (lf 105014769303560) (lf 4630618117) (lf 4630618117)) (node (lf 98531217821732469624815622) (lf 1062970465587003428) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2007157) (lf 1008913530592428078)) (node (node (lf 10182728842672787832836) (lf 105014769303590) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 102158438020455122562727954) (lf 2105591) (lf 1080987066810892384)) (node (node (lf 6509830173) (lf 1062930883167813640) (lf 6509830173) (lf 6509830173)) (lf 53332555817045) (lf 3162419) (lf 963880277192015896)) (node (node (lf 1548437) (lf 846753702739410956) (lf 1548437) (lf 1548437)) (lf 7852564517) (lf 3219847) (lf 1135020364117164096))) (node (node (node (lf 13745036271623) (lf 891789698409218060) (lf 13745036271623) (lf 13745036271623)) (node (lf 57729259970569) (lf 7305757423382114566186) (lf 57729259970569) (lf 57729259970569)) (lf 8389615675) (lf 102265521111098)) (node (node (lf 6107127827) (lf 882810542942093372) (lf 6107127827) (lf 6107127827)) (lf 7852433477) (lf 8658034753) (lf 79172890460176)) (node (node (lf 1315106069256880132) (lf 1062947375842476040) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 123709890977949) (lf 3293509) (lf 1080983764853276696)) (node (node (lf 9224227824150620029082) (lf 891794094777729044) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7315742795) (lf 89619861864464) (lf 1008916274136907848))) (node (node (node (lf 10537246853) (lf 860290892853379092) (lf 10537246853) (lf 10537246853)) (node (lf 1941707) (lf 9002893916859104002108) (lf 1941707) (lf 1941707)) (lf 68726792364093) (lf 109964249694280)) (node (node (lf 85837127663780156267462668) (lf 1062957271447494724) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 8120885333) (lf 3293449) (lf 927820696129224720)) (node (node (lf 7315218469) (lf 666609713080860684) (lf 7315218469) (lf 7315218469)) (lf 1843297) (lf 3227987) (lf 7600959364060951412764)) (node (node (lf 16980091037) (lf 882786897804951572) (lf 16980091037) (lf 16980091037)) (lf 1957999) (lf 13086752792) (lf 1135020364117213262)))) (node (node (node (node (lf 1335431) (lf 1008923972329013334) (lf 1335431) (lf 1335431)) (node (lf 1728707) (lf 990885382684229668) (lf 1728707) (lf 1728707)) (lf 2105585) (lf 963877533110681628)) (node (node (lf 3422724115) (lf 108858027065380) (lf 3422724115) (lf 3422724115)) (node (lf 1974479) (lf 1099008059235991656) (lf 1974479) (lf 1974479)) (lf 9445872513900345000124) (lf 131952334995540)) (node (node (lf 1319055) (lf 76968364179464) (lf 1319055) (lf 1319055)) (lf 1794139) (lf 3260709) (lf 102258876825624)) (node (node (lf 16107552912) (lf 1062926485121449996) (lf 16107552912) (lf 16107552912)) (lf 1925283) (lf 3285391) (lf 102262634971194))) (node (node (node (lf 10000375941) (lf 129755190755336) (lf 10000375941) (lf 10000375941)) (node (lf 127008023109831) (lf 846770192460890150) (lf 127008023109831) (lf 127008023109831)) (lf 13724936101522781798484) (lf 102265520603190)) (node (node (lf 10182981046451145187332) (lf 120959097602086) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 6241820755) (lf 2056431) (lf 1135030264486920288)) (node (node (lf 4362346513) (lf 97859890610184) (lf 4362346513) (lf 4362346513)) (lf 51133398294557) (lf 3506491) (lf 1135017065582231576)) (node (node (lf 134153036513428) (lf 8707745985290935238668) (lf 134153036513428) (lf 134153036513428)) (lf 16443547845) (lf 3473789) (lf 138546787287104))) (node (node (node (lf 5033271307) (lf 990896930777956364) (lf 5033271307) (lf 5033271307)) (node (lf 1663051) (lf 846770195413827626) (lf 1663051) (lf 1663051)) (lf 16980599027) (lf 113260637044800)) (node (node (lf 10537361547) (lf 1062954528037240892) (lf 10537361547) (lf 10537361547)) (lf 51132995510293) (lf 17249050849) (lf 9297861653864642740240)) (node (node (lf 1400875) (lf 891820483057057800) (lf 1400875) (lf 1400875)) (lf 16980386013) (lf 3227975) (lf 131949449314328)) (node (node (lf 4362575931) (lf 846758097832951828) (lf 4362575931) (lf 4362575931)) (lf 15906726059) (lf 89619862028304) (lf 8265105225299742343240))) (node (node (node (lf 5301739535) (lf 909808494965243924) (lf 5301739535) (lf 5301739535)) (node (lf 1941701) (lf 9003002003250161090620) (lf 1941701) (lf 1941701)) (lf 114852675792889672121417788) (lf 109959216431139)) (node (node (lf 88521223348365) (lf 990902975072010314) (lf 88521223348365) (lf 88521223348365)) (lf 6510272537) (lf 3457297) (lf 79172890951696)) (node (node (lf 4093943821) (lf 666609717644263436) (lf 4093943821) (lf 4093943821)) (lf 17248821409) (lf 3178845) (lf 9298059818845317169180)) (node (node (lf 516151) (lf 945837292588253204) (lf 516151) (lf 516151)) (lf 7584210991) (lf 13086916632) (lf 8855419053356566134862)))) (node (node (node (node (lf 7158066364012550996100) (lf 1135030259722158176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97926681115941660810297348) (lf 97863514603556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577896691) (lf 107212853674012)) (node (node (lf 10134659219) (lf 120959097602084) (lf 10134659219) (lf 10134659219)) (lf 1843401) (lf 1056891) (lf 1080981571400237142)) (node (node (lf 1564827) (lf 882782497342062600) (lf 1564827) (lf 1564827)) (lf 121510733439179) (lf 3211559) (lf 1135009369000722456)) (node (node (lf 12550824083) (lf 7305676342096147333132) (lf 12550824083) (lf 12550824083)) (lf 7315726437) (lf 3506545) (lf 1135009369001230394))) (node (node (node (lf 1006706695) (lf 105012755988492) (lf 1006706695) (lf 1006706695)) (node (lf 4899528773) (lf 1062952873400696870) (lf 4899528773) (lf 4899528773)) (lf 2023543) (lf 123156241842230)) (node (node (lf 3691192343) (lf 882798991828877354) (lf 3691192343) (lf 3691192343)) (lf 51132995625029) (lf 1958079) (lf 138549404860536)) (node (node (lf 15100813469) (lf 6979616776) (lf 15100813469) (lf 15100813469)) (lf 68725987057693) (lf 3473729) (lf 113257751363608)) (node (node (lf 33539064487979) (lf 8707854071681992327180) (lf 33539064487979) (lf 33539064487979)) (lf 6912794663) (lf 3506559) (lf 138546787582016))) (node (node (node (lf 11476787339) (lf 1062954524816015372) (lf 11476787339) (lf 11476787339)) (node (lf 12175328519691862294538) (lf 1062942977796407338) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16846315739) (lf 123156241842240)) (node (node (lf 14698373275) (lf 909834883244310596) (lf 14698373275) (lf 14698373275)) (lf 135804116164807) (lf 3187075) (lf 79170474868752)) (node (node (lf 129204361715851) (lf 1062957271447273480) (lf 129204361715851) (lf 129204361715851)) (lf 794719) (lf 3162443) (lf 837755298235498524)) (node (node (lf 8389107771) (lf 1098959680723795988) (lf 8389107771) (lf 8389107771)) (lf 1941613) (lf 1080953530431176720) (lf 1008916275747618888))) (node (node (node (lf 11745222795) (lf 990873288258060308) (lf 11745222795) (lf 11745222795)) (node (lf 1941645) (lf 8707755023276515573828) (lf 1941645) (lf 1941645)) (lf 139105067245757) (lf 113260637093966)) (node (node (lf 8117288054694580748428) (lf 1098989367538212938) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 6510256201) (lf 3277077) (lf 8855446040869469945872)) (node (node (lf 1351139265865924644) (lf 765688905285795852) (lf 1351139265865924644) (lf 1351139265865924644)) (lf 942183) (lf 3375457) (lf 1008892084881096732)) (node (node (lf 1441187619047702560) (lf 9003001981259928535060) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 16040943791) (lf 123158389325848) (lf 1135020364117508174))))))
set_option maxRecDepth 524288 in
private def p15425 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x70459dc5330a792cae595821c95872b0c0c34b3982762ab20e7c0d9039d2c6e2c58b1a957b04ac27c850915792c2e03b812b154b2c2c5528088963f134409c8b1e89cf139c0444b378086055259ac3db02cd2cce0978b0a963b113423b45bb898e16ea279c3f509e613e42b4859f16392cc6262812b07c613ee03484fa8a17142c07645b580860ef42da4b2f806e01c2596c4e10a212cae1e68b2989c21522593c1e3164b081407685090a812c8e03b808896432bd410f4b1f87ea01dc27d4b0781962c1a293c5270815035606a80d7003d2c1e0f08b06963b0a2c122840c89cf13dc2734b1b8b32102a58cc4af096a126258bc4d708ba1262221c44309810a261fd8288884f109c2604b1587f6061a589c3cd09c21452588c45b069a1262587c1e7040516f62de8088961b01d40444b0b867e131c1154b0981962c1e22781c082c70f5c0b14b0589922c0e10284771603165c29e4aff82b20702250c0db09412bf609d8aa095f70fdc5684af984ae0a22568c4d315a12bde0a78af58a361542579cac109e52bc603e828a95df01dc145824908192bae03a8adf840a2acc0444ad1957216e62d0840a8a1b1414286450b8a1616e2566c0d308aa0702563c0ed0a0e02222ddc5bb04552af655e80ec958b2acc1024abb81b60ca2250c2630651103e06f84630651102620784a108112ae60968ab789a60812559c4f90a812ab626a8204954313541028ab904552a162cd840c8b43150c2d045c1845616fe2c2859e8b7b15a4279418987f60622283c4f70a0d16ee23b85970b0116d6272850e8b6704442c644fb8112102c27d85a08b5f01dc04540dd829a03722d6c249155916ae15d8a848b4f0094563459d874e2aca2c3c3af156115f60f98aba8ad700a4568454583f22b7a101c1f304050dc61048acc856308245624145828a2ada103c1f3040d061e0fc818684c30834130425d826e2a82115c35f06e1082e105822a82ab051c0aa4153828e054a0c4c1f903110676106825c829f05140a7414982920672100c1f3040107fe0f981fe843b082410e421b8412086a110c209044108b6105822c841f083c158428986ca0a222a1c5450a8513ee2a284fa8223161c08845098b0e142229cc5870ad513e62c384f8801314e4004451b8a72146a278c53909e113962be84e48b3716742cd452b8b3a14aa2cbc5b50b6514ce2da85328a4b16d4292458b8b7a162a2b4c5bd0ad114c62de85308b1f165c2d3457b8b2e15ea2bac5970ae915e62d585788ac716ac2b145738b5e15ca26ec5ad09b915b62d6856c89571704255458d8b7e12aa2c5c5bb09550e062c683808b13162c1c045118b120e02287c58f07010446288811089cf143c088400989ce0022272c4e50011137626e8008838307d40e0428b86ca0a2a12dc20d04b5097e106825e84b3083412c42af841e0aba4fac2d113e92b960a58aee959307ec57541cf83f6073a557c21715c90db609c8ac8820f1354083436984122aba117c20b045d063e0fe818e85230db41484161829605820b2c14b02c9058e0a58162864b0da41924269842a09a20e9c1fb03a507360fd81cc839707ec0e541678296059a174c36b05d10b9e1b582e6834305340d04169829605a211dc213047508e61098238856b085c15a42e386d60b8a172c36b05c90de61b3837886570da4195432786d20c9a194c36906512b6e0a58ada8a1b143408849df8066087a4edc9db13bd2bbe0c5805f02c92bb628085a89483020403f801e843f082410f42bb85760b4c16789ea8567085c15949db95da276c16d8a4095db0b1c16189d895070b6c1638a828a1715142854aeb88ba0732574c30906020bbc3a54a8593e60af45424ae3895e12d424942b3885a0aca523cae30eda075c3b149df93be291c1628a44856702ac159471d8e52075c38e4ae7806e148a572c0a5056903760d0801f02b603740e8419b8292066a571c1dd03c61e5a570c217014a0aca0e7c45d039d2ab61dd8045079a01542cac59509df15f42774527955a149a56fc075031107460fd81d095bb03640814adb87ba018c0b34ad987460f3256bc40307fe0e7256ac3110fad2b4e17e82f705f61f7a389c71300d21b3a568c24f0746087a567c02f159b0ea4110454f8afa153a280c57d0a012b2e1fb81f900ea061a101c4c904052b261af84d106e12b1e06382d3016514be2d6852e89db13b42a4410783e6041a562c02904392b0e29d8ac18b7a149a282c5b50a092afe22c845707392af6087808895770d7c09d810706e22ae62a085858b0e1612083c13b040d04160828113020d2ade1d2814e845f0efc023822e956b014c28a84ed8b5e13b2559c46905b210da558c46b086d157e2af85ad0a8d2abe1d6803305b608822b8c51709ff165c27f452380ba01c228ec5710a3912760b98a168937126c256849c89d313a4291455b8afa156a556c5bd0b31154e2d6855e89bf137c2a945718b5a1642271c4e30ae1164e1e684e189c2164a2aac4e10aa92aae2b185ab0add089e10882268a3f16bc28f4aa98b5a1472553c3bd07992a962c184f78b3a13da551c0c10186007a550c07501152a7e29885bd0b6108160f98204953b0c0c18082eb0e992a6e08a811b02052a6608b811d020527d615c82c913e900ae0158a990046009c4b74a998056249c01689128057009401580311229) (q (ReplayFast.packedGroup 6 0x6541f64799867e20123c9c18f032d1df612782b08b4b0f5c0b345938b2616920a4c31902911d961eb83b3091a1d7e20a83ec87bb0c3c40042698abe0dc2031c06307ba09a221bcb0108e502ce0598aed086d1d7603e8b148b530c542b9c5730a91168e03e83fb1585161e103852f950a14fa1adc4d706b62d2227fc78306621df227ec46301be0742236c4c9089a2c0a1e5cb29079511ae1d08b688777011c0a9438582da252a1b4c3bd0086054a0cec057079e06720dac02d004e247a0d4c1a9036a212218fc31f155d066e01a83b10441028e1d88035029d016604a8059070a028a05ac3af0836053c0cd852f0a25028e42580a3119221c404b846b06d20eec01883af01690da643881fb05a60b34478836911c911ae20d83bb836223c21c2c059012a0e1441d82d1077606c443143bb8146211c04b83b1006a106c05ac0b5029d0e1645882c911620b4443e8b6d059e22221bec12d16490da607e8b6a816b07ec28c85170a02163c05a8b61086d09ce1d88900837f2d5405a4149813a10741574059812a028c0a488cf109200d41d8814f0a32153c02c88d706e20b44437405990de00d41d888c7012e053c289883111c222ec1048491028e010c26e805904e6234a0a4c095029206a60b58179108a058c42f4149812a05240d4817911d906a6470887882d3031c02a414991620b440b58b5f10d502560518893107e06a4447837d10ce05a40d988ab059e0eb401b8891097207ec25981bf029202541b480bd01f6125c3ce436983f611b444f80fb0ebe079c3c94149837e106c0a4852f0b4610dc232846d113e03ec1b4437d9122223c05681b7070a0384019809705a202d427e84ff0a5e15345af888d037e05241be821f049a20aa1c2c891070a0b5c1dd889e87a3133c10343bb96be22340df817306d2122c4534385912207ec5af888d037e1d7c0f1879286d307ec1b4876503ca1d721b4c1fb03c607a43cc41a98146224c447836903f606bc0d888671156025c019841b035216a428080b501c20e140f841a9875a00cc0fd843708ca07c407081a901690e16455841b075a00cc232843716de16a21b4c1af0362219c16d88aa850b0e140d5c393087906a627f854d0441028e1dd883f014622ac0d58b5111222d7c4468173114d028e1dd883f014605a65af888c81470eec4498587107e05a4051886703f6068404a8b65113a0b0c20c8853050a229c45e81a3112105a65b2889d058610641c98169111a0da445381a9050b0a14139889f113201641e88319055e2aac12f41a986d2229c5b2889d058610640018b7510ce06a4448846b0a9a163c21b846d050a227a235c89d058608821b4c39302d222341b48867035205cc448436996ca2274161841906d216a421b846503f611ac234889116e2227a429c3690b51161e1dd8587075a224a2c3c3bb034e22aa1ddc3bb07620ebc1d5884b11e223b40d588e116b90eee47488530b0e220416883ba86d3153c1b448e98b0e23a245ec2c708322ac2429c0a3072606a4429884b119e05a443cc16b117905a60fd81fd02d1214e5b281ad10a60eee01a83ba90a70b3c15c8904904f010c02a4587834a161c5b2885310f220ec41382bf04fa21f2413c0350412209c57a856a920300d40a285190a9e2402429c8530b0d2406125821e90a700d40a285190a9e08245b2890110a60b142b58822920300d40a285190a9e2d945bd822105ae09f44804b7b8a32153c16282208b0f212c2c38145006221c45af81a916b9161e425858716f523860fd81fd07ae05a22c3c5170b1e161c0d388f08b0f2d944708419034606944678871058e161a5c0c08516a52dfe425816d11792bd657a814496fb22f40b78b7b84fe23b25bcc05703392dde0a78af504392dd604b8099111e2d9444e4b7396e60e941d1889296e723a41d888a296bb22f40b588ce814707ec05181a0965b011402a4b219642053a0b4c05d02d122de20388b696272cb41e648b9804e009443348b5812e210c57685a690870e84421488b874a2c4c0a2484388362da2248c88b16ba210c24888b502f609dc45c4b5d892209e445a4b5183fa105445bc093032d124624888b70592222c458c03507620eee57b822084170eec10548af80b20f4412f4491911607ec5ae8b51116222bc0b7816d1172210c2488b7181fa07c25b7c54f04412db607e81fb16d7123c0f84b6988920b4c21a4b6181c22d825a8c88b16be058c5a84b67884610f25b2c1fb16c702ac21681a096c311940f84b5d911605e40b58b5c96bf07ec0fe8b5896bb22e4457816383f607f40b14b5b849608725acc05d02c12d5e01880b316ab15c40a74b5383fa065a5a8c8b902f6210a56fc4d3085704dc56f44278856109a5a7c44f08ed0a2625782e8827b01f4144410380da04f40814b4d9566081a5a5c4c7066208aa5a4c13f06f12c8e09c8b22961307a40ac8b08968b10bc0db4ad58762087a569c339066e203a400c2fd061220023a5cad30ea61cc417c874a95a72b4c56a881696832d043a382ff0e692b765a2830d15b92d1e1fa858a8b7711342dd4b45968a1f64187872e968b0bd417b873495bb0c2c179874c81af040c56e80d702cd2d0e18683030fa52d0618583010e59099606d826506512ab609d853b15592cfe0eb8b3d82b22b3222ac1c116760812069c13b02b2075c22a80d3155a) (ReplayFast.packedGroup 6 0xdf21b6c5bf06d9268e0b0805f164906a60d4883e91db262c0b589a29127052c0c7484b912623b44258b5f16f923b6449806502f62dfc0b188ec96db04cc09b86ca96d7024c5974add89920f8c56e80b0855f10641574b698fd20c243fc443d8a960d12210c3b70879099e22f839d04ce0ca2193c42108460c9a230c36106be201222fc45f08c20e725b0c03b044d2c860068b2096bb0d941af87e880030d941b0800096b715942bd834496ab15541054b4d805e2cd42af821c882310442604577968615dc1a1425b86c20d7c1a983590fb500062ab84df0ac6151c12d800104392cd61b2836116690d0e1b0835f08d20d0a5a1c36506c20f3c12c420b86ca0d8c1054b418aea0c5259ac05704b52ca60738344964f096c2bbc5530aed08b6022822c84bf0f3c12f4429888a0ba20e2c1c516691096214842509812a7e54f81c0883f108420f84c0962b04ac0f4806901d92bc609b820583ca081227dc12b09f5062603e818895bb12942394383826e2d3404542e3817601bc08240c187060e1c17180c1056a005411c4ac5878613021dac3b5044d2ae609b8204956f04dc26988c904091cb6265872c8ae300c40a78571015d06ae1d981ab07d90e46267842a858b0b1454640178722005a558c3e314bf0fd45694959958a0232474c07715bd234e1c1838d07d916e60b98a2481e304ac0f4806901e111560eb815909a60fdc2dc81870216043c22a45b98a522b04299853b0382042455b40b78eba04f429c852c8163134c2dc8200800702dc00180b0902f0094474480d87462ac23a3c3b112b11cd626587348e830fec578435588b60d52132c46104c9073e0f681ce851f0a3c46943dd902e0f743a3880c87bb0f743a047618b561d824cec99d02f605d4508499d933a05bc4c245ab92fe16aa4fcca3114be27024bfc17d02e605e44bf45ab8af2260c0b7899a8af305ec56e42bb8b560aec16882b913f1152e2bc854a908f0ec44234a9392fa05c45034a03962a2ae2162ca93058a280a58ac16b02ee267257ac12d0b41170626885c1081516862d087ca95d705dc4d14add82ea05f45074ab5956a05d40bd893495a72adc2d0c5a103cd2ae650881711309259e0bb816b131d24660b58918837f0b140df495987520e8c518492d874a0eac1d88a8a858f0b1c495892d058624c2163c2c705b60b144b342c792c20b1c4ac47bb83b21eea55ac91902de245252fc16d14bd0e16491838512812a160218a5b804e2ad40a749bb945a296c0b58a6c815710b40554953806224aa401c3ab029d1f664aa8a79144e29b40148af50ef914be269852f15711eee065837c8ec71eec58a87628f9b26bc0bd8a248ec326c452c816d144d1d4e0f181d70ec11d0e0ac875c8e5b0f2420642ef81ea0bbc39687d305e21f62398c3b115d502f656980bd0e621d0c18287528f97134c10347638ec61c922dfc5bf08111ee64da824313751d8e18087228e8f200c17b87468e9b0ef444547418e821d0a0f3c4d3081505560aa81db03ce1d8a0aac78b03b21e7a023c04702a911c62cb8470815702ac15a434d869a124a05ecad3150a0c4418487ce814b029405e4735899a133c3dc472f8e5e092c12889508e5f29ac12689528e5b0c2417e87ca85df1cb439782ef0e6903d607a82fb06220c1c40140f581ea1d1c176874c8e970ccc19e87cc87b32b743a54049809208e20b2c3d902c92c9603081248e830bd43a04a85950a203418387de9643006405e4b15861e0c243d94aed8296053432e8aed0c85100629c8540802f005c11c43fd88020ff2587c03701790b8e17382e3018608e2581c21704260b8a23ac1db089e10ce219847496030d4419440c185d203041714abb80be05921aac3551575156e2ad83ba951f2a3c3f1830710212a3e18883090fa1030606082b48b4f009c01689228a1725ac5458243151d0eee1df83ba81e303342858b1c81df03bc08480f085f3025c2d340f585f20c143a0405b80b603d2577c35109252ba6574875710220c0c40e47bb8e521eec18187b495db037c0e94aeb808613b2574cae90ea20c043a24ae9861e0c244054ad3950a2d022d9c9ef0d86280a220c441017e16ca07ac0f500e1156e290855b045d2b3e12184ec94ff009449d42498492093c53f4ac3803201c2276c02900a613b415843cb8a9e1df215fc3cb0439052615f8148956300bc5ad45bb866216ea557c13715d5205e574881690fb0ccc43e4871876621c2550c02f04412a761998ad2950b0c3c5a149fb82722a82429c3b110a524160f18ab8836b00d40da426586a60992480c12d161d12861a984a084130824567456b841215aa478c0d903a51df61d1877c91d30934168821e864f036c19348e58236045407f48e186a60ad2469c3c1047112fe25f84bb06d6030c17488cf80920492361c2d505b627ea2fdc097037d17e62fc85fb073915be096813702661b0a0a4c31902920d1c2bc856e902f2a743a98a9d05e2205a464c3f500ee150429f84f90a72166c577808a87fb0ff41ce48c7825e1354593457d89aa15f245ec3e3098a102a145c07707ea0a2a444c05d02cd220625884b7092521f6066812f01d906fe01881be89ff13fc3bf4879804e0512438c48d07d921be018814e89d72aa4275486b806a2c820a9c043079a14740a94853806a0872423c03516ed200601c82268f3b))) (q (q (ReplayFast.packedGroup 6 0x25fc220865106ba09e450b8a110592191a033c3f5027613440a580670b420f840be817b02ea2ce450385410a7e13e429c859b0b5e0a2c206855b05ea0bdc2d6450d8bda0c0c32d44d38552064c30083030d2d10fe06f84410bb6075457e8333066217240e785e287070e0c11544278676175a1cac4c915e10e4657e833d0d2d0e3e19e85d683b3173c2e681d90b910e0e19d865a866f2bf419d86968657198c26a86bd0c9a0e2c1cb83ed029607c430e8761067e0e3a178c14d029623c20f3c2f10d4a079c30d42f185e21864197861485e30ccc19e869083cf0cdc34940878552064404341338266187435e85bf0d5104ce26983e30c421ab4066837c810f0aa40c9829f072204cc17682f1010e1a1c331860100ee014419586b8810f0bb40a583950cae17cc09b84d30f960144043853f070601942cd8073156a224c1f781e6872b0fd417585ed026201442d784f90b3e22f41ad866a85d704dc26982ea85e30aa40c9829f072204cc176814b0cda19d4329807707ea04dc2d087cb07c6150433e84f9011207bc2bc413385da17542ef85d30b8e173c09983f505e20f242f0439185520bb414f801703260e2c00d8011044e01c427983910cda174c3088675087e194a1c8c3910baa1a1c32b86130d12134c03483c90f72109a1c8c3910bbe173c2e485e107ea0f24297439182960e44331860f0cce0fd4096806907920e544d0816f13110e4603b8ab70c3a1ae4034839089e7075422084cd0c1e077432144cd83ae078c306447b826e1f2a23cc66b03be190a238c1d70c89118e33181d70c9911060a6814b0396073408e84b711250e5603b8a5f0c1e199c26584fa870b04dc52f42ff826e2b7c0398ad307de224a176c083080a224a154c2ff072a182c1c2862505520a9414b85cb0c5a18a403484d505d90bfe220862708c6172c15382ff0c59118e042819688830e5430583850c4a0a8431882a30526172c314843f80d223a217fc2ff0c550e561ca81ef087e18b431583030bcd10fe31a843f070a189415282950c622ac4314443f8c4a04cc2f34395887e0e541ef83850c4a10543188299054e18a431683f502762b4a21fc39507a310540cb43bf812601c21ccc19500e10e561c2814b0ec222dc0a583850ec201943128631032a172c152862d1672150427c8b23052e18a21c2c62503ae079431183850c690e3e03287ba87130a7c11342f3898a195206fc0df05e50e160a6814b03d62b22195c4cf07050c2e23d849f08f1021e0998087040d0bee19b8341067a206a179c14d0296118c0e9412d825a04ac2e742f189a6161a175c8c90f95085e1d6821e842b2ad41c24213896e125a108c0750a1a2c52084c109153d04864b38a92823711c42c0407d80fa048410a807d8426085c08d82e5022a01f458184af06f2084215ec9f513da0af4540411b87320e241ca838f02360bac2fc42b7856e27aa08dc11b0c810bb603b842a85d71a84184868e842b0c0c3324121964a17da03ec12100fa084610882150ce50846108821304a901f603e82110426095417982eb0cdd08565178694824301f408dc29f023617c417685f682370bc417d866e80fb176403e811b09e6187a08dc11b024217942ff412186121a2a08dc6b30c7a181203ec213160612ec10a821705ca0484148811b096a0cac2f481f7087e19a430b830b099a17d415085ef00fa1acc35586c10d760efc1af844d0b1a16142ac407d8252084c10a829103ee0c3c35386850d621adc1b080cd07ea1134220858b00fa14ec1e8862e8beb19cc187867a899b17fc30285fd0bea198430485f1099a113415085590c062d1c2bf46178d020a7c30b85f68d030a7c30b86808cd30d5c33485ff0bca1812334c6690d172c9434a46818cde0c4434c466586021812185c30b061a0c44359430b8bfe0c2c30246178c2e0c24183867a8c2f181418285f08bb3199434e85d906b2185a2ecc6650d3a0a9434f8357054e0a5435185d90d0201dc1fa8b308ccb1a3c1cc8389072a0e3c18185f88c83190434a82f70bed190617582f10bfd187e1ac861e8c7b0c0c59245e5860217da279c4f306b21792279c3090cc90f461e884f28bd317a432083090c7919a6184830306ae1aca332c311053e19ba319c0d90395083e1b18361041d0986004856704c10ac61d482b0877f0fdc1fa868b16de18ca023c3bf008d13ce0c884f28cc30d942fa45078a0e21f232ac3e3169d17be2f786b309a21aea2f7c4cb099a1ac22e8c91d12322452279c1930ba213cc32a86690cc20c3c2f74655853e195402885ee8cb3135c1ab837889e719942e884f309a21cb433044f38ba219945b7865900ee0844109872d0cc204e404584f304aa1952396cb6f0cb20fd403b8b7101160a7c27c86550b3e1cb43344b71826217ba5b7c40504260854041829094bb046c08a8100945f0bfc18385fe893b127453a8a5502de288a24eca5d093a28ba52ec16b02f229725a0cb2315e61d7226cc4d916912c96187869887ab0c2c17f87b483b7076c5a743d387a60f5426046d783c61b5a496c42305691d1e4968747145a0e7c515495993e60b2c4f642bf87460ef415f486b876221aa2acc12f066608aa212c4250569110e5a08558884f04dc0f1806912b1021e559808684770dac221410b884e0682046c2e10475021e043810b011916fe26480cd0672) (ReplayFast.packedGroup 6 0x6c00880710159026e0a6814b00e62b2404d84cd0c1d026e04d814d029601cc56480670306006c00880d103b201c43b083e9032d034615380788137026c042814b003600440688071082a1d82077c4d716210346033808500f5026e0ee814d029601cc564809a80f301e40a6814b00e62b24033801b00220564306864b01a203bc0b6816f021201c42e68761132201d40c284150c9a134427d4109832a05340a58073159218340a6814b00e62b243218067029a052c0398ac915f61932077c0d100ce056400d8011141206141df814d029601cc564860d0b561d841f4864d15a2190a068c14d029601cc564806702b2026e30681e30c85021e033807b8306065a03cc14d029601cc564806700f2192c32184cd010e2ce429d8ac10eba0a64322407981de077404d8067032a042432f85c50d5e24141fb84550a76114c2288ac1030e01ec03c80d08213024c0a5819500ce16ac084866307ee134414c86570a4e1d72084c14b03ba16ac09780cb167214ec29881c1094a0a640338b390a762b043ae819515a61a1a077c09b0c3603bc0eb860e81df052c03381950c3a28dc1fb85c30c1e252459c8455008614ec229845101a22b0403c818681a3052c507814d149628dc0a18a5712920ef41d280270a1e1444272851f03322cda04dc01b002201c4043809b0c1d02d60a58aeb143502b6039814b07d21d8204dc14b03ba06fc4cd40878022006c038814d029601cc5648067030613341e8876080e7019c0a6801b0286052c00881bd05ea04b403980ad01de01c42d58193026604240c8831709920bb40ac8087089e14ec29e8a4b141e266c56085310b2e00b43ae8b09038211cc2e18613021e026c06880b504c6061c0a88a5107f209820c9c0ef0022006c056807105ea06f4033814b032605644cd81b90c1e06fe03485ce8373019c0ac82ed0a762b04298875d16120a543094193815a01cc0968193037903be0568073025a06f403380ef055606e40ac8193832618320dcc38b072e0fb4056812d05ea06f40a58a5907c6193430e8663160e2cec48040ef815a01cc09681bd00ce06440ac819501dd0646306833f0c950426307833f0cbd03be056812d05ea06f41c5839702960fb452c83e306561aba056c38b072e1d7c0a582f500ce02b40ac8073037a060c3b08a5900ca01b4233819705420a5c13c801714ae293452782410ca62abc2e940ad825a06f4039838b072e03bc05683ec81df019c09681bd00e60bd40c1814b0ec201b40cb80ad854a192c19d864680e704b417a81bd015a190c03983e30c9a0a9457e864a80e704b4056864300e60bd40de838b072e03bc3af8a7481df0d641a9864b0c9204ec23640ad80e60bd4033814b02b22954056827b14b102b60a582f500ce0564507814d149603840de839b003a16ac1f280fb13c2025c14088e1149a06fc5294073825a0bd40de80670036052c00880730c1e18340ac844f08aa187405683990b5502b622784c903b604245824073825a0bd40de806700e6190c0ac80cb032101ce09682f5037a019c0a589010a8214ec2848ac10a622c240dc807302ea16ac0b780ef14460a0432382d1144101ce03381bd120214ec560853d0a622c240dc85970a82142409682f5053a084403980ac853b0bd40de8a2302da02b2108c2f507160e5c0a5819507da1d8414087d8837304b417a806707160e5c0a5875d0c8a06e452c829707d906e609681bd0036052c00883e30b56193414e807083232c2429b85350a62142429585b1162a0bcc2e78663053a1d7432b412d842205340a581cb01b2037c0de812d054e04ce0dc833f032104b60a6814b039603641548065042204b40de84c90192073422580df05ea0df417f819502650bfe582813b054e186a154c2ff042305340a581cb01b20bd41c5801b072e0044038875f0ec106e630c83310c35064619c86a4825b05340a581cb0192036406f82f5037a019c0fc801b0022197431c860f06c20ce40c885cf00e204b40348211132206e44d34191829a052c0e580d90c1e06f406f865d06720d8431c81cd08960bd417f827f03220bd40de814b055229641f181950cc50aa603382f5037a07e40a68185032a198c26283e308ee298c15485b085ff0bd41c5839702961e743b042f5837a05340a581e503d211e4319860e837b181c35f83090d35044629d8ac10a8207e403a81370a8a06f408842ed89922ae448085c8855306ec2c540ad829a03bc18580ad1689064e1a08646832328dc504816f147d021e033814b02b2077c51b40738c1a01a42e64067810e019c32f82a903260aa40c8808700ce1abc15482ed0d060fd4039814b0bba04dc4748ad300d20f8c2bc861b03de1ad2039c067010e0aa40ea84410c96075c32f406785520644286813b09a60aa4176808703260ab411e80670baa0fd403985cd03ae2bf456983e307c2178c17a85db05fe0e3c2e442ff829603841aa827104d6267416483470a96086a17ac32f0bad01ce154814d087d019e03382ff05520bb41f1868d07be0bd457e832d09a210340398893096212dc44081b10931103615482ed029610ac034857903de184a17fc2a900ce0bd457e832d05da04ec0a58ad305fe0fbc0328069031e184c08e8117153206bc07f42f585da0754220847080cf08f4154814b00ce23a458f81d503ae0794279817302f2)) (q (ReplayFast.packedGroup 6 0x22ea185c03312dd08ce222823285e70bcc0bc82f302de295a176c2ed12810c0e197878685db0bb44a5407380e6282a17fc035057d0bde0b7817b13410bd617a893502e624e217ac16f02f22522179c5b914310bc63b088ed02e205dc50d42ed82d6255216fc98902ea2862130c03b0769031606281f083a70a744ff418784c2061a062c1a303a5004e00980c48557120c155423b8476111405640f1898603c2119c23307890b76275805481a7034c19783310df104d609a86c4851f059c1c6828e855f28044f8824f125d0aae244816881fb03f429142a98dee0c3c379429d85a20b4c1668a88847304b411c41a182ce0e4c0d0428f8726111a062c0190189099e0e180610b4909860e18124849307a439541dd8ed607743ca42418a1609244af824112c9097e3e7874b0ee1097636c81df0dc9095e03882548293106c22481488487251406389d68423090c10841f984ae07e43b3425783ca078c3bb422f845e07940f187828487079436b422f8f6e07a43b442118da607a437241f983d21e9a048ca25049e24e2047c091011e04920f3c1e713160e7c4c441e7874a0eac4e041db81a2124a0ecc3af10dd0706016814e837f15d4189412182420ca2003c3a7079e083418c84190b120e042b184e3000d06f627e80aa83770b7c190832302d2037c147401b8036063a0dcc3a114b506661d08aa683270eb44ef414b80c2049206fc0df029504b606f812c816f037c05b419181be0f4a0c4c0df0849061e06f89a28217037c085418581be107a0b4c0df0981049606f812482b3130c21941498742164c21a4143804e222a09ec027104d04be00c8166800f097c00382ae822309dc24c40df86ce0dac1ee40d38de20cec37e40cf89de04ca05bc4130821022e4e2816d14c1021e18483030ff100260048297010d01ee0348aa4808f116c577404582ea28d2004c0670012101c03d400980ce011c03a8045001206140b4801103aa033c09c80b70c26183c59c854109f214e404587410542091c30840b7827200440ea8067016e01a458684f70b0614fc5998b390cd6190c22e8aec819f019c00881d50c96186c03480df02562c3435284f5019a14140f380ec8197141458a40b7827200440ea806700d2141c5864047808a00240b485c90bba173406f85db066600440ea8afd0b9d0116022800902d200440ea80670b9217542ee812f019605643ae852d0a5216142998aff093e0e3c1154045801205a403380450d06186c0ac812b00d21d745798b0c808b019c03a80090022075402286130cae13540a4404580220754033815916821d740348ac1155a183a004c1690022075403380090baa17742e78b3915fa150429c813d04ae011421385e2808b004403381ed06aa173406985da801300440338047030e002435a868303da192c0ac80b70eba095c29483550a662cfc3524009802200240f7868c8013019c00881d509aa2abc59c854109f20974011853b158214e457e83fb027a1d043ae818900ae002418d81908013091c022820d0022075459c854309aa0d7c03381f9028612ac16e822f0aba155c0048563115e033c19781110c75061e00881d500ce195c33581ed0c86056405b875d04ae14a41aa8533167a1972023c1870c7e18e400881d516722bf42a0853b06760cc429c8ac10cfe019c09e87410eba0624457856709d2011a0c3c01103aa019c0fc81870cbe1a0c264836507f62abc55c85410a7614f429c8ac10b2e04f43ae81930c960bc406f844b0d4a05d42c58b1d063a04420c9c15900cd061e033801103aa131c0c38b3915fa2abc2a0853b06760cc427c853915820974011867f032304f43a0875d0312091c45785670ac213c42aa8b2d05ee08ba0c3c139002207540338657030e190c06f865d169616ec2bf8583158213dc3ae81751645061e26381390706019c2bf8ac10e8506160b481850c3a198c3578687030e1af400881d5066d061e00881d500ce07b4331864d167205642d1418582d21abc00881d50722198a0b4c0670306054615281968297012c46740f1867203c20a4c069085504ee06a80fe826700940b4412d87822b1203ec07d04cd048603e845e81ab01f406a410980fa0ff2081c07d15ad037603e80dc81a301f455f40b580fa2a8a00fc07d003d02b603e839c813705bc0bd898e811b25f40ba8a0680f30ccc4634073947205b44cb407187860232036c45b1601007609d8b6c803701f40c180671481005e26484748023052c033801b02b20074008841514ae1d840328093054a0a8414b8279002e293452782410ba619c45a0866c8023052c00e8067003605645078a37010e0214008806d0ec20a641518277002e29344a48a4f0762010c567401d80f2019c0ac8071010a00440a5806d0b56048405a8299054609bc13b8017140600740bb83b1133e17441218a84803b0044039835d0206036c07084650736053400e814b141a284c50b8149056a285203cc06700f20fdc0388011029a052c0398ac903f201b4153835d020616ac090864b01b60a641af84d10c921914205859f0b3214e4560813d0eba05ac0b88981130e18dc18d81bb163501e60a6814b00e62b24231819500e3006c0eb8087054a143432f401b829a052c0398ac90c9e05340a58073159217ac008814d029601cc564830f06b6192a008c079054e026c0338183032e) (ReplayFast.packedGroup 6 0x30c42389f28187275413b8a0504f205ec4bd401f803e037c05a84bf018505565a881b3092206bc0aa889111aa20c40b2802704a21d320aac4b3097206cc24a8b5f03f604640c4815501f60de43b181d703ca1e7a0c4c1890892228c0b588c2831322ac0bc890e82cb0efc46c413b853e0bba093c2e102d1042e085817b02f22642085ca3f02ee265a07acb690e75004e009805e809f0014027857081e30b6c0c94003859a03a400140a7814e0882031c29500c503762a58220802b0fdc00a40d785ce0bba061c2e905ca12bc25a8329031102ee0e28164814f0cac185408785ae22c200ac01500c310545a94015810e02f414f80150766002420a819700c210e426b848b08fa040c1bc81170f260f5c11d82ee80c310540d54049846e0ba201ec24d0079005613f8415002900f611f8962802b021c05e80bb04ee012401e829504de09ec004819700c204fc09d8b4901fe00542588267003501860e981d507be0ebc030848703e20cdc20783c501e20ce4226834080c30f7c0ea81d3075e00241bc8127014e12941f7806103e20cdc20783c501e20ce458240a7878201a41c887d115a61e82030c3eb07f60bba024c0bb066a09dc13d829504de065c01e81b701ae12bc25684b106ee135c46980610036063c053804880c30c8c0c183d715ca018406e8125018603d40da40d7832e060c1bc8113022e035c25b818d042607440e340d7836e065c0c18793033e042c24b832903120aec117872f036902ee13f8415017606bc0f080bc817706940d7841503c2098406b81dd04f6072c0cb81830176071e0e381b4817702e405d8383169107761ab86590426045c3c940d7835e10541eb80d709ae0d6c1ab8302838f1cbc1c881dd148e05dc1e48a2b049a24fa06bc3d7035e0784130827b01ae065c0c181b50e5e0e44108824902ee01440e3893a836b07e41cd81b481af04fc06b4303892e1174181440d95b60a1a1fec84712710f961f287bf03d21db21fdc48709020f9c11d43f9908625821c7c93f018e2742024c049071d067e00c819f0b490fde15382a30179048603688d302410fb612681c7849624fa0d0c3b716c102a60be893880c3018405481c703410fa649d825114550cce25a84ad06650f960f281e30f150d9e1b38a31074e28ca1b3c3a507420e7c51a42f782fa262216fc9f905be0bdc4fc4135829e200c1b3401d803a04d21ccc01d073204c437043d382de26921ccc01d026a1c921cbc16f14990b8e1d1821a85870e5c4c64087882a0a4c14f83df010d03c63da87b70dbe1ec40788768826b04e409a42c183220b0a102c35f06c60d943f9405589de001402a415f8992081203fc07f02bd0ade0958ac6800f0b0400342578186095a11ac4ff056e0e62069c0d309fe2a7403487e710122c2c402408795d20f4c1fa83e1010e1cfc180873a83c30a7c13b829304f60f7c0f08ae90ec60f4c1fa83e10736021c0f1870a83c309dc12a819704fe0a7c149827b07be0b8c08281a503c2073c574876307a60fd41f0839b010e075c38c41e1820a02e400483dd15d20f4c11a83ef07ea007c00d815b07c20e6c04381e087c31ce43f4830f0fd905960b28168866b0d6408241b5866a288451d8a6b14de06d41ce433590d624e4504838b14490b861708124858b12bc16240d381a60cd21edc89f01ce219a1a4c57b06910f4e57483d30ec50f5608b837887a700742d043d1894a170219ac6f30e060cd437d41cd839a08ea1e5c0290066249a1e2c7e70de21ec41c28806878728942248a28842712c410943c18dbe2bd437a439d88921d321cdc39d07350efe22488d4875f1e043b486d5070a1de219bc7b710261fbc1c286f8839b12dc19b41cb839a072c256811306f10e7616482cb14dd0e6e53b82cf14d10e663c483350f090e5e2248988858b12d425d84bd047506f60de8b62858704b405641c99446272c073898282970b1454189f7058627ba097c77f00d21bca085c3db039204bc085407b827201ea02fc05f02950e4e0078ac2830f2aec0c343418ade2c12124c24906821c22124c1e304910e461c889210496247a1c8c24d04a226d21a0c1e50e290bd639b81e50e410bb617a82ec84bb09740f286e503ae1b6a0efc1df03ca1e420f0c3410e56077c38b415582aa07821c7c2e905dd0e36128895682bf057c0c7438b86d20f2c290438786d214740cc43838962006a1c0c4050106063a1a0c1e503ae1c7a022c98d008a2872050c3e30eb5027e5878b210142027c0478b2e86072c840b341bf8a9a11240df42bd851601dc2de4165831a0592103c7cb040e1cd440e42b785f60cec18141e186821e5c0f087be853b27d415e82cd056d074e0e9829c86fb05dc4e0436b8f9a29e2191c39306450d9e1d78a9685e316ac1784347952e05ec4e140dd815203721a0c1550ed902a605380a883bb1d4c0ee433784660342199c3b3032211f41f643218b660ccc190432b806a0caa199c5b30d860b5c54a4331822e0a42185c02f06150cae016803112e90c8e1c383ec86432a3416c8a8680e300d456a404b809601c218ec1e515b9074e16481d2853b0a744ac41d3859e074a054c0a90249080e264843704050c6e1ea87a506021e82115c0b505cd046e263811b045508ee11d8168863302e405d801e8403133c100431782c60c5a0d4c1a900b10c5e448884902da)))) (q (q (ReplayFast.packedGroup 6 0xd940a388e708d205d445f819d00c6062413187ee833b11841318b5c828f051c0c8c16f007200b41b2819d0aca15ec1a1819111ce0d941b0819f069606a614a87e6833f0d941b0835f0fd2201414b835110160f8c407419184ea0d940ce8565030b15ec1a1817082df00b4089816f02e305ec450416f805a00e4167827502d5051e13688de828b0f8c03486fe82270b2c01c405780ae0d941b08b27028d00b60aa811311de09ac47e890d115200b40b78512805b00b40a2416f8aa62cd2089c155007200bc089890c82d705ec44a4169859e00e2089c2cf022505862ab856304de2cd446f415582aa09dc13f803902c20eb4167814302c621720b2c19b1081058e1b1835f0892092c189857305c505864268b350ace146c44a802d028a23aa0aac27704de09fc01c885111be055413d88f682ab0b5401788f902270d8c1af8112828f0d841af8b2882872cd42af8aa081670eb40594113849606fc10b4039915a00e4488883904ee23cc13788ff04fe219412683b1169900e601c88ac81fb0ea410e4039822600e42898553168603f201cc093075600e401b886f0185044e0bd886481fb09c447f403986ca0d841af816f02f209c446288db11fe148c13c80f901fa0f3c07088f31212096401c8b5a8223157c5a140f188f6100414540c1851e02ea01ec0c1049600f2060c0c1048e09144ae40c1871a29f2036c27904a9011e1f185c0801f042c4be400b854a0a7c08880c108fe011c1ab84d706f20a541358113022a01b4113800b001e03c449682e505dd0446023835709ae044413b849908b211740b3800d071104461ab84d7054e065c08884b707aa063a088c35709ae0442060c047054e00241ab84d7054a0a7c13b849b0926076c0cb8227001a07141ea80c0826b051409a412d832e0306201818e808f0edc11183eb06ae2b8c14a84d7008e03041774007800e064200fc007003d049e00381268027001c009405f800e017a05dc0070175049600382c08247001c0e6411f800e0cca08cc007055503c6003823881bf001c0dd408f800e023a069c007025902de00380b6819b001c0c24099800e05a204ac007024901e606680788113001c079831901ee037a042c1df0f36075c3d74075846a2a7417d8799101100e616b803880b32224206403b859e0b440614023939600ec4f2802313d209e40bd897280a71124061403b9252272c01189e90752279c127817b02de1df42a38551155213c44eb82ff033e0da409e8075159604c4579808880730b540614023925209dc4f389e5049e272c42985510a3621e2010c021004628a40bd8a7a804705dc0be8a34804326344e281791365001e00381a70042223c029802304ee229a011c023107e014c02c81a1105622e44338b7511460edc24881470972047c1cf827504d6089c44c8329001e083402b83cf125a16d420e889c8043014c00383b700b207ec0fe82271002003408c81610042217c42281b102d60c5a010c1b10395001e0108007007600e4487802302f6218a01dc007004200ec01c890b03f607f40bd816f10b62d64461403b800e0084011803b1046016402983b501e100ee0038491077a09442248142804709e40294007914620ac003825100b2014c14188a702aa219c45584b909660a04249889f08d20b643ea4007907e22ac45183a109220ef40108053028e20ac0118039114e021444f826b113208341e78057000e22745b2888f083616d40e88b7502c500e602c83b500a5008604a80d302ca034c04a8053007600e401080530922051c20a885f106e2214487804303b2144c13588fb041a015c26e8097013223345b2890281a7034c04a411980a600e400681fb03fa05ec0b781611089034e1ef819500a600ec01c84b90966047c152829704ea09ac2498329024612cc25c83df0926046408f80ff02f6215c431883b05b2034a091c0530072046401d811f01fe20fc1ed8235113d025604a82a716a5025602c80bc810b09d4029405985420a8c5a9405380b2014c04a882b010a03c60bd8836810b048c08c81fd02e205b4417405980a601640aa882280c30e8c5954053812a014c0d7805880a72dcc2488043109600a404a8061049e06a4042805309e215440d781b114b6219c07888aa8353212c0308b53092200a420381b682cb10544534163835e219a030c8a302c60214030817b1215058e0e38490812b06d41ef816302ca06d40ee84910086212c0d4809500b2055442d8863049e06e420a8b8083bb06d40b18831105605ac417416580ca072c0b241b5836a01940e881cb114d07460be817b112106d604a805902aa21240bc885e835306d40d440af812e02ba0e5c177062e235a0e3c24d0e6106d60aa805882e705cc0bc816b13c505ce4e981731391064e0c989ba81d706d44f4897901d627f2099c251026502ce10f854909c215342c7843506fe2b62012c2d3018e009405941b7849e0afa0dac1b501d203944df41b59362039c53a419f8086093c2764193832605e41cb4193942205cc51040a9922a02a44a04191815a03440c8849880ab00c40ec8b5700aa1462059c097083602ca0c4c4d7031101262228048803b0e641b7801c80ff0ffc03f4107820e081a04fc155013d062622d834c830f1654099417187ae058c0c3416585e20c5c04a81711119030e0b280c313e60934498416593aa) (q (ReplayFast.packedGroup 6 0x15c038887310ea01f61db8253100101c602b802f00e201ac590407180e200b403e8147005a00bc01b80a511c606b44658145009101f6038802f01f200440444071800200bc031c27911b9015e0a18057053e015c017829300c62d7202bc829049a00bc1af805700c61f3a02bc829049a01c4000887500ae0d941b0807d0f8a1f04073837506e6037a03ec00110ea00bc146887704fe221c08882b080e30d941b1835f01b5018e13e80e680af050c4418143105221ec15c802d0ad6151c2b6809d034e21b201cc36306be16a40384001807208a401e811300c600bc02b827d04e20002031c03911d6091410585570ac60122000c4df0a8e018c2ab856306ca0d84000837b04b1018e47e88f707520b2410d405784fe00ba024c02f04fe09c44778b4311bd00e613c802f80ae09b40a1802f1106012408480ff04960642017c10901a603fc0a18049007212a41b28295054a00bc03e81910ef21ea407287ea805f034c1528295021200bc02b8049007212a41b2836100c61f143d587f7021a0396072824b0a5d043607f8049007208242a6857b06c20d7c1a281751181042614f80d2805f00bc1378056805f03fc01c8049005e0d841af8907121a058421e80dc81ff050c073804880af050c02480ff00ae039e168816280af00e407f80e7166a154c2a381430092066c02b886881cf03fc0a1804900720d841af88f710ee042407383450af615340cd889a81ff034c1a580ff01a60d941b081a88213050c02482d110ed03fe0a180490072055443b8b350aa6151c406888281a70d7c1b080d3021a1e1401c83650fea0a6403486fa81a7043401c835f01a62d7414c812e81a7034c13d8143007205540b240d381a60654086803906ca0d7c14b877b00d21bb2069c049043200b407f826305320a1c00483b3023e0484192811d0846042414881ab076612141f380d3015903fe086803906ca0d7c3bd80690dda0a8c07f4161828600e444380e7120d04360a1802d021a0a5c0b0827b020a05a4132887082d300b40b0814304f6041424681d507be043414b842f0952129c1b084a306be206440d84730b6e166c45e4161821a0a5c024836106be05841a9835d1032206c40282d102860f8c4434161821a0a4c024821906c20d7c143828d04c600f43ed410d86be0d940a1810d04da01243f4816102c70b2443f416186be0d943f4815585a20122086c36106be0d943fa814300920864016842f094e04341aa87fb06a60a1c08283df03aa080c3d64145955602720a1c1b3005903fe3f487c706ca0d7c183873a809300e402480ff04d609dc016823d0342059413a8143028a05ec02bc8a100ae226a0a2c90700ae23f20a1c2cd02d903fe01c889502d60584477404980920a4c0a1816906be03fc1b288730e76031c41940ff853e01261b2836306be012406dc7d7052a1f0a03ec34f01b604fc07f4049828605a44398039009201f447380e702c501f61b2836100fa0a541a587c480fb01241af802d02d2050c43980390ee60394468848f0fc20d943e3827b052e0a640a288ee8093096c0a1836506c2012409f80ff01b60612024c1690286239401c802d06ca0d841af87db0f8e19c419380db00920ecc0aa4049809201f20b4c143005a0d941b0836306be0edc0b4816f065a09ac0ce81710fb61f1c3eb8671064e036c03e810901fe08dc1984171865a2394082802d04a605c4149820482e30edc0b8419d82d223941b2836106c604fc07f80db033a094c14d8b4905121fc20cec36506c2061614a87c482e30b940f78b6682df09d401c88a104ee05ec4834169807209dc13a816902c6039c0b6c171120d058e1b2835f02c60a7c149877a82d309dc0b2c88702f621a20b1c36506be1dbc14a877282c300b40bb816d02c1050e01680390286051c44a817b02ee05b4477816191a21d9445f414784a606820a1c14311ba09dc47a817b112d050e0a1814702ab05ac4774147828623ac0b0820a828709dc13581130aae158c59a819d11f9044e1058113106900e60168039107a051c426827703422184135823d04a62144427885d02862d0a0a3c841028e058c43541478592216415c885502aa159c28d814682c7092c42e4155807220f40168423063e21445a1827b10c1051e0518840813b107404e820e81bb092c1d1821e807300e442c836306be0b3406e884d006621741d1824b043e15342ba8315018e209206ec03910b20b344128147109e094c0c8825110b900e601c8275109900e61688275109a00cc13d826d10c20594428402d82d20374016815502c6218401c827504d621642bb885082d3058c06e802d007209d4165885882c709e406e414786c60d7c06382470886044e1b28363045903760a3802d02aa00e406e884d11de239c089857704e2237a089c0dd028e044c47340dd80720b3c0b4814702aa037448388a1006a059413888f681bb055406e88b11151037601c80dd02c600d445241698072051c016885905aa05a401a884081bb0eb406e416980720eb4016815510c2216406ec0dd068505961348b42828f00b40aa827d04da218442688511686154c2a3816902c9050e5aa8560805b05bc0a38039005a061413683a7028606720c8c36506be1f3c14a87c0830b00bc1d38221030a15320a3c02d0322051c135819d82f6226a0a3c19111be05bc01681550072) (ReplayFast.packedGroup 6 0x19dc022810d00d60cec1b68047016a0fcc1f883a108622c4a069c7df065e0cf43ee877508b612840b440d1832a26b2062c2950179024e13181688103008c08181870485005e049819d002e06ac0f4805900d2031455e8541072a067a00bc0c50126067400b81b50102067a00bc0c501260674047805901a6067c0af81e50a8214f429c8597002e06a42268159036d005e0f28359011e016414a81b900ee06dc00b8159037e129457c840e818b024c0ce808f067606d414f8045011e0c140db4093801606d40478301036d016608e809302a20794062805902c903160b1829502aa0fd408e809302a207940e580b08127002c09781650602049202cc0db025d00661b4804305b9002e1ab801909ae005424d8499162e10ec22c80d1001601641bc81170259007e049819305ae127200cc015053e05ac26b81b115c62204249845708b207ac00f84d706f2045408b818f02ce006415a80d6800f0d740038ada80b705ac02d816d018a12dc04d41cb82a20f8c0b1410d821a01aa0e4c74907c6023a035c73700d61f920e3c18302d50586186881e828f0c040a3410f821e058207ec10f01f904b6087812c811f043c0474039821e00e2017c10f005d034e08780d2813b043c04e4107821e041a0e2c10f15d105ae087816a82d3043c0b44163821e058a0dfc10f0e3506ee08787fc8373043c39e41b7821e1d5a0dac10f0ea106b608787bc8357043c388411f821e047a0d4c10f0e9d0686087878e833f043c393419d821e1d620cdc10f104106660218132830f09441de8043030e0f32066c0cd0841065e1288048832b04044c240bb84e202ea0c8c92512da05ec4a14189927e06160bd892082eb112418e412382f2040a07ec08f0e462adc39c4091812200d200fc015003d001e00a8006806b03f4510403382460592018c033006a00c20b0c1610f2a0a2c3c8412d87ee04b2073c3f701cd048e1fb82a880730fdc01c409b87ee026a04ec3f7013900761fb801c80130024091417387ee0e4a0b8c3f704b9035600480d480b70fdc02d416f87ee1c4a068c00901a105b61fb852282d70fdc0cb416987ee0ab20a0c3f7028105961fb86c882c70fdc366416187ee1b62056c0090159056e1fb86ee82ab0fdc363415187ee1b420a6c3f70e01051e1fb86e6828b0fdc374414387ee1bda09fc3f70dbd04ee1fb86ea826f0fdc379412f87ee1b2a092c3f70d9d04861fb8706823f0fdc382411d87ee1b1208dc3f70dc500261fb80088227031c48a41118b4e053a081c103002a0122086c3e30089040e13c89510e5e0ff2045c54d061e0d22022c10d020500de02280370115043e150810d854a02f2084c30104bd041618d87a282072a3c3994007839e07b4003849a820305e40bb89b681fb03f413b8a2681fb09d451183df01fa06cc51483c309360b2c234881481fb24e4511827901f903fe12880fa81fb04140e48023059a031c38640fb81f6019400a836a81f726bc07d83f701fa039c011827d14e6021c51240fd802a0bcc53c40fb84f229aa07cc0c7004503de50f89a902f6299a079c97702f62802077c92d0539039e0088ae6813f004404f40e585a6001206fc3f70db9037614a87c8819704dc1ca8ab30b5d02ee13e840e817300ec4b082d3125502d61e8811a815f056c05d408d8052087a044c2cd0596030a039c07301120232055c0c7015d02a620b84da814324ec0bc895e812705cc011403180622732047c745011e1f441888810811f1d14047829f1015023e18788108103079457e407b889202aa030c3bd00c100161d580c7000a200a036c33f00f501ae18487d4806f01140bd83d2805f02843ab401f81de06c40c44011806e09c407c801101f603cc07b80b9005e0f74035801e805f024c07d80f706f213642588197001a00bc09d403980da0ab2017c0f9002203cc07b8037016a0c6404a808f0102054200dc27504a90036006801a800f001c0174035806a00e2053c219014d01ee03d8b33021e032c2c0405d83c601a40c04049809202a40bd817712a9006e00c805d0035036e19d8afc81a704dc0988726819f04fc1ac8100816f0dac05b837d146102de0bc82f680ab031c169825100a902ae1288198814b09ac12a4033806a0f2a018c033006229fa04ec7570fc60144382409b8726148c00d409983ee07cc0fa878c8113026c039400596ae146400280ce80fb0ec4014824d15ee03f2038c00f141605f4504405587420152033c44900620764445851706fe163c235406380c60934125896a80c72a2c128895e80af0fb41f44049924624540bc891c8073009c4a9402f83de0d7401781ad020900be138806f00d60d5458c835b029a02ac11583dc800f00bc246848b04fe041454d8039091a00441d9847d090a122c2118ae1024a10a40034039805e1234245827f00722a6c1ad82e707b100e623e802f016e0a8c0cb847d090a00bc04c83b3087200b2017c48d00220ecc1f382c506b60f72016c18300ce040a000c4e70002015c01982d1007209341b1835f018e0c542ba854d043e0ea4016802f04fe22a201cc82d005b00b441a805700020b4412680c7007100b602b802d018e00041688273105900b602b800105a200cc1b1835f049616a406e4001800200bc031802d106600b4475802d0092159c28d8879112900b6017807d0059015e000802f005a))) (q (q (ReplayFast.packedGroup 6 0x9400a80b704ea000c43c851509c2009400a8005036600dc0bb8a3f00f629ea002c8790a3214041d28027003603ac002817701d6006c0118a7514c60b342fd4037938a01ec4cb4005935602ac4bc4003800606cc012817b10f214542708179132201ec4d9400384ea00dc01288790a3213bc001817d004e00f400f8005027a0b3451e400390f214642778501007209440638003027a265201cc199132100de012802b82f2008a012c279002a06c40d7802b026a145c2c78025006e006c4b6896b125e210c4a74037804a061401281b1002a06bc01581350a2e163c0bd801b124a244c421891a8067144c554802c804b06c400a81af005604d428c8501003600cc0128a6714020be454b4025806606c400a81af005604d428a84e10a3213bc0128a490332030a012c055004900ce0d88015035e00ac09a8513155205ac02b817b030608f401980f301ca0112019c3691332019c4b8402d838e0da2012c07b13b9006e00d8279034600540d281a7005605ac09a81830a262aa405b804906d2042a00fc0f90205006600c80b6803700543a3816b0306068c0d381a5077200c40a785131552006c00f842d056606f45b1802d02ba02b41198006803f276c0a58369058d006e0b58007053e05ac00382550452068c00d886b001e019400e808f07ba08c41f082bd0065006e11e8006801f011c06b400d807621aa005c0b911610026070800f02e6002400a800b04f209f401281b3001a007c1428889017603ba006c0690012003c0068039045204ac00d4025801e027c006800f007208a413e8279001201a409581d30037023c15e87ef00da1fa2005c05701c2003c006800903aa06c40f881af00b6089412a827d017608a40e9800a801f0034034800900ae038400a816b0306006c0d8800f05e2012405b8369031a14842a780a90efa0334068401b802a079c0b5823d00a2004c0f881af0316070c0a080a9012a02bc025801b014a103c01b807513790036149805680130174026846500ae08f4034800d001200540f381af034600dc022898901ee045c01280f2806f00ac01b891503220e7448b403783ce05ac0c18037016a25c44be8997132a02240024037858604d42898aa906d211244cc4009801a013402b823d00d200540f382930012004e10a803705be1124039400980ba05ac0c681190316055c2448483065a075402b8069025603840f581410012030400d8229024e032407685030a0a14c42b4853d03fe043c15b8acd00ee0d443d5400980fe004c02f80090446095a006c04d002a003413e8880801b013402b80e102d6003404d822500d204ac12a827d052608a40e9808f057a0f8202ec04d00ae08f40348015093609f4028400d801a2daa028c0210092003c0f380b7089202d2026c1b10099002e034812b011e014415e800b00f21f9a026c04d00ae005413c82930e8e01bc01c81b3045201a409581c500ba0af407d8081061e03d2037c017009a015c1498069025600e4035c229057a1cec39f83010e71013600a805d02d6060c05b804d009101760f1876280af001c0b54051811e04fc15e87a8802304ac0948058801704dc3d988e90fd1001e0038011060a0c4400580c500b2075407e400b800e014439780150016018a028c00704f2034a022c015068e28ca005c17900ad001e003800b03ca0374035400b800e0044005804505e9002e0058104800f001c3908011008b0c243d04007808a0044037847b00a201c4035800b0a7a14940b4838102ae01740418093000e1dcc08489fa810701440428015010629c40d88a90810701c4035800b008a0044037847b0a7a149402881690702055c0c0853f0b3610241e384cb08160fc41c28b790ace146c0414085808a0044037847b0a7e166c0288449081101c6028804500e20042041c181038205fa037c0510022011406f806f028a002c035807183ca080429f859b0a7a165c0ba840880df051c008405181ba043200cc015009200ac00c810b00e1013602683691552144c43c838b0069013600a810b1411011e00a810101a205f4516403d81fe040a008c0470022037401e804d00a2046c0f28120809b1ca40f2875a807b00f407d804704a2004606e804d052a00f408183e5002a0124008804704f209f4050806f12820abc043896880df05e4017893d08de0582026c03d020605ac00a80db07ca05a41ac82ed0092062c073806500de033c52e80c901aa036402680850e3a05c404c8229026201dc15e8001017e068201ec03d01b600f404e80b103aa011c0418015128e05ac0c1896507762aa428980bd12d625041d28110817b005413c82408107020c05e811f035a032c0cd40bd87c61efc55b8120810706ec1f187fe807b05ac0588047080a020c148826b007902c605e809d813a075402380b100a21ca417580c50e7d02c608d8059061a0534005811501620fd414a815a817b06bc08e80bd04520a540d880b901e1047605e8229008e00540d882790322002c00a829504ea03c418382cb005e25a2078c08f0f6a050c07887ec822f00540c4896a822b0f8c01780510241037600580bc81b7002c0b440d7802a00d44d6817b14d9034e00a8197016d011e09d8047001601ac08680450f4a07941c280dc80e7005416f8073016b05ac0c183bd02a5011e3e9804701a61f7c2be87a4808f1f7c09d81390cf2) (ReplayFast.packedGroup 4 0xd9c3b18013020e055c29e852502fe0f8c01781c906021d52001c007001a060c11e801900b2068c0d8800302de002438783010e19003614f80068017044c4b740038002000c48a400580020e3c0638052800700044b7898d130222d44c44001800a028c28c854f10a60004001801500c5001600a80030002257c01387471516290c019814e800300040d7812300fa001400081af000600540738192800b00040d7800c8003000400280110006002a002c0030062200c28b858f000a000400780118362048a007c01b129a24ac4b0841b04fa16744ad40018002000c01888030a32153c1d58817000600c440185190a9e0014000802b000606c413e877d064222c2000c00f000a000c1d5801b018e0004532809716ae0b3413e8a868003003c0638059000600c4401851909de0eac0998055007e0104021804f0022003c00280650006291445981b11476038c000400f800627bc01888030a262aa401689d8800b000c01888030a32153c1d58005001e040c011802505a2029a012c17b1225008e0bb891e801f00140018031100614642a783ab001e205c015400f800a0036001800e800b06c40018005001a05ec1c840058062200c28b858f003600144ae892b07f22532002c03110061454270817b136a26e403d8992800709e401280150092)) (q (ReplayFast.packedGroup 3 0x4048800101f600d408183c3145200a416780b2800705ac003800100060e3c004816b030608f4002801f00162504493893304f209f4018893b127a0b44030837101d211bc045400b800208f40b58183018e274c4e3839f077a0da42908aa90a9e16441e6830905fa02342ad89cd04a6273a004c16b000e000c004816b030608f4002801f00920004063817d13a50016000838f034606c40028927126624dc4a183bd05a60522002c001071e031c00289c7070e030a004c0010015000e0b58007053e000c003801d00ca005c02c8279052601ac12a40038306000c0068007047a0064000823d003a005c0ea81b103de) (ReplayFast.packedGroup 1 0x1502d6000c0d981af000a001c04f800103660d9c0d7823d009202dc028802102fa112405a8a0a800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15425 : (runProg 6 (evenMask 217) (s15425,get4 s15425 0) p15425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6253 := (m.poolC false [18, 33] [30] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h82 h84 h86 h88 h90 h92 h102 h104 h106
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s15425 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5839 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z7170 u116 116),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,(R u127 Z2849 127),(R Z4110 u76 76)⟩,⟨⟨(R u79 Z343 79),(R Z6158 u116 116),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u102 Z1968 102),Z7755,(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3212,Z4628⟩,⟨⟨Z720,Z6658,Z720,Z720⟩,(R u44 Z2254 44),Z3418,(R Z4899 u124 124)⟩,⟨⟨(R (R u22 Z1100 22) u24 24),(R Z6904 u82 82),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,(R u49 Z2524 49),Z3759,(R Z5175 u106 106)⟩⟩,⟨⟨⟨Z35,(R Z5872 u124 124),Z35,Z35⟩,⟨(R Z1737 u38 38),(R Z7238 u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u113 Z2943 113),Z4186⟩,⟨⟨(R u65 Z437 65),(R Z6219 u82 82),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u104 (R u102 Z2068 102) 104),(R u63 Z3234 63),(R Z4688 u124 124)⟩,⟨⟨(R u79 Z751 79),(R (R Z6728 u68 68) u116 116),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2327,Z3505,(R (R Z5002 u76 76) u96 96)⟩,⟨⟨(R Z1287 u91 91),(R Z6943 u116 116),(R Z1287 u91 91),(R Z1287 u91 91)⟩,(R u49 Z2543 49),Z3832,(R (R Z5710 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6035 u82 82),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1821,(R Z7356 u83 83),Z1821,Z1821⟩,(R u63 Z3025 63),(R (R Z4464 u91 91) u124 124)⟩,⟨⟨(R u79 Z551 79),Z6335,(R u79 Z551 79),(R u79 Z551 79)⟩,Z2142,(R u127 Z3263 127),(R Z4732 u124 124)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z6762 u68 68) u82 82),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,Z2367,Z3618,(R (R Z5036 u76 76) u106 106)⟩,⟨⟨Z1471,(R Z7034 u116 116),Z1471,Z1471⟩,(R u113 Z2632 113),Z3886,(R Z5761 u106 106)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6095,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1897,Z7488,Z1897,Z1897⟩,(R u127 Z3164 127),(R Z4540 u96 96)⟩,⟨⟨Z671,Z6546,Z671,Z671⟩,Z2235,Z3320,(R Z4855 u96 96)⟩,⟨⟨(R Z1070 u86 86),(R Z6847 u68 68),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u63 (R u15 Z2417 15) 63),Z3663,Z5135⟩,⟨⟨Z1510,Z7071,Z1510,Z1510⟩,(R u22 Z2766 22),(R Z4042 u124 124),Z5785⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5846 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7177 u82 82) u83 83),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2882 u24 24) u40 40),(R Z4120 u76 76)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z6166,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z2001 u40 40),Z7765,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3219,(R Z4642 u124 124)⟩,⟨⟨(R u15 Z726 15),Z6699,(R u15 Z726 15),(R u15 Z726 15)⟩,(R u44 Z2258 44),Z3456,(R (R Z4910 u76 76) u96 96)⟩,⟨⟨(R Z1154 u24 24),(R (R Z6914 u82 82) u116 116),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2528 113),Z3767,Z5189⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5959 u68 68),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1765,(R Z7247 u82 82),Z1765,Z1765⟩,(R u113 Z2955 113),Z4338⟩,⟨⟨(R u65 Z449 65),(R Z6227 u82 82),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u104 (R u102 Z2072 102) 104),(R u63 Z3244 63),Z4698⟩,⟨⟨(R u15 Z759 15),(R Z6737 u68 68),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2345,Z3538,(R (R (R Z5010 u76 76) u96 96) u124 124)⟩,⟨⟨(R u90 Z1320 90),(R Z6968 u116 116),(R u90 Z1320 90),(R u90 Z1320 90)⟩,(R u49 Z2547 49),Z3848,(R (R Z5725 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6058,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1828,(R Z7397 u83 83),Z1828,Z1828⟩,(R u44 Z3085 44),Z4494⟩,⟨⟨Z618,Z6410,Z618,Z618⟩,(R u44 Z2147 44),(R u63 Z3268 63),(R (R Z4744 u76 76) u106 106)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6782 u68 68),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R Z2374 u38 38),Z3633,(R (R Z5041 u76 76) u106 106)⟩,⟨⟨Z1491,(R Z7038 u82 82),Z1491,Z1491⟩,Z2664,Z3978,(R Z5766 u124 124)⟩⟩,⟨⟨⟨(R u22 Z261 22),(R Z6103 u82 82),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1923,Z7693,Z1923,Z1923⟩,Z3194,(R (R Z4548 u96 96) u124 124)⟩,⟨⟨Z690,(R Z6558 u116 116),Z690,Z690⟩,(R Z2240 u108 108),Z3328,Z4864⟩,⟨⟨Z1075,(R Z6879 u68 68),Z1075,Z1075⟩,(R u127 (R u79 Z2443 79) 127),Z3680,(R (R Z5141 u96 96) u106 106)⟩,⟨⟨(R u22 Z1520 22),Z7126,(R u22 Z1520 22),(R u22 Z1520 22)⟩,(R u102 Z2793 102),(R (R Z4072 u76 76) u91 91),(R Z5819 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5850 u106 106) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7192 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u88 Z2889 88),Z4150⟩,⟨⟨(R u88 Z393 88),(R Z6190 u82 82),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z2029,Z7817,Z2029,Z2029⟩,Z3223,(R Z4654 u106 106)⟩,⟨⟨(R u15 Z741 15),Z6711,(R u15 Z741 15),(R u15 Z741 15)⟩,(R u44 Z2262 44),Z3465,(R Z4918 u76 76)⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),(R Z6921 u83 83),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,(R u113 Z2533 113),Z3793,(R Z5655 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5986 u68 68),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1796,(R (R Z7290 u82 82) u116 116),Z1796,Z1796⟩,Z2971,Z4358⟩,⟨⟨(R Z482 u26 26),(R Z6250 u83 83),(R Z482 u26 26),(R Z482 u26 26)⟩,Z2109,(R u127 Z3250 127),Z4712⟩,⟨⟨(R u15 Z763 15),(R Z6747 u68 68),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2351,Z3589,(R Z5017 u76 76)⟩,⟨⟨(R u92 (R u90 Z1327 90) 92),Z6990,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,(R u49 Z2551 49),Z3873,(R (R Z5733 u96 96) u106 106)⟩⟩,⟨⟨⟨Z159,Z6071,Z159,Z159⟩,⟨(R u44 Z1838 44),Z7436,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u63 Z3137 63),Z4510⟩,⟨⟨(R u15 Z632 15),Z6495,(R u15 Z632 15),(R u15 Z632 15)⟩,(R u44 Z2151 44),(R u63 Z3272 63),(R Z4750 u76 76)⟩,⟨⟨Z934,(R Z6829 u68 68),Z934,Z934⟩,(R u102 Z2382 102),Z3641,(R Z5051 u76 76)⟩,⟨⟨Z1497,(R (R Z7050 u82 82) u116 116),Z1497,Z1497⟩,(R u49 Z2719 49),(R Z4008 u96 96),(R Z5771 u106 106)⟩⟩,⟨⟨⟨(R Z294 u86 86),Z6130,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z7710,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,Z3198,Z4574⟩,⟨⟨Z697,Z6566,Z697,Z697⟩,(R u44 Z2246 44),Z3359,(R Z4884 u106 106)⟩,⟨⟨(R u22 Z1084 22),(R Z6885 u83 83),(R u22 Z1084 22),(R u22 Z1084 22)⟩,(R Z2478 u40 40),Z3703,(R Z5150 u106 106)⟩,⟨⟨(R (R Z1550 u86 86) u96 96),Z7135,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,(R u63 Z2808 63),(R Z4084 u76 76),Z5823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5863,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1712,(R (R Z7199 u82 82) u116 116),Z1712,Z1712⟩,(R u49 Z2920 49),Z4170⟩,⟨⟨(R u1 Z415 1),(R Z6202 u82 82),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u104 (R u102 Z2060 102) 104),Z3227,(R (R Z4668 u106 106) u124 124)⟩,⟨⟨(R u79 Z745 79),(R Z6716 u68 68),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2300,Z3495,(R Z4994 u76 76)⟩,⟨⟨Z1247,(R Z6931 u83 83),Z1247,Z1247⟩,(R u113 Z2537 113),Z3826,(R Z5662 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6027 u68 68),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1814,(R Z7305 u83 83),Z1814,Z1814⟩,(R u90 Z2998 90),(R (R Z4426 u91 91) u96 96)⟩,⟨⟨(R u90 Z491 90),(R Z6286 u83 83),(R u90 Z491 90),(R u90 Z491 90)⟩,(R u44 Z2138 44),(R u127 Z3256 127),(R Z4722 u124 124)⟩,⟨⟨(R u15 Z767 15),(R (R Z6753 u68 68) u82 82),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2358,Z3613,(R (R Z5029 u76 76) u106 106)⟩,⟨⟨Z1355,Z7000,Z1355,Z1355⟩,(R (R Z2593 u82 82) u116 116),Z3879,(R Z5747 u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6087,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1892 u38 38),Z7442,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u127 Z3152 127),(R Z4524 u96 96)⟩,⟨⟨(R u79 Z647 79),Z6530,(R u79 Z647 79),(R u79 Z647 79)⟩,Z2155,(R u127 Z3298 127),(R Z4838 u96 96)⟩,⟨⟨(R u22 Z1025 22),(R Z6842 u68 68),(R u22 Z1025 22),(R u22 Z1025 22)⟩,(R u102 Z2389 102),Z3647,(R Z5055 u76 76)⟩,⟨⟨Z1503,(R Z7058 u83 83),Z1503,Z1503⟩,(R u113 Z2739 113),Z4028,(R Z5777 u124 124)⟩⟩,⟨⟨⟨(R u15 Z314 15),Z6146,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z7730 u116 116),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,Z3202,(R Z4583 u124 124)⟩,⟨⟨Z714,(R Z6619 u116 116),Z714,Z714⟩,(R u44 Z2250 44),Z3397,(R Z4888 u106 106)⟩,⟨⟨(R u22 Z1094 22),Z6899,(R u22 Z1094 22),(R u22 Z1094 22)⟩,(R Z2503 u108 108),Z3745,(R Z5165 u106 106)⟩,⟨⟨(R u63 (R u15 Z1573 15) 63),Z7162,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u63 Z2821 63),(R Z4098 u76 76),(R Z5833 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5841 u106 106) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1629 u28 28),(R Z7171 u116 116),(R Z1629 u28 28),(R Z1629 u28 28)⟩,(R u127 Z2850 127),(R Z4112 u76 76)⟩,⟨⟨(R u79 Z346 79),(R Z6159 u116 116),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u102 Z1969 102),(R Z7756 u116 116),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3213,Z4634⟩,⟨⟨Z721,Z6666,Z721,Z721⟩,(R u44 Z2255 44),Z3451,Z4900⟩,⟨⟨Z1129,(R Z6906 u82 82),Z1129,Z1129⟩,(R u113 Z2525 113),Z3761,(R Z5177 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5954 u68 68),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u102 Z1750 102),(R Z7244 u82 82),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u113 Z2946 113),Z4322⟩,⟨⟨(R u65 Z440 65),(R (R Z6222 u82 82) u116 116),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u104 (R u102 Z2069 102) 104),(R u63 Z3235 63),Z4692⟩,⟨⟨(R u79 Z752 79),(R Z6729 u68 68),(R u79 Z752 79),(R u79 Z752 79)⟩,Z2328,Z3506,(R (R (R Z5005 u76 76) u96 96) u106 106)⟩,⟨⟨(R u92 (R u90 Z1315 90) 92),Z6944,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,(R u49 Z2544 49),Z3842,(R Z5713 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6038 u83 83),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1822,(R Z7360 u83 83),Z1822,Z1822⟩,(R u127 Z3056 127),(R Z4470 u96 96)⟩,⟨⟨(R u79 Z556 79),(R Z6338 u116 116),(R u79 Z556 79),(R u79 Z556 79)⟩,Z2144,(R u63 Z3265 63),(R Z4733 u76 76)⟩,⟨⟨Z811,(R (R Z6763 u68 68) u82 82),Z811,Z811⟩,(R Z2369 u38 38),Z3619,(R (R Z5038 u76 76) u106 106)⟩,⟨⟨Z1481,(R Z7035 u116 116),Z1481,Z1481⟩,(R u113 Z2634 113),Z3903,Z5762⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6098,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u102 Z1899 102),Z7586,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 Z3166 127),(R Z4542 u96 96)⟩,⟨⟨Z677,Z6547,Z677,Z677⟩,(R Z2236 u108 108),Z3324,(R (R Z4857 u96 96) u124 124)⟩,⟨⟨(R Z1071 u86 86),(R (R Z6853 u68 68) u116 116),(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R u63 (R u15 Z2420 15) 63),Z3665,(R Z5136 u124 124)⟩,⟨⟨(R u22 Z1514 22),Z7080,(R u22 Z1514 22),(R u22 Z1514 22)⟩,(R u22 Z2768 22),Z4046,(R Z5786 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5847 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7186 u82 82) u83 83),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2883 u24 24) u40 40),Z4130⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z6170 u82 82) u83 83),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z2002 u40 40),(R Z7766 u116 116),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3220,(R Z4644 u124 124)⟩,⟨⟨(R u15 Z728 15),(R Z6702 u116 116),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u44 Z2259 44),Z3458,(R Z4913 u76 76)⟩,⟨⟨(R u88 Z1158 88),(R Z6915 u82 82),(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R u113 Z2529 113),Z3769,(R Z5192 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5962 u68 68) u82 82),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1786,(R (R Z7254 u82 82) u116 116),Z1786,Z1786⟩,(R u113 Z2956 113),(R Z4342 u106 106)⟩,⟨⟨(R u65 Z452 65),(R Z6230 u82 82),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u104 Z2076 104),(R u63 Z3247 63),(R Z4704 u124 124)⟩,⟨⟨(R u15 Z760 15),(R Z6738 u68 68),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2347,Z3540,(R (R Z5011 u76 76) u96 96)⟩,⟨⟨(R u90 Z1321 90),Z6969,(R u90 Z1321 90),(R u90 Z1321 90)⟩,(R u49 Z2548 49),Z3854,(R Z5727 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6062,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u44 Z1832 44),Z7412,(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z3124,Z4498⟩,⟨⟨(R u15 Z621 15),Z6411,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u44 Z2148 44),(R u63 Z3269 63),(R Z4747 u76 76)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6791 u68 68),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u102 Z2376 102),Z3635,(R Z5043 u76 76)⟩,⟨⟨Z1494,(R Z7042 u82 82),Z1494,Z1494⟩,(R Z2670 u20 20),Z3990,(R Z5768 u106 106)⟩⟩,⟨⟨⟨(R u102 Z282 102),Z6110,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z7694 u116 116),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,Z3195,(R Z4550 u96 96)⟩,⟨⟨Z691,(R Z6559 u116 116),Z691,Z691⟩,(R u44 Z2243 44),Z3351,(R Z4866 u124 124)⟩,⟨⟨(R u22 Z1081 22),(R (R Z6881 u68 68) u116 116),(R u22 Z1081 22),(R u22 Z1081 22)⟩,(R u127 (R u79 Z2446 79) 127),Z3686,(R Z5145 u96 96)⟩,⟨⟨(R u90 Z1533 90),Z7131,(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u102 Z2796 102),(R Z4074 u76 76),(R Z5820 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5851 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7194 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u88 Z2900 88),Z4158⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z6194 u82 82),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z7841 u116 116),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,Z3224,(R Z4658 u106 106)⟩,⟨⟨(R u79 Z742 79),(R Z6713 u68 68),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u44 Z2263 44),Z3488,(R (R Z4919 u76 76) u124 124)⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),(R Z6922 u83 83),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,(R u113 Z2534 113),Z3794,(R (R Z5656 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5991 u68 68),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1799,(R (R Z7291 u82 82) u116 116),Z1799,Z1799⟩,Z2977,(R Z4364 u124 124)⟩,⟨⟨(R Z483 u26 26),(R Z6253 u83 83),(R Z483 u26 26),(R Z483 u26 26)⟩,(R Z2133 u106 106),(R u127 Z3252 127),(R Z4716 u124 124)⟩,⟨⟨(R u15 Z764 15),(R (R (R Z6748 u68 68) u82 82) u83 83),(R u15 Z764 15),(R u15 Z764 15)⟩,Z2352,Z3591,(R Z5018 u76 76)⟩,⟨⟨(R u92 (R u90 Z1330 90) 92),Z6991,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,(R u113 Z2572 113),Z3874,(R (R Z5734 u96 96) u106 106)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z6078,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u104 Z1845 104),Z7438,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u63 Z3139 63),(R Z4514 u96 96)⟩,⟨⟨(R u15 Z634 15),Z6502,(R u15 Z634 15),(R u15 Z634 15)⟩,(R u44 Z2152 44),(R u63 Z3273 63),(R Z4757 u96 96)⟩,⟨⟨(R Z940 u20 20),(R (R Z6836 u68 68) u116 116),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u102 Z2383 102),Z3642,(R (R Z5052 u76 76) u124 124)⟩,⟨⟨Z1499,(R Z7051 u82 82),Z1499,Z1499⟩,(R u113 Z2727 113),Z4010,(R (R Z5772 u106 106) u124 124)⟩⟩,⟨⟨⟨Z300,Z6131,Z300,Z300⟩,⟨(R u102 Z1960 102),(R Z7727 u116 116),(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z3199,Z4576⟩,⟨⟨Z702,Z6567,Z702,Z702⟩,(R u44 Z2247 44),Z3392,(R Z4885 u106 106)⟩,⟨⟨(R u22 Z1085 22),Z6890,(R u22 Z1085 22),(R u22 Z1085 22)⟩,(R u104 Z2494 104),Z3726,Z5153⟩,⟨⟨(R u63 (R u15 Z1563 15) 63),Z7136,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u63 Z2811 63),(R Z4090 u76 76),Z5824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5865,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1733 u38 38),(R Z7200 u82 82),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u49 Z2921 49),Z4174⟩,⟨⟨(R u1 Z423 1),(R Z6203 u82 82),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u104 Z2061 104),Z3228,(R Z4670 u106 106)⟩,⟨⟨(R u79 Z747 79),(R Z6718 u68 68),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2303,Z3496,(R Z4999 u76 76)⟩,⟨⟨(R Z1259 u26 26),Z6935,(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u113 Z2538 113),Z3829,Z5686⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6030,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1817,(R Z7343 u83 83),Z1817,Z1817⟩,(R u90 Z3009 90),(R (R Z4442 u91 91) u106 106)⟩,⟨⟨(R u90 Z502 90),Z6306,(R u90 Z502 90),(R u90 Z502 90)⟩,(R u44 Z2139 44),(R u127 Z3257 127),(R Z4724 u124 124)⟩,⟨⟨(R u15 Z768 15),(R (R Z6754 u68 68) u82 82),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2360,Z3614,(R Z5032 u76 76)⟩,⟨⟨Z1356,(R Z7006 u116 116),Z1356,Z1356⟩,(R u49 Z2597 49),Z3880,(R (R Z5748 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6090 u116 116),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1893 u38 38),Z7451,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z3153 127),(R (R Z4526 u96 96) u106 106)⟩,⟨⟨(R u79 Z648 79),Z6531,(R u79 Z648 79),(R u79 Z648 79)⟩,Z2156,(R (R Z3316 u96 96) u124 124),Z4848⟩,⟨⟨Z1063,(R Z6844 u68 68),Z1063,Z1063⟩,Z2390,Z3649,(R (R Z5056 u76 76) u124 124)⟩,⟨⟨Z1504,(R Z7062 u83 83),Z1504,Z1504⟩,(R u113 Z2744 113),Z4030,Z5779⟩⟩,⟨⟨⟨(R u15 Z317 15),Z6147,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z7732,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,Z3203,(R Z4584 u124 124)⟩,⟨⟨Z715,Z6622,Z715,Z715⟩,(R u44 Z2251 44),Z3399,Z4894⟩,⟨⟨(R u22 Z1095 22),Z6900,(R u22 Z1095 22),(R u22 Z1095 22)⟩,(R u49 Z2510 49),Z3746,Z5168⟩,⟨⟨(R u127 (R u79 Z1595 79) 127),(R Z7167 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u63 Z2826 63),(R Z4100 u76 76),Z5834⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5843 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1630 u24 24),Z7172,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u127 Z2852 127),(R (R Z4116 u76 76) u124 124)⟩,⟨⟨Z353,Z6162,Z353,Z353⟩,⟨(R u102 Z1970 102),Z7758,(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z3214,Z4636⟩,⟨⟨Z722,Z6670,Z722,Z722⟩,(R u44 Z2256 44),Z3452,(R Z4901 u124 124)⟩,⟨⟨Z1142,(R Z6907 u82 82),Z1142,Z1142⟩,(R u113 Z2526 113),Z3762,Z5183⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5955 u68 68),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u102 Z1751 102),(R (R Z7245 u82 82) u116 116),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u113 Z2952 113),(R Z4326 u96 96)⟩,⟨⟨(R u65 Z441 65),(R (R Z6223 u82 82) u116 116),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u104 (R u102 Z2070 102) 104),(R u63 Z3238 63),Z4694⟩,⟨⟨(R u79 Z757 79),(R Z6730 u68 68),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2342,Z3528,(R (R Z5008 u76 76) u96 96)⟩,⟨⟨(R u92 (R u90 Z1317 90) 92),Z6945,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,(R u49 Z2545 49),Z3843,(R (R Z5715 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6042,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u44 Z1826 44),(R Z7361 u83 83),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u127 Z3061 127),Z4482⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z6347,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,Z2145,(R u63 Z3266 63),(R (R Z4740 u76 76) u96 96)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z6768 u68 68) u83 83),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R Z2370 u38 38),Z3620,(R (R Z5039 u76 76) u106 106)⟩,⟨⟨Z1482,Z7036,Z1482,Z1482⟩,(R (R Z2645 u83 83) u116 116),Z3959,Z5763⟩⟩,⟨⟨⟨Z247,Z6099,Z247,Z247⟩,⟨(R u102 Z1905 102),(R Z7594 u116 116),(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z3177,(R Z4544 u96 96)⟩,⟨⟨Z688,Z6554,Z688,Z688⟩,(R Z2237 u108 108),Z3325,(R Z4858 u96 96)⟩,⟨⟨(R Z1072 u86 86),(R Z6854 u68 68),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u63 (R u15 Z2421 15) 63),Z3666,Z5137⟩,⟨⟨(R u22 Z1515 22),Z7118,(R u22 Z1515 22),(R u22 Z1515 22)⟩,(R u22 Z2771 22),(R Z4052 u76 76),(R Z5788 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5848 u106 106) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7189 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2884 u24 24) u40 40),Z4142⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z6174 u82 82),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u104 Z2004 104),(R Z7767 u116 116),(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3221,Z4646⟩,⟨⟨(R u15 Z730 15),(R Z6703 u116 116),(R u15 Z730 15),(R u15 Z730 15)⟩,(R u44 Z2260 44),Z3462,(R (R Z4914 u76 76) u106 106)⟩,⟨⟨(R u88 Z1159 88),(R Z6916 u82 82),(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R u113 Z2530 113),Z3771,(R (R Z5587 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5963 u68 68) u82 82),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1787,(R Z7255 u82 82),Z1787,Z1787⟩,(R u113 Z2958 113),Z4354⟩,⟨⟨Z459,(R Z6231 u82 82),Z459,Z459⟩,(R u104 Z2081 104),(R u127 Z3248 127),Z4706⟩,⟨⟨(R u15 Z761 15),(R Z6742 u68 68),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2348,Z3542,(R (R Z5014 u76 76) u106 106)⟩,⟨⟨(R u90 Z1324 90),Z6982,(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u49 Z2549 49),Z3866,(R Z5728 u96 96)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z6063,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R u44 Z1833 44),Z7434,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u63 Z3127 63),Z4502⟩,⟨⟨(R u15 Z622 15),Z6442,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u44 Z2149 44),(R u63 Z3270 63),(R Z4748 u76 76)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6808 u68 68),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2377,Z3637,(R (R Z5045 u76 76) u124 124)⟩,⟨⟨Z1495,(R Z7043 u82 82),Z1495,Z1495⟩,(R Z2671 u20 20),Z4002,(R Z5769 u106 106)⟩⟩,⟨⟨⟨(R u102 Z288 102),Z6119,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z7695,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,Z3196,Z4558⟩,⟨⟨Z695,Z6562,Z695,Z695⟩,(R u44 Z2244 44),Z3352,Z4879⟩,⟨⟨(R u22 Z1082 22),(R Z6883 u68 68),(R u22 Z1082 22),(R u22 Z1082 22)⟩,(R u127 (R u79 Z2447 79) 127),Z3697,(R (R Z5146 u96 96) u124 124)⟩,⟨⟨Z1536,Z7133,Z1536,Z1536⟩,(R Z2801 u86 86),(R (R Z4078 u76 76) u96 96),(R (R Z5821 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5852 u106 106) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7196 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u104 (R u88 Z2901 88) 104),(R Z4162 u106 106)⟩,⟨⟨Z406,(R Z6195 u82 82),Z406,Z406⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z7850 u116 116),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,Z3225,(R Z4660 u106 106)⟩,⟨⟨(R u79 Z743 79),(R (R Z6714 u68 68) u82 82),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u44 Z2264 44),Z3489,(R Z4920 u76 76)⟩,⟨⟨(R u88 (R u84 Z1227 84) 88),(R Z6928 u83 83),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,(R u113 Z2535 113),Z3799,(R Z5660 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6019 u68 68) u116 116),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1800,(R Z7292 u82 82),Z1800,Z1800⟩,(R Z2989 u26 26),Z4366⟩,⟨⟨(R Z484 u26 26),(R Z6254 u83 83),(R Z484 u26 26),(R Z484 u26 26)⟩,(R Z2134 u106 106),(R u127 Z3253 127),Z4718⟩,⟨⟨(R u15 Z765 15),(R (R Z6749 u68 68) u82 82),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2354,Z3594,(R (R Z5019 u76 76) u124 124)⟩,⟨⟨(R u90 Z1333 90),(R Z6998 u116 116),(R u90 Z1333 90),(R u90 Z1333 90)⟩,(R u113 Z2573 113),Z3875,(R (R (R Z5736 u96 96) u106 106) u124 124)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z6079,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),Z7440,(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,(R u63 Z3140 63),(R Z4516 u96 96)⟩,⟨⟨(R u79 Z645 79),(R Z6522 u116 116),(R u79 Z645 79),(R u79 Z645 79)⟩,Z2153,(R u63 Z3274 63),(R Z4761 u106 106)⟩,⟨⟨(R Z941 u20 20),(R Z6837 u68 68),(R Z941 u20 20),(R Z941 u20 20)⟩,Z2384,Z3644,(R Z5053 u76 76)⟩,⟨⟨Z1500,(R Z7052 u82 82),Z1500,Z1500⟩,(R u113 Z2731 113),Z4018,(R Z5773 u106 106)⟩⟩,⟨⟨⟨(R u15 Z308 15),Z6135,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z7728,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,Z3200,Z4578⟩,⟨⟨Z705,Z6595,Z705,Z705⟩,(R u44 Z2248 44),Z3393,(R Z4886 u106 106)⟩,⟨⟨(R u22 Z1086 22),Z6891,(R u22 Z1086 22),(R u22 Z1086 22)⟩,(R u104 Z2495 104),Z3729,(R Z5155 u124 124)⟩,⟨⟨(R u63 (R u15 Z1569 15) 63),Z7159,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z2814 63),(R Z4092 u76 76),Z5828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5869 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1735 u38 38),(R Z7201 u82 82),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u49 Z2932 49),Z4178⟩,⟨⟨(R u1 Z426 1),(R Z6210 u82 82),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u104 Z2066 104),Z3229,Z4680⟩,⟨⟨(R u79 Z748 79),(R Z6720 u68 68),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2304,Z3498,(R (R Z5000 u76 76) u124 124)⟩,⟨⟨(R Z1260 u26 26),Z6936,(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u113 Z2540 113),Z3830,(R Z5692 u106 106)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z6031,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1818,(R Z7349 u83 83),Z1818,Z1818⟩,(R (R Z3012 u106 106) u124 124),(R (R Z4444 u91 91) u106 106)⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z6310,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,(R u44 Z2140 44),(R u127 Z3259 127),Z4726⟩,⟨⟨(R u79 Z786 79),(R (R Z6760 u68 68) u82 82),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2361,Z3615,(R Z5033 u76 76)⟩,⟨⟨Z1361,(R Z7031 u116 116),Z1361,Z1361⟩,(R u49 Z2598 49),Z3881,(R (R Z5750 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6091 u116 116),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1894 u38 38),Z7484,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3154 127),(R Z4534 u96 96)⟩,⟨⟨(R u79 Z658 79),Z6535,(R u79 Z658 79),(R u79 Z658 79)⟩,(R u44 Z2197 44),Z3317,(R Z4849 u96 96)⟩,⟨⟨Z1064,(R (R Z6845 u68 68) u116 116),Z1064,Z1064⟩,(R u102 Z2394 102),Z3651,(R Z5127 u96 96)⟩,⟨⟨(R u22 Z1508 22),(R Z7066 u83 83),(R u22 Z1508 22),(R u22 Z1508 22)⟩,(R u113 Z2745 113),Z4034,(R Z5781 u124 124)⟩⟩,⟨⟨⟨(R u15 Z320 15),Z6154,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z7738 u116 116),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,Z3208,Z4586⟩,⟨⟨Z717,Z6623,Z717,Z717⟩,(R u44 Z2252 44),Z3412,Z4897⟩,⟨⟨(R u22 Z1096 22),(R (R Z6901 u82 82) u83 83),(R u22 Z1096 22),(R u22 Z1096 22)⟩,(R u49 Z2511 49),Z3756,(R Z5173 u106 106)⟩,⟨⟨(R u127 (R u79 Z1599 79) 127),Z7168,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z2846 127),(R Z4104 u76 76),(R Z5835 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5844 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z7173 u82 82) u83 83),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,Z2859,(R Z4118 u76 76)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z6163,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u102 Z1975 102),(R Z7763 u116 116),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z3218,Z4638⟩,⟨⟨Z723,Z6695,Z723,Z723⟩,(R u44 Z2257 44),Z3455,(R Z4903 u124 124)⟩,⟨⟨(R Z1153 u24 24),(R Z6913 u82 82),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u113 Z2527 113),Z3763,Z5186⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5958 u68 68),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1762 u106 106),(R Z7246 u82 82),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u113 Z2953 113),Z4330⟩,⟨⟨(R u65 Z446 65),(R Z6226 u82 82),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u104 (R u102 Z2071 102) 104),(R u63 Z3239 63),Z4696⟩,⟨⟨Z758,(R (R Z6731 u68 68) u82 82),Z758,Z758⟩,Z2344,Z3536,(R (R Z5009 u76 76) u96 96)⟩,⟨⟨(R u92 (R u90 Z1318 90) 92),Z6960,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,(R u49 Z2546 49),Z3847,(R Z5716 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6050,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u44 Z1827 44),(R Z7387 u83 83),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R (R Z3068 u91 91) u124 124),(R Z4486 u106 106)⟩,⟨⟨(R u44 Z580 44),Z6406,(R u44 Z580 44),(R u44 Z580 44)⟩,Z2146,(R u63 Z3267 63),(R Z4743 u76 76)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6777 u68 68) u83 83),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R Z2373 u38 38),Z3632,(R (R (R Z5040 u76 76) u106 106) u124 124)⟩,⟨⟨Z1490,(R (R Z7037 u82 82) u83 83),Z1490,Z1490⟩,Z2658,(R Z3974 u76 76),Z5764⟩⟩,⟨⟨⟨(R u22 Z259 22),(R Z6102 u82 82),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1911,(R Z7630 u116 116),Z1911,Z1911⟩,Z3191,(R (R Z4546 u96 96) u124 124)⟩,⟨⟨Z689,Z6555,Z689,Z689⟩,(R Z2238 u108 108),Z3327,(R Z4861 u106 106)⟩,⟨⟨(R Z1074 u86 86),(R Z6873 u68 68),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u127 (R u79 Z2437 79) 127),Z3670,(R Z5138 u96 96)⟩,⟨⟨Z1516,(R Z7125 u116 116),Z1516,Z1516⟩,(R u102 Z2787 102),(R Z4062 u76 76),(R Z5818 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5849 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7191 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2885 u24 24) u40 40),(R Z4146 u96 96)⟩,⟨⟨(R u88 Z382 88),(R Z6182 u82 82),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u104 Z2009 104),(R Z7794 u116 116),(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z3222,(R Z4652 u106 106)⟩,⟨⟨(R u15 Z732 15),Z6710,(R u15 Z732 15),(R u15 Z732 15)⟩,(R u44 Z2261 44),Z3464,(R Z4917 u76 76)⟩,⟨⟨(R Z1181 u83 83),(R Z6917 u83 83),(R Z1181 u83 83),(R Z1181 u83 83)⟩,(R u113 Z2532 113),Z3773,(R (R Z5650 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5970 u68 68),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1789,(R Z7288 u82 82),Z1789,Z1789⟩,Z2965,Z4356⟩,⟨⟨(R Z480 u26 26),(R Z6234 u83 83),(R Z480 u26 26),(R Z480 u26 26)⟩,Z2108,(R u127 Z3249 127),Z4710⟩,⟨⟨(R u15 Z762 15),(R Z6746 u68 68),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2349,Z3553,(R Z5015 u76 76)⟩,⟨⟨(R u92 (R u90 Z1326 90) 92),(R Z6989 u116 116),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,(R u49 Z2550 49),Z3868,(R Z5731 u96 96)⟩⟩,⟨⟨⟨Z146,Z6067,Z146,Z146⟩,⟨Z1834,Z7435,Z1834,Z1834⟩,(R u63 Z3128 63),(R Z4506 u124 124)⟩,⟨⟨(R u15 Z631 15),Z6494,(R u15 Z631 15),(R u15 Z631 15)⟩,(R u44 Z2150 44),(R u63 Z3271 63),(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z6816 u68 68),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,Z2378,Z3639,(R Z5048 u76 76)⟩,⟨⟨Z1496,(R Z7044 u82 82),Z1496,Z1496⟩,(R u49 Z2706 49),(R Z4006 u96 96),(R Z5770 u106 106)⟩⟩,⟨⟨⟨(R u102 Z291 102),Z6126,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z7696,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,Z3197,(R Z4564 u106 106)⟩,⟨⟨Z696,Z6563,Z696,Z696⟩,(R u44 Z2245 44),Z3357,(R Z4881 u124 124)⟩,⟨⟨(R u22 Z1083 22),(R Z6884 u82 82),(R u22 Z1083 22),(R u22 Z1083 22)⟩,Z2454,Z3701,Z5149⟩,⟨⟨(R u90 Z1545 90),(R Z7134 u116 116),(R u90 Z1545 90),(R u90 Z1545 90)⟩,Z2806,(R (R Z4080 u76 76) u96 96),(R Z5822 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5858 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7198 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u104 (R u88 Z2905 88) 104),Z4168⟩,⟨⟨(R u1 Z414 1),(R Z6199 u82 82),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z7852 u116 116),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,Z3226,(R Z4662 u106 106)⟩,⟨⟨(R u79 Z744 79),(R (R Z6715 u68 68) u83 83),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2295,Z3493,(R (R Z4991 u76 76) u96 96)⟩,⟨⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z6930 u83 83),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,(R u113 Z2536 113),Z3823,(R (R Z5661 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6022 u68 68),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1808,(R Z7296 u83 83),Z1808,Z1808⟩,(R Z2990 u26 26),(R Z4422 u91 91)⟩,⟨⟨(R Z485 u26 26),(R Z6278 u83 83),(R Z485 u26 26),(R Z485 u26 26)⟩,(R u44 Z2137 44),(R u127 Z3254 127),Z4720⟩,⟨⟨(R u15 Z766 15),(R (R Z6751 u68 68) u82 82),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2355,Z3595,(R Z5020 u76 76)⟩,⟨⟨(R u90 (R Z1339 u82 82) 90),Z6999,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,(R u113 Z2575 113),Z3877,(R (R Z5737 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6086,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1871,(R Z7441 u116 116),Z1871,Z1871⟩,(R u127 Z3151 127),(R Z4522 u96 96)⟩,⟨⟨(R u79 Z646 79),Z6526,(R u79 Z646 79),(R u79 Z646 79)⟩,Z2154,(R u127 Z3293 127),Z4767⟩,⟨⟨Z1023,(R Z6839 u68 68),Z1023,Z1023⟩,(R u102 Z2388 102),Z3645,(R (R Z5054 u76 76) u124 124)⟩,⟨⟨(R u22 Z1502 22),(R Z7057 u83 83),(R u22 Z1502 22),(R u22 Z1502 22)⟩,(R u113 Z2733 113),(R Z4022 u106 106),Z5775⟩⟩,⟨⟨⟨(R u15 Z309 15),Z6139,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z7729,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,Z3201,(R Z4581 u124 124)⟩,⟨⟨Z708,Z6615,Z708,Z708⟩,(R u44 Z2249 44),Z3395,(R (R Z4887 u106 106) u124 124)⟩,⟨⟨(R u22 Z1093 22),(R Z6898 u116 116),(R u22 Z1093 22),(R u22 Z1093 22)⟩,(R u104 Z2500 104),Z3742,Z5156⟩,⟨⟨(R u63 (R u15 Z1572 15) 63),(R Z7160 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 Z2815 63),(R (R Z4096 u76 76) u106 106),Z5829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5871 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1736,(R (R Z7224 u82 82) u116 116),Z1736,Z1736⟩,(R u113 Z2940 113),(R Z4184 u124 124)⟩,⟨⟨(R u65 Z434 65),(R Z6218 u82 82),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u104 (R u102 Z2067 102) 104),(R u63 Z3232 63),Z4684⟩,⟨⟨(R u79 Z749 79),(R Z6721 u68 68),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2326,Z3500,(R Z5001 u76 76)⟩,⟨⟨(R u90 Z1267 90),Z6937,(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u49 Z2542 49),Z3831,(R Z5707 u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6034 u82 82),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u44 Z1820 44),(R Z7351 u83 83),(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z3018,(R Z4454 u91 91)⟩,⟨⟨(R u15 Z518 15),Z6311,(R u15 Z518 15),(R u15 Z518 15)⟩,Z2141,(R u127 Z3261 127),(R Z4730 u124 124)⟩,⟨⟨(R u79 Z788 79),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u79 Z788 79),(R u79 Z788 79)⟩,Z2364,Z3617,(R (R Z5034 u76 76) u124 124)⟩,⟨⟨Z1452,Z7032,Z1452,Z1452⟩,(R u49 Z2610 49),Z3885,(R (R Z5752 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6094,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1896 u38 38),(R Z7486 u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3162 127),(R Z4538 u96 96)⟩,⟨⟨(R u79 Z660 79),Z6539,(R u79 Z660 79),(R u79 Z660 79)⟩,Z2229,Z3318,(R (R Z4852 u96 96) u106 106)⟩,⟨⟨Z1065,(R Z6846 u68 68),Z1065,Z1065⟩,(R u63 (R u15 Z2411 15) 63),Z3661,(R Z5131 u106 106)⟩,⟨⟨(R u22 Z1509 22),(R Z7067 u83 83),(R u22 Z1509 22),(R u22 Z1509 22)⟩,Z2753,Z4038,(R Z5784 u124 124)⟩⟩,⟨⟨⟨(R u79 Z340 79),Z6155,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z7739,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,Z3210,(R Z4622 u106 106)⟩,⟨⟨Z719,Z6627,Z719,Z719⟩,(R u44 Z2253 44),Z3417,Z4898⟩,⟨⟨(R (R u22 Z1098 22) u24 24),(R Z6902 u82 82),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,(R u49 Z2515 49),Z3758,(R Z5174 u106 106)⟩,⟨⟨(R (R Z1627 u24 24) u28 28),Z7169,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,(R u127 Z2847 127),(R Z4108 u76 76),(R Z5837 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15425 ok15425)
