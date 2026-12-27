import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s32185 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211569) (lf 6125057699778824273932) (lf 57349)) (node (lf 6510092321) (lf 981897979403911246) (lf 7969930299621600002122) (lf 6510092321)) (node (lf 14698537163) (lf 981879282807078956) (lf 14698537163) (lf 14698537163)) (node (lf 1892515) (lf 909832139095752740) (lf 1892515) (lf 1892515))) (node (node (lf 9731907717) (lf 3490145) (lf 7674728321559367811092) (lf 9731907717)) (node (lf 8633913990596238000266) (lf 1080943082922639376) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1080987069898670224) (lf 963883575726948416) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1974507) (lf 972882534818578482) (lf 1974507) (lf 1974507))) (node (node (lf 720655664502898824) (lf 1134996725959720976) (lf 8560226089090658467876) (lf 720655664502898824)) (node (lf 1548467) (lf 7822194192156302082076) (lf 1548467) (lf 1548467)) (node (lf 134704470204565) (lf 1135026961187274842) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513980628) (lf 972888583004946506) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6107389979) (lf 1135014320024813612) (lf 8117459208518689669180) (lf 6107389979)) (node (lf 516155) (lf 837765192095219752) (lf 516155) (lf 516155)) (node (lf 68725718605853) (lf 1004411577950584844) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 7305577260705321746440) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1204363) (lf 3375425) (lf 8560054939110678544396) (lf 1204363)) (node (lf 10773096719422698307588) (lf 1008922877850550356) (lf 9002983999846767853648) (lf 10773096719422698307588)) (node (lf 1810641) (lf 963864886311043116) (lf 1810641) (lf 1810641)) (node (lf 16443580645) (lf 1004400584578973734) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740957921293) (lf 3309941) (lf 8117504222524730900500) (lf 24740957921293)) (node (lf 11611234445) (lf 837748699823554576) (lf 11611234445) (lf 11611234445)) (node (lf 133605361377491) (lf 131949449314368) (lf 133605361377491) (lf 133605361377491)) (node (lf 7449960527) (lf 972882535489667132) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013723795) (lf 963877533110681628) (lf 9002857875967457067046) (lf 12013723795)) (node (lf 16443220133) (lf 7822257242551085383708) (lf 16443220133) (lf 16443220133)) (node (lf 119311441649815) (lf 860277697908342792) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615707) (lf 1044957723055947856) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384569877) (lf 10939269174) (lf 9003002003250161090620) (lf 51131384569877)) (node (lf 11953940565910645915652) (lf 117653516058664) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15101305045) (lf 1098983321835044876) (lf 15101305045) (lf 15101305045)) (node (lf 8658034785) (lf 6936723444023752441864) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630814725) (lf 3260747) (lf 9002893890470824935436) (lf 4630814725)) (node (lf 95668720124038) (lf 1080983768276009050) (lf 95668720124038) (lf 95668720124038)) (node (lf 114912858300615) (lf 1008901980485582894) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911047) (lf 1044940128051331110) (lf 16040911047) (lf 16040911047))) (node (node (lf 11611021453) (lf 3539325) (lf 7674593222366639472676) (lf 11611021453)) (node (lf 8781505959233624260750) (lf 7896161305839299887120) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158341) (lf 8855446074954330406990) (lf 64327135158341) (lf 64327135158341)) (node (lf 13577380161132323209296) (lf 1004418178778546244) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 117108525670547) (lf 10939269160) (lf 7305757423382114566186) (lf 117108525670547)) (node (lf 102816351084699) (lf 8043735265026314502172) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769429) (lf 936853734980976648) (lf 66526963769429) (lf 66526963769429)) (node (lf 14020102025499227619388) (lf 990910671653404760) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 8117414157133615939724) (lf 927848738104918074) (lf 8560226106682844512324) (lf 8117414157133615939724)) (node (lf 1035945575395639430) (lf 981902372551442472) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1827031) (lf 1004411578487455764) (lf 1827031) (lf 1827031)) (node (lf 3211529) (lf 8117414143935113560072) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617434119) (lf 3408215) (lf 7748371182666264117268) (lf 2617434119)) (node (lf 32438747504683) (lf 6862891436130552741904) (lf 32438747504683) (lf 32438747504683)) (node (lf 62127843434513) (lf 1008926169741606966) (lf 62127843434513) (lf 62127843434513)) (node (lf 15638249700) (lf 972882534281707562) (lf 15638249700) (lf 15638249700))) (node (node (lf 11745222791) (lf 878304191582781456) (lf 7969840206738331500580) (lf 11745222791)) (node (lf 7583670289) (lf 9298167898639304491024) (lf 7583670289) (lf 7583670289)) (node (lf 134704738771155) (lf 9298167936022699835476) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880275) (lf 1004417079401119814) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659209) (lf 138551552344104) (lf 8117414167024857743410) (lf 10134659209)) (node (lf 68723570745373) (lf 1080949680529866780) (lf 68723570745373) (lf 68723570745373)) (node (lf 138003542139091) (lf 666609717040283660) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345000124) (lf 1099005860212703327) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1826977) (lf 117658683621440) (lf 7748569368537659473990) (lf 1826977)) (node (lf 5973254153) (lf 7895990184446622285868) (lf 5973254153) (lf 5973254153)) (node (lf 9445746397715736690848) (lf 1044916484390510612) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3522845) (lf 7969930263337716285448) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155655) (lf 3227955) (lf 7305649320498383061004) (lf 155655)) (node (lf 1319057) (lf 1080977171206242382) (lf 8117513259410799607882) (lf 1319057)) (node (lf 129207314800843) (lf 1135001672419377196) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990851) (lf 945860936114782244) (lf 1990851) (lf 1990851))) (node (node (lf 5033271307) (lf 3195235) (lf 8560172037099036901396) (lf 5033271307)) (node (lf 4094009387) (lf 774698304369164304) (lf 4094009387) (lf 4094009387)) (node (lf 50033618214931) (lf 1008922871206674496) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175112365) (lf 1044940128856637490) (lf 16175112365) (lf 16175112365))) (node (node (lf 936836693155233928) (lf 878297595318222876) (lf 8560262117887677497380) (lf 936836693155233928)) (node (lf 12685041813) (lf 8855211860285916020764) (lf 12685041813) (lf 12685041813)) (node (lf 9002984002601856041108) (lf 105013293342740) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986667575) (lf 1004423676739420234) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698127515) (lf 927848737299611694) (lf 8560199080687033729084) (lf 14698127515)) (node (lf 1564847) (lf 963865983540641832) (lf 1564847) (lf 1564847)) (node (lf 68725718556701) (lf 1004417075508805644) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023647) (lf 9002677715489687502856) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597587) (lf 3522881) (lf 7453331359479384997900) (lf 1597587)) (node (lf 10773348923200854310916) (lf 1135023667417153620) (lf 8117540285406610391122) (lf 10773348923200854310916)) (node (lf 14832672909) (lf 9298140892434703007788) (lf 14832672909) (lf 14832672909)) (node (lf 1876165) (lf 891817740720455718) (lf 1876165) (lf 1876165))) (node (node (lf 9887652997286160605194) (lf 3424633) (lf 8117513229723985657876) (lf 9887652997286160605194)) (node (lf 846771849111306380) (lf 954842291477413904) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8043744303020015894674) (lf 8043735292514105196622) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194343) (lf 1044957721713770556) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161436819) (lf 1008913529384468508) (lf 9002893904764476096550) (lf 14161436819)) (node (lf 65424633258023) (lf 9297996768450533867548) (lf 65424633258023) (lf 65424633258023)) (node (lf 8191327264458147414166) (lf 860280996443275272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599019) (lf 972892981051457618) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663780156267462668) (lf 116559171977270) (lf 7969885260326791331908) (lf 85837127663780156267462668)) (node (lf 1630279) (lf 8053588008) (lf 1630279) (lf 1630279)) (node (lf 139103322218653) (lf 1004392886789505044) (lf 139103322218653) (lf 139103322218653)) (node (lf 8657838145) (lf 8560036922513145774088) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13221568645) (lf 3457359) (lf 9002902897670079692812) (lf 13221568645)) (node (lf 1035923583015338118) (lf 1080987066810892384) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405532684431) (lf 8265069182209072152622) (lf 131405532684431) (lf 131405532684431)) (node (lf 15503777959) (lf 860285396771553322) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 3441023) (lf 9002758795676143108132) (lf 1171471)) (node (lf 7583686701) (lf 954842293893496848) (lf 7583686701) (lf 7583686701)) (node (lf 64327672078421) (lf 9298239990318203011150) (lf 64327672078421) (lf 64327672078421)) (node (lf 16175145169) (lf 990899676335603775) (lf 16175145169) (lf 16175145169))) (node (node (lf 1220741) (lf 117653515862051) (lf 7305793452179133595690) (lf 1220741)) (node (lf 9224227824150620029082) (lf 9298113862040845713436) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564384981) (lf 972882532000006152) (lf 14564384981) (lf 14564384981)) (node (lf 16980599029) (lf 1098997064119550015) (lf 16980599029) (lf 16980599029))) (node (node (lf 270359) (lf 981886984287633466) (lf 8560235113882099269700) (lf 270359)) (node (lf 7047012421) (lf 1008926169741606952) (lf 7047012421) (lf 7047012421)) (node (lf 106390194929471084095537232) (lf 936853735786283028) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3293453) (lf 7674728314962298044424) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 7748380189865518874644) (lf 11208302727)) (node (lf 90068884532267570048622626) (lf 8264843985735028801552) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 62128917192721) (lf 1080966172667019322) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449960491) (lf 1044928579018416170) (lf 7449960491) (lf 7449960491))) (node (node (lf 1140957193) (lf 927848735286345744) (lf 7305793448880598712356) (lf 1140957193)) (node (lf 7583834129) (lf 783712100156768284) (lf 7583834129) (lf 7583834129)) (node (lf 121510330785941) (lf 981902374564741206) (lf 121510330785941) (lf 121510330785941)) (node (lf 16309182643) (lf 1004421477447696454) (lf 16309182643) (lf 16309182643))) (node (node (lf 1777815) (lf 107213926957100) (lf 8560262125584258891826) (lf 1777815)) (node (lf 12685107373) (lf 94561624227880) (lf 12685107373) (lf 12685107373)) (node (lf 120410684874907) (lf 860278797688422412) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056863) (lf 6272523563778688778248) (lf 1056863) (lf 1056863))) (node (node (lf 1826971) (lf 123156241842240) (lf 9002947965552190685254) (lf 1826971)) (node (lf 7047094281) (lf 783720901215895596) (lf 7047094281) (lf 7047094281)) (node (lf 876647) (lf 1099000914557960212) (lf 876647) (lf 876647)) (node (lf 3178789) (lf 8117513223126915891208) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 8117306059743079727116) (lf 1138821)) (node (lf 319523) (lf 1135020366734786638) (lf 8560280153176907939914) (lf 319523)) (node (lf 14832722117) (lf 927836089292013612) (lf 14832722117) (lf 14832722117)) (node (lf 1876069) (lf 990896932388569124) (lf 1876069) (lf 1876069))) (node (node (lf 11476770955) (lf 3506539) (lf 7969885233938512265236) (lf 11476770955)) (node (lf 33538124898317) (lf 8043555114444149587984) (lf 33538124898317) (lf 33538124898317)) (node (lf 102158438020455122562727954) (lf 1008923970718318656) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2072805) (lf 882810542942093372) (lf 2072805) (lf 2072805))) (node (node (lf 3422724115) (lf 878304192388087836) (lf 6936741474914936373286) (lf 3422724115)) (node (lf 16443138197) (lf 783712101364776988) (lf 16443138197) (lf 16443138197)) (node (lf 48934106587207) (lf 118760074371160) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077785) (lf 1098989372571549770) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698111115) (lf 1008901984982138926) (lf 9002947960054632546364) (lf 14698111115)) (node (lf 581699) (lf 1135002771930857512) (lf 581699) (lf 581699)) (node (lf 139103322218715) (lf 972854491702034444) (lf 139103322218715) (lf 139103322218715)) (node (lf 1827007) (lf 6936714436824497684488) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 8117414146134136815628) (lf 1409359877)) (node (lf 30239321546759) (lf 1008923977362178134) (lf 9003002015344788996178) (lf 30239321546759)) (node (lf 1695823) (lf 1080958476622889004) (lf 1695823) (lf 1695823)) (node (lf 1892455) (lf 936853736994242598) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743115) (lf 3539321) (lf 8560262109091584475156) (lf 95117487743115)) (node (lf 61026049810471) (lf 79172890787856) (lf 61026049810471) (lf 61026049810471)) (node (lf 1744981) (lf 8043744299713359953998) (lf 1744981) (lf 1744981)) (node (lf 16040943791) (lf 1004411581708681284) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182981046450943836164) (lf 1135014318951071772) (lf 7969939287029645459494) (lf 10182981046450943836164)) (node (lf 33539064487979) (lf 1080949679992602652) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777753) (lf 882780300131205128) (lf 1777753) (lf 1777753)) (node (lf 16846315707) (lf 990907373118521426) (lf 16846315707) (lf 16846315707))) (node (node (lf 88521223348365) (lf 119859854393398) (lf 7674755369545411149892) (lf 88521223348365)) (node (lf 5839052807) (lf 1008919572671741992) (lf 5839052807) (lf 5839052807)) (node (lf 9298167940976811344028) (lf 860285395295158292) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304157569248) (lf 7674611221371986198536) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 11074183301) (lf 3162451) (lf 9002947933666353479692) (lf 11074183301)) (node (lf 2751782921) (lf 1135030262339436640) (lf 2751782921) (lf 2751782921)) (node (lf 8781650092566125265038) (lf 8265105211006091182126) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121098345) (lf 1004410480452206634) (lf 8121098345) (lf 8121098345))) (node (node (lf 5301723143) (lf 116561319460899) (lf 7674611236765148987428) (lf 5301723143)) (node (lf 4362461201) (lf 8855401004873196158992) (lf 4362461201) (lf 4362461201)) (node (lf 64327403610133) (lf 963886876543598676) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679251) (lf 1044942878508122180) (lf 7852679251) (lf 7852679251))) (node (node (lf 14295474325) (lf 119857706909736) (lf 7674737340853250474026) (lf 14295474325)) (node (lf 35738222026797) (lf 9298122869240100470812) (lf 35738222026797) (lf 35738222026797)) (node (lf 1794139) (lf 1004423672310235144) (lf 1794139) (lf 1794139)) (node (lf 141304224719069) (lf 1044956072647655516) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 778267) (lf 1080971125435793466) (lf 9002983993249698086980) (lf 778267)) (node (lf 5436399625) (lf 131949449314344) (lf 5436399625) (lf 5436399625)) (node (lf 106390194929471083827036192) (lf 1004418175557320724) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3227925) (lf 8560172030501967134728) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208417415) (lf 3178845) (lf 7969795161945964691476) (lf 11208417415)) (node (lf 96218878664843) (lf 783705503087001616) (lf 96218878664843) (lf 96218878664843)) (node (lf 14027448465) (lf 8265096210403906191418) (lf 14027448465) (lf 14027448465)) (node (lf 2056427) (lf 882810542271004722) (lf 2056427) (lf 2056427))) (node (node (lf 5435957257) (lf 963877532305375248) (lf 8117450188125295378468) (lf 5435957257)) (node (lf 32439284424723) (lf 1008892084880736284) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510599237829) (lf 9298167937122211463254) (lf 121510599237829) (lf 121510599237829)) (node (lf 68727597867109) (lf 1044943972181205062) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1319049) (lf 963877534184423468) (lf 7674728343549600366652) (lf 1319049)) (node (lf 139100906021037) (lf 954857684640038952) (lf 139100906021037) (lf 139100906021037)) (node (lf 9224371956933029609626) (lf 860285394758287372) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974943) (lf 7674476113383164837896) (lf 974943) (lf 974943))) (node (node (lf 1564815) (lf 10939727936) (lf 9002956972751445442630) (lf 1564815)) (node (lf 12101532535098593280008) (lf 1008900880973873196) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1892581) (lf 860285396368900132) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 8560280116893024223240) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 6936741460621285212172) (lf 1138823)) (node (lf 1368227) (lf 981901277938794580) (lf 8117513262709334491216) (lf 1368227)) (node (lf 1663117) (lf 9298113870836938735660) (lf 1663117) (lf 1663117)) (node (lf 7852564549) (lf 1098983323445657636) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624369291) (lf 3482023) (lf 7748542319452104507412) (lf 13624369291)) (node (lf 33538124849165) (lf 783705504295010320) (lf 33538124849165) (lf 33538124849165)) (node (lf 118211795902611) (lf 1080983764853276736) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135039063198040236) (lf 909832140706365500) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 10134659219) (lf 927848736091652124) (lf 7674692302657953431590) (lf 10134659219)) (node (lf 1351829) (lf 9297942725255005323292) (lf 1351829) (lf 1351829)) (node (lf 103367511432038939215151126) (lf 1004379691844468744) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872496543863466164312) (lf 1004421478118785104) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 33537051025429) (lf 107214061633582) (lf 8117540273311982485564) (lf 33537051025429)) (node (lf 1630403) (lf 1080966172666970152) (lf 1630403) (lf 1630403)) (node (lf 121510733455517) (lf 1004423672578670604) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067569) (lf 7969732104954111623176) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483134469) (lf 3457353) (lf 7674728317161321299980) (lf 2483134469)) (node (lf 56628540137479) (lf 117660831383638) (lf 9003056061838852423768) (lf 56628540137479)) (node (lf 61028197556239) (lf 837765192497971246) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040927463) (lf 972882534013272102) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743109) (lf 3391869) (lf 9003056024455457079316) (lf 95117487743109)) (node (lf 855780147877691534) (lf 8265069165716397735952) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48933972369429) (lf 9298122896727891165262) (lf 48933972369429) (lf 48933972369429)) (node (lf 8855513644349823500462) (lf 936856487451033668) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1243039678521843716) (lf 107214061027368) (lf 9002983976757023670310) (lf 1243039678521843716)) (node (lf 103916399648939) (lf 8043708243428550230044) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510288983) (lf 1004411577682149384) (lf 6510288983) (lf 6510288983)) (node (lf 9298289549712696230074) (lf 1098993770618060882) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121508719730829) (lf 138551552344118) (lf 9002920942854914785348) (lf 121508719730829)) (node (lf 127007486173319) (lf 1008922871206674472) (lf 127007486173319) (lf 127007486173319)) (node (lf 778327) (lf 882786897200971796) (lf 778327) (lf 778327)) (node (lf 3260675) (lf 7305757404690416893960) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1105927) (lf 3293523) (lf 8560280119092047478796) (lf 1105927)) (node (lf 7046766629) (lf 1135039060579942512) (lf 7046766629) (lf 7046766629)) (node (lf 7583965263) (lf 9298239972726016966702) (lf 7583965263) (lf 7583965263)) (node (lf 108807751488355205487820840) (lf 1004413778987139114) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11745239183) (lf 878297594512916496) (lf 7305757420083579682852) (lf 11745239183)) (node (lf 3020234769) (lf 981863891657768976) (lf 3020234769) (lf 3020234769)) (node (lf 64327135043605) (lf 981901275053113428) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 1098986069003329604) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237127) (lf 131952334995496) (lf 9002947950159027896362) (lf 1237127)) (node (lf 68723570860061) (lf 9298140883638609985564) (lf 68723570860061) (lf 68723570860061)) (node (lf 104576584825608357357961290) (lf 1098983321566609416) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980549853) (lf 1098999268176199772) (lf 16980549853) (lf 16980549853))) (node (node (lf 1319067) (lf 113260637044800) (lf 7674755370644922777670) (lf 1319067)) (node (lf 5973352517) (lf 6862972516317008347180) (lf 5973352517) (lf 5973352517)) (node (lf 9445746397716005191888) (lf 990896931314827284) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3375389) (lf 7969885227341442498568) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3375457) (lf 8560136008302017871892) (lf 1122313)) (node (lf 102816082649227) (lf 954842291477217296) (lf 102816082649227) (lf 102816082649227)) (node (lf 16175079633) (lf 8265123232001670463546) (lf 16175079633) (lf 16175079633)) (node (lf 16846250187) (lf 936853737799548978) (lf 16846250187) (lf 16846250187))) (node (node (lf 114908697059465) (lf 1008913528579162128) (lf 7969885242734605287460) (lf 114908697059465)) (node (lf 12550824083) (lf 6420241642551826022428) (lf 12550824083) (lf 12550824083)) (node (lf 119311307415701) (lf 1008926171352268890) (lf 119311307415701) (lf 119311307415701)) (node (lf 13724936103172250566740) (lf 1099000917913403462) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 972865490509791368) (lf 1080958479508570156) (lf 8560172059089269456956) (lf 972865490509791368)) (node (lf 16980091037) (lf 1080958476085461032) (lf 16980091037) (lf 16980091037)) (node (lf 68725987057755) (lf 882810539720867852) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105583) (lf 9002641686692668473352) (lf 2105583) (lf 2105583))) (node (node (lf 4362346525) (lf 954876381639639118) (lf 8560280150977884684358) (lf 4362346525)) (node (lf 12175256455500754599946) (lf 9297996777246626889772) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1876131) (lf 882810541331480612) (lf 1876131) (lf 1876131)) (node (lf 3162411) (lf 7231790286609372577804) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 90117) (lf 3244337) (lf 6272631652368769122316) (lf 90117)) (node (lf 1319069) (lf 981897981551394894) (lf 8117504252211544850506) (lf 1319069)) (node (lf 15772278987) (lf 1008900880973955116) (lf 15772278987) (lf 15772278987)) (node (lf 1990891) (lf 1004413778584485924) (lf 1990891) (lf 1990891))) (node (node (lf 79174032212100) (lf 3514795) (lf 7748515297854340235284) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 79172890591248) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 1008919572671742016) (lf 1728595) (lf 1728595)) (node (lf 2072811) (lf 1004421476105519154) (lf 2072811) (lf 2072811))) (node (node (lf 7674566190327676371080) (lf 1135014318145765392) (lf 9002947946860493013028) (lf 7674566190327676371080)) (node (lf 1466533) (lf 7895981168451274506268) (lf 1466533) (lf 1466533)) (node (lf 9003002018649834406084) (lf 1080987063925211232) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 972888576562495562) (lf 2023543) (lf 2023543))) (node (node (lf 10537361555) (lf 107214061092910) (lf 8560181066288524214332) (lf 10537361555)) (node (lf 516151) (lf 95661806960680) (lf 516151) (lf 516151)) (node (lf 68725987057749) (lf 909832137485139980) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056415) (lf 7748299118475156291592) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1335435) (lf 3408193) (lf 6936777489418304241676) (lf 1335435)) (node (lf 10773348923201055662114) (lf 1080980469741125716) (lf 8560280156475442823248) (lf 10773348923201055662114)) (node (lf 14832771213) (lf 9298122878036193493036) (lf 14832771213) (lf 14832771213)) (node (lf 15638241477) (lf 860290894061338662) (lf 15638241477) (lf 15638241477))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 8560226080294565445652) (lf 80999653353768227677749252)) (node (lf 12684992677) (lf 8855274904083629555728) (lf 12684992677) (lf 12684992677)) (node (lf 120410953375891) (lf 1135039055815114816) (lf 120410953375891) (lf 120410953375891)) (node (lf 7449927759) (lf 990896933999181884) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161207443) (lf 981870486713819164) (lf 7748515307749944885286) (lf 14161207443)) (node (lf 16443220117) (lf 8264979100320919928860) (lf 16443220117) (lf 16443220117)) (node (lf 135804116164807) (lf 1004392885984198664) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615675) (lf 1098992666072973375) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569869) (lf 13086752822) (lf 9003056046445689634876) (lf 51131384569869)) (node (lf 15369674949) (lf 119852807749672) (lf 15369674949) (lf 15369674949)) (node (lf 139103322218709) (lf 1098955282677751820) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658034753) (lf 7674593206973476683784) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9463472261) (lf 3359055) (lf 7674737324360576057356) (lf 9463472261)) (node (lf 126455515504802) (lf 1080983770423492698) (lf 126455515504802) (lf 126455515504802)) (node (lf 131405666967751) (lf 1080959575597252654) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911015) (lf 1044957720237375526) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537246853) (lf 3359103) (lf 7969741127546529169444) (lf 10537246853)) (node (lf 3154485289) (lf 8043735258429244735504) (lf 3154485289) (lf 3154485289)) (node (lf 46734814781461) (lf 1008919574282502222) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194345) (lf 972885284470063172) (lf 16175194345) (lf 16175194345))) (node (node (lf 10537312389) (lf 13086752808) (lf 7674692304856976687146) (lf 10537312389)) (node (lf 138001260109995) (lf 8265096193911231774748) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901717) (lf 1004417075240370184) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658288700) (lf 1004423677678944344) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414155484147122316) (lf 954865386523361338) (lf 9002947964452679057476) (lf 8117414155484147122316)) (node (lf 8486466157489704943750) (lf 1008923970718318632) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1827023) (lf 909832138022010900) (lf 1827023) (lf 1827023)) (node (lf 3178765) (lf 8560136001704948105224) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 7969732111551181389844) (lf 4765048839)) (node (lf 32438613270539) (lf 702640711002193936) (lf 32438613270539) (lf 32438613270539)) (node (lf 7584096337) (lf 123153356161078) (lf 7584096337) (lf 7584096337)) (node (lf 16108036326) (lf 990896932791222314) (lf 16108036326) (lf 16108036326))) (node (node (lf 13892706439) (lf 89619861864464) (lf 8117414159328276348964) (lf 13892706439)) (node (lf 4362412049) (lf 1080943083460100112) (lf 4362412049) (lf 4362412049)) (node (lf 119311307530389) (lf 1135023662652391508) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880243) (lf 945864786217418822) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237141) (lf 783720904101576748) (lf 8560136024794692288562) (lf 1237141)) (node (lf 11658630518499585654812) (lf 9298239962830412316700) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 121510733439131) (lf 1004384090159480844) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056891) (lf 1099005867393450088) (lf 1056891) (lf 1056891))) (node (node (lf 1269911) (lf 117660831105088) (lf 7969930297422576746566) (lf 1269911)) (node (lf 7046995977) (lf 8043564137036567134252) (lf 7046995977) (lf 7046995977)) (node (lf 843877) (lf 1044957719029415956) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 8117504215927661133832) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155659) (lf 3309875) (lf 7674584201973245181964) (lf 155659)) (node (lf 1843361) (lf 1080977173353726030) (lf 8117540281008563880010) (lf 1843361)) (node (lf 8634058124478159274122) (lf 7822347323339725979692) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990819) (lf 1004418176631062564) (lf 1990819) (lf 1990819))) (node (node (lf 5033517067) (lf 3309923) (lf 9002893894868871446548) (lf 5033517067)) (node (lf 3020251149) (lf 774698305040252944) (lf 3020251149) (lf 3020251149)) (node (lf 102158438020456222141603906) (lf 1080980466318344256) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2072817) (lf 1044932977064927282) (lf 2072817) (lf 2072817))) (node (node (lf 936836693155217544) (lf 89620667088924) (lf 9002983975657512042532) (lf 936836693155217544)) (node (lf 16443220147) (lf 774704905868115996) (lf 16443220147) (lf 16443220147)) (node (lf 9003002017000365523092) (lf 105014501302310) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880279) (lf 1044946177043005514) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627475) (lf 954858784151855150) (lf 7969930291925018607676) (lf 12550627475)) (node (lf 11806492703664705601568) (lf 1008901980485435432) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 12839366271999406669852) (lf 945860934504169484) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023615) (lf 6125057697579801018376) (lf 2023615) (lf 2023615)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7674692288364302270476) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 981902377450422358) (lf 8560262143176444936274) (lf 1026915284114751620)) (node (lf 1613965) (lf 8855446056262632734764) (lf 1613965) (lf 1613965)) (node (lf 1876133) (lf 1004411579695415334) (lf 1876133) (lf 1876133))) (node (node (lf 9887652997285959254020) (lf 3449251) (lf 8560235087493820203028) (lf 9887652997285959254020)) (node (lf 1433647) (lf 963849490866372624) (lf 1433647) (lf 1433647)) (node (lf 8929188018558074372242) (lf 8265096221399022469198) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194319) (lf 1099000917242314812) (lf 16175194319) (lf 16175194319))) (node (node (lf 7748434236364146507923) (lf 1080971123422527516) (lf 8560181054193896308774) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 954848888547180572) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798002144061571222) (lf 1004400582565707784) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599003) (lf 972892974609006674) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736230924) (lf 116561319460918) (lf 8117459212916736180292) (lf 85837127663781805736230924)) (node (lf 5839118407) (lf 138546787123240) (lf 5839118407) (lf 5839118407)) (node (lf 16980353237) (lf 860278798225293332) (lf 16980353237) (lf 16980353237)) (node (lf 17249050865) (lf 6936741458422261956616) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10000375941) (lf 3490127) (lf 7969930265536739541004) (lf 10000375941)) (node (lf 2751782949) (lf 1080987068958376032) (lf 2751782949) (lf 2751782949)) (node (lf 8781650092566125297862) (lf 8855364992568851546158) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9076870068535266164902) (lf 1004400584847409194) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3154255887) (lf 3506559) (lf 6936741473815424745508) (lf 3154255887)) (node (lf 4362461225) (lf 9298113855443775946768) (lf 4362461225) (lf 4362461225)) (node (lf 51133264076821) (lf 1135020364117508174) (lf 51133264076821) (lf 51133264076821)) (node (lf 17248952529) (lf 990899682979577924) (lf 17248952529) (lf 17248952529))) (node (node (lf 1745045) (lf 117658683621416) (lf 7674728333653995716650) (lf 1745045)) (node (lf 9224227824150619963546) (lf 8043744272225569259548) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101272279) (lf 972852292678778888) (lf 15101272279) (lf 15101272279)) (node (lf 16980599005) (lf 1098997069152944216) (lf 16980599005) (lf 16980599005))) (node (node (lf 270351) (lf 981891933633462330) (lf 9002956971651933814852) (lf 270351)) (node (lf 4765294601) (lf 1080983764853276712) (lf 4765294601) (lf 4765294601)) (node (lf 106389051217826615441096736) (lf 1004417076045676564) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3326221) (lf 7748515291257270468616) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 7969741118750436147220) (lf 13355786375)) (node (lf 90068884478223274941366282) (lf 8855139796094808195088) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396716473473078771728) (lf 102262634971194) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7181262891) (lf 1098983323848310826) (lf 7181262891) (lf 7181262891))) (node (node (lf 44531361882121) (lf 954852740864573456) (lf 7674728330355460833316) (lf 44531361882121)) (node (lf 11215908652483279650832) (lf 837755296490520604) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 134704470319301) (lf 9298140915524447191126) (lf 134704470319301) (lf 134704470319301)) (node (lf 9224480056519836713138) (lf 990900782491205702) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220745) (lf 927848737165393964) (lf 9003001997752602951730) (lf 1220745)) (node (lf 12685107357) (lf 837764092583575592) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029675210) (lf 1004393985764278284) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007735) (lf 6936606350433440595976) (lf 1007735) (lf 1007735))) (node (node (lf 1237135) (lf 123158389325888) (lf 7969939304621831503942) (lf 1237135)) (node (lf 7047159817) (lf 9297942734051098345516) (lf 7047159817) (lf 7047159817)) (node (lf 942183) (lf 860278799299035172) (lf 942183) (lf 942183)) (node (lf 3195173) (lf 9002956938666584981512) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 8560027917512914272268) (lf 1204357)) (node (lf 352291) (lf 1135020368882270286) (lf 9003002010946742485066) (lf 352291)) (node (lf 1663173) (lf 8043735273822407524396) (lf 1663173) (lf 1663173)) (node (lf 7852597349) (lf 1004423674189283364) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624254603) (lf 3285391) (lf 8117459186528457113620) (lf 13624254603)) (node (lf 4094009381) (lf 8264916043329066860560) (lf 4094009381) (lf 4094009381)) (node (lf 102158438020456222074355730) (lf 1080981565829988416) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980418733) (lf 882808887433527356) (lf 16980418733) (lf 16980418733))) (node (node (lf 5570207763) (lf 89620667170844) (lf 7231970444888118886438) (lf 5570207763)) (node (lf 1548453) (lf 7822203199355556839452) (lf 1548453) (lf 1548453)) (node (lf 65426781003847) (lf 120959097626716) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950943320) (lf 1098989367538212938) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14698373275) (lf 1008913530592428078) (lf 7969939299124273365052) (lf 14698373275)) (node (lf 614467) (lf 117653515976744) (lf 614467) (lf 614467)) (node (lf 123709890977949) (lf 1004421473555382284) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445859000902036996286) (lf 7231862342004387381256) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 8560136003903971360780) (lf 2483101701)) (node (lf 56628540153895) (lf 1080981569252753494) (lf 9003056058540317540434) (lf 56628540153895)) (node (lf 44535523139655) (lf 9298239971626505338924) (lf 44535523139655) (lf 44535523139655)) (node (lf 7047274567) (lf 1004417077253636134) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731940491) (lf 3187075) (lf 9002983966861419020308) (lf 9731940491)) (node (lf 96218744414351) (lf 1134986279256588304) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133264076883) (lf 8265105228598277226574) (lf 51133264076883) (lf 51133264076883)) (node (lf 16040911055) (lf 909834889686761540) (lf 16040911055) (lf 16040911055))) (node (node (lf 1243039678521843730) (lf 94568939094056) (lf 9002956955159259398182) (lf 1243039678521843730)) (node (lf 67623924949035) (lf 85769960554524) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332287348821) (lf 1004410478170505224) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846250203) (lf 1004423677276291154) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914654638221) (lf 123158389325878) (lf 7748542345840383574084) (lf 103914654638221)) (node (lf 47834057990151) (lf 1080977167783411752) (lf 47834057990151) (lf 47834057990151)) (node (lf 1826911) (lf 1004400583371014164) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 8560054936911655288840) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3195219) (lf 8117540246923703418892) (lf 13221666949)) (node (lf 7046766631) (lf 1135030264486920288) (lf 7046766631) (lf 7046766631)) (node (lf 8781650092016033906830) (lf 8855446057362144362542) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528037642281) (lf 891817740988891178) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5301985295) (lf 878287698908119056) (lf 8560054952304818077732) (lf 5301985295)) (node (lf 7583834159) (lf 963849493148254224) (lf 7583834159) (lf 7583834159)) (node (lf 64327672045637) (lf 9298122900026426048596) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852679219) (lf 1044942872669577284) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237015) (lf 119859854393384) (lf 8560181056392919564330) (lf 1237015)) (node (lf 35738222026781) (lf 8265123215508996046876) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398278219) (lf 1044940126038065160) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050845) (lf 1044956066809110620) (lf 17249050845) (lf 17249050845))) (node (node (lf 188431) (lf 107214866939962) (lf 8560280149878373056580) (lf 188431)) (node (lf 7047159879) (lf 1135039055815114792) (lf 7047159879) (lf 7047159879)) (node (lf 123709890961617) (lf 972882532805312532) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277077) (lf 9002893888271801679880) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355901063) (lf 3244381) (lf 7231970434992514236436) (lf 13355901063)) (node (lf 129204361732267) (lf 837748699420753936) (lf 129204361732267) (lf 129204361732267)) (node (lf 132506252353743) (lf 9298113878533520130106) (lf 132506252353743) (lf 132506252353743)) (node (lf 1925323) (lf 1004410480989077554) (lf 1925323) (lf 1925323))) (node (node (lf 82209907356971112272592904) (lf 981874338628845584) (lf 8560172045895129923620) (lf 82209907356971112272592904)) (node (lf 63225878470707) (lf 1080949679992406044) (lf 63225878470707) (lf 63225878470707)) (node (lf 134705007239381) (lf 1080981566367072342) (lf 134705007239381) (lf 134705007239381)) (node (lf 68727597867093) (lf 1044957722384859206) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14563942537) (lf 981891932693938220) (lf 7748515319844572790844) (lf 14563942537)) (node (lf 139100906021021) (lf 963864884028997672) (lf 139100906021021) (lf 139100906021021)) (node (lf 9224371956382669815962) (lf 860290892316508172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138689183988937637950) (lf 7969624018563054534664) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826959) (lf 13087211584) (lf 8117540278809540624454) (lf 1826959)) (node (lf 1663051) (lf 1080958476085542956) (lf 1663051) (lf 1663051)) (node (lf 1925349) (lf 1004400584444756004) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 9003001974662858768392) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 7231889365801174908940) (lf 1204359)) (node (lf 1400995) (lf 981901280086278228) (lf 9002956978249003581520) (lf 1400995)) (node (lf 14832771269) (lf 8043744281021662281772) (lf 14832771269) (lf 14832771269)) (node (lf 7852564517) (lf 1099000915631702052) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624500363) (lf 3506545) (lf 7969903248337021779988) (lf 13624500363)) (node (lf 11611234469) (lf 7822203192758487072784) (lf 11611234469) (lf 11611234469)) (node (lf 133605361361107) (lf 1080987063388209216) (lf 133605361361107) (lf 133605361361107)) (node (lf 1957999) (lf 1004413780195098684) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 954852741669879836) (lf 7969840207837843128358) (lf 10403094675)) (node (lf 2007205) (lf 837755296490635292) (lf 2007205) (lf 2007205)) (node (lf 103367511432038939215052822) (lf 860268901815189512) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13872528070710259417176) (lf 990906273405468735) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 33537319477269) (lf 1135014320159031342) (lf 8560262131081817030716) (lf 33537319477269)) (node (lf 1663171) (lf 1135009369000722472) (lf 1663171) (lf 1663171)) (node (lf 16980353243) (lf 1044940126306500620) (lf 16980353243) (lf 16980353243)) (node (lf 8658067553) (lf 8117306057544056471560) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630618117) (lf 3490121) (lf 7969876222341210996748) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 1135024766928781398) (lf 9003056064037875679324) (lf 88858040197222780681601030)) (node (lf 100948774286038799349235726) (lf 7822257252446690033710) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577798375) (lf 1004421475300212774) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731940485) (lf 3416479) (lf 6936723459416915230756) (lf 9731940485)) (node (lf 1071961176664260774) (lf 8855364976076177129488) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995625029) (lf 8265123242996786741326) (lf 51132995625029) (lf 51132995625029)) (node (lf 1974385) (lf 1004417079266902084) (lf 1974385) (lf 1974385))) (node (node (lf 10537312403) (lf 10939187240) (lf 8560280133385698639910) (lf 10537312403)) (node (lf 103916399583387) (lf 8265069172313467502620) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526963769431) (lf 909832137216704520) (lf 66526963769431) (lf 66526963769431)) (node (lf 2072701) (lf 1098993765584724050) (lf 2072701) (lf 2072701))) (node (node (lf 6936696433977169445004) (lf 102265520652346) (lf 7748569367438147846212) (lf 6936696433977169445004)) (node (lf 1035945575865442498) (lf 1080980466318344232) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 778319) (lf 1004410478975811604) (lf 778319) (lf 778319)) (node (lf 3285391) (lf 7674692286165279014920) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3342675) (lf 6125057704176870785044) (lf 2617319431)) (node (lf 57727112224777) (lf 138551552344184) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465169) (lf 102258876825654) (lf 5436465169) (lf 5436465169)) (node (lf 131957033582820) (lf 936853737262678058) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13892722831) (lf 89619861782544) (lf 7453331372673524531236) (lf 13892722831)) (node (lf 7583670313) (lf 9298140877041540218896) (lf 7583670313) (lf 7583670313)) (node (lf 102762089264516544363790356) (lf 9298140914424935563348) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846332147) (lf 1099000917779185732) (lf 16846332147) (lf 16846332147))) (node (node (lf 1761431) (lf 131954482479144) (lf 8117540263416377835562) (lf 1761431)) (node (lf 35738221912093) (lf 8855446047466539712540) (lf 35738221912093) (lf 35738221912093)) (node (lf 104576584825608357357961242) (lf 1098953083654496264) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980549821) (lf 1098999263142862940) (lf 16980549821) (lf 16980549821))) (node (node (lf 1319063) (lf 113262784528448) (lf 7748542346939895201862) (lf 1319063)) (node (lf 7047094341) (lf 783720897457799212) (lf 7047094341) (lf 7047094341)) (node (lf 8302034753247350751392) (lf 990873288258060308) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3391773) (lf 8560181037701221892104) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2751602697) (lf 3408225) (lf 9002857866071852417044) (lf 2751602697)) (node (lf 6862972516324592599178) (lf 963849490866176016) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15101206673) (lf 9298167921729048674362) (lf 15101206673) (lf 15101206673)) (node (lf 16846250155) (lf 1004417078058942514) (lf 16846250155) (lf 16846250155))) (node (node (lf 88520417976457) (lf 1080953530431176720) (lf 8560181053094384680996) (lf 88520417976457)) (node (lf 16308986035) (lf 774704901438930972) (lf 16308986035) (lf 16308986035)) (node (lf 134704738771093) (lf 9298167939321234718810) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662549) (lf 1004417079669555274) (lf 16443662549) (lf 16443662549))) (node (node (lf 1269787) (lf 1080971124496269356) (lf 9002893916859104002108) (lf 1269787)) (node (lf 1135011022429847708) (lf 94566053412904) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 53332555816989) (lf 882782499154460684) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105567) (lf 6051198663690790535176) (lf 2105567) (lf 2105567))) (node (node (lf 6509830173) (lf 954876383787122766) (lf 9003002008747719229510) (lf 6509830173)) (node (lf 12175328513094792527882) (lf 927836086473326636) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1925351) (lf 1004410480049553444) (lf 1925351) (lf 1925351)) (node (lf 3195179) (lf 7674512144379207122956) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 155653) (lf 3162419) (lf 6936714439023520940044) (lf 155653)) (node (lf 10805813393) (lf 1008919577168183374) (lf 9002947967751213940810) (lf 10805813393)) (node (lf 15772377291) (lf 1080958476085624876) (lf 15772377291) (lf 15772377291)) (node (lf 1925315) (lf 936853736860024868) (lf 1925315) (lf 1925315))) (node (node (lf 1138699) (lf 3539297) (lf 7969876226739257507860) (lf 1138699)) (node (lf 1417261) (lf 1134986279256391696) (lf 1417261) (lf 1417261)) (node (lf 50033618231379) (lf 1080977167783411776) (lf 50033618231379) (lf 50033618231379)) (node (lf 1925293) (lf 990896933328093234) (lf 1925293) (lf 1925293))) (node (node (lf 936828446616682632) (lf 89620666974236) (lf 7969939285930133831716) (lf 936828446616682632)) (node (lf 1466517) (lf 8043555121041219354652) (lf 1466517) (lf 1466517)) (node (lf 8117540287063797563540) (lf 9298240000213807661152) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121147479) (lf 1004421477716131914) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361547) (lf 95668450885678) (lf 9002902924058358759484) (lf 10537361547)) (node (lf 516143) (lf 927837185984806952) (lf 516143) (lf 516143)) (node (lf 53332555767837) (lf 909804096918732812) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056383) (lf 8117233999950018412552) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597579) (lf 3440961) (lf 7231970430594467725324) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 1080980471888609364) (lf 9003002014245277368400) (lf 88255274378863047984037892)) (node (lf 1712269) (lf 8265123224305089069100) (lf 1712269) (lf 1712269)) (node (lf 15638241445) (lf 882810541465698342) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887580933094851559428) (lf 3375481) (lf 9002947938064399990804) (lf 9887580933094851559428)) (node (lf 11611185293) (lf 9297996761853464100880) (lf 11611185293) (lf 11611185293)) (node (lf 133605092909203) (lf 138546787582016) (lf 133605092909203) (lf 133605092909203)) (node (lf 7449731119) (lf 1004423675799896124) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013756563) (lf 981874339434151964) (lf 7969876236634862157862) (lf 12013756563)) (node (lf 16443023509) (lf 8855274910680699322396) (lf 16443023509) (lf 16443023509)) (node (lf 118211661586583) (lf 860278797419986952) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255135803) (lf 1098992671106433104) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280084) (lf 113260637044790) (lf 7674737355146901635140) (lf 85837127663781805736280084)) (node (lf 14295801989) (lf 123151745286184) (lf 14295801989) (lf 14295801989)) (node (lf 16980386013) (lf 1099000914021089292) (lf 16980386013) (lf 16980386013)) (node (lf 8657969249) (lf 7969741112153366380552) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10000343173) (lf 3408207) (lf 7969885229540465754124) (lf 10000343173)) (node (lf 1035923583015338118) (lf 119859854639194) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405532717255) (lf 95665565204526) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577781959) (lf 1098983323579875366) (lf 16577781959) (lf 16577781959))) (node (node (lf 11611119757) (lf 3383707) (lf 8117315080136474017828) (lf 11611119757)) (node (lf 4362461229) (lf 8265096187314162008080) (lf 4362461229) (lf 4362461229)) (node (lf 64327135158293) (lf 9298167932724164952142) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175194321) (lf 972885278027612228) (lf 16175194321) (lf 16175194321))) (node (node (lf 1286293) (lf 113262784528424) (lf 8117414162626811232298) (lf 1286293)) (node (lf 7010609527555859234970) (lf 8855392004271011168284) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8120967257) (lf 945830694914506760) (lf 8120967257) (lf 8120967257)) (node (lf 14020102025499227422780) (lf 1044953867785855064) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 8117414157133615890572) (lf 954870335869190202) (lf 7969939303522319876164) (lf 8117414157133615890572)) (node (lf 5436399685) (lf 1080981565829988392) (lf 5436399685) (lf 5436399685)) (node (lf 1843297) (lf 909808494965243924) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 9002857859474782650376) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9597689991) (lf 3473751) (lf 8560027921910960783380) (lf 9597689991)) (node (lf 58827831877675) (lf 7600761199080276983824) (lf 58827831877675) (lf 58827831877675)) (node (lf 6510223377) (lf 954865381221597242) (lf 6510223377) (lf 6510223377)) (node (lf 16108036324) (lf 1004423674591936554) (lf 16108036324) (lf 16108036324))) (node (node (lf 13892968591) (lf 107212047908880) (lf 8560136017098110894116) (lf 13892968591)) (node (lf 7583834153) (lf 9298239956233342550032) (lf 7583834153) (lf 7583834153)) (node (lf 121510330785989) (lf 8265123247394833252438) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846315731) (lf 1004418178912763974) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237129) (lf 878297596391964716) (lf 7969876243231931924530) (lf 1237129)) (node (lf 11658900734477227884572) (lf 1134992876326813724) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 138003542139035) (lf 860277698176778252) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056887) (lf 5460866824533992112136) (lf 1056887) (lf 1056887))) (node (node (lf 1269903) (lf 119857706909760) (lf 8117504250012521594950) (lf 1269903)) (node (lf 7047159889) (lf 8264925065921484406828) (lf 7047159889) (lf 7047159889)) (node (lf 876645) (lf 1098983322371915796) (lf 876645) (lf 876645)) (node (lf 3490079) (lf 8560226073697495678984) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 7748371178268217606156) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 113260637388878) (lf 8560262138778398425162) (lf 15100813457)) (node (lf 14027415749) (lf 8265069181109560524844) (lf 14027415749) (lf 14027415749)) (node (lf 1597603) (lf 972882533879054372) (lf 1597603) (lf 1597603))) (node (node (lf 9597722763) (lf 3342691) (lf 7674737328758622568468) (lf 9597722763)) (node (lf 33538124898341) (lf 7600833256674315042832) (lf 33538124898341) (lf 33538124898341)) (node (lf 102157552558725185994768402) (lf 1135023662652096576) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980517037) (lf 1044957721042681906) (lf 16980517037) (lf 16980517037))) (node (node (lf 1204243) (lf 107212853133340) (lf 8560280132286187012132) (lf 1204243)) (node (lf 12013838485) (lf 9297933718055750565916) (lf 12013838485) (lf 12013838485)) (node (lf 9003002018649834291348) (lf 107764958093380) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577781975) (lf 1044946171204460618) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111123) (lf 954870335063883822) (lf 8117504244514963456060) (lf 14698111123)) (node (lf 1597507) (lf 1080959575597105192) (lf 1597507) (lf 1597507)) (node (lf 123709890978005) (lf 945832893937762316) (lf 123709890978005) (lf 123709890978005)) (node (lf 1958111) (lf 6272631650169745866760) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1089541) (lf 3178821) (lf 7748479264659274694668) (lf 1089541)) (node (lf 1368103) (lf 981902379597906006) (lf 9002984000946279481426) (lf 1368103)) (node (lf 1810573) (lf 1008900882584829996) (lf 1810573) (lf 1810573)) (node (lf 16443547845) (lf 909832139229970470) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887652997286160605188) (lf 3473785) (lf 9002956945263654748180) (lf 9887652997286160605188)) (node (lf 3154468903) (lf 1008885487811166224) (lf 3154468903) (lf 3154468903)) (node (lf 8929206032956583854226) (lf 8855392031758801862734) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16175194287) (lf 891820491177246788) (lf 16175194287) (lf 16175194287))) (node (node (lf 1220629) (lf 107212853674012) (lf 7969930279830390702118) (lf 1220629)) (node (lf 11437512784544503480342) (lf 981870486714056732) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076798002144061472918) (lf 1004406080123928584) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980598971) (lf 1004421478253002834) (lf 16980598971) (lf 16980598971))) (node (node (lf 86322065875085) (lf 117660831105078) (lf 8560181070686570725444) (lf 86322065875085)) (node (lf 5302181895) (lf 963883575726948392) (lf 5302181895) (lf 5302181895)) (node (lf 14832803997) (lf 1004393986301149204) (lf 14832803997) (lf 14832803997)) (node (lf 17249050849) (lf 7231889363602151653384) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11074117765) (lf 3539279) (lf 8117504218126684389388) (lf 11074117765)) (node (lf 22542605918217) (lf 123156242038880) (lf 22542605918217) (lf 22542605918217)) (node (lf 8191291231262545068174) (lf 8855392014166615818286) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1908841) (lf 860290894329774122) (lf 1908841) (lf 1908841))) (node (node (lf 5301739535) (lf 3539327) (lf 7231889378995314442276) (lf 5301739535)) (node (lf 3154452497) (lf 8043744265628499492880) (lf 3154452497) (lf 3154452497)) (node (lf 64327403610181) (lf 8043744303011894837332) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153054011731804368) (lf 990899676537126980) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10537312389) (lf 117653516083240) (lf 7969876238833885413418) (lf 10537312389)) (node (lf 9224227823600260169882) (lf 8265105201110486532124) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272277) (lf 1004421473286946824) (lf 15101272277) (lf 15101272277)) (node (lf 16980598973) (lf 1098997064119607384) (lf 16980598973) (lf 16980598973))) (node (node (lf 778273) (lf 1008913531397734458) (lf 8117540277710028996676) (lf 778273)) (node (lf 5973352519) (lf 1080987063388209192) (lf 5973352519) (lf 5973352519)) (node (lf 106390194929471084095537184) (lf 945860935041040404) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3457297) (lf 7969876220142187741192) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3440987) (lf 8560036929110215540756) (lf 11208351879)) (node (lf 90068884532266470469812234) (lf 9297861653864642740240) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15101206735) (lf 1135009369000771642) (lf 15101206735) (lf 15101206735)) (node (lf 13355992209000575352874) (lf 1099000916034355242) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 2214731789) (lf 954870333050617872) (lf 7748515306650433257508) (lf 2214731789)) (node (lf 11216124825265393434640) (lf 85766202261532) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 117112149942421) (lf 8855446079352376918102) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 1004423676470984774) (lf 2007157) (lf 2007157))) (node (node (lf 14563844233) (lf 954870334929666092) (lf 7305793462074738245692) (lf 14563844233)) (node (lf 16980091067) (lf 94562295316520) (lf 16980091067) (lf 16980091067)) (node (lf 8191345281055680184474) (lf 860280996711710732) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007711) (lf 7231754255613330292744) (lf 1007711) (lf 1007711))) (node (node (lf 1564823) (lf 131952334995520) (lf 8117513257211776352326) (lf 1564823)) (node (lf 12101532535098593296452) (lf 94562295398444) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 942187) (lf 1004393987374891044) (lf 942187) (lf 942187)) (node (lf 3227941) (lf 8117540244724680163336) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 6936723446222775697420) (lf 1335429)) (node (lf 417827) (lf 963886879429279828) (lf 9003056054142271029322) (lf 417827)) (node (lf 1810635) (lf 8265096202707324796972) (lf 1810635) (lf 1810635)) (node (lf 7047258181) (lf 1044940127917113380) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3441009) (lf 8560181044298291658772) (lf 11476787339)) (node (lf 3020201997) (lf 8855211853688846254096) (lf 3020201997) (lf 3020201997)) (node (lf 120410953392339) (lf 117655797940288) (lf 120410953392339) (lf 120410953392339)) (node (lf 1876141) (lf 1004410481660166204) (lf 1876141) (lf 1876141))) (node (node (lf 5570256915) (lf 107212853215260) (lf 7305757421183091310630) (lf 5570256915)) (node (lf 1548437) (lf 8855220867485170778140) (lf 1548437) (lf 1548437)) (node (lf 47834326425623) (lf 860264503768612872) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710259515496) (lf 1004418179583852624) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 8043618171440365453450) (lf 1080959579020197934) (lf 8560235109484052758588) (lf 8043618171440365453450)) (node (lf 680003) (lf 131948911968296) (lf 680003) (lf 680003)) (node (lf 14832853205) (lf 990896930777956364) (lf 14832853205) (lf 14832853205)) (node (lf 2105473) (lf 7305649318299359805448) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630585349) (lf 3375433) (lf 7305793435686459179020) (lf 4630585349)) (node (lf 30239724199943) (lf 1080981571400237142) (lf 8560280160873489334360) (lf 30239724199943)) (node (lf 61028197556295) (lf 1135001672419835948) (lf 61028197556295) (lf 61028197556295)) (node (lf 7047274535) (lf 945860936248999974) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049483) (lf 3219847) (lf 8560280123490093989908) (lf 95118293049483)) (node (lf 131403384971431) (lf 7822347307946563190800) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933972369477) (lf 8855401038958056620110) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040911023) (lf 909834883244310596) (lf 16040911023) (lf 16040911023))) (node (node (lf 1243039678052057092) (lf 107213926793256) (lf 8117540261217354580006) (lf 1243039678052057092)) (node (lf 94905178124558541550665754) (lf 1134992876326354972) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401685) (lf 891817738707189768) (lf 5973401685) (lf 5973401685)) (node (lf 16846250171) (lf 1044950569250971730) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386137229) (lf 131952334995510) (lf 7969903274725300846660) (lf 103914386137229)) (node (lf 127008023109831) (lf 963886874261880872) (lf 127008023109831) (lf 127008023109831)) (node (lf 794719) (lf 1004406080929234964) (lf 794719) (lf 794719)) (node (lf 3219847) (lf 6936777487219280986120) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 3227987) (lf 8560262104693537964044) (lf 13221798021)) (node (lf 57727112241161) (lf 131954482544752) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712209) (lf 1008901982096457774) (lf 1712209) (lf 1712209)) (node (lf 7584161833) (lf 1004411579963850794) (lf 7584161833) (lf 7584161833))) (node (node (lf 9731956875) (lf 89619861667856) (lf 8560090981101837107236) (lf 9731956875)) (node (lf 7583686673) (lf 8265123208911926280208) (lf 7583686673) (lf 7583686673)) (node (lf 51132995510293) (lf 8265123246295321624660) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986896979) (lf 1044957722250641476) (lf 7986896979) (lf 7986896979))) (node (node (lf 5838921751) (lf 123156241842216) (lf 7969930282029413957674) (lf 5838921751)) (node (lf 68723839311931) (lf 8855419025868775440412) (lf 68723839311931) (lf 68723839311931)) (node (lf 67626206978131) (lf 1044909887320743944) (lf 67626206978131) (lf 67626206978131)) (node (lf 17249050813) (lf 1044957723861254236) (lf 17249050813) (lf 17249050813))) (node (node (lf 778263) (lf 1135009371618508858) (lf 9003002007648207601732) (lf 778263)) (node (lf 5973270537) (lf 138546787581992) (lf 5973270537) (lf 5973270537)) (node (lf 141302345474257) (lf 972858889748545556) (lf 141302345474257) (lf 141302345474257)) (node (lf 3293461) (lf 7674737322161552801800) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13356032135) (lf 3277149) (lf 7674692292762348781588) (lf 13356032135)) (node (lf 102815948431499) (lf 79169132494864) (lf 102815948431499) (lf 102815948431499)) (node (lf 123709085573265) (lf 8043744288718243676218) (lf 123709085573265) (lf 123709085573265)) (node (lf 1925291) (lf 1004411580500721714) (lf 1925291) (lf 1925291))) (node (node (lf 79724190736521) (lf 981891930814890000) (lf 9002893903664964468772) (lf 79724190736521)) (node (lf 11289920813158002606098) (lf 85769960357916) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510599237781) (lf 1135024762164019286) (lf 121510599237781) (lf 121510599237781)) (node (lf 13724918087124272316500) (lf 1098987173548294214) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1777825) (lf 1008900885470511148) (lf 7969876248729490063420) (lf 1777825)) (node (lf 12684992669) (lf 981879282806915112) (lf 12684992669) (lf 12684992669)) (node (lf 1810525) (lf 846753702135431180) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 8117197971152999383048) (lf 2105595) (lf 2105595))) (node (node (lf 8191210140627507527822) (lf 138549404860480) (lf 8560262136579375169606) (lf 8191210140627507527822)) (node (lf 58829979639883) (lf 837764092986343468) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990885) (lf 860290893927120932) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 9003056017858387312648) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3277117) (lf 7305676342096147333132) (lf 1335431)) (node (lf 1466531) (lf 1008922871206674467) (lf 8117540284307098763344) (lf 1466531)) (node (lf 1712325) (lf 8265105209906579554348) (lf 1712325) (lf 1712325)) (node (lf 6778560549) (lf 860280998456541222) (lf 6778560549) (lf 6778560549))) (node (node (lf 7453250302387237781643) (lf 3178869) (lf 7748569341049868779540) (lf 7453250302387237781643)) (node (lf 103915460059277) (lf 8264925050528321617936) (lf 103915460059277) (lf 103915460059277)) (node (lf 120410819158163) (lf 123153356161088) (lf 120410819158163) (lf 120410819158163)) (node (lf 7584211023) (lf 1004417078730031164) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 954870333855924252) (lf 8117414160427787976742) (lf 12013707411)) (node (lf 2007189) (lf 85766202376220) (lf 2007189) (lf 2007189)) (node (lf 119311441748167) (lf 666607518017028104) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872528070710125199448) (lf 1004423677142073424) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 33537050976269) (lf 102265520603190) (lf 9002983988851651575868) (lf 33537050976269)) (node (lf 1728707) (lf 113254932676648) (lf 1728707) (lf 1728707)) (node (lf 14832853149) (lf 1044912086343999500) (lf 14832853149) (lf 14832853149)) (node (lf 8658067521) (lf 8560027915313891016712) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2483200005) (lf 3162443) (lf 8117450174931155845132) (lf 2483200005)) (node (lf 88859811120685952419553314) (lf 1008926174237950042) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 100949364644900102929465358) (lf 927837185984954414) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15638257863) (lf 990896932522786854) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293082253) (lf 3441021) (lf 7231871364596804927524) (lf 95118293082253)) (node (lf 1071961176664260750) (lf 927820696129224720) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045651) (lf 981897976518230094) (lf 64327672045651) (lf 64327672045651)) (node (lf 7584211049) (lf 945863686705791044) (lf 7584211049) (lf 7584211049))) (node (node (lf 1220755) (lf 13086670888) (lf 9003056034351061729318) (lf 1220755)) (node (lf 138001394393259) (lf 8855364982673246896156) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901719) (lf 909801897895477256) (lf 8120901719) (lf 8120901719)) (node (lf 68727329235005) (lf 1099000918718709842) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117288054694580748428) (lf 107214866481210) (lf 7969930296323065118788) (lf 8117288054694580748428)) (node (lf 963883583311200390) (lf 116556286296104) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1843423) (lf 891817739512496148) (lf 1843423) (lf 1843423)) (node (lf 3293443) (lf 7748479262460251439112) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3424597) (lf 6936714443421567451156) (lf 4764803079)) (node (lf 7046766601) (lf 702640709391581200) (lf 7046766601) (lf 7046766601)) (node (lf 62128917192783) (lf 131948912050230) (lf 62128917192783) (lf 62128917192783)) (node (lf 131957033582820) (lf 945860936517435434) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11745222795) (lf 107212047826960) (lf 7674692301558441803812) (lf 11745222795)) (node (lf 4362444817) (lf 8855446040869469945872) (lf 4362444817) (lf 4362444817)) (node (lf 121510599237843) (lf 8855446078252865290324) (lf 121510599237843) (lf 121510599237843)) (node (lf 16443662547) (lf 1004413780866187334) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642899) (lf 13087211560) (lf 9003001993354556440618) (lf 14429642899)) (node (lf 68723839311917) (lf 1008892086491807772) (lf 68723839311917) (lf 68723839311917)) (node (lf 104576584825608357357895706) (lf 1099000913752653832) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664395965) (lf 1099000919389798492) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319055) (lf 116559171977280) (lf 7969903275824812474438) (lf 1319055)) (node (lf 5436383241) (lf 7600842279266732589100) (lf 5436383241) (lf 5436383241)) (node (lf 9445746397716005191840) (lf 1004423673115541524) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3473693) (lf 9002902895471056437256) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740061023700435124228) (lf 3440993) (lf 7305793440084505690132) (lf 9740061023700435124228)) (node (lf 8633913991695816810658) (lf 981863889644093456) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16174948497) (lf 9298239979323086733370) (lf 16174948497) (lf 16174948497)) (node (lf 15772246187) (lf 945860937054306354) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697043081) (lf 1080971122617221136) (lf 7969903257133114802212) (lf 114908697043081)) (node (lf 133603213598867) (lf 6862963500321660567580) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206597) (lf 1080983765390327898) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549845) (lf 945866978798223434) (lf 16980549845) (lf 16980549845))) (node (node (lf 3959660571) (lf 94568939716652) (lf 7674737350748855124028) (lf 3959660571)) (node (lf 1564735) (lf 1135001672419213352) (lf 1564735) (lf 1564735)) (node (lf 68725718605909) (lf 1004410478438940684) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105535) (lf 6936642379230459625480) (lf 2105535) (lf 2105535))) (node (node (lf 4362346513) (lf 963883580894396494) (lf 9003056051943247773766) (lf 4362346513)) (node (lf 12175328519691862294538) (lf 954857684640202796) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1990887) (lf 891817740586237988) (lf 1990887) (lf 1990887)) (node (lf 3244331) (lf 7969660049559096819724) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 286725) (lf 3195187) (lf 7231862344203410636812) (lf 286725)) (node (lf 15100813469) (lf 1008919579315667022) (lf 7969939306820854759498) (lf 15100813469)) (node (lf 14698504331) (lf 94566053576748) (lf 14698504331) (lf 14698504331)) (node (lf 1925283) (lf 1004417077119418404) (lf 1925283) (lf 1925283))) (node (node (lf 2885787659) (lf 3162467) (lf 8117450179329202356244) (lf 2885787659)) (node (lf 3020251173) (lf 6420241635954756255760) (lf 3020251173) (lf 3020251173)) (node (lf 63228026216531) (lf 981901273039798336) (lf 63228026216531) (lf 63228026216531)) (node (lf 1974501) (lf 1004423675128807474) (lf 1974501) (lf 1974501))) (node (node (lf 936836693155233932) (lf 107212853018652) (lf 8117540260117842952228) (lf 936836693155233932)) (node (lf 2007219) (lf 8264916049926136627228) (lf 2007219) (lf 2007219)) (node (lf 9003002018649834406036) (lf 1135030259722158176) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147447) (lf 990902975072010314) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550643867) (lf 107214061174830) (lf 7969903270327254335548) (lf 12550643867)) (node (lf 1564859) (lf 954858784151683112) (lf 1564859) (lf 1564859)) (node (lf 68725987057693) (lf 936853735249412108) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 8559955857719852957704) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335443) (lf 3506497) (lf 7305757406889440149516) (lf 1335443)) (node (lf 10773348921001831055364) (lf 116561319755860) (lf 9003056057440805912656) (lf 10773348921001831055364)) (node (lf 1810629) (lf 8855419034664868462636) (lf 1810629) (lf 1810629)) (node (lf 2007269) (lf 1004410480183771174) (lf 2007269) (lf 2007269))) (node (node (lf 9887652990688889487364) (lf 3408249) (lf 7969939277134040809492) (lf 9887652990688889487364)) (node (lf 12684992653) (lf 927820693310537744) (lf 12684992653) (lf 12684992653)) (node (lf 8929206034056162730178) (lf 7896161339924160348238) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175194347) (lf 1044940129527726140) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161240211) (lf 981891931620196380) (lf 8560172046994641551398) (lf 14161240211)) (node (lf 1098981675118133396) (lf 837755300651417628) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 9076798002144061571270) (lf 1004393985495842824) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599027) (lf 1099000918584492112) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736280076) (lf 113262784528438) (lf 7748524331441874059332) (lf 85837127663781805736280076)) (node (lf 1026937276495052932) (lf 131948912050216) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15101304989) (lf 860277698713649172) (lf 15101304989) (lf 15101304989)) (node (lf 8657969217) (lf 8117315064743311228936) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11074084997) (lf 3440975) (lf 8560181039900245147660) (lf 11074084997)) (node (lf 126455045701766) (lf 1135026965952036954) (lf 126455045701766) (lf 126455045701766)) (node (lf 113813078204559) (lf 1135002771931004974) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577781927) (lf 1099000915765919782) (lf 16577781927) (lf 16577781927))) (node (node (lf 6346382602072256233604) (lf 3408255) (lf 8560036937906308562980) (lf 6346382602072256233604)) (node (lf 3154485265) (lf 8855391997673941401616) (lf 3154485265) (lf 3154485265)) (node (lf 51133264076869) (lf 1080977168320561230) (lf 51133264076869) (lf 51133264076869)) (node (lf 17248952553) (lf 1004421477313478724) (lf 17248952553) (lf 17248952553))) (node (node (lf 14295474325) (lf 116561319460904) (lf 8560136020396645777450) (lf 14295474325)) (node (lf 9224227824150620029098) (lf 954848890963263516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709622509781) (lf 1004418174752014344) (lf 123709622509781) (lf 123709622509781)) (node (lf 14020102025498824769596) (lf 1044957723592818776) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 270363) (lf 963877535123947578) (lf 8117513256112264724548) (lf 270363)) (node (lf 5973270597) (lf 117655797940264) (lf 5973270597) (lf 5973270597)) (node (lf 53332555800657) (lf 1004413777510744084) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260685) (lf 7305793433487435923464) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10134560903) (lf 3490135) (lf 7231871355800711905300) (lf 10134560903)) (node (lf 90067113590792198824411146) (lf 8043483056850111528976) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7583965201) (lf 1008908577555349562) (lf 7583965201) (lf 7583965201)) (node (lf 1925227) (lf 1044940128319766570) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 927831143100301328) (lf 9002857874867945439268) (lf 1187857)) (node (lf 7583637521) (lf 774704900767809564) (lf 7583637521) (lf 7583637521)) (node (lf 134705007206611) (lf 8855419057754612645974) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846315699) (lf 972886377539240006) (lf 16846315699) (lf 16846315699))) (node (node (lf 14563860617) (lf 94568939257900) (lf 8117540267814424346674) (lf 14563860617)) (node (lf 11658900736126696652828) (lf 783720896249823272) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 138003407855819) (lf 1004392886252634124) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056879) (lf 6051162634893771505672) (lf 1056879) (lf 1056879))) (node (node (lf 1564827) (lf 119859854393408) (lf 8560226107782356140102) (lf 1564827)) (node (lf 5973352457) (lf 8855220876281263800364) (lf 5973352457) (lf 5973352457)) (node (lf 942181) (lf 1098959680724262932) (lf 942181) (lf 942181)) (node (lf 3522847) (lf 9002947931467330224136) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 7969732107153134878732) (lf 1106053)) (node (lf 303139) (lf 113262784872526) (lf 9002983996548232970314) (lf 303139)) (node (lf 1712331) (lf 8855364991469339918380) (lf 1712331) (lf 1712331)) (node (lf 8929278100447367282850) (lf 1004421475165995044) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403029131) (lf 3211625) (lf 7748524305053594992660) (lf 10403029131)) (node (lf 24741897609229) (lf 7895981161854204739600) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438002440724053245970) (lf 981902372551442496) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1974445) (lf 1098983324385181746) (lf 1974445) (lf 1974445))) (node (node (lf 1543675923) (lf 837759151358033948) (lf 9003056033251550101540) (lf 1543675923)) (node (lf 16443138213) (lf 6862972507520915324956) (lf 16443138213) (lf 16443138213)) (node (lf 1761367) (lf 115461539487826) (lf 1761367) (lf 1761367)) (node (lf 135805928259798) (lf 1044957722653294666) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 12550627467) (lf 963877534318641198) (lf 8560226102284798001212) (lf 12550627467)) (node (lf 565315) (lf 95665565057064) (lf 565315) (lf 565315)) (node (lf 15101305051) (lf 972882532268441612) (lf 15101305051) (lf 15101305051)) (node (lf 1958079) (lf 6567779555349635563528) (lf 1958079) (lf 1958079)))) (node (node (node (lf 872488965) (lf 3260741) (lf 7969840193544191967244) (lf 872488965)) (node (lf 30239724216359) (lf 1008923975214694486) (lf 8560280157574954451026) (lf 30239724216359)) (node (lf 990906280788394124) (lf 9298167914032467279916) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 15369543845) (lf 1004413778718703654) (lf 15369543845) (lf 15369543845))) (node (node (lf 86321394720907) (lf 3506553) (lf 8117540251321749930004) (lf 86321394720907)) (node (lf 3154468879) (lf 1080943082922835984) (lf 3154468879) (lf 3154468879)) (node (lf 8929206034056095482002) (lf 954876378753957966) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040943823) (lf 891820484734795844) (lf 16040943823) (lf 16040943823))) (node (node (lf 1243008891726479364) (lf 1134996726765027356) (lf 8560226090190170095654) (lf 1243008891726479364)) (node (lf 1531963) (lf 1008892084880932892) (lf 1531963) (lf 1531963)) (node (lf 9076798001593970114710) (lf 882810539452432392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 990907379560972370) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914386186381) (lf 119857706909750) (lf 9002902928456405270596) (lf 103914386186381)) (node (lf 6912925767) (lf 981897974504865832) (lf 6912925767) (lf 6912925767)) (node (lf 16980353181) (lf 860280997248581652) (lf 16980353181) (lf 16980353181)) (node (lf 17248952545) (lf 7305676339897124077576) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221601413) (lf 3211601) (lf 8560226075896518934540) (lf 13221601413)) (node (lf 57727112241189) (lf 123158389522528) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125297806) (lf 9298113871936450363438) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584161895) (lf 882810541734133802) (lf 7584161895) (lf 7584161895))) (node (node (lf 5301723147) (lf 13086752803) (lf 7305676355290286866468) (lf 5301723147)) (node (lf 7583686697) (lf 8265105194513416765456) (lf 7583686697) (lf 7583686697)) (node (lf 48933972254741) (lf 8265105231896812109908) (lf 48933972254741) (lf 48933972254741)) (node (lf 1990771) (lf 1004423676336767044) (lf 1990771) (lf 1990771))) (node (node (lf 117108525670533) (lf 117660831105064) (lf 8560172049193664806954) (lf 117108525670533)) (node (lf 1548349) (lf 963856090218020892) (lf 1548349) (lf 1548349)) (node (lf 123159866687700) (lf 990866691188293640) (lf 123159866687700) (lf 123159866687700)) (node (lf 17249050869) (lf 1099000919121363032) (lf 17249050869) (lf 17249050869))) (node (node (lf 221199) (lf 1080966176089964602) (lf 8560262135479863541828) (lf 221199)) (node (lf 7047094343) (lf 123153356161064) (lf 7047094343) (lf 7047094343)) (node (lf 106390194929471084095471648) (lf 945837291984273428) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178773) (lf 8117450172732132589576) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 9002758786880050085908) (lf 13355835527)) (node (lf 102816082665643) (lf 774698303698042896) (lf 102816082665643) (lf 102816082665643)) (node (lf 16174948559) (lf 8265069188806141919290) (lf 16174948559) (lf 16174948559)) (node (lf 1958123) (lf 1004406082942500914) (lf 1958123) (lf 1958123))) (node (node (lf 5435957261) (lf 963859940119330832) (lf 7969876235535350530084) (lf 5435957261)) (node (lf 1466419) (lf 954848888546983964) (lf 1466419) (lf 1466419)) (node (lf 134704470319253) (lf 1008923972329013334) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867123) (lf 1044943978019749958) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1777813) (lf 963864889196724268) (lf 7453367414664683094076) (lf 1777813)) (node (lf 103916399599773) (lf 927836086473162792) (lf 103916399599773) (lf 103916399599773)) (node (lf 9224371956933029675162) (lf 765688908842614796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974959) (lf 7305541231908302716936) (lf 974959) (lf 974959))) (node (node (lf 1826967) (lf 131954482479168) (lf 8560235114981610897478) (lf 1826967)) (node (lf 12101532535098593296392) (lf 954857684640120876) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 106994141370981130044981282) (lf 860280998322323492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260709) (lf 8560262102494514708488) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 8560036924712169029644) (lf 1597573)) (node (lf 1351843) (lf 963886881576763476) (lf 7969939310119389642832) (lf 1351843)) (node (lf 14832722061) (lf 954857687056285740) (lf 14832722061) (lf 14832722061)) (node (lf 7047258149) (lf 1044957720103157796) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476885643) (lf 3457393) (lf 9002902902068126203924) (lf 11476885643)) (node (lf 4094009357) (lf 774698308798349328) (lf 4094009357) (lf 4094009357)) (node (lf 133605092925651) (lf 1008926169741606976) (lf 133605092925651) (lf 133605092925651)) (node (lf 2072749) (lf 1004411581171810364) (lf 2072749) (lf 2072749))) (node (node (lf 5570453523) (lf 927831143905607708) (lf 7453331373773036159014) (lf 5570453523)) (node (lf 2007229) (lf 783712105122873372) (lf 2007229) (lf 2007229)) (node (lf 65426780905495) (lf 630578720997998600) (lf 65426780905495) (lf 65426780905495)) (node (lf 13872528070710259515480) (lf 972891881539829840) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1286173) (lf 1080971124630487086) (lf 9002956967253887303740) (lf 1286173)) (node (lf 1614019) (lf 102258876825640) (lf 1614019) (lf 1614019)) (node (lf 139103053766869) (lf 990868890211549196) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067577) (lf 7674584199774221926408) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1409392645) (lf 3424585) (lf 7453367388276404027404) (lf 1409392645)) (node (lf 56628540203047) (lf 117658683899990) (lf 9003002018643323879512) (lf 56628540203047)) (node (lf 43435743043599) (lf 954858784151748654) (lf 43435743043599) (lf 43435743043599)) (node (lf 6912794663) (lf 1004418176765280294) (lf 6912794663) (lf 6912794663))) (node (node (lf 10537246859) (lf 3375485) (lf 9003001981259928535060) (lf 10537246859)) (node (lf 131403384971407) (lf 7896134284241535614992) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610195) (lf 963883578008715342) (lf 64327403610195) (lf 64327403610195)) (node (lf 16040714415) (lf 1004413780731969604) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182981046450943836164) (lf 95668450738216) (lf 8560262118987189125158) (lf 10182981046450943836164)) (node (lf 94905178124558541550600218) (lf 7896134290838605381660) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426882133) (lf 891787499385962504) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846119099) (lf 1044957723190165586) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572181645) (lf 131954482479158) (lf 8117477227315245695044) (lf 121506572181645)) (node (lf 118211393151111) (lf 981901273039798312) (lf 118211393151111) (lf 118211393151111)) (node (lf 778331) (lf 882810540257738772) (lf 778331) (lf 778331)) (node (lf 3227907) (lf 7231970428395444469768) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7231862348606289805445) (lf 3277139) (lf 9002983962463372509196) (lf 7231862348606289805445)) (node (lf 2751766537) (lf 1135039058432458864) (lf 2751766537) (lf 2751766537)) (node (lf 6510223439) (lf 1080959576134516782) (lf 6510223439) (lf 6510223439)) (node (lf 8121032745) (lf 909832139498405930) (lf 8121032745) (lf 8121032745))) (node (node (lf 9731956871) (lf 107212047712272) (lf 7231970443788607258660) (lf 9731956871)) (node (lf 4362444841) (lf 8855419019271705673744) (lf 4362444841) (lf 4362444841)) (node (lf 64327672045589) (lf 8855419056655101018196) (lf 64327672045589) (lf 64327672045589)) (node (lf 7718199347) (lf 1098986074036666436) (lf 7718199347) (lf 7718199347))) (node (node (lf 1237139) (lf 123158389325864) (lf 8560226092389193351210) (lf 1237139)) (node (lf 68723570860077) (lf 981870488727535644) (lf 68723570860077) (lf 68723570860077)) (node (lf 67626072694859) (lf 1044957718224109576) (lf 67626072694859) (lf 67626072694859)) (node (lf 141304224522429) (lf 1098999263142838335) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 86441664369572614215221262) (lf 1135014320964337722) (lf 9003056050843736145988) (lf 86441664369572614215221262)) (node (lf 7047012361) (lf 783720896786710572) (lf 7047012361) (lf 7047012361)) (node (lf 141302345474209) (lf 1004421474092253204) (lf 141302345474209) (lf 141302345474209)) (node (lf 3326229) (lf 7748524298456525225992) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 7969840197942238478356) (lf 7305658333200028598407)) (node (lf 129205167038635) (lf 927820693310341136) (lf 129205167038635) (lf 129205167038635)) (node (lf 132505178595473) (lf 8265105217603160948794) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040943787) (lf 1004413779524010034) (lf 16040943787) (lf 16040943787))) (node (node (lf 114908697059469) (lf 1008895936393117712) (lf 7674737337554715590692) (lf 114908697059469)) (node (lf 11289920815357025861650) (lf 1134992876326158364) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134704738771141) (lf 8855446081551400173658) (lf 134704738771141) (lf 134704738771141)) (node (lf 13724936101522781798484) (lf 1098987168514957382) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1777801) (lf 1008913530458210348) (lf 8117450201319434911804) (lf 1777801)) (node (lf 16980091053) (lf 1008900880973791272) (lf 16980091053) (lf 16980091053)) (node (lf 53332555817045) (lf 1004406080392364044) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105591) (lf 8559919828922833928200) (lf 2105591) (lf 2105591))) (node (node (lf 2214830097) (lf 138551552344128) (lf 9002983994349209714758) (lf 2214830097)) (node (lf 58829979607051) (lf 7822257251347178405932) (lf 58829979607051) (lf 58829979607051)) (node (lf 1876163) (lf 1004406082002976804) (lf 1876163) (lf 1876163)) (node (lf 3211559) (lf 6051198665889813790732) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 7674611223571009454092) (lf 1597575)) (node (lf 1351717) (lf 1008922875703066708) (lf 8560262142076933308496) (lf 1351717)) (node (lf 14027366541) (lf 8855401020266358947884) (lf 14027366541) (lf 14027366541)) (node (lf 1908965) (lf 860285396503117862) (lf 1908965) (lf 1908965))) (node (node (lf 1155085) (lf 3277173) (lf 7969930269934786052116) (lf 1155085)) (node (lf 12684992683) (lf 8855220860888101011472) (lf 12684992683) (lf 12684992683)) (node (lf 133604958691475) (lf 1135030259721961536) (lf 133604958691475) (lf 133604958691475)) (node (lf 7584210991) (lf 1004418178241675324) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 963859940924637212) (lf 8560136018197622521894) (lf 14161191059)) (node (lf 12684927125) (lf 837755296893321244) (lf 12684927125) (lf 12684927125)) (node (lf 135804250415303) (lf 1004384089891045384) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056315) (lf 1044949475577888848) (lf 2056315) (lf 2056315))) (node (node (lf 51129237020685) (lf 107214866432054) (lf 8560280145480326545468) (lf 51129237020685)) (node (lf 1613893) (lf 116553870213160) (lf 1613893) (lf 1613893)) (node (lf 139103053766813) (lf 1044957718492545036) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034801) (lf 9002749773083725561864) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630683653) (lf 3244363) (lf 8560172032700990390284) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 1008926176385433690) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929432590) (lf 954858784151830574) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15638257831) (lf 1004423674323501094) (lf 15638257831) (lf 15638257831))) (node (node (lf 10537279629) (lf 3506557) (lf 7305658340891777351716) (lf 10537279629)) (node (lf 1071961176664227982) (lf 9298086833846011674640) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995624981) (lf 9298140911126400680014) (lf 51132995624981) (lf 51132995624981)) (node (lf 7584161873) (lf 945863680263340100) (lf 7584161873) (lf 7584161873))) (node (node (lf 10537312403) (lf 102265520603176) (lf 7231970447087142141994) (lf 10537312403)) (node (lf 138001394393243) (lf 927827293198991388) (lf 138001394393243) (lf 138001394393243)) (node (lf 6510288981) (lf 1004413776705437704) (lf 6510288981) (lf 6510288981)) (node (lf 14020102025499227619420) (lf 990910678095855704) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 8117414157133615939732) (lf 927843788759089210) (lf 8117504248913009967172) (lf 8117414157133615939732)) (node (lf 1035941177349128326) (lf 1135023662652096552) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1827035) (lf 891794096455729172) (lf 1827035) (lf 1827035)) (node (lf 3326211) (lf 7969840191345168711688) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617368583) (lf 3359063) (lf 7231862348601457147924) (lf 2617368583)) (node (lf 1400875) (lf 6346382602065745772560) (lf 1400875) (lf 1400875)) (node (lf 53331750412305) (lf 138546787123254) (lf 53331750412305) (lf 53331750412305)) (node (lf 131957033582820) (lf 1004418177033715754) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13892706443) (lf 837759150552727568) (lf 7748479277853414228004) (lf 13892706443)) (node (lf 7583834157) (lf 1008885489422041104) (lf 7583834157) (lf 7583834157)) (node (lf 119311307530437) (lf 1008922872817385556) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662515) (lf 936857586962661446) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642887) (lf 138549404860456) (lf 7231970451485188653106) (lf 14429642887)) (node (lf 68723839311901) (lf 9298167905236374257692) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733439179) (lf 860268902083624972) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980353213) (lf 1099005865245966440) (lf 16980353213) (lf 16980353213))) (node (node (lf 1564833) (lf 116561319460928) (lf 9002920943954426413126) (lf 1564833)) (node (lf 7047159877) (lf 7822203208151649861676) (lf 7047159877) (lf 7047159877)) (node (lf 9445746397716005126304) (lf 1044940126843371540) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3490077) (lf 8560199052099731406856) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9731907719) (lf 3473761) (lf 7453367392674450538516) (lf 9731907719)) (node (lf 8633859947400709554314) (lf 1008885487810969616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132506252353681) (lf 1135009369001230394) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980517099) (lf 1004418177570586674) (lf 16980517099) (lf 16980517099))) (node (node (lf 114909770817673) (lf 107212048367632) (lf 7969930278730879074340) (lf 114909770817673)) (node (lf 1089973376418857106) (lf 774704902110019612) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134705007206549) (lf 9298239996915272777818) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443547861) (lf 1004418179181199434) (lf 16443547861) (lf 16443547861))) (node (node (lf 6107144219) (lf 107213927415852) (lf 7969885255928744820796) (lf 6107144219)) (node (lf 532543) (lf 95661135872040) (lf 532543) (lf 532543)) (node (lf 51133398294557) (lf 891817738975625228) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056439) (lf 7231790284410349322248) (lf 2056439) (lf 2056439))) (node (node (lf 6509830161) (lf 963883583041880142) (lf 7748569370736682729546) (lf 6509830161)) (node (lf 99740291233317385788735498) (lf 963864884029161516) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1892547) (lf 1004411579561197604) (lf 1892547) (lf 1892547)) (node (lf 3309867) (lf 8559955859918876213260) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p32185 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2076449881c90e7228c439483f914620fa401c8a310051f1645187c4909f22d44274801916a2002443c8b3110d1ece45987b290a322cc4284773919a1dca448c8c70ee522364658772911723243b9488991861dca336c8910cd917be44485ee910f221c2f747e7911a17ba3f2c88b0bdd075e3f281d68f7f1f9c0eb400d8f7e00323dec7bd00191ee63dc800c8f6f1edc00647b38f66003219ac38106690cde1c083368ab716dc2ad45198b72146228dc5b90a3510ee2dd843a887f16ec21f43f987260fe21fec39307f912461ca84908b9b16d42e645c98b6a17222e5c5b50b9542a626790a8a5eb080498452dd870e4bd21d3c397074d49762df925ca5a3086496852b18b824ac2965c38725954b0e05f92c2a5b30e7496c52ad8cd64ab2946c6e9251949ae1c7926aa4bf0e2492f52518c46494215dc38905750b061c482c088a7170c229427b843609ea13fc21b04fd09f610d827c8ad716fc2b5440b8736102a226c5c30899112e2e1844a88a3170c228434d870e0d321a3c387068d0d161c38344848f086412342438432090a140c21b050112be1ce84ae89530e742544241843209021e0c399078114be2e0852e8a5b1704296452b8b8214aa17fc21d05fd0a0e10d8282877f0e641df43bb87320eea1dec399077912b61ce84ac8a4f170429345298b8214a22eec5bd0bb92b263558ac88ae716fc2b9456f8b7e15ba2b6c5bf0ad915c62df85708bb716f42ed45d98b7a17622efc5bd0bbd0f0e1cc83c2a5b718ac96e44a7873a129a306c60d25b5046e10c811aa6331ab4366531782124c560368244857b0904123864305794c4e40888679106219a407c8ab101d4c461378344a26708240845069a0d244ca987c7d511410f0e03a864907854c3607080dd00554c2e00b85f704554c262da87a90b994c1e16c82db155d4c1698284b709a213348415305a60a13142609084a60b429c26c91c4a247448c89284d920d5448e26884cd20cd41a6982906909b2448a982c4c50982419a981c38901b2497a980c2170c7e4a2c0078246a5ff05f40d251c989b213148e452fd832203540fa52fb8f4216e497b848510d221ac46288bb10f2218495081c90a314be630f86608fc320ac3f052f783021c94242855aa5eb1cb41a352f38a8214dc64845d18b6a1742978c5410a6e2f0a1d3c049074d4bbe2e085bd0a9d4bb631f8660a5d7473c85884d524694ba635486a70c1d4b9e43e88a9915622a2972c5b503f616142e652e1817a070a7c2d2e11f0a06840d18f649f0b3e140ce8f74a5c718fc32e52e19efa3dac0cf8fc0a54b18bc95252dfa116474425c91caa32f42dc8ea84c3246102d60c280b5037544ce8379133098644a283dd07b232e130c8bd52dd809a0a9411552db8bfe007c1234349870e0d2296cc11f09594b5e96792d0a5ab4b5425d84b321dd4b5688284c721d94b4e17f802b04f2063c1a552d180d2091a253c5bf0b82129a967c6470c861e4a966c26f068d0bd610a82f4a5971cb41a4527d8f5649f2255c39d09554b261cc863d077d4b1e8d791b90866470a962c2190c7e090a961c20506e616bc95f434b870e0d2a960c3870e5a0d2a95fc18703814af610280bd020d0afe1c482bea577084c0438266a5730aec95bc6b50d62183a95ad2b5239e0f5c8d452b587c60f2c8fa52b38f321d0a958c15b0a554abe0ec81e302f14ab6109808b04d920c643b8830a557044c01e84c524ca4aa693081348fab21dc3ea52a7871e067c935927b10661f5e40f87d6a54b01541154fe99fd23fcc2608fcea54717ec2fe8738a487192492152a18a821732227c5bd08ea036c227529f81b2041a94ec79d07154a6e3fc87e8a533042c3e752978732170c2e083c2a52b08349414805811609aa085c8b31009041608581dd02094a4e16782e515314a46104928f81b6040a946c129095d0cae1c1832aa51718941155289809a08aa943c1df03e2040a942c87b0fb722ec3ed47278e521c9c307528381b20422115c2170455091610c8244a4870864921528182fe157292cc5c301ca496293fc8271103220c440527d8d4e1e4a0e2c5bf070e1cdc3c941c3838607640e2527b89b2044409b52798c2e089a3e0c7eb116a1f0293bc0fd010549d63968792a4e7083c12d8226a4e300bc07580a6a4df09641438224a4db1d7c1bd41b1841e0a3411441ad818e06b40d881f4a4d7186401f84d9074149a62629267822604da932c61b04511f8e0fd81d70b9a1f8c4628878a4c704dc930c7ef0fa7224c3e9525f8d5a0afa92ec72b0add496e04880c68bc316f42f0411b8c7e01c41234119823604640fa52598d6e113a92bc3890579223e2e186b708a520f62e1844e800f22cc41e4001800e000431a823e8ff322cc3fc485782b607d23ddc7bb10ad1ed63da888e900f20fc45188548fef1fdc45a8806a4ab22d43fb42b987120ae2929c7f7116a1fea928c4f9249d1fd645987f4a49f0e5c1d3524d90121ff645187fca49721fc3e6c8990f9949260ae815f0055491e0ac81570055491630f86cca48701d41234ac98b7e11bc200844e958b205446288b695832b24562853b1581092610c801f0bfe0922920c3c907c60f7c7ec4225841e089291fc77d0eea061c1a448fd91fa27bc47282d5130d23f691f899705a223f291fc2d305d22362854c4b5098e42a291ec2010715) (ReplayFast.packedGroup 6 0x4c4e989851aa80f188c1d354058dba4b62a01c389280301a412053f388e64fca94ec47725394ffe1c08723111112962fe83bf09494ff610d821905751b9e373846508ae2ada373cacf08b632ca252c4a50a5d1b8e37386e2a7f71c8c3a2539b80564c349cd53f9807a08829fbc7af041a11fc2ef53f5841a11fc9f9c7af0bc14fc63e78134a7df078c2b9486582b605e2424c0bf040a07023b3c0cd10ca217c4248879087e1d9c9f053ed83261cdc2b752d78f364b5a9f5c0d501ae00aa9f4c18503064f9e040807f00554f9610593418f5a4d0219ac17d0e460cd29f1c79b0af2173a9f0c1ff08ca17429efc70902aa0cb29b8c36104c24dc29eec587034d4f6e2c3934d86b24d323b7c87d10fe22a444b871b0ede1b029ecc4e10a5d331e2318cc6a50b07ec0bf857b250a17329ebc581233d4f568f991cd079248d27fec1a103463ff29e9c5fb0be21a62586cb05185215ec5864b058af2161c5824bd58ca22f529e8c5450a7233a42bc8cf4a79f1c8496f53cd8e0a1c5a091c127024607d29e5c4950a4d4f2633a8280a78f061c1b581baa78b0e1c0c381f4a78706242028570a78311646614cc788ae331a55ecabd1a062b8c22f8cc6957b2af4234846119852af656f845d15794efe35b80e508a14eae0aa93aaa77b024495fc67504fd199613f80950122041a2d4c5a9040e4afa331c6630be21992408c1550e12075c408832aa777010c06353b9892a14aa949c6b725254ede33d8280a76b1c843a24819903206929d9c84910fd05060c1814103794ec60ad852ca5af173496b87429027204c3b952df8f364b7a9d7d30d057d4ea69d484950efe15ba9d6c39d073615b2949c0e5057d05660c381be829f16b40f1815902ae4ce40a79292a7571c2419553a9892a15b4295840724914e9620093a4a6bf4d7c423484d8f7e21329d3c18d03e94e963ba8779274715c49d0c1e510794e7e9a581a690331f7c40c534d82fa1c8c9a681a6a73b012c063539b84e2495a9ccc17f0ab54e5e0f285708fff1f543ff53958c9201d41e0530981ca4c229c9c0a70f9620ca9b7c20726dd4e4605f928ea6f30e1c9bc538f808a019c015538da5ae17329c5c1e502114cee395933aa713140492753879fca3e5c1278fa2a70b21ac43d53438f5a4d0a9c1c205010200ac0c1813b827606ea9c0c15b0a5d0cde0be8336a6ff060c0c2802aa6fb062c0fa433786b20cda422c86b10894dee3858792a6f31cc41a486e38dc61e4a9bbc827110217429b9c18726e54b06137934f03ca4b029bac5870f36173a9b9c26f269e1e041a5537182fa0cde3918336a6df1ebc2ef536d8cea09f29b5c295203d215e2e08856a6d31ebc96953678e8a4d9644f8822a6c720e443f4143828604ec0155361893a00aa9afc8630a354cc606481cf26614d760c4933a829f030c0a781bca6b71eb42d293228d630ae415f86b105014d660f2925ca6af034c21f40b98e6e15ca058c0b9016200aa9aac53907561c240aa851aa6a7082408042fd8e62062c17e834ca6a303649a7c26f24ad4d363a2934b8fc223022aec1810ab94af606c92bca69307740f58178a68f01a412253458d56036c083841910794b7e96f85cea687081c2d485dea68316942ef52d3840e4b4a922c6ab01b61b3492287dd08a14cfe0c48570a67b1c842ae533b880215c299cc203028e06f299bc401266b064c39b8570a6671e1c2965331866e097c92b532f81b6041a996c0d924ad4a1694281a6a657036498853298c421982993c69d075610fa992c0630f6620b2991c20d08f6177a990c3ab07dd4c7e0338082a63b05fc39084850ab54c6e06c826f26231ab492b53098d6e495a983c54d0bb91f7631e86608f9b1f343ee52fd88f6178297dc7bb105d4bde390855aa5bf1d1496bc89f10f54b4e2d385dea59b20c43f252b9911221e2033c06500ce07d2955c7bd0fc94a9e30f865ca543075c446529d8d561142949c0b7005522ae39088aaa5031e6c2c385cca4fb1ab415d527b9036221293cc21d25a506b602581ac8fc716d43f142bd84320af293bc70525f549be1c492b8a4cb086496b523da60a4b7a466c7a12541232e1c3931091930b5c98348c78b7e4bf2462c5b725ed1ca6394927c91870e2496648bb85ce4a4a45cc37f253922d610792aa916700fc95348058cd62012455c5b72501228e01e92648363186c0d84899841e49e2441c03f24f521de021927690df185c9374221841e0882134c21304d109b6109826c84d7084c13543ff87260ffa2e7c5b50b9d0cb61c1832c847b084411e423f842208fa11dc21104750fee1c983fa844f083c1134223841e088a133c21304cd08a6107822885ef085417b482b86fe48f21c5c37f07150e861c783a0891f0e54247448b872a122a249c395092512361ca848c8abb16dc2ae443d8b7610f22acc5b70ab11efe41587be905320ac414481b9056206a409c82b1025075e44181d68fbf220c3ef484b9106212a41dc88310dd207e441883a801b207c00647f3903e1fca3e5c81f0f951ef643b87bc8f9321dc3e4485990ee216244bc899112d212644c88489073226441c485d91562172431c8ab10c520de4558836913f22ec45c486b917621aa40bc8bb102d2226462888890d32314434485f918a217a421c8c5108520564628814901b231440648939126227a43ac89310e9)) (q (ReplayFast.packedGroup 6 0x18843168e411c4a130c71a83e31a4a0f2471494398a3a50de03583c0a86350ac3f887c9281e066c2588e39099e3894214862d1ad20e9c69292718822106c7168e31011249c20cdd445110637ac01e819b1c7a4aa4a15d40f110637ac01e94530451503e4418deb070e0a14a1494431c4638741478d69055f1d7c0dc837a8337220c6f5803d0332083c0cd8e450c360abca0788a2855f066c7229439110637ac30d9445007a1fc43f787d511260aba0cdd445110637ac01e819b2552342e69288831bd650c412b93f88337220c6f5803d0332066c712861d1a161fc4114940f85ae089a685c8831bd6187401e836790620e820cdc57503da1e140f3878b0c5a0e9c37e84f709d638e471a856f0a56516ca2288831bd600f409b87d110e6104c716855327a2162a0ccc1991c46066c18b8e448337066c71e88831bd60d9c7208617286250ac01e82290fde224c3f887d5288a50e426b82af826e1bdc39d945a83370abc0cd8d0b1c8a220c6f583671c82185ca18942b007a08a43f887d5288a136409a4d0b8332388c1578c5b83720e1c3aec75d28b10abe1578e25084e35a40cc8e23110637ac1b38e410c2e50c4a15803d04521fc43e4812d03be079c71e81bd033e2bfc14f944e90231c4426886f4855f35a40cc8e23055e0dd41b38e41285620440cf8e3d07b650da408c3671c82220c6f5825915d90abe4418deb06ce390430b9431285600f411487f10f92066471182af1c3a0e1c418926b284639140cb875b06f50abe157936c86c7065c39d837a855f066414f8e228333220c6f583671c82185ca18942b007a08a43f887c9025a0e1c0ef81e707120d3c1578e1f033235a40dd819d163e0cc470e8675050602140554199855e387ca18940f03320cc41508e1c8333220ca1582af1c3e06647228deb06ce390430b9431007a08a43f7881d0fd2042ca22838705ee0d8c36b81a11c6a38f4273842918ca38942678e3902ee51545cb42afa88238d415788831bd60d9c7208617286250ac01e82290fe21f54a228d69033a04ba157c8831bd60d9c7208617286250ac01e82290fe21f54a2282af026e130c25f8e25085238f2157c8831bd60d9c7208617286250ac01e82290fe2068471e94470986066e2148e2483330d3c4418deb06ce390430b9431285600f411487ef11261fc43ea87e910a251140968d0b070e0df41c486ed28720c9c17794411c6a49a4262848f033a06640cd86f71ad20d645fa8c5b18720a8440882af1c39515612d8d24a863220ca188dea86cf220c6f5943106cd510e142936c86cf50aca2288831bd600f409683670bce187430d8e251c8a510ca2a81370f9e2144a2e945716561bf4a2f545783be079ca2b545f9c7a1df40ef8b2b166a13dc27585dd1c6a2cbc2bc8490a8bb077c0f3842909fa2ff45958375037551564418deb28aa0d9aa2dc197070e067c0d08d691c465166153837aa8870d9ca2188831bd6515630e8e25285651542138e3ca8ab220c6f5861d1c4a067ca25c42b1ad1510e4418deb06ce1874712942b025a077c0f3944328965154a2bc42b037951564418deb06ce514e30e944d884e3892a25c8831bd618747128b35084e220c6f5861d1c4a1df40ef8e3d0b062cbc20e85dea887220c6f583670c363914a15812d03be079c3ac875b037e1a5c57f4367910637aca15803d04521fc43f7881d28863914a269447289651441b38e2306ee0de457f54518eb6388c0d087591c79511e3ea9446a89b220c6f5942b007a08a43f887d5288a1cec09a944ba856510c722944d1c4a12c431088831bd600f411487f10f920e1c1c48701249e180c008804f050635a4a25944fa8463872a26c4b10c42130c71a86dd0e01512e6b4942b033a512618b8e22a887220c6f5942b007a08a43f887d5288a512471e84d7288551264418deb285600f411487f110621f243ea926b1c4a512ca2454398da650e470f544b896210a420d84111ad238c47169407011249c46925449a856511ea2194458226044471a94411c3d510e4418deb007a04d2a20c387287f04a437482fea8730e1c36786d105fe04a471a542ba85636aaa18c28526da0a1c70e542b862a50ac1828e1ea4a3014c928542b9c4650a44418deb070e0e24a159431054219d46b4828300720214a1e87f10f9250e2a1ec8831bd608a430d943b863a3912a1cc8831bd600e4a1480ab014e068c0778e3d286f10847185435844250cea0f80a6a863388ca159429110637ac70e8331286610ac712861d008208a43f487f9286150ce44182a8a85750a41c3942b17e950a64418deb050a0a34a145431a55a1064716542f88ee0422a07c38717ea5074a07542d884a1b32a0ec3870712507202ac055284b18bc9274883a84a0c4c18d83030632388c7228e1f1b564b6c6b48883254a3892441c19d0da6044444187cf02160bdca15c331285338749b6c38707124db2a12d2db2849509e23e8106a84b0c646d58d69070e077c0f383130606388c0dd8e1f033a509ca128b1ea84f388c1c38389053638741988aeb05962c3aa12c33105363872a11c0870155508619882f6a83f1f143f6538980a64e22a0ec09104f5506e01e9261826a498444c54198c36505e01e9415826a498411354138dae045c24754118c5a13dc1d353898c5a4e22a07c3311c395036280940b80a6493aa04c62d074d) (ReplayFast.packedGroup 6 0x394e1838da09c8301047298e571c823b8e11387f11dbf20c49354e41860e3d7c6ac83cb07ba3bd47208f249d8734941124e579ca603f4a208307008207b43be81df0f1605dc29585090bc2395c7a58f291b37366c1134e57899e2ed429c8bb89ca7377c7298d1b01fa37240bb83d91ba5394e0f881df00f204241e58dbd1c8318f46fec61f289137ae12581989a2b0c146bc8d151b6d366e26281132551361e1838ed69a2b345410f8e4e9a2b0664125803d1b0e0a1411287e90ff234526c3c19904960e24a0e8e4f050e0ab45b34d1584220ab44028d149b07092c1134d7f870e0e247204d3b9a4a089a176c30505da34ec6bf83e31a3535fe1ef81771ba534ee17680410332093c44c87f1106249ac69d4d418d9e1bd269dc0410332093c44c94411a760c1c79c4d3b8fe220c469ac4c3074134961b387f09a2b106475942ed9af2066412782ed1132088c01e82851b6e5074184942a85db35e43f487ed0fea200c68a8d2f0086087c7278d25033218d41278287055a08fc17680591a53039c0414d258d7e515268ac7e90fea35e40cc8635049e016c11f821f167b0ab4727421f870e0e2433a8e40833702242a983fc8333066c215819b043e4b140cc8d250f1e07c43be81df071210742098451020e1b3459e8d7f1b0e360c6f586bf086632141688c4a967b0664a01878f258a1df40cd841d0d9a07c40ef8107082634ec68a8b3d043e185c0cc8d25070e0e2469a825b01d208943f887c91c7a029c6948085289534a610f81991a4a394c1eb8d289a77066c1cf94531679066e59e81991a763504142819b1b360a1c6b64d9b852a2cf26b4cd79051e393a6a0c21f033234946a0807928ba518a6a0cd15167a087c30b82291a76345459e821f0c2e066469283890fe220c46a083a128860f6c1e480691dbe09142fe84b1033234943c281e7081e10842b88eeb0976135477192d91b7935063f887c90332087c6928ead1af234bca2680a7015603bc75c84211d96067c6db816d07a63b0a69dc21f033234946a08d3b1d59354e12c82249a83087c0cc8d2507b60f242128ede9a7710941e78eb8843f0664a0192c51aa634ec962821f033234947778d53083e35a210fd2c51aa6087c9628d9b1bfa354c6a086671cae399c3358f0b082634ea72bcdfd167a00cc1c383890506021412b8e0581d250cc1124dfd967a4b140cc8285051e066c733421fa58a06646928eef167a087ca30943a9ad30f4478f4d41a58a366c59e8d53006608a496281991a4a3bbc3f4800728ba3b4420e84131e3e3c2c219808907f534eea2e8ed0967b2cf468ac1992806350469d8d15006a00bc6bc4d159a5e00ec68a4d3b8332500c9628d250f1e1df420e8413250e1b3469d8d531a6a345269dd2c5033234940178d3a9a8310ac0cc9403258a350401a94451aa535060cc9403258a34946a04b3da58a0664a2f8b3d0856511c7684d41a8c63b4259ed45f258a0664692878f03e2077c0f38d411ad238546fe8def1bf2359471c819b084e10742298e01053e1a3c7088e05086637d40e086bf03462cf26b4d2c5033234943c781f10efa077ca01943d0202393c7338d291ca635b4074841d0826114472d86cd1ad2395a6a0d45f258a066469294031a823b447778d531b36107420980e90516021c78f8f0b1c7a10cc33587c3000e0fea6a0c199280607c40ef8101258a34943c7877d1a82107420986cd28ca34d41eb83e91dbd519668a83d71afd3506a2381989a77361c0788dea9a6b07c43c784511a6a350469d86bf01de10cc55d54639a5e0f5c756546187a2107478f545f8332500c0cc92c51a4a5174a218d52a8bb4b140cc8d2507c60f2c777545383320a140cd8295050e514c2158d6ca8b7188427b924ea8b3044c09a52c583320e24962545788f2177aa2ac4251d71514e14282870336393aa28c113070e510417f86df1e71513e08881131be25104704544d810e02247278e391d65512e33a8282a8931b2432d54479a4a3ab4a0183d71a5d5116a018d2528870f241f18d3484f7003c115419b870e0e2413e819b04f550f614d936ca87750ec30b86151bf150ee768861d1c2950c65b382d116d950ae727828d1d2150a61c3811d05fd503e369873d0ded49c63138e458eb21c02720c091050538f604380a69c730e1c1c48e358cfa026c1414e318faa04da716c66b07f538a6433851a9c3b184c70e4e258c36089a711c2950449387e08892609c3b1b4c4084deb8f1e1df422a86cd03e211446cd8d7f1b0635a621986bf157534961c48d0b8c92220e03a8244833717ec00c82448333066c71288831bd6066401c944a8333342c718819b1c4a10ac2098d691c5a022469281990fe21f246d5c0ef014d06666b48d25033250f46d54d25910637aca21828f1c39342e0cd841d1c49066e0cd8e3d033236ac68584d32875342e4418deb008218740cc8dab074220cc3f9822928520c54711419ba89a108471881991b560f641ee8e3902da34920ccc19b0332391426c8e250c52066c25881991c8a136471283a71a4a135c71e84291ad250ac3f887c9281e49c20ccc19b096251144418deb007a066471e84d51c4a18b41d38d0b0fe21f5409781a1289106660cd84b1288a220c6f5803d033250ac3f487f102161f540978e29062e0c1c7118e1f06a60bdc36794510e0138a6a18819b0be2))) (q (q (ReplayFast.packedGroup 6 0x87e73881991b6e08cc088803d1d2208dc78585e50bce087c727828d06624fe417b822f10121ff413442379ce236dc088803d09624aa2119c1990496044401e82651dae08cc74882371b0e088211bc11109621fa43f8810b0faa0bd409b86d703423af42738eca846700f4088819904c608c20dcc237046606e46db42658c361b4c11382f5047b042c3f4423184621fa411385e70bc60bd43fb823c84631fd408585ea837306dc1188d7904ca10c40cc8d731c9e084426b8ecb03720bcc14288a30fd21fe440284171d650bce26b8ecb070e49b2132c1991af2098e6b98b3c846335e43ae82ed1ce235e42a88d731c9e04441c3838918760c5c1798ed7054e186c1c4898b070e30ec01e819917be0d8c132826304611d766b9863797ee393a1b1c03d0c360d8c11345519ae6393c0cc83890c6d10c618b8ed6846708dc0db82ed0862357c2a88c6c846308441188233255518de1568c368aa3136418b8da088630e1c59484311b62135426c8e850eba3a3a218cb291ae235fc21884d509a612ec6ef8de50c6e3732218cb291ae235fc21884c309b215447ac8f511e5e18de31086dd0eb61c022a8c4d9099e04446b8861d00820e3c0cc82111bd6089c3f483171e9605dc6ac805b0f66022c20b8f10886306646ec8c5b1bca092c2668dd30982373430e80410332089c6ca87e90bd218c431b80071b7a14741dd83c10862006c25485510abe370c04583fe9aff066412786351afe362c6ec8d831b2b1874020838f0332084436982270fd2221c33584171b85362e2698d83862e37926bfc4d509b235fc0dc83171eb135fe1c382a706f61d6c1c3837b0ebe3d626b8cd73070e36bc26a84d91cc639ac3aec1b90eb92ca66b98d711b5e35cc72481110c3a01040cc8b29062e39ac3698d8306c70e1c3f887ef0faa224c09b83630ded2ca630e8041165135ce14e941c9ae306641c4824b055a2e1a405c117101535b630e8d21808208a262fc61d163f010458f480b8dae124211bc1b7046e3a446b980410c3a3c2c3f4821f1c9a1fe40cc8211050e0ab440284191d3108de0db82ed101635e46b88d5f008218740888d7f04521fa43f887ef0fe6042c3ea881d064e08dc17b86cf0c4e49c43808d950e7606841b24237822208dc09b84c309aa362c6908d94846f0cc46b68111071e0e240d0835906a636543ac8c5f188e0bcc0cc8211070e0e2411b82350fce1ecc3338085050535fe142828d26da35b2405c1b705da202c6bf4d87850a0a34a0e8e4e9aff39c410f8e4f066206641c3838904960ab45c04c4f83422c4e1568b0e9017010430e83271e161fc43ea8d871b6235fc58984c309aa39f474286dd1c8a188474483db10152c4e6d88199070e0e243138b130eb21c0436e8e7d02260ab409b8c3b06b2313a589cdb10332077c0f383891d0a06fc0d082ad162535fe020861d1e161fc44188d7f0741361e020861d1e161fa408587f918da361c6f78285051a50746d74def9bde087c6d74def86622fdc13482670bda369e00582f69b0f010430e8f0b0fd2042c3fc8199022235fc146833105ee17b415682689aff087c26a84c31cba398c36e8e450c42399c1ed84231cb5348631386dd1c8931b630e8ec296530a1458fcd250451202e2118e7886cf20a445841b785da37e46b28e531be2202c6d38d87063a386459486d30c3237d41988b1f000a045c7048367070e1cf470881b709d22c841af8c64963f0cc436982f71012042c3fe889d163d2ca6266816f1c192c7e37b873b0e7a38440db8b1f255a1064700480b9bea37c40ef81e7025a044401f83271652065c0df812f0f9e042c3ac880b09ce087c7048def0dae5082405c03f0222087c3138def0e020cc436786dd05ee382440584c31c612ca66fa8b29099e38346368def1afe17ec2f981770cc234841f18e1498db0cc47068199070e0e245fb817717022fe61288d2097ef0ab40cc4b299bea0e1c79c941d1bde0cc45fb8b1f0dfa2c841ad8c64963f0e1c5fc8b2906ba2c7a5fcc38706b60d846364bf7870e2fdc57e8bf50dfa0d7c5fc4f399bea06641c38389043e37bc1988f390dae38241568c3b161e139c0d08e109e7337d40888285043e37bc198803f05ee202c40487d50ffa04dc95681a11c02105c7084e5385da37e46f88e53062a0c5c6d38e191deb186401f8ee310660e82771c1111b350d9e37b83671141394e18a83171b4e136470c4d87843e37ba2f5c23d0bd60bd2176c2ed0606361c1838e189b0f0bb41818df91aca361ca148da7007e0e1c17f810d288238242608d149c8320cc6cdc7d70269361ea208e0909821b443018d7f1bde361c21684191c223804045866b0aa6124440383fc9b0f513c1828da69a371fd411f4d15826a1f4c417926a85db0bb430e861b1b0d0bb617683051a2a390468d8e531a2a0c141768e411a36357ca208d8b008237ac6cd4d1b8332346c77a8f39049601047714f39860e3d7a792c3a110661fcc78fc0411e1737ac1134ef5a8823b0c25884c309aa136479c8f2f0c421b7c7224ec39bd637260208d3a9a370e1c6ef8ec305fe004c00d8ef502ee346c1ee86630d92372277ac1ed03be020c0bc4eefa5f6123a761d4411b9a0c1c6f284c10c0635fc6d780410332092c1438ec29dd713041d04e57821a5142720cd1500820c1417694411bd639046c58d5f1b36) (ReplayFast.packedGroup 6 0x202c1888e6e8f6f1c4c454888a8ebf1b4466992688e77154c59c83ab1695179e3dd87b889c74b9c38d43ad89c635ca179c4a9094e004c2fa924e84e713ac6bf41318b82170c6af40d181a2367c13983ad026212c46c58f0f0ebe3d1c27084fb09e63cdc6f18f55022600fc2a9873b0742179c17984908e7704c41d6875f1e8e138479b84fb1bc600fc08984b11c810eb60688d9f0e760eb23afcd571b611cee2ba813101a2367c215814b1daa3d8c25885c10b7e378c285803f24d60e7494688331dc63a32098c0d11b3e17042df81311e6e12a4253801b0bfa4a5c779842b084a3b541e28f20875b10b47aa413181a2367c2168f5501a2367c6c58f0f0aa604c425d827388563b52098c0d11b3e16f42df85c319aa32a421287b681a3362c787873b075a3d543e38ed501a235fc79b85530ebe12ec6f28de281a31f1c76a803b1b163c3c1d68f5501120e4c13985c10b7e12c40688f37073a4a3427784e11d1a378c7a382150222067c09887cf0f66355c1d88ef281a30eb43e3814b1eaa362c7878553013e07a499c84b11daa00ec044839304e617042df85c31bc6067c0898923167204c43e783ab0f66034477947c784e607bc2e081e10b861f1c27584f70a023cdc7a381790a22357c77947c7875a3d543138d8b1e1e35fc79b875f2816378a3afc09f03c207a42df812d033e06f42a984bf16810eb66de875f1bc61d6413983ad09ce13cc79b8da11e8d0eb601b8d8b1e1e02242de85bf0b620eb421081971e4204e43e787d10fa6001c3e2882f014a0e842f2845b07f51d7e3ac85bd0b7e13fc4a5473b9ec61f1c7aa875f1b5e35cc79b86d10b7a16fc2138ed50076186426083a1105e224c37b873b129536be0a5875f9ec617042df8de3006e377c3af8daf073a4a342728e8d1daa044468a4daf9ec6378c6ef80371e6e044c6d7475f9bc600dc6f78f370ebe1f4c4178dc28ebf044c6ef80370b7a16fc0988431032e3aa43af85b09bdf377c2e085bf095204346d7c4271b5d377e26c8dbc9b8749ac6dec4271da91f1e7b18d8b1e1e02246f78dc31bbe378c0cf80ab0f8e1f4c6de4ddf9bde370c6c58f0f1ec602246ef8ed50c32134c1d088330f961fcc05581a31d520c7c1148e169bdf00dc01d8de31bbe3b526e1cf631b86377c6f78f37029635ca6f7c14b1b163c3c2a98f631daa134c6f2c2730b7a16fc66a853902de3d1a6efcd8b1e1e09cc31480531b9a3cdc2a9924f0b7a16fc27c8f471bbe14f467c4ddf8b8e10747904dd98b7a16fc5a9853b16ad37362768d729b870a146f18dc31daa4a9414a8e169b87135c0cf88b324d63a344198d950fae499c79b4dbd806e067c26b81389b630f1c779467d8b7a16fc5a48cdb0af6338204dc5bf0b86026c33e840a9b17103c2098f211daa0f146c54daf9a2a3b5228ac1130a2700fc68a44378a2a144c21b8435254136862888ef31aaf17042e183e1077a01ac6ab40d180b20ef2067c0cf01a21eca6cdc8a90e3536562e085bf1ae1362e77985c10b7e170c1dd83bd0bf600642054cd3a61e1bda5d6cd710a152d463458480929b0404240494b828a16c23dbc4571e4109ce13987b7129610847aa85bd0b8216fc4a68ce5199e15f43458cf0929b3d545a8868b12992d462e085bf0af2160c666494d8b8216fc669857719d5252e3db82730b8207a42df894b084a108434593391eaa2534675857b16a125362e085bf0af2161c5a5494b84e61edc4a585bd0b822b3c2de85c103d21a3c2128421183a367c99c80a116991ede3db82728dcf16f42e185c10dcd252e139878d0ef6252623e86cc8f6f1e343bd86cc875b13642618f631afe3cda139c1f30b7a17040f08d8b04e633b464983ad15a2030408081771e8e151467943ad8b820b8c5e24273850a1e340f985c103c216fc2e18d9b1b2a0b941698bad14f6252c4a78949129a2e24060810124ae0afc13882731b3e05ac1e193e70816378c779810d1e1e00dc1d68089014e1f143db4d958b82366c6ca81f303c22aac060810102ee3d1c2a28c949b370b9c1748ba09b2b16f42e08c9105ca2f0a6c5c5bd0b82362c60e8ced05b62f0a6c5c5c11b2a307c6c58f21084a367c14a82971c2e0c4c7544d8b88aa362a6cacd9505b60b7c2e08ba09b2b17045ff82e516e5362e79084630b82170c22b8cb49b0f07bc2de85c103c2361c29e85450a86333c0a581789b0f3d1c6a683e907c63c6420e8ec69b07047c2574d738b8216fc6b94d599ab2367a6bfc6dd094d35ce08f84a88b5320cc0d085a89ae30e749464d6b9b020f0c6b54d5f80d60ef26acc5c10b860f246c083e3077a01ac68c4c6d9e863d541ef8ece98b71e6c3a34c3b8af22d0261bc73703260d2a5fbc47926d12cf62da85830de62334973871696530db4965498b89d60e9a404c7ab24e91ff608886d3026a4a6417b47f7865e0a023aec5ed092105d614c81748bd704dc3e987c68b531f5c0984551853208a2218c19d24d1105e395856a86e71cf45a44175833a498c114416982ea05a40fa4363831215ca179cd9b10b50abe1b985a884d309d40c78344847b045c17b823d0451087e97d83a083730d6437b41b7843e06e40db861d008212c479242658c3a3c7a131c7a3046f0e2c1b3871684670a9c1c382ae843f06e425881b705da39c46bc8db7043e04440cc82a7062e3b5c369824b06c5)) (q (ReplayFast.packedGroup 6 0x30e407786d108423c526f6c089010e396261cc0a7015606e437b835f18d20b5461c4de58dee045c1ac82f69bc700346efc77b0f1a376621086cc9b8700342448db5084e37ec1928eda9b6b36d40684dbd81de4e4a6dac4211b5936ce20d8ee095af18d402d8255047d2b465638ad7090a2b426d8c71102de383a6d7c0ab2846021404493c91cb136b61f183c907b63b840988d4289d313a46b94da98c6a18cc6cfcded078637fa6a0cec71e9e3bac7964489801a12246a08dbb079203426a0c41b01a20f3c6e54489801a03446e081311a3e12241f18dba8913106c244400d81a200346a08dbb1b3e37046d0c13107c6347a6cfc3c91b75362e2e085c30c6a18cc6d683c31b812d1e5a38cd89a8335040684b4799be15ec5a34d41883a12266e583cf1b8204c41f48d1e890f17042df82f389be0bca067c013249d00360678487091200340b78dcd01a235046e68d830aa60fac1e98d4702623b926c1c5bd0b8216fc67c853919d135062de85bf0b863cb42a98cf9197a115c426c41d1e310036067800d090e12246e680d1109a350438880d11b0e04c4774841d1aaf0f3c78c4d418b7a17042df8f4f1e7a154c69fc5450a7a3392426c5bd0b8213e42a7448981a212240b78f0489130fac1e98d3f02623b7221ec84d08790ece24483b30f65121e0b7848699a717042e186350c66287671383c31d61179e1c987c7022e179a243c48702d6034476383eb1a65121e00680cf01a2185401d8cd3074220cc3f98a1d090e1c446a083191c1e093c44c4d4181a234840b583d71a9934862e085c31c760f0c7744a1d943a0342669c4d3098e3d3a636c5c10b86391c1e18ef8890f121c50ec3df1e9d1be62e085bf1b05121e01d86150b7a16fc26983a1105e224c243850319b2337c2bc86f8890f134c30a85c10b7e047c6a084ae819f00340688487143a3b3c0678f33075a0f7c7a140cf801a121c50e84830a0603440678ece943b034427c8f4307d60f4c4a5cd51124704c47764487890e00b401d80391d9e509470944879eba03442438ecf0f73014c2aac629249d121e2438d731e661b4402c86131e1202241c985bf09820e84416883310a21fcc443855510163a1c1868e130f720a5460947b9850a252a2aacd731e660e4c2e085c30aaa0fd46534487841e0854709830d1d0d01662e085c30c6a18cc017ce3f07863bb2006c0d1001a35fc4918cdb005e3ccc7678059096a3d0c067c16d07c6354202cc00d01a2248c66d80cf005e3b3c01d861501120e8441684871afe3ccc1c98059022e0c44743405981a21ecc02c83c91dd9155624487b300b23bb4288805d1e8605b46a8405980b217042e183bc890f083c1928e12805f033c24387b90aaa12ec2598ec719a605b46368d33005e12ec6698089143a02aa669c32516830a546fd4a1d897612cc76387c30f92001c3f8819b0bca0c946fd8e2304b605dc69945559afe15523dccd7f0aa6155676084c71e5a0f8c0b68d46890f033c0448d7f090e154c760861500760e8441987cb0aaa02ac0cb81a30b023a7c3ad867c8cdb19d434c4555864a0a5470544878b7e027c0f081e9090e362c5a044878b7a16fc66a8d7f032e068c66985870cfa1d6c19287b91bed033e6bf809f1dfe3c2475b8615007612ec1d0882d10a210bc067880b1a41033e22a8f091afe3bfc25d803b0c2a0e8441683950b7a17042e185551aae333c6558a1d090e12240678d9f1dba18cc1d988870f661a84043843d109619b26cfc5c10b860ef403583e31a7d355e784809f03c207a42bc857b1aae2d246c5c3230381355e04f81e103d21a5c3ad832503823a6c70182991601336e316940a99a716f42df8c6d19aa304c2c3869719b531b62de85bf0b0a1624612869719f5248e6bf809f03c207a42df8ddd1b8e06f46e8855318da248c5a04c6d9b8e37746bf8dd10aa616f42df81a31b6a31b466a85870eb6336a636cd7f1ba2248e25992ef1bad0036068800d1bba371c4918089096231b4428831b1b52185c01c894b0fe21f2441880ab0742068c6dd8db509d60c2c6e887c71b6531b63f4894b063636a24a5c617007208a2491c00d12460a5c6da492386420a546d447c78aa6202a006c0d10962140427784fb0f8e248c043821312963d0c7998f091d9e0e54335861500760e84416883310a20c4474381170dae123c00688870a22016431892971dd9252e06884b10a0213bc27d87c71246021c109894b1dfe3c1475b861500760e84416883310a231b42f68cd31a430c4473b4cd389de3bfc1ca84fb1e0a12c42e085c3022e123c006851100b20ef476e4c6d90a20e540438213062239dc08b86d7091e0034443851100b218c494b8edc929719ac4a58ec10aa6066c42087bb10160c44739494b8cd6185401d83a1105a20cc00387f303360c944378e0a9247394472c8e5f1cca185401d8553074220b4428880b0622392a3e3c4ef0a0212c406887c7064a37ec7098e0b1c06185401d83a10aa620b4428880b062237ca3e3c4fb09de140425880d10c2e00e43dc8923053e31b43e385bd0b8216fc7638ec11d6e154c61285391835248e258850109de13ec3dc809f0b8207840f485bf0382248c7638ec11d6e3b3c74a8553034637645a549238072185c3e3c3a10c2e20cc3f98d208f7300e430b829906463a547528e9f1d36154c1d0882d10a2) (q (ReplayFast.packedGroup 6 0x4b421381bd0c9a35047a1819f0b8216fc2e18d57081a1cec7824cd3801a0f4c1868c6d001a0ea420f8de498db0c346ec800c976b2ed429d8bb88ccf00f49318226872b044ca0b430d861a39040068c6d063637ec30b8395019e00f43338ec1022650521cac64d157a05b41ca4c6d86360c3472082591bf52ef63d0928495a300345de8ad08ebb154c3ae819a977b107400683cf1c652b461e48e26943b0f4c006489d8b022d32408c20f11464a6c402463387920e561eb8d32819f00341e484b1072a35fc067800d1d8212fc76783cf15a10e5606784b1001a0c347138edb098a3b0425385fd07ae4b44699430d87920032179c5fd048d033e31484b1074e12c400685c10b7e033c25883d71a8e12e49778d4c819f033c254405989ae132c7a7400d943a22746698d2109be38541cb8bbd18da0e54258864d00b220446d8830d001a380401881350f9e042c428848f06060bcc17a81550c65334e00683eb1c012ef602c8811113a2874006864d1b6204b40f781e109ee05e250ec0591022015444ec00d1c020f8c3fb48118b82170c6cf4059801a38043268059157a05bc1f58d2080b32044258805925de3482408c00d1c02096c186803324c11fde2e085c31439199e2708d7e8c671b5c17a848f27be1c24989430d822604443198e150dd20bca02cc4b109a212e4718400d826201646ff8617061a3b843268425084210742078d6b1dda3ac400680371aa61354692405986360162186c13100b20c3418d8dfe861b04c43338e9708aa0c346b58dad08563ac2333c31700b10c3671185fd0c9a185c1868633007a0a640ce8229025f1fc43ea812e8c6717042df810d022612bc70a40599c4617fc6368395026201621cac5c10b7e1b443698e15251a0bca02cc6671bfe083c715806918da184c71186010bfe17f42fd80590c9a1fdc4088d41157a09646b580450df2378c70a8edd072a221c3358e55012200ac086811d0c660bca408c6671bfe31b401e861304b2089c3f7889310211fde309889d0fee204640881771a411fde326816b1579199e636864d1b62388c2f8830305e6044436980470456362c0bb8d211c3a227408582f705360cc472a463381363b741c982ef042a0244319829d0216085444382f70cce1fda319c09101363b741c9878303d23a5c1a4829304461fa444386670c630a8414044e9979a115c5d942f38b82170c70b40598c6618d432684e91a4205dc7008bbd0c6618d47228c6d09d2348470c8cd30bc617042df803100b236a493987f10faa18c41798e148c63044c262813480b318cc31a8e4518da18c42748d211c32334c6fb8e2b1c8e385426280589c8f17042df84df09521d7e00d824680b318d43198e1919a618c42748d211bee362c7228c6d0bc61d7c72384f100b11d7e0d0873d0ebd391e70c805519a5391670c8cd30c6618d42748d211c8313dc9774e3198da35fc70a4e198c6618d42748d2107c605dc7004d8b86263a5a5dec16f157913a631986351b1631b4388864d09d238646d88abd1b52052c0b58bbd04b6380270cc6330c6a14c4318812d03de078471181789b1718cc31a8d8b1c2a35fc2758e189b1713a431986350bc618c418d831d1b52362c01e8113026a1f4c3f7822704b63804711c13125a238aa710c31d0a0913a63198635096213a46368d7f1c42385425a8cd289d318cc31a864d096e13242688e1500b213a455e4e21896218cc31a864d1afe385425c84b31a8201642148d6a9c330f7c6694e179cea0f0c7104e158b82170c71b83c31dc9382606080829c0317042e18d390786349a6fbc5c10b860eea6b5c5c10b8635aa6d4c5c10b8636a26f8c42b1bf537b6048827e9bcb3c641e78ee89ac714446744d599ab235f255ecd4101a2358c55e842b1b75378e2df85c30126102a6efc1f303c204226ecc3d307923b1a27ac4f516c536c66a0831925b6358a6a0c0d1001a026c186840f082635046d88dc39b5a39426d8c413081e03446d88dbd9b5a3aea6d8c413081e10540688dad013e07840f48dfb1d9e0c7c74a81c10522068c077809f01a207cc0f08db1020e297a6d8c1f303c21a3c08386bf14d536ae1488da1834602aa6a0cdcb07b636ea61cc4e71afd309e3f08772891312245844abd9b420f246e044f599fe15ec68244898b7a16fc615857b184d0c3601c80d1001a16fc2e182951aa61fc43e48673081e104c2058dad010a36ac75d400d801a122418684f5084e03442748ddf1b6a2af476044f581a213fc27a84270072185c2748c391a8220cc3f98d538072185c14a8d529a830f7c6a04c399d8e0f94568c4211d750c360068489061a00ec2138c38957b108404f81f303c23aec08386bf01de17042df8ad0861b370c0068489013e03443c6877b061a36f46d88dd903e616f40f085c30842041c55e8e069b7b0a140288daf8c5608aa186c00d0912109c6e18de3061a30e618c8dfa861b13a406886130f0607a46de831f18720c341a48ded1be20e844168833105e042c3e588931b5e37940534ded810a4f246f64de581de108478a8e9d1cf61b446f24dbd81a2184c2748e0b1c0613040448421074236f47034c3981a2184c3c6878303e607a418f829b24ae0d2c6f68df1074230e441987cb0842029c0778e9c9be313a426084cd1bdf05bc7964c3981a2184c27483a1106620bc3e58893014e) (ReplayFast.packedGroup 6 0x2e9c5f386b7190a301454a8c9b08ae187c315946919361e046cd8b310d221094207842103f63262a34d46904ba09647cb4c99a4ca15c46518c9906c23cba0d5ca95261e06ac16f8be70d6e0b945b78b7708ba1a6ca2e92d883572a5498781aaa8d715c42b5818d095551a688082571fc95176328820128b906ae54a8be70d6e1a6c6cd946b05b649a40d58ba515da1944a34546b96da4b645fd8c0315fe195422c94698a8a07ec41c541f8f4a174299dc7a50b9130ce328945c9613366c22b932716120d7c3488c32a56b074c21f5241a56a49025f3d41f279e4cec60282cb17cd519e1f183d721d151967cb90eb07c64402a31c471020951862a2945f88ae4b9aa2ec5451071515602083a09a7701042588d3aa8a7116464148398f4a49b42e843f190720fc268dcf69203a0f5c810489b9a361fa240fc81f113551462a186f30e394c1e2d09306a89f11943d0924b83fe15142e8924b01e53ec68a5915107963ec2a25c80d065951260fc944786be22e2a22c86b1045510e2fb85f50f1e1e343c3815b1aae14b42978549024612b299cc5ad2671507e9e7933b16f14a7e106847b020d4a1e01c92871c794a5e01c8003250f507c1124f4782fe4e7c9da41ab85be4a5a0d4c1a9038e06aa613c5b5184e3c9254ac8c9250e2de47a38a949ee70efc07082b89107220c03a8f728d734a7c35c5433950229dca15c45d14fd4a5e5ce845d174949a693482d705b6328235cc6b9020d232694b88c905be0b8453a4c5d9942317464d87070f424aaa9e7d3cf05be0b2416d8b82a8530f5c804542583260d329e7d3cf174e0b145c64f8b9f16094c7ce5421990a115c64d541d80e2091a861cf9904a2430a9b4c0dd26d15056a0a838aa7273e5c9c990eaa82b0d9c38d54058e0e2cf2920cfef24823f329eecfdd1fea0f247e953cf85ae0b0c6215297a52e232454053c3a112390485c4d9b840a02fc6cd53bda212094c86153a7883e042295dc7f92575494e2c785a1095908fe929823ea1ef0f1c87b539b82ee059429652e784024b9a9c9c3cb21ed4e469bb82e517f60eac5ff5377a6ee2dba9b1d3630ba14a5623d9294a61f11ec10685f30be24a549875385914a22c44068829065a07241c548ad8e3620e641c88aca6ef0eac5b9537597da0b945b4537384024aaa9b7c1fb25554da604882b8a6bb0eac28d533ba6760b4c1728b66a6772db41678bdaa64f08042a292e6a63b195c5bc4d9b9b364c4e0f58100a61f042435cc0db0d7149fe97a927f10554b9e3d4937710554b6660382e516f54b3639292b8a58b048c25752ab8a8a138e27185d09b3717cc2f8878f24ca040471180d90d7102b6383871a81531c1c6cd4003815a000c054529da59a49aa94cc06b25914a5e16e82d9174d4a361048106a50f4a1c54582e514dd4a1e17382e916d94a1610280bf020149de0c38348a4eb22a444a527381b20ae2936c87f112e1b02934cbd105be2ea27afcf5f16f12dae5b68b7d06aa2daa933c0890bcd49960ec81e50201498e10281baa4c301ac1df522787b644fa7b9c6b71ca5110e2218e529ec72eac1b08aec9ebf19445bd4f5986060d227aac00b01553d1e1718c049e73222445287168bcf08542f3423d8dae08f279bd3fd2735398e23e8e62943b15dc50e4dab810e36aa69ac03f1a6905d601c8174967b1e5c59e4f2f8af24f3a3b3c45b0ecd387e01e8e1e9e4b07ec9ee414f83b6053a790c47d26893c7e29d92769e23500c9324e1983f63862404c387101110c601b84309e1f00ec1d0436f86de4dca785c459264d3bfe2bf931c919b16d44664c6d88e231b24c5c62d13150cd61ac83349de716749e14eeb83f64dd2771c59b267520162ce935c8427084c40248a3841e228a415c7a910553b76023928a9bef11b46fb4ed585424ef2765c12d1b6113be27794049c87036c94e4ad195a2390a761c293050e451a754c1d903ca041a74cce991d5227541a9892e9d530d541af890e9d3326ec4fa835912253a3e149828722853a361e783db21d13a2674482c5059624ca744c9410586259a58fc61d09aa2c7a742c6390c761e4a73ec7b31cf31fa41104b3d8a822cf2195c707065539de2c9936e9cd7024404692569ccf173c9d9843e9cc710ac0824e5fa41a48d42a9922a9cbb06242b74e5b840e176a72cc5ff0bee196a660ccc107ba0f448d44cc19fb20f147e644a5803605742524abb9576396422d84671981396655d8ab908b22b7255dc46508c6115c55d4e558b5a16742564e538c820efa726c06f03e9392e22d8c829c8b391407880ef1ee539167f080e92095390626984d9216938c67258e311c8a0f5c7204e319c9638c47e483cf1fa1392e7268e451c963902726ce311f8d392e72283e92349390672091c09c8b0f747224e4987920f6c87b4e479c8e0f241e292269c8f47f41ed91e89c8b0f8c1e591e69c830fa41e891ac9c6338c47f283c91fa938c61ed83c51fb5388e2e180db03e9387610c83990c921c9a70cc57b0b99385e2da85b919dd3856357860e9bef163c2008de5a74a177c0ec81dd0ae2378e3c0883c9b5303342308d9f8d3a10fa6c5c6df0e0135ae04882809aaf082446393e70b7e4e9a669c20d08fe041a636c2052721287629988c5270a172a39dc1fb03490bd636982f4861b00340f081e90c9a0c34636827319a628746c98f2d1a82))))) (q (q (q (ReplayFast.packedGroup 6 0x4ba259ed477262d25960c28be10d521aac35381ab0d362cf449a8d9b12c9391e7318e3097c32ffc5b982cb17c132662a2948d0e3a1ac2604d48704ba4ef25fac4790bc12cf65ed8bfb17fe4d7c5f6480f901e22e435486ab030a06ac543866127ea11fc2a583bb02ee2cf25efce4719312cf60828afb885638c2407c80f030a50c2407cbdf0a860614a4181ab030a22e45ef880f030a08044b28707167a527a4b2cbd705962da249ac9350c1e3a244b1493592ca0b2c49a480f8b6a1a6c407949115f61a2c6044afb8de63ce2407c78712ce1aa435389690c1e2fb43838bdb0d562fec06983850f4216d434d8aff03f616149728afb10fa21e4604880f111252645ff8bf502b61c9460084a10a5e0ea422b8e66a93f1a2c5f54bdf830a2f7a7d2c2571f4922e60c28be686cf07e41af88b906ce30aa9bbc6f326ed3ce63cb8bdb17ea2fb41c287230e0e3ce2a4cc36d29312f7e5ef8b70a9331a9c3c082fb29315276729852ea9374a241158047020952460c3836b29212beea4d8b3d0e0e2fb49878afa97bf2f7c5fe549b97fa4c3c5805499a9220d1c0c7827ea92f07ac0844141817e16b408281071d5205040de804527d552560f58106a92711f408254918d4e1e041a4834b043a0bec13f802525d1523e35d8be6a91311c4083541f893610042b553cd8cde1a629c8c5ad03854dde9ff872306b222dc3a153758b723bfc39092fd90d6224238dc6510e354b669f581f4a52b18e432d4e158d6638527acc47b2265366e10087a90a761744407887c8e3b152438e4c2b8f2e1bcc38b4c1f88b64d2a607c5a1264530160aa935c901f22a440786ed27992fce32880ac92fb0c4c7ac415f8a56149c0af83be92ef0e741cc85268f4f25f44bf860e8d6325d44bb860e830b1ab40c28c310d6e1ab40c28c0f152a06ac60287a718561ac460f83ab0d6a0eec32f931d0a7a47d40bb92948f4f08043d486b70d5a303c22b8c31263a4aac3838bf2830b1ab454a81ab0d6a197c35b81850d620eec3d3939105ca19545fd845929111e9e35a86b70d5a2a540c286b1077606ac32f937716de116454a92d9263a5222358c2090ef2152c97e41858f4e0b9460386b70f4e0b945fd8c030caa0aac6cd818517fe1c142a287a525561c6c0e588af065b212c78541858f4e0b9460185450f4a19541558d9b0d5a2a5410480d90f1e1e340ad885726ea1c1c05692ab114a07240fd880d15fe0cb49e28185045a1ac23d3cb7716da08043d382ab1b361ab496c931d0a8a507c43e88a9015a4dd29d5c58f0ad5203e38481550f021e1c431880f27553086a468c2d0a723082a46c5450a7a3072a45d0fb079643caa44c47b23cd4c76328931ca90f4ef4a42c25722114f7e10d821924e54ef63c0878d0ef24f7c7889137a77a096489b53ab8a324eac24182ef0dd544de12591368e3b125c95847198e3a1d9438c5475a8ea0b0c1628b9e97bf0b2c5ef5483a67e2ddaa40c457187951fe22b8bfa83571a1c0d554778b8a51dc22b82cb17f551f622b8b9ca8e71514a394e29915e0eac0aa8e28a64311542e451c388ae2a328abc52d2386149a724c09504fd311e7249321050e455a5f5cbeb188e0b141618baa988f311c16b8b9097d72fac5be82cb181151ee90f91bd0792478aa3cc57303c614baa3bcbdd08ae2f929afc0d3269705549af41a5a6960692a3acc3f05ae2e1aa39c35d25cd51c6a3982c328e151ce62082d717154e369c693faa8e30b145d2535f87561c249af5443a8860b5c1618c44a8872e3c1628ba8a8632dec60382cb17d14f7e7cc82591fdd4cfe5f282cb18053ea612c824b1f5149d61af8b069c8f391c8eb83cf235d413e8279274a62f115c5b75275a202092c89750c7a68e4c5a827c25904a6430254cc25d04a2095c863459f8b3e4cfa545c70727fd2a1e8279275150e0b5c1618a98950f2a2c1658a86a4eb413c5378a71058a29d2827d04f05b20b8c1668bdaa09f50c416e82c7170540e60aa851898b7227c62d4f718516401a649cf71209e0f8c81c4c338d8249d438e489588c630ca409c3830e12204c9ef41ab97ce2a5406c87792296324c2f881ab17ce1adc9308a9501b222542fc947105ae2ecc5e684e904021ea41049443178a14e42e8887d10c64d545ca5471992617c40d58be70d6e498454a80d9112a17e46078c2b04021ea422b82092886307c29c85d110fa218c9aa8bf2992717c40d58be70d6e498454a80d9112a18ac30f8779174e3214649914b1935324e2fc82092886324c1d5853902ee43e412c91f4a8df163c2ec535fa6be10faa2ec293052e403a990cb0922014c3e2c3835f24fd225644a82df17ce1adc1728b6f08b22a5406c87790d364b64a2e914b16ed225654a8be701b21adc0d5889505b62e7403c85f90be21a6c930820928862e84934881f88b21e7c328853d0d82207c990489597f611645b686550be2498403c85f90d364b643cf86c1112a20dc104944327222ffc29e83eea3870574256514ba53e10b49914e4996120a1c8a883c92295366e2318be50d6e11646064c999c8e470a584ce4921d506ae54a930f193206ac5f38a9516120b5c5e682010d6e03643c084e91b362bcc1ad91330d221094207842117a649942b88f2f17952c260d58be719322a5461886b7181e2c246154c99952a4c3c64c546da1e6095c7e84c998356) (ReplayFast.packedGroup 6 0x3dbe7b783c91eed3dee7bd8f9a9f1f0f8c1e591fc9c5b022c7164afd86622bf27c5c19f1efd3dee7cf8f931ece3dec4598f8e95332a647d48f8a9fd72e1c5cf82d317751f063e082209fa718648874fcb859e0b944c24f898c860912292c5250ae53e0e7e58f7f1f0613047c44fcb9f9613642618fea9f973f4c2628fcaa1eb1b4437b425b84b63f0c7c8824f1f41096e12d90e504aa42ea12dc24d04b6447a876d0ed20be131487a5381858a2e1264dc69705b5310664d82cf188144be5cc835315e52e2e5e682d31715265e897899713de0b3c4c3499785ca0b2c4cb512f92b624e41698942a203303c9c581091c461a9a5e3d3810a9d2f0e5e3853d0a8a2f0a860d3872202095412d90c0a2034404126912ea7db4fb47e18fb707b63eea9f6d3ed07d20f8c8b853eda2f20f748c746e98dd24fb2a1ac087051e50d2a29c61b250d1cee0bf857b0e755086a10846328a522663fa87e9113152261e59046a28744fc7d583dd2285521e200844ca50f0a3c9434b23a90e0d541af8b22a90f31ec1a98b5e834b1c8c0be81a4a9030ddc13782fb25b94f0604f82a8834b06943a2527b81824a7a663ceeb24f60cda63fccc72782340a593cc7f06aa0d7c5934c7f96ca0d4c63f547d95422acaa3cc1e303d6027492352d78de615042c192d6a8ef086c10b82a8a887116c59d543182a2070aa0ac15127212a865308a6306b22a82562cac5066d29861aa835f14c11f3610085d081e71f3407944e38f421c1429d84e2a7db04a4256539b8e0e4dca9c6c70722954dde0ff9376a6e71e8c9b953778f421194955536f8f42115c9b7471d8d861c7254eca9d271a0ba49bb4a9d953a2b729c6cc9b05a2314a9bbc2d518814d8e2ca84af0a11392e7258aac953b2a741698aac82770dd409d53138f021e1ca3c52e98b0e4e3296cc0db291111d610680db08ea041a95ad36307dd4a16020803d210949a63d1838a98cf2cbc6338359193d30ce328879f1865478e06d844ca37b1e843d18c9aa2971e8ca0a4fd9a29646f41f483cf1fb146f67f783d123e93fb68e68fed079647ca8a8d15107be0fac7db5151a2f20f847e14fe1a33645d41f18fbe998333047f091bd0796478a8a5cfe1243e0f5c8f150439fc246f41f1921e9f4708342f04f598c424a52723c6410775366e0ed931298d3328c598835918d1303e0ed949697132e246078a4e971315145c44c5d81820412607c53914712e2629e8a308e3b187c94a44a5a3aa48ec1e491fa811f19447f891f90796474a046c08f011a07d216dc2db030a129435688c88d5329fc22b8a768d4f01bc1df44a5950e0b6e0c281ab0ef2082416d82d705be1c7435386b70d5a03649ef92691cc64adc3548107094a2f147ac86ad05ae0b7c35b8bcd09d2366c5ca44a584121e3c3c38857094a023c9f346a9830a1ab43d182df05ae1adc5d9869b08aa1aa45e2853d08f62f3410085d110fa21e443188430a351aa603f8e530f0e4e6a28dc70507564ad428d46a783561c74040822b00fe061416d82c505ae08243bc8be728861aac35486a70f462e14729866118ba19945c480f50856311c22b914b28e12e265f386a70cca1aac5c285bb035624dc49c92e9030a1de434d8ea9020e03549f592d905fa2e245c087050756391c22b947126b6303c5fb932317d651d4574857526ed391e8a8828b208531763628be68e3b061416d871d0d5a49a406c91330d5a061416b82df0d6e11ec06c8bb3179a4a14579835b28c11c76104871d0212035c5f386a90d5606ac3308e531c8d1c7623e8be685b708243bc82db0e3a317406c929f01fa3d660bb85e099e7195c5d34c5d97ce1c7416d8afb82ee4fd238ec2db03561c7462e92951eb2035c06d80f71ca62bea62ec71d181310b49fb471d88f6041216dc71d0d76061416d8c09291e1adc06c93df24d2398c5ce8ba500f208243c7869b112a207c0fd8ba115da4fa442b4c098e3a0824a4780d922661094080471d83561c7462e808100fe08ac5f386b71ca61e1c64d8cf3174e06ac94a81771811317638e818517ce2e9c9348c9b0d6e036432b8fa3250a2cc40fd8c5ca77b040406c8be68e3b06140d586ad0d521984a21871d0456011c0d592890d8a04125e3cbcf0a722f1a6f6d26127352f8623e91328e3b1a9c35486ad0d560614a388545277a1c741dd8be10d8a05dc6f6471d830a1aac35693bd0d52082438e847d0212391c06b83be8e3b06ac38e86a70d521ab43558209030a49841d386c50cca311a9ded47128fa0b0c9d94cf38a624ec42a2853919e54ecea408c409517115c4ed4821951620823f1c53b02aa1f8a9c5c1d9271537b687f8295050e412c6f691549d1f3a3c86e828921a14b66355878f0f1a1e1c9749249094a4b6298bc5950ad54b963768718a59b076ca4a4ac5958a4fea70cc5b5259a38623f1c57b02fe1f8a93bc39d27da291a7d1c5c509d2115c16b8c849e731e043bc842d0ec1399e1b582fb24ed398e64c89ef05ae256a64cc2db05be250a59ed0ff049644b245ccfa304ae4302407c45707562cf42e84185830a50c440787791172082c9834be18d8a391a59ed3b326ad259623291c28e3b1aa435587870e3a056c2a489770a5a4ba449ac01d077d22e645c86a90d561a9c407818503561e1ca418c99167a259435486a7101e06140d587870e3a15244bb893512ce)) (q (ReplayFast.packedGroup 6 0x36346628da38d16198a6c8c7ab0f2536362da84010b761bcc6c2c549195535be9a087ad0e56077c34594c29ab732fc2a58415197e0fe442780530b6e16d46ad85491a8a33523ddcef1078a3b4a245c3f900a6122c3dd8413083220bc7698d9d0c323c3a6adc5b70b6a32fc6ad8d618a9233526adc5b50b6e014c67c86f319f616ec65d884f08aa1a2c67b92950cb6119c31e8ad51a9f036c2284d1d874e494468e8dcf07a214746df4d459ea6134c26b8d3d9da6502c6f04d178416177a65fc5b90b6e11542da8ce500a633a465f854d199932fe2db85b50b72339437993e519d532f63c384450a5d21d61ee8d5490e73a1430748718c761c2c30744ed997a1bcc65f43f987f213b41ed83e902ee34c2420c3cf1d5d162e1f48d3089db0fe41f283db1d890fe642780530b6e16d41f2842b084e104c1fc8d911e823c0c23588410f7621d41f48d4b074e12c42c5848b033e3cac2768dd487f3213c1fc84b1074e014c43984d707d221c2439c3e91a9d0fe6427805308aa0fe41d3887307d2345a439c3a710e611ac1f48d3c90e70e9c420887507d2353c1d385b70b6a162c0cf8871a81634721fcc5b70b6a13e426f83f910aa122c6c68f311dfa373c235819f108221d42c543f98b7616dc2dc85b5107e21cc4388d971b0a35842c583f907fe06840428d6f1aea0a7c95f93c924b24cd465d8547196121c6439883f0b6e16d42358f071e263712339c6730ad5216e339860e87ff16ec2db808b0cd60ffa427c629109d214e1dd92611a9614746a2484f909e014a235c5bb0b6e11aa245c5b70b721b44245484f8be2187c42783dd07b60f641e28d551e8a3bc4a1b851d1e6a16e436885b70982122c42d87d702da378401f9458909f187c76983e907ca34c40bb8ec48c23024c015448d8092020a235c08907f1014e0298de708d63b6401f83dd07b60f641e28d5b1ec23d3477b863d286e147479d84c3091a1eec41783a10c221982235c0531bce53946ad83e907a20f9c7b08ef71e9a18f4438800f009e0f046d1851d01d63cec235848d097e109c7ad446b8c4616ec2da8853109e11ac35d865ea9cb014c6f3804910e13c4e0cf858a891b16dc2dc8113091921c62dd85b70b6a18a4215924f1b46109c20984b11eb63c4c0cf80890b160fe4003887080a7539476c80531ec249443118f4d079a1f7477b4053a9d2539476c805307ca493c27c8f4ca9d353943148ed8a9cf1ebc2ec54e5a9ca356c1ec816d1e9953961f483dd07ce3d8476c92511e99538e14d92bea9c312ec62f548b810e4a1c15685e504d5453e023806901053f7e03a8fdea293082c2ed4fada292453c1eb8faca8cf40ec82283c920a93e567ca946729153f7e32483be9eef3e747ef8f771f66186c01c8213253608a27cacf9d1f260f247ca54df8e1a14b29dbc33d276d535e356925f29ae0aeaa6ec5fb0be6198240cc17d10320cdaa6dc01901ba091c92f46e18dca1b843c954d98e161e4c372852e8e531ca414054d781ba0a02a6ad2c90c7a1a9c03a925ea9a711e436654d18db61b643c954cf83ee0d8405081a6a83f1cbca0f54cd8e4215f439f414d827e0534986473b86be1ceaa65c1eb08a153263d786cca53f1e9494f54ad813e06ea94fc1ff08d21742919d4bd171a2a041688ba6840f2fdc2d394ad2466081c94f8a94a98f19cc20554c58c8a1e4aa61ce850cb5530695781bc840f081c2d394ad03ca05140de54bf8aaa10baa5ed4bd05d20b4c53854bd97060b5453a4e47a72a0afc35b8e46a3934ff4015930d00d20afa855d0ab23924f0aa5dcba915060ba45e854b984320b02a5bc015003a020a919c375242b05140e15173a42a48ec2a99232a14712141d591ec9f7b45cc8ca83e31f79420684090a2825f00f40978226a96b219c425851aa96718142fb8698a15742ac8eb49358c0224d29aec7050a7a4d72a58c5fd0d4d52be041806500d61142a56cbf7018a02fc54a54ab80d6020aa54c1f706c202847a354a78ce21a623e0c145072b03140e14139861a0342099c61d09860e5203ec0e9052a1f0403e40058272001409954a58c7a197a73ec20f049a016c73e4ae995d22bcc1698aeca11b0d545755081a1020f2484654978732525aa51caed17560d645cb4c6786aa2d8a591cb2318cd43b615a90eca94316142bb8b54971731045c5549f841205149f481ba971f2e3c1698ba89e3f15dc78f51bd8f3e46f29abc6a526ad399e3988e668b3f1cac2cf4ef38e663bca21bc5bb086d10f62dd843c87670e441d953a9a75a4ea29c1c07f2705220e32188829ddf1b440898eeea933052c28654978c82183aa4ac0471b5d18e631c86230cbd524651a8a43090a28928f3d1e7234a0f4c8e051e787be0f1c8f35481a9024adaa47cc5f239d52360358e52a34705940fa5121878e0f7c1ec91e6a15b1ea45d45067a47a4c1426784b52159321e6448b2b0af6321a82fd06920be0f6c83390aaa1db01a47c450aba466130c85c506789821364830824f2155417e83490ed20be093c8e491d6a0c3130426c9060814b468c890824f21cd002e0cf81370016029282fd05f20ce093c844547f851e317a626c2cb05ca31329c3d47f1805314e06c81008487190c1214c4198820b2c1728c52a2a32cec1a98c6e97172e2c5d2512fa25e2e9a7f0d1511fc13ea610081fb15d93e7e5b692e716ed) (ReplayFast.packedGroup 6 0x1c2c528884f00a616842db8a0d1432122a528c455076e1eb42d285d8892f082c2f087770ef21eb429694cb1419113e24b83b708aa113c375c5a1229112a61db83f90dd5113e24b8c6d076e0fe442780530b6611542548fa327ea4d6c10687790efa176c0918a0d095a113c2fe84110cb61bae7a283d91da512a624b83b700a616dc22a84a90bb21ebc3d68ad88953125c1db84550952175e10585e08953125c2d28c6d076e0fe442780530b6e16cc22a87790efa175c3d78a0d0dd6048c228883d08ce12a41da8cd70cb62942636c3b700a616dc22a81dd0bb617843d787ad0b42283406d8ad98dd6119c66b8cfd0de633fa506c5bb0b6e13b465446eb95862b643798ada892f0e741db884f00a616ec2db85b90b6a339465d8a3d0dd60ed4506849701b62b542338cf71a0616dc2da8c6c9a071a0430744978b7616dc2da8cbb08aa283441e85b919ca1bac1da8a3d073a0edc1fc884f00a6100c307849719aa294432f8c6d99f216dc2da85b919ca125c66a85b30de6150c67d8d110f561b82528cd451e8a10442668ed2941b16dc2da85b919ca28f42dd8cbb073a0edc1fc884f0d56385424b8cd5252a16dc2da8f450a8633e2375c5b50b6e16ec65d85b919ca0e741db84550dd611443c393b08dd716d42db8a3d0b7632ec2dc8ce5076e213c22a81eb29be14b43c3870b0896122e201860e876f16ec2db85b90b6a11542458a0d14a2339465d83b70a3a112c8f186ab15aa119c67b43b788aa122c50685bb0b6e16d45288cbb147a16e46728a3f0dd60fe442780530b66307428f83b7076a31b441e81e503ba07c406d80df15aa119c67b8d6f1a061c9c6c84d6f896235bc6dc924f009e109c0de4db99b723afc26c8dce9b7313046dc4d6f8b6e16d451e8a3f028534f62588f350982131469e4c6d8b6a294450685b708aa122c2dc8ce50b7632ec60e83b5076e148492c8a3d147e1bac25883f9109e014c3c786ab19ee119c56a8dbf1c4635bc5a9937f18da0e9c0238045268e2f24a52905e9adf283452886eb07f2213c02981971add36fe1028d6f9936340e2db85b516a612c467d85b10b1237146a24c1d889611343c381eb0a5d294660e8a0d0916213c2dc85b51a0636fc1ce8dd51bb633c45288d6e9bb7307424584551bb6166c6ad4ddb891630745068d031b7e375435586b30f1e16e42da84550a3a50e46768467159e08248804dd58b7216d422a883d0896079428e8ee319e136fe6818c1d141a122c42785b508aa363465783991b7e20f466581e514a21cac2b94dbf89161e042b98455183a28346818d8d195e11243c783b70a4233842da8dbf08ce166c5708a511ba936fe2458c1d0d562834681845519c216d42cd8d049b7313146dc4d8d88aa33842dc85b50b3633c2681c6eb096228342a7848b1b1a1154029884f141a1bac60e86f30b6a32bc1cc8d03149a332a681ca0d0dd6307402986f308aa122c6c68caf0f02340c2b984490f1e0edc29085b508ce36fc5268dd5831a06440ec8399005602ec6ab928e9a071aac2da8d029b7f16d456f4d8d88aa213c2458a0d0dd6307425885b5073a153c28e84a10896478c3558e1511ee119c5244d858896478c3558acf08ce33b26adc44b089a1e049cb4ce18ad615b43c093a0983b16ec2da8a0d00a61bac60e8cc50de6330a05cc19301713076506848b07f2166c2da85bb0b3e14c43b881cd266a330c641915122951bae506848b0b7616e42da86eb1ab630746598cab198a12542cb8416983b28342dc85b5183a356c3758a0d0916213c2da854908aa287c5108ce119961cac70a84a11ac3166c2b54d5b941a16dc2dc85b51ac23392375ca0d0b6e16d46ad8d61141a356c2dd85b51b0a1154427848b141a356c2da86eb107a112c0f283990a3a332c2b68c718b2a287a375c48b1ab61e043758495262d1bae3c08787109e122c5068d5b0eda1da42da8a1f14423854250856b06c615cc37585751686064c1778c71066a0d6440a88b70e8935be2508e149ab728342dc85b5183b333c2dc85b5141a115424585bb1966496462885b719ca0fe44278d1d107a112c06d80df01c62b3c1e084670bf618f46768595266a31dc1418e690d1e098460e4d1d8b7216d451785bb196616dc6728a310f02385424d9316997f37dc65c4a0d8a96014c506858f0b6e16e467485a10b4a33343798cea941b152c65f848b08aa379422a854b07f2213c02985bb0b7228342dd85b9196e16cc2588d450de635bc65c44ed8b7616dc2764ccb889620f428e83b503ca1cbc2b94cafa626112a399cac308ce335a397c72f0e66183a439c61b097a1cf487a448b8b7616e46ad8401091632dc6ad84010b72122c2dd84550b6a32cc0298873141b153465348738b7216d42dd8cb30de64f9465c448b9ab6100442780530b7616cc22a8d8d091637542a38d6f195e332c43984d3097a135c2c4873d1a3a2cfc7498e7706ea4f4c95348739b1a16ec6ad84011baa28342a38caf0916101420a884f00a616cc6898dbf1e6221cc3d786629bab36346ad84010b7616d46614dc59e6236fe26084c51d9a49446ed48738736159c2508872891736346ad8401082a0fe44278053091616ec6a28cae9b1b356c200841507f2213c0298d8d0916152c6df448b87f212c424a848b1e6936fe2dd85b51a8a32aa6c6cd5b0b6a16ec200854b00a6))) (q (q (ReplayFast.packedGroup 6 0x124e3bf8523088d111603781f10b66014c22294d103ca3b8c25880530893189c38044458f0e01bc0f584490a5e014c36e81e509623b8c38083ff8c5a1492037c3ff08aa125c03783ff09261acc28e805308aa1aac7ac8781088a02e467083630d6e16d42cd870b02ee0c5c59193ec8e1716d4a08842925222a722c5c3db0b151ace22a94868ac717e43058700892737dc1ffc45500de0ffc249883d089a152c2b1458d8c5a493c00a860e8ac71abc02985b70b6a28f4313949689270e6c1ff84550b1a01bc25880530ac6124c256851d004e114470a85258c4214922c6c6b3076a1142292c7bb07b62102249c06f0a96014c1ff85b50b6e28f422a815b197a11441da852487ff01bc1ff805309261b742d9815b197a53440b78d088927014c36e85b302b632f4a688d0f098612fc68684111a250ffe22a9259107a1aac2fa92950926014c36e86df0d9e0ffa249c5f5252a122c2db8cfd0cae2f2a245c0530dba1b7c36786bf07fd11ae2db85b91d6a3afc6bd81170926201c23543ff8b6e16e47868e8b1e6a045c2498855107e0ffc2358e691daa3672037c05300de122c3c3858d0ce71b74958458d8f0e25dc35784b100a6455c2c6862d249e0054a4b458d80a616342028e14891701bc25880530b66115441e8451076e0ed42b1858d080a0e6c245458d8b6e16d422a85d71479158e1cd862d249e005424545258736189c42d406f88aa01bc24b43b7a9a21b7436c81ed0a5501be227805308aa0edc36e878712ee1abc359806f0c1d113e029862d080b18841fcc3f91d8a0f9476943f987b60f647a243b78f0e149c29584450d0501be3c0845500de078c2008525089901be00a86b70d561e3c3c384b10b6a1154296852b088a493c6fb8a491322119c47b82091c46158c21780c1059225d2029c455076e113c037946f089e01bc2c783f908aa0edc227806f0ce61ddc2c6870b0f5e1dd402985bb0bb607641068571080a32b42338ab487f311541db844f00de19cc3bb858d0e16213c927858f001e00542ed81db0a5a0fe41df458d8b1a4ee4506c1db0bb5214e2fe8601076a0ee2339c06f089e16ec2dc86731bee32da339c06f089e0edc02985bb0b72115433988530de628342ec85e10b22077424b8cb8941b014c42986f300de113c2dd85b90f5a32fa429c455076e01bc22785bb0b721c2c653858d0bb2176c3d7820d196a119c55b470b80de37dc227467380de113c1db84550ef251ba250c18d0055101620284cd099212dc766855f1d7d101676284c109a63cac2af8f4080df113c1db884f0b7616e42da806f19662814503840509ca128425483a70b2a1254276c70d02bf1cbc0af86730c1d12a625483cd07ce34da254cee707a2352a250c3b70b6a16ec03784050b724ec4659415f8942057a202c5b50b7601bc50285b919660edc1fc84ed080a057e385815e87f3113c1db83f9109e1c3431e8f4509520f9c6aa83a7009216549dc81e3275110162da85bb00de281c50285b91966113c1db884f00a60efc397860f001e13b46618853080a4c5a429c5b50b7632ac92785431e56130476244ed877e003c930844f076e213c2418495249e283442983dd1d890ee670a844b08a210240f594df0c1d01be276844f00de128424a839d076e213c22a83b909ca493c20080151c2a112a272c4e51d8a0f1477344e5879a0f6475743b9889e100403783b509da113c2508495073a213c22a83b9249e005470a872f107a07942138570877312a403783b5109e198206fc6ab252901be22783b708020ee403784a90c7a50dc50c406f889e10041dc83b707f2213c22a80df1e8a18f403743b98b7216d422a8d8481bf113c20084ed109e11541e683e701be356c69b84e5074d037e22784010b7216d451784ed07f2213c22a80df00df0f04007806f249e347441e40df873a1acc31e83b9107a355406f83a700924d82276c44f080213b250cca0d1d8a0f746a54a0d87ce0f6469844ed8b7216d4276844f109e014c22a8d8d141a15cc0f2883d1a3a333c3798e16941b11542278ce10b7216d42768a2f14620fe442780530f021cbc225863d1a7a1654667468383c607ac6f1857289db113c1db84550a4e13b43c38781088a4fbc29544ed88aa113c27681eb092d13b622a83b70a4e113c295877f088e125e200883c888f07942238572889f0edc42785bb0b6e16e42da8455089e125c51f8ce5197628f42768527076a2834295870b0d06183a506c5b70b6a2832293c5290a4e07ac3c3845089db014c1db844f092e16dc2da8cfb09da16e467285bb197611540a585070a1228640248411183a294441e80db295529462db85b50b7233943c392b09433014c24b85b70b6a33ec276814b076e113c28485070822125c2db85b5089e0edc2dc8ce50b7632ec22a8a190a561e1c41e81dd02f128662da84970b6e28362dc815b19c913b62db85b519aa1bcc67c44978b6e16e424b8ce90b7216dc528849719d611541db80530de61bac666449794a2113c1db83f9109e014c22a8a0d0962125c27683b51a7a196c10593f2941b28645064ad9a6ce0e2a506c3b708aa113c29581db0bc21ebc3bc85db03d6149c528884f00a6168450683b5107a196c20884a8943311541db85bb0b6e1ddc3c385d90bc2077450c883d0b4232a250cc3b7089e11543bb85e103b614a41cc85d90e1a) (ReplayFast.packedGroup 6 0x70425483a7131613f427693ca839b16d403785bb09c216e4659805303a215246618701190616d403785bb034a2cec0e6832b116220a4934835b0d2e30320e8c5b50b7616e465985b719761b6c36e86d90a5e078c2b784f3178d07060378a1907f24a6427241a580de16ec2db85b5197616740e8805300de16ec2db85b51976069463781c106d6070a0e0c73703120c8c1888348834b16e42da85bb00de32cc50280530b6e32ec19a84e1140e3bcc307870d031216cc0ea8323038221240ef8ab919060ed4662874f0e561a5c3c98c0d256e06921dac35501de35d20eac20303790746029806f0b7616dc2da8cbb066a062427085b9196610642cf856d092a1c020d2c2c5189101be0ea81d100de014c22a81a5274a1d442ca870085df1eac38041a5889e0bbc0ea806f0ef21dd402987710b7216d422a8531274a1004402875109e6112c0d2851d199e2d346778cf106ce3242177cdf703a908de2a684550dd5075611b832b076a01bc02986ed0eda16dc0ea87690b6a0bbc1dc8cf685df1eac67d82ef192d0cae02986ed0ee21da438b83e50e290bbe45288a7101a227c3a0834f06be0d545a98c79247e0bbc1958c60877301bc02986bb0e9e1ec21dac06f0b6e16e43d783b5191e339c2338acd01b60b7c93d8c1a876b01bc3d687af03a21ddc029845507721c042a3840509ca0fe41da865a880b151c27584fd141a14aa1dcc54b089d08de037852303a21ddc0298455088a152c8a487ad2562139c227870083b7168410685da83a301bc02986ed0dbe07441dc87ad03b614c42a587710b6e07343b485b919d6323c6748405046d076e03783b90f5a074402986df0dda1db42db81cd0ed216e422a81db19d6323c67491490aea0ffc202c5b70b720d3c1af8355169648fc63a43ff8e864d9493441db80de0ee43d780530dba17d42fe87790eee1154295865b03b607ac2ed883d08220fe21dcc1d100a61b7403787770b6e16e42da8ce5256216d40e885b700de014c2dc8ce50bea1dc40e683b919ee0ffc23384f728222b54927804f28c50ee63d583b9192d0ffe2db85b519f216e467280530dba17d42fe8cf70cb6194424b8ed31e6a15240b68cd5098637821dcccfb19f214c42a48cd506ce2d4c6158e67116231e4414835524d1074602986dd00de1de43ba8455080206962258447107901be02985b508aa01bc0d281d107fe0ee42fa86db0dba1b642049259183a101434184470a5620f427986ab19ba4a54245440580a616dc2da84048813014c1dc81a500de16dc2da8401080b1bec66a43b987fe07440d2806f00a616d422a840508120ee42798a1f09c238542008cca8773113c22a81d1080a10241ff81a500de16cc2da8c71077110261ce839b073232ba1dcce1510a60ee4397860f081220f40f884930f2510161ff81d1034a01bc02985b70b6616d422a8a3f19aa28f427384fd09e6149c1da83f9089e385430784050efe1e2c34094c2880b14ac0f581ed107a19e43c943ff80a607441ff83b508d606942da85b7080a28f40378cd50df628fc20186ff0c1d0ffe2db806f0b6a06942028cd500a61bec0d281d1080a16dc03785b519aa0ffc2358a3d147e014c22a8e1508a207ac201860f0e1a4f64a6f43ff87fe014a235c1a50b6a16dc2028a3d147e0744029845509c211ac60e844b0dba3852235c1a5080a16dc03785b519aa014c37d81a5080a13842da85b7147a28fc70a846a89c3189c029446b8b6a10140d285b703a20ed451e8a3f00a6115441e80db15aa119c67b86271a0510160e881a500de014c2da8455080233846ad839d0dba12541da851d143e10149d186270e5d101602986af292e163420241d183a201bc0d285b50b72333c5178a310b6e3394029845509c2507c20086271c2a4e8423544e18b6e16d42dc8ce5080216dc2da85b919ca014c22a8ce11ab61384275863d07f111ae397860f081215c21dbd3f9007a044495441d1834a16e42da806f199e16dc2ca8ce4834b06942d081d100de16dc2dc8df7199907462a58df7034a07442d080e700de014c2db85b30e661aac2d283b7089107460d2805308aa074427985d683a301bc2db84550a963e8c6fb8ac2834b115468b406f88aa069468b806f0b4a0692037c5b903a201bc0d285b71bee33aa0e8c1a51bee14940d2806f08aa4b4c0e8820b0bc214c43b885b70b720d9c64741d18b6e16e46fb8b4a834b01bc25880530b6e16e42da845519ca1e3c0d281d1169a112419ac6db0dba39720e8c5b90b6a33c425885b30b12344c0e886ab29a211220e8c5b90b6a16dc672876d03a207346768cf10dda100499b8ce118ee1b741ac87010f7618b404f842e834b01bc2dc85b50f1e33c42db8ce50a4a12c402986ed0ee21db40e687690aea49c439f86cf0db61b7445e88b7115220543598b4d0802109c21685730172079463b8ac906b2069419a8ced08d6133c32887128d671b6c2db85b50b721aca3ddd39f25651e3e2db85b50b7201bc672805308aa166c2db85b50b72339439584b1080251ac36e8ce08e17064c39b83488a4b14940378e168d67201467245259bee14922c5c63d286d149603785238b6e16e467444458b6e16d467c406f888a01bc29184b100a6189c0f885b300a616dc2da80db15aa119c67b86ab29a21a2c380452380de077422a854b0bc1125e2c588751da5)) (q (ReplayFast.packedGroup 6 0xcc738806102d634bc02d807c80c30e241c386371c6a3acc0448393050a0d3c0cc821103be36dc05a819d0222028c3d982d1046a2c72019c387287e0c1c1828ebd1dae10c46db40099bf20a140008387071200cc7278e350cea0a8475982831af20e4c0448009007206641258285069e0e1c0ef83891b6e02d40ce822116222c3c1aa822316320ba43468b14801335e401c819904960c147388061044208c43f480090fea08ea030cd790332092c030819900720bc473e816b1a5d088e3f688030fe21f241758353014501861c38389170100ce0cc8df904960a141a7825f0552027c17681b71ce20cc418e8ed70c361b4c11187e90ff2042c6d3826680033a440768e4f00020a1c1898df8800306640008d2f04a2016c74880ed0c6e393c1898df900660c5419a81b680033a4407686371c9e06641c48001047e3b746fc824b00c108fe07686371c9e066414282a7054635e46fc823f0072092c75982130ff239e2000c1991da2094c74880ed0c6e393c1c480011af24b6c1538df900c30a1c5b3400183323b441298e9101da18dc727838900c23acc145821316ce1fec3fc82a324aa1fa46fc800110dd03b614f936c80c3513404f81991da2094c31a8e911a1a0e1c0f8837d03be0e241f98e391c9e18dc1458b6717022dfc5c182a31bf250ec01c886f066a1fa43f887eb00c6018402f87f90f921ed4756826b0cd203b407381070146115422081f902fa10f45c240ed970648cc53894bd0d1a03b432c8b910f462084934423f9c72027c6fc8d69007251340cc81f103be0e2431b824b047e018c756929908823ae408380ef14e108fe72781990c6e092c11f43ad8d4a4d7a112c5450f42195c11780ad255622940e4944a80bb07cc2de81e10b860e42017c02f08aa017470981f30b7a07842e1822501a2033c77683d11aa23b7496d868f0723041c55d4225805e0f3c1f4894a805f3c7420e8ecf005e034420882251aa1070614d8dae805f00bc2078f08805f1074767839100ba384c2128d99011207041d6838f07f200bc68a8f5c805f0fe402e8e13061e0c847438ea5042a067409b87cf0fa21ecc3e2802f015635441428edc875b017470984b1075a3d741928d7f1bba130c799439180ba384c20e8ecf007e070618c8ddc819f17042e181c080bb033c767842b00b9033e06784111aa1033e06780d1044b0f2449140cf80ba16f42e1840901fa1b24240405d9b3201746a880cf1d9e11142028c5e819f170c02e8d51080a033c20092991dda104c2288d991e1207cc0f08455086603bc08385bd0b862aec3478a8c819f111c76780cf08263c22067c05d1aa2111c76781311dda033c30d8f5d083a504478e83cd1e85033e6cc808900ba35442238ecf02623bb41c88039080a083c11287f10f9211ac1fc87bd00c6113c25880cf280e0342235c08902623bb46ee8d4124a237347a18f330a22029c07386e708a3107478e444f87f2505a223c05d1aa2366401c84050c3a08943f88831074211162de87890b8612c41d68f5d1afe3ccc26184b51a823d0c94c8bc6875b133426c84c11e8637741d68f3280bb366402e8f5d0c36111c7848257088a026c732840d250e03ac78e444780ba3d7430d8d9904ae022401c84051c0901766cc8039080a083c12b80e900ba3bb41c883d701a218842238f090112104476780a7005e1f0c3d983f9281a3772223c09b1cca4a1c30e84131d9d017612b802f007210142e085c3078638fc02e8f0901363994156833480bb0174222c4111d9d017604483930b8617041e18e3f073203a412b802f0072101410782731e66029c3e187f90f66522c1fc81171cca37746a08e870cea140431e86df0b1900be2e085c300b6017401744118b82170c1f183cb01a2070477644098b863c746d683c507ba034477692991aa1101620282871cc910163c681f30b82170c14a8d991daa0afc215842507863b3c78e83c51dd90fe6089811107f1100612c80d087f33a1c6ca8f3287731e343bd841d0d990ed68fb84c123d50cd6043823e86570634095423f865617942f1823f04d50cae112832b0fd217a43fc826a8657226c11242ef9a1603947ef41d58afa23120e8c57f273107363b28763090a14642ad806f90d62182029c3890d6a1e4a027c04f00a6152c22a804f039a014c03785b90b76320465385310ee232dc9f2820719720d9c59b41cd80a6153402741c18c7a0eea029c04f00a611540e081d50b1e074431685db03b2073436e84eb0e01075602981c10c5a013c03785bb0b6e16e422a8cb103aa13f42d2820b0bc21ddc339870083ab11548a4804e83a31eb42c885d8839b15bc3ba85d8834b0644250415f80861842027c5b90b6a16ec0378cb3009e07042a481cd09c21f742dc85b50b7601bc65981cd009e0704290851d09c2281c50285b71976014c24b92610bfa057c3be82ef15761c046ab859b26b1057e03781cd009e16d42dd849724c217f4a4685b91966070428f851d09c216dc65d80530b661c04395859b0f26079c92e404f89c211540af924f074e013c082806f09c2057c927804f0b7616d465581a516762ae455d84270d161a3c6628c0d0b1202846cb415f8b6a01bc2dd84e1140e28142dc8cb30b6e32ec02984f709fa12541d2815f27521c340f193b8839b13842dd85b500de281c50285b9196616dc65d8053039a) (q (ReplayFast.packedGroup 6 0x250446a82d1126d1636a388b768abf2a542a8c2db04d90bb635682ec8a8f16c411d452785664df49e4452585ca2aa2291d2b70c1e19d492b452185b20b745d4451f86ea070a28ccab115060b5c54b44efa442427c90090ff10224552276c7490e961432273c74f0ea61432272c66f0cea4cb2270c259220d12a68708295205d12868cd825921c1125e6348497164a0d7c63e449786a6319a249cbb308be2f32245c5a10a0911ae73593ba841b08340834451a976114417382e51561114657182e31941113e5638bbb05c6322a21fc2e705d22e7a21bd08b0992421a1fec5ab0a190d961fe843706ca10fa21bc3fd086e10fe18c9122886f094c8e7831909a242221fec3fd086e094c18d91d6886f0c6c89443fd86ca0ff4267831b22710ff618d831920dd0d961298364872744dc190838f899e13341b9c373071e096482d831d21910e3e1b9906d063a44f21b9c2530496419418e910e86cb0c641b9831b06c90dce26684d921610d9685c84cf24710cd66268c3f059e322a199c333059a0b2c5544333987e0b8c54d4325857e497c0d593cc84fb19d413e4321864242f412990f2864309641259126863f094c809430f955a14ec555430991760c2416682cb155d0c2654f82e318850bd6347949485db1eac3664299a6c61432147c28f053242cc18f919c85330c941909076851f442c870832320c50a363bb87870d9909f69e4827d012a0afa13bc42d037d09b606c82be84cb036c3558477107908f61c2843726ad08e633a82a11ad508ce2a691488453194467941d184ee1cd41a641b18b461eb42ee40ed8e0a14f438d408582fa0d640d3405f8b023d1a019c033150a0ba45d5403385ca0b9c559400180023a0401983051ba500ce0198ea101da3cfc0008e8128823ca43c2877d03be079c09681a1097e06fc02f8e0d061e3d2c3b0850706e5017e0008e8128823ca40768f3f097e00cc75081a1022600f409b87d5114221cc1838f4a806700041808e808003017c706831900be38340428ea103be079c6e980011e7e06fc0d081b0800300cc00084291ba6021475081df03ce363c0dd819d00be38340428ea1036306641c38389287a39841988b1280bf017c076c033084e000202fc1b101da017c01c8d8e83633cfc0ef80851d420744730833103320e1c0f383891ba606fc62740ed9e7e077c3be85dd010a3a840e88e61066203b41428785070e0c747a587610da606c430d873d0fde31ec449881d0dee16141b241d181da074401c82a11b1d07461c483871c6a3c040768285010a3a84019800103323b546c7824b04421fc43e48175084e3cfa0bac0891b4103b607680851d4205d40cc838707120cc41568bd882eb0a34076d36d1cc1021618a8033000203b41c9808481db017c6c783131c1a03b4730828f010e00cc0008dd3007a066418b8f4b1146186c3f482390cd602162098f0080bf00cc21580008067017c18981d11d0205d46e98085013e017ca1e8e61070e077c0f383891d4206ec0ce833100662c3a0e8c30300bd05d618c805e810b017c96d8d8e80bf0e7c119808500be0c8c0db405f810a03b47308e0d051e08cc02f8f3f163e0c8c6e9405f9c1a02140768e61051e187402082290fe220c43e487e9000e1fe4043823302ea3a041c7819904220c8c6e981110f66018c02f82f50cd63c3c95682131c5a34d41fe8e3d28460ccc158845b087e21140e84085846638340ba8e81008218741c383891d420bb414c826504521fc43e4823d1cc219d41418085014e03bc2108f16847b0a6411487e902161fe4043833104da08f495685ed1e523c0417b86dd09ce157c08684ac85db08cc1cf831d036d099679f8e0d0466010430e878503ce0a6411494e1163e1fc47948dd30f9213bc6d585711c723982119ce0d02ea3d2c11982ed1d420c9c02083350fe21f2414c83870712099473086750506021405380e902d63522132c61d00820cd43f8883104ca3cfc3f487f9053205d47408331255a0bd620a8f0085db3d2c17684d9062a374a132c4d31e1d08ce70680410c3a363c17a8ea104663cfc13284d31a490bd61c48ed51cc205d47408041051a06c419887e90ff24ab420c8f0085db03b4a3f8e6082eb510479482f51e9613041cf82ed02ea0c24750829918bd05d6a208f2905ea3d2c260839f05da18746e9811302ea0c0475042f5a8823ca41cf82ed0c3a1bb41888dd31cae130c18581751d4108e608582110da6044444387b304720bd2223d045078a40ea222c5c126f511062fe85f50cc110f606c8411840a02fca134409813e3c92202c6e305fd100606c8c0919a50fe606c927a876b1a4ca40437d86b24fea0c6c18d093a15b219ac61b0aa10bc65fc819883db077c0f68178855f4d0c21282ae84cf1e843f1423f88b21a749a5423ba98e10ba08fc9770a5607d408f93ea846b18547e942318c2a186491c42238bf617cc32e40b5876a46a2051c21b297101f62d38e5a80c34dfc0dd403383320e1c575822f1635002601b819d015500061c381df03ce0e24000834f00124db4727863705122f6c5ec833106a639c457c8305295a0bb2004c00100120a6c1528e4f0c6e00cc1818e70806735e41a7838703be079c1c48331063236dc0dd819d161d002600083870712002431b867505420a0c6bc8df900720664125828504421fa43f887d50f92) (ReplayFast.packedGroup 6 0x14fc1cc8e431232115c375847d0dcd1c563bf8bc68dcf0e5c1cc921d23ca46fc1e586e702da3f8a375c5830d1624c2373c39d08fa428426192188dbf1ebc10594568db306249d646b3872e0e64357d1d31f9e0f5c8d54693872e0e648bb918107963f02341c5d9123919c61cc839b0d361a7422989fa8bb348544ef85d9018a0b744b6466b88de112a17ac3990736032c06682f48ccb2fdc2f9c0c52965176605f88ec8a430394447431f840605140df42f593f6223c4c64183830604fe09f81be80a729bc5b68b7715ce2df40fe85d8808b0bd4029804524864c0a022c2f5063e05c402244eda8ba438218fc6450cd50116035808300220c7c17a80530be613b433283890262148402288090e5101160358083008a010c2748b7d0ce21a0c5bb467196da2dec34981e501ca19c45b74693a486497a290c2f503620c7c09882f500a617cc332806b01061484022804309d201e41df8fdf0bf616cca6b80c903ca2024341869305ba29dc53f8a8508ae51ca349cba514ea2eac0ff944f08ca0a5c0508f2f15da2e8c2ce81bc8b37166c53f45218a422a0a341c7af0a962fd2338c54528c24c3c1a781bb15cd19be10193c489db49f41c9c2ef24ad0c7e332949505ea13a402985f327fa01ac1cc866f0be217ec2fe863d0c8a192493794d70b664c0c0f281dd03d6020c0b581770396004c0168043009214ac18f8321072613b41ef86710cf30a5462f4671a0ca19c48728297033a19ce57f82e314bd19c6197833921aa0c5c3fe910e8cdf0bd4335c1b124c1199634780528c2311bc7ef45d586aa4b5a276ce55037913a69ca92931abd014e02984e78c3e5292029c2f500a606c6921929280a70bd430881b1026201ac6af83bf1fbe394c32285b3057607940ee80d907124c7c02280490086004c0bb85fd152a09bc17f815b0a5613a49dc84e700a613b495144e788a21e5427387b1152a097c14f83270376168437685d5174e2a045cc8bcb092e2bcc5e981f70e4a16041ff45d5806619442ea8b9717462bb4a518581158917561748a6114ba4f5c53e44e98bfa2a5413782ff0be212b427485d506ee1d3c19345d588a22a543d88701064e0dd433285d50cd619443378b9f05d229e2337c54325d519ae5d38b95089e2bcc5e987070a860d9a332c58f229113a62fe84ad0712014c27485610bba120421746358b56142a308c06b008e52ac06c92430b674a4c72982be89d31e4c2b3836487df523c884438f8c4e148a1b9c82b24fe20942ba88a925ca142a0d8d24305ea0e24098806b2526357c1df8e530bfa191415d82bf03ca077406c931f02d6004c0218049039605dc958831f06420fbc2408207071e12c40d885a10abe2324286826f0dda0dcc18b8c5f0946125c0ce82e505ce298a251d0e504a642ea1c7c45109460e3c22744a385ca0b9c2a18aa887df413c55d925322910bd603e82f5061201f41d4c68f150d0bd603e82f5150d0d9637084ac85eb01f43479232844b19a436641cb82ee44da09dc707044901f603e8471041201f406d81070276342c060855e80fb04ec03e80810cd2342c035807907520e6449a8d5f077e17c432281cb01f24fac17a8ba7170619bc5ce845904524d5c423883707de14c42a192b109322e7a17ac5b305ea31042a592b109320e9c1b2833485eb195c2e2854509d205dc90f41cb827601f4685807907520bd42518b8b09d216cc8de86110a8a195c0e583ef106a210c31a8c4326ae321231ac2cf1b3e30f22d9cca1059e3112251d27b0abd0bd609d807d1a1601e41d4855f174e2e0c3378b9d045211649ab8847106e0fbc2a28634827711f410493450be619a436687af00fa0824685806b077e17ec0bb813b05ea4ecc34782c3270d0bd617a904e82772e945c18ba9173a151422b912d055a4554347866480fb19a409d807d0be611d623f94c880fb04ec23d807c86cb0d941c9407d88ea0b941658c570cae1e8c09d82090946357c2a585e1229201f43d68b1518b2512441288a928a2168419a44a39a16157c09d80db24f511d633787a30bd2342c2af813b01020824035839908f64d04060927b040e16cc23a93eb15d2357c1df81f906be152c32292b12292128c24c85750716208c44f93b50e8e1bcc5db413b8412342c03c83a9027619c42af8b8b04021ea406086730cd619bc2a285d1256a21e43288843171a4d5c96c8bb28ce7115499784e88ce319a42f989488cdf2e3c5e8466b8f52080417282cb18ae18462a28657256917b62a492b0827704ec3d88d0b0d2e157a09dc2090cde04ec49a858d81b611dc083413b8cde1eac3bb8081041201ac1cc86cb020e036c06a93eb1abe0efc2fd813b0cd6128c24c840b0b6252fa09dc2091a1619a433786cb020e0e6404093eb00d603547548143270606f41a7813b0aea52542d6842702ee16342f6904e8b1b1634308853f24fd19be07a877d0eee0204104813100d60e6420c8265126a357c0ad808d0056048c335c177256119a631e92f88cbb092c5b846598b0e07ec96f463788f62e2a31ad27b17150c7e31a824b063d18d680b825920011846a3a8b708be71aaca4645eda26e0f6419044e99716115ca10846318960b2c27445e992b224dc16989408bc700cc5e945d98b0e511c1af8c5b104516ce5c88bd305a62eaa2d1c66f0ce21e4a2afc55f17cd166e16e8ba48b2b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe6492045cf929e0eac4a245afa186092c7d245738d3e1a74507873d13310b261cb839b073a46d42609206847b0e5c1ce930523a2072685984c32459034e0a8898701a627dc11e81c908fa27bc34b82c912d108f611e89eb073207241cd91e313b6115c0a88987134627cc09d894288e71d8c01283970b5e02fc11d423d8392034c9ad89f68393054447e80d30d1627da0e3c53120cd0586237855c81a707244f580d3122a19ac0a88987070a11cc35d86d50db2279c2bc816113be071c2b989f2838f1e6c2da8397073a22344448881116e172439f85310dda140a0b0c1c913d6034c48a86d50db2279c2bc86bb08e61e6c2da866b02a2261c1c28161111a2224440883b116e173c2e4873f038e12dc2ad4161896207244f580d3122a1b5436c89e70af21aec11e89ef0f3619ac38186c10b9221ec44f8745069e058236ac1c913d61e6c06989150f6a034c48a85ad13be15d435d8473039227ac3cd85b50cd605444c38385117e22dc44088890b921c0c360c5310a6625dc4f146bb847a27bc0e489eb08aa2a2c2aec39907361ca211ec6bb02a2265a0e4c0d3040e2452069c66b02a2261c1c28397073627cc2b9879708e615744f581c906b208f44448891116e205c9b8896901a607dc472847b018210bc2ba874481a707244f987970cd611cc0a88987070a15cc2ae89eb047a1dcc0be80d30f7e1b544f18155134508f62db85bb13ce37dc4ed41c98aba27ac0e489e3046f056c3e241c9846e072436089f30f2e11cc0a88987070a19ac2b9839d073626f405c89e70b6e222c431935c846f1b04335839d073626f405c89e70b0205fc4f987970ae605444c3838508e616dc446883b0ab64cf442587730aba27ac06987bf0daa278c9ba823d046e277a36ac1530f891b061cd8151130e15744f5839913b6097c23689ef23c60b54472466b87360e7439187508abb11cc4f987970ae605444c3838507360e742da81fb0b0e1e542e68879110222349ff875088e705444c3839907361a6c34f86a513de19ac4ed40d382a2261c1cc839b0196034c47289db05d711c48f1425f87320e6c3558473089505462ae815105d627dc36a89bd0e462454360825f13de1cf44ed876907f227ac22e86588ed3157412f94b28dab157412f85f70c0a1a640a882eb0aba1b044fb825f13de245439e89db073a0e6c05c89e707f227ac0fd845d1e5d1b060a882eb0aba27dc48a80d906b20d844de896904de183415c464f81820aa212fc55d02a20bac4fb891504be0d641b089bd263625a212fc2eb02a2157448a840113d607ec995825f13ee0e6c1ce864f198e26f405c87688c9f054420089eb0e7a2a2a2f7c5752699157634b868b0fb910462c8841686df326c9a842eb85d61a5c20842eb82a2104406c836f137a4af422a82850e7a276c2dd88cf01ce0aac1c689f70e461f8c4f7869d0f321d4c4f3818107f227ac2bc87950b9221e443d887f10d24ffc44f88970aba156c39f86c107ea1b54309864f0caa17bc40082ea8fc710f40a8441182a2036420887dd9cc625a23e8c399073a16d42dc85bb140e27fc2a5874a8f8b0e641ce854b0a511ef63d085450b911eee1cb839d246a48ac25d91ce8f4b0e5c1cc839d23f246b425d91ee8f1f1e3c52787a514a91e3e3cf87a11495105e1cd839d082d1d963b285890b0e28823b2c91d0b0624a23a5c15b0a5115ce38389a282a31d94472873d13b61e3c4f5845f0f7607fc1cb839d0d1e1a2c4b489f70f361d2c43d889f0ae6245436c89e70af21c849da873f069e1bb43de91bf243213044ef81510a151ef648a8425286205822b9c5870ae51d2e77593e30e951eee39e89db11ca1d943c789eb08be07fc2ba868f0d1625a44fb879b0b9e21ec44f8573122a1ed63da89f28ae707fc3cd85cf10f61f6c1cd839d06c2533ca54865902f6279c38f85728f6b16742d689e713be1bcca6647958a8a27ca3c7c8e50f1216944fb858f13ce2fdc48a85750d1e25a4a54879713e51e265fb8479004a0e5c00b839b085e1a3c06347658eca250a3b8d195233e12ec8bc476d829614123b4cf2f13cd1d9e13782a88b27164c36c476593de0b9c472476387360e743958d608ea7167436c473d8d6e1cf23a8c9bd0e4202e44f3474b93ce1b6448a474787564d5429c87668e7b0e641cd80e508a51b7e36f82e30596236236fc8d705a224e20b0c6df02c11cd61cb839d0dcd1cce1cb839d0dd6471c26290868dd70e641ce86eb079247b426190928dd748bc26190b48dbf1a2c36f46e7a452473426092368dbf18242fb87010052080c0a281c3037e061c17f92db064d172e1cb839d2452473426190ae82c31b7c341839b073a24a40b085830aee24c420b892682c31b7c49486830dce234c23281ff0a7e0e641cd839d0b9621e40b0921d1e36480c90c91e50dd62464394c6ab0895058634186df125214fc1cb8399073a1ca423789190e6648a48f98fed09860eac857892102c214a2399c6830e521b7c49486e711a607fc29f84650b9621e41cc839d0e6647b426084c323f60c74849473388de24641cd839d079224343648383245e1bac90847298dbe24a434186e711a607fc29f84650b9621e41cb839907360e748e691c7235646dc76486eb08de2462375c9290b6a0e641cd839d086a24344968bc70f421c1c3bf88890ad6155c49346e79252) (ReplayFast.packedGroup 6 0x56603d86830f3605642cc8175129e25744a985790616235c49e8747128a034c39e86de861708441cc839b061621e42e4845508ae478c4a2430b929e0844421885f05d625142e784570a364d5c34e8939087a256a0bac59902ea29142bc82110c1217dc30285ff01a60b9452a927f06ba0d5417182cb0f4e274c47f931b133105d62fb85ff0cae1984341814b04220e5c1cc839d01a60dcc1ae8175001205dc22a8e3082eb08049b984e30e0e26b20acc07b02b2241c49686831242034c32b820105ca138c495845508ae157448c415980f6084498780d281db21ec44f93b480f7052c10885f7072e17fc1ce8a4f14a60564494807b001214241b0817512ae198432b91690616466a03dc6831462294c52785f70bfe255c330807b14960fdc17388f901da01e4175881f140d03b63cb8397073238c44d9815501da22bc433935d08e2281a03dc9570cae0e5c1cc81771c6211541d688f900f63f6c1d58630875b08441cd8265140e26cc30683ad2606264a341c54903810566527814b072e0e742cc85ad0a161bb40ac865712ad18c60b08a0682b3294c3cb8a3f0b6e1c8430c8a4b040605644e685e5082e08443db8713114e227c0b08a070d4a264c0a883550e8118662f2841704220fdc32887b68b33166436c45e58e0e26ca0acc36b02b1172e2dc85b7145916ae23d93f70b550bae1cc839b05d516ae1cb839b085e0304a59451f86b24bfa27fc7a104221c5c25cc70713710ec632889b685ef1c1c4864249818a147a10ac3c90e2508461088215076209242988397073a0bdc3b68a16842b0e7429882490429124625c91c6888f12cc841443187ca46b21d9c2d701a509261d982490a1e2e2220bc37f070a05444c943fb947e02e44e643f78d3a1a7c503873d13250ece12485a1076314d429e8a26849308441248a1705ef150c51c42c991e208c617482d5046109262d08b88847b16b42d58930846305444c7421f8e7a2632108c5310381083e4e380b9145907061cc839d0e9506e60f4879282eb070401e839707360e74107821102ea43f488291070aa6388420b4175863a083c1cb839d0a0a06e448e8317043e06840ba9174843f002414991988423083c1cb839d032e0c7428283170d05045e020861d022d05d6020861d07360e748c98175230d083e18e8397073a06e42e584bf09aa47120e0c317038200f4004842d09d90706004829300120a54216902e83730e5c1cd839d210a141484d90a7215e154c25d841682eb466408bc21f0f8d029e10790ee807b0024142930a807705444c64009807a0c6c01e8017073a0e5c00491c5073646d48e886d1007645d40e0914d022e0c0c8b2403b814e00f2004c03d0736002401d9187014f0a8c985403b801200f41cd803b0636483a01dc009049200ec1648619074200241ce839b240e092401e88330fae10c418c909a801300f4335800907623b72004c009049208c401e83190626183410840098492022401d823105ee0ecc41987cb014e02ac0fb882f112620b401e8399073a00240ba8319060608f485990a7212206e483843b383523c3a108c08900760e341cc839d232645fc83b911b1a6a044c108932485ef0c6c01e4117822e0cc417b924d255908c601e930b07620c6c11843b18bee17fc347865e8493007c3358249007a4c2c00b8e08851f061c1a24249849241541cc8397088e0a3c8254249872e0e64326946725b600f601e82490cd6007c00b808307f619ac1cb839928ce03f41d74249807a19ac00f85f70bfe005c1cc83b1078a0ecc107824921fd0ece01e83b107920f141cd83b3241a0a3c90043b3807a00ec335801f002e022404180e707650ec601e803b0cd6007c00b83990736477404483b11a52029a1d8c03d073243e430e839d23d619ac3e588331a6a05ac84843afa8f60f141ed91f4825f044c097428f8cd6007c2fb85ff002e0926041847d0cbd083e87c83c9221106a61cb8399073a02d41e4922b098248e20cdc39d220a130c260828e82170ba406940f3835207dc079403d875e18240cd803d096249c411e408ba922119c478403d872e00f48e8824921de066c304808b09fe49c2045c39d072e471408b820f250a42149f8839d072e471408b86d7073646d41cc91a9004a18141c6810b10a20bdc247832f07621ecc0458089229a18c481d403d873a0e5c8e290ef073646d41cc91a9071a00f484283af82d619aa124c397071a0e648d4839b236a0e748e290ef22ca0c1c8e8803d060a421201ec6d10c36083c01e88a302261fa43f98851091e12441d783b10fce0fdc3d9419b8cd6007c00b819b010508561cb876c83370854335839707320e6c1ce80e7049243bc87e910521f24b541e290ff01fa403c01d8089014e1f0c3e580071066066c787441787360e7450d8417275a1b642b58a2903b21dd42ee8764849308541cb8399073a0fec12491a929c247aa124c399073a19ac0b28529072e05ac28282490f760f248e284bf210909264a38a17075627ec39e824903950fee2fb85ff0cc10856335839707320e6c88391cd23e6482c02083c5243a085407380fd20a602241d9c0a70f921fc46b642158cd6007c00b80828337179404483fb033610cc883842121fd06e636886f710a2001c0858215022e202c17b9413076606e471688188cd70e5c2ff83990cd637f4660466b872e)) (q (ReplayFast.packedGroup 6 0xe0403d8a29034e1734442882906a620aa11ec6a50d3e284c0b08a58819b097c054810f047a03343d180d2847b0e6c1ce871f0e4a4eac52340cd84be0e04054810f00f628a40d384b907320e6c1ce80cd14261cf40b0846d1bee266c52c8c1d0b96291c34f83231475033612f83810152043c03d8a29034e12e40668a590c62163c52382f513360544200823c85eb16ec1c086a5111a20ec17a40cd8b76097c1c080a9021e01ec51481a709721a74446883b019a240c2d5858f148e0bd6462826b846e28ea066c5bb04be02a408784b907021a74446884b019a08dc7858a3a834f12e4108839907360e742ba857f0b0a291c52993ad0ad637dc2d5863103c61dfc38f8a131206296429785bb0d3a11843cf8a3b296a2232087c19701520e0412f807b07320e6c1ce87230f2e043c2ba87650b0216242d5863114360b4c4768a25275a15ac6fb81e303ca1dfc4fd82f50ce214bc2dd888d065a285a087c10f03f2034a087c48b0fa20bdc03d89fb05a60d6412f87970e4605f41c08573131a05442cc869b0d42069c40d810f26621efa0d3c25f0f2e23041be410f86b205f43f0881b034e147c19b8087006e043c145826b0ffe04d22ccc7970e460e043b98829289115ce39183810d4a224444f837c89170bdc03d83f78e7a0bac0b0898d11da0b5451242f784be1e5c1ac87230de61d0c46088292892034a054c7630151087e26285ce815301ec05482f726b611e410f810b91da042c512421f815216943d6820b043e1772191d2fd1189087e054821f05ee0fdc2d28479046e15fc72c848b01a60d4c2b986eb064605b4349457384be01ec1cb839d238e474c328949087ef0fdc17b80a904be01ec2d284791cb215cc103891d1256248432883ab0f4915ce11b80a887ef0bdc05483f708da1296103891887ef0bdc10f80a904be01ec108839707320e6c1ce83f713f615fc2d2847914163964328808f1cbe474c0b686ea87ef0bdc23680a886df12144ff42f7846202a2169c25f00f60bda10fc0a9043e08c61cb839b0b4a1294217421f84be1a2c521807b143602a42d2846d1cb2280c32887a5075608dc51640a98d1602a20a9c6a5111221e422b85c8815301ec0548a251496290c2bb80d3042249fc1a8869712f502a605480d305be1a5c4b940a987021c9405489b30b6e1e3c1fb825f0bca2224452821117e5032e242903881531e3c12f807b0422032c0a982eb043e1a7434f89fb131215dc0a889a725ea21f435e80a8843f1e3c065815304be01ec10f845d04620b4c17bc70713550b4e39285b70702084444488790f9a034a118c78f0196054c10f845d05d61c942db838104be08442bb85c910f22224381823108e60bdc32881fb042220e2118c25f00f608441cc839d1cb22f1c32884210f75087e17587250b6e0e0412f807b042227ec2bb89a70e0e222470c88791232172422a847282a71c942db838104be01ec1cc839b073a23b478f857711e223743838153111221e43de845508ba307447441538d3a1a7c474873d11b1032e0c087250b6e0e0412f807b042207fc234929f10f2032c3828a1d02a5032e065825e82a7222434e869f043e27ea065c5b70462084494f888510f207fc1cc839d05a615cc44487030a5e054c3df80cb019a0dba2b9c69d0d3e0dbe4d3873d13050b4e108929f10fa22a45f9425f85a61a0c52a815105be097c52785b50d8221e4341878f14aa15cc36a836f11121c0c03d821107320e74359436f8d06295416981510b320b4c0a886bb148a1c944e9872114b61a0c52a86090bee18142ff82df06de1e9a169c68314aa266416980d28dab0dfc1c2815113311b0612f8a4f00f6289c35d8a450aee1a0c3c78a5504224a7c2e488ff08ba0bac50746bb8d761d4c49646bb84be293c3b18a5b073a0e6c05c89d30d061e3c10886ba8d672f1c004468384be293c108839b073a1a0c05c876313a6296c3cd86b30b3a24b435dc1fb06b24ba2359c25f149e1a0c3b18a5b00f6289c2c186090bee1c041ce839b04220e642b587150e691a0e345868289b710cc26d4683948a296c03d825f149e289c2bb82110d1e25fc31ac0d301db1e6c1ae80ed25e9173e1cb839d2376136490d425f8b9e18c42d2858f148a08dc12f8a388c634fdc3c444db872e0e6484b84c120f9097e2e78bf7125a01ec5138a5b0b1218242fb870108f2097c507839707320e742428eff10da217426d860d075647c426c91a68c1b0e641cd839d21324274219908e89b7173c23c825f141e1ebc03d8a2704220e641ce812d09b6082c2f0816d075647841ee8fd68b9f034c52a85cf05be25fa2e7c5cf14aa0fe416989988b9f295408588fe8b330ba447f44a5804a005c9a1935b0d2e031a245c211072e0e641ce84a50e6a1ccc0b68fe90d660f8c1e587a48763084438b87190e0e0ec203dc48b00f5074e43c884310fa218c0e9448b872e0e7437e814b0c69074e9ae83ab03a610ea1d6c3ad08c629621fdc39b073a22249ff872107f501ee1cb839d029601ec2a6848a876703645f043ad88aa115c2ae8a1286170b5452c423d92060b740acc68f130101ee0ac8a5b0d0628ec03d89610cae08f4185893086e71a94407430b83f61c141cc839b26de4ddc2718a13120611548f1423d92c20ecc0a5868314761c140ba819713020dd411e92e082eb258432b93771205) (ReplayFast.packedGroup 6 0x286c39085b704be1e5c1698211111a219c425851b02b1073e03d8180836b08441cc91e9086a0f243db41a7809e01ec0458115072e0e648d281818756056611b8a16822b01ec23c847b0215022e03d839b003e27140278397011624741b585d902b2045421091b0822b0564027821104be01ec514839d0736007c4e280b9143628842bc80cd10f2210c434933d039e10ec3908559022a16dc3cb82d30076222435186a110fa22a4468838d03021bc437787e510b2074c247418184be01ec514879705a6084410a415980f62884045891d0422097c0278a29073a0e6c00f89c50172286c2bc80cd0b6e1e5c43c872105a600ec44486a5131a0dac2ec869d144a1a8c350887b113e234430485f70e020e341cc8435087206040ac823d04be1e5c03d88d1071a1bc43778887105a0e847878035249610f44764181872e0e6421091a482b31c843cb873f02a71bc4377929c811701ec1ce839b003e271405c8a1b0b6e097c51487970422013c5108579019a21e439082d30076222443d87db10d218242fb8701032e22ac2d8808a80770dfc1c2803a811701ec1ce839b003e271405c8a1b07ea15e4468825f071a0e5c1cc86a3086a1a948d591fb131a1bc43778151110e1cec416926a809f007c12f807b07360e74027808b05a6271451480b90f2e286c3908153144205640c089fa82b31cf40ac8385131906061ce839b0172286c2bc821108ba2894347863512d9054e11b807b011628a422a83990736054c4fd855d23c6289423388ec82a701ec0278a17073a0e6c00f89c50172286c390825f0f2e0b4c108845908b628944768401131a0e14352888d10ce30144d5408b8c1217dc03d87010116069c0c083c5098608441cb8399073a054c05a418181160e640d386090bee01ec3808180834f022c30485f700f61c04108839707320e7426084d9078a0f7405a908f02da3f5a0c0c39d078a47c20a9c3dd212e05b47ee408b811606042ce81810116054c30485f700f61c0412f839707320e740d386f3148e169c52981b5234e10cc50982eb02c2240c2348a58836b1bcc22a839907360e742628485147630740a284db1425069e30485f700f61c041cb8455073217fc3308bde8303022c0a984550c1217dc03d8701072e0e641cd839d0db2069c0c091d5258e472c2a98a03085e05842f94181830e115412f839707361bcc1b5842f10921994481846514a5022e0a984550c1217dc03d870104be0e5c1cc839b073a022c0c081a7036a1bcc49892770afe471c8d58485086628ec60e8a12836b0e5c1ce91d52396154c493858924ed069e30485f700f61c0400f825f072e275c4e586f30afa47520c0c6090bee01ec380801f04be0e5c1cc839b073a02e46ad89d713821bcc963408b82a618242fb807b0e02097c1cb8399073a022c8e591a70de610cc50982eb02c2240c2338a588117115430485f700f61c0400f839707320e6c1ce8181258e022c2d880b913822734175816111c211a44e8408b872e18242fb807b0e0206041cd845507324b1c2c782370116121450182eb02c2069c47a408b872e0e6c22a8399258e27fc17581610115069e2339490830301ec00f825f07360e7437989d70172291c2d8848504d5054e30485f700f61c0400f825f072e0e6c1ce8153236646e437984bd098a275c087907f0172291c2428a3b028a08dc2d8415387320e6c1ce815309820f148ed41538c1217dc03d870107320e6c1e291de821f0e5c1cd839d236e48242609212819b1e842e440cb872e0e6c1ce91b1098247fa054c2110736481490985d3241d00a63838716803f007c1038028803f00a4054832f072e043c12f807b019a247437980d306aa18242fb8701073a032c83d837b003e17fc11b892102a62424486824520d208bc483415387321cf41fc891911a60eac22d82e923d211e449540cb821e034c1aa825f00f6033448e86f30c1217dc0548701062a08441cb8399233a46148bd816d07963f12014c029019a097c087892900f6075448e4029821e01ec0a986d90052288451f857d019500a60a986d9021e01ec1088029143615e40c080d28053097c08787970e4618242fb807b01521c04197821100520094302839707360e743798583034e465c0a882ff050645ac8ae833123421d0c0da88bf085e220499041538aea097c08787970e460e0403d821105ea0b4c51085b5030205640a889fb02a6263217ac5750b3a097c08780cb03ab034c0d3c723040217520c0c35524fd032e087825f0de61c8c30485f700f602a438083970732179451f85b70302069c2ad933d03aa292c0b08a07019610d48d784c3047b051484b40cb8f2e1c8c1c082110196222a0eac6f30f2e18620d3c5e5042221b4065c8a9185501be065806f03a90566108873d05d605844c688ed144a4a7c34f92b8821f02a4066893105ee0bd405480cd1262043c12f84b900f628a41c085b50f420c8c5238577034e21e4444815914261cf411e41598d4a1a744cd8a5902a20d440ac42f581520334498875305e90c8e05480cd0ea624c217ac0a9019a24c417a82f7840e294a17ac0a9148e16dc0668931021e097c25c807b14520e043d08577034e21e44428889047a20a44158150847b08f44cd41a78f4208441d685c8821f0e6c1ce871f0e4a0d8c52340cd81a6097c054810f019a294c0fd82110f42))) (q (q (ReplayFast.packedGroup 6 0x23ac03788ee842b28444d289f913fa26fc0378a0083af08540eb890b121e249448d806f125d075e0eb89c9133a270c4e789d507061c243cc937483af075c4da8a4114ae01bc51141d785d227d40be838103ee16ec391879906fa22fc45b884b03ae222428b8da880df1c24037421594660ba44f042118f0e5272107c4210bc107563bc9306836b06d44b1898505ae24da0e9c217043607240e7d0050516432a0e4c287052a406202fc21704360aa404f805e836b1a3c0da41c78e561d820e0c09f28ed06d64ca8fcb126d06a606294768327085c10d864e816b064c05a41a7843a086c1b692dc833700241da41818f4202b20baca8314f614ec53f41618c7e4b420acc0db285d054e36286cb29a105469788bb4822b093c70f410fa60a48f40e381c882173304087810b07b20f1c7ea410f82163f1c1e68fc882170f541f383e1234903ce26684b7238d034e26484c70966472a066c57f0b12161467d40cba05646340cf9074817307ec0fc81f7155902d610e821b0e6e0d32054c1f903ee238a045c5870e8901ee1849232809f2ee45778b9f261e2efa01ec44f087e149453c403b9f4244541e59112806b00d47db83d722f100d61e583c91f8500969a781e51195007e14e93b6802f0f8c8a94009804a013c00b80350c1217dc30285ff00121a5c34586b11932292a004c2eb001200d434b868b12d632645054009806a08441cb839908ae1a2c72c801f0cd651ec07e8008803f005c03d8399073a007c5e34009806a1a2c3b1807b04220e5c1cc8009007a51eca33842128ba326414a8a252942066c878401f88ae007c3bb80350d16396412f87a10e5a084406987cd10fa22a41d886ed007610841b68760803f0bac00b801f139a24444e081fb003e005c4e6803504be1a2c4e8869d1129013e0128017006a007c12f807b04220e6c2cf82eb08e64b0c22a847d138a27344e589d113821e3c2bb933b0ca21a749364025802e00d403d80250a9e1a2c1088017072e0e6472c88fd0e7a120455d947a804b005c012804f09021cf447e404f804a39640e0803b872e0e640bb8e30804b1a2c01a4017846e00d41188017004a00d4208825f00f60e7423685a508f227ec2528a03141639642bf8651245d009600b8035082201ec23689fb06de280a00bc035082201ec00b935b0b4a11e4a488e590216097c32887a507560b2200bc035003e097c03d8025002e00ec1d58a1701e6271c34b935b0b4a11e44b888f1055e396451a8921018e19442bf80a120b100ee1ce8399042247ac2e991ed006a104412f807b08f2081c72c91ef0ca22894521857f125500d600f825f07320e6c1ce80350076022c05489d714a602e452380b514761214027847914b2396432883ab23dd013e054839d0736007c4eb80b9148e00d405a8a3b090a00ec02783990756478205ac0a9011608dc52940a9806a007c06580b50b12054405480cb016a00d42c48207124d02d605480cb006a097c379804f0c1217dc03d8701016a08dc08a40a984be00ec2dd87970e42084430485f700f61c0402780350de6032c2be80cd299a22dc05a80a9086a22243838705046e26b2065c03504be1bcc3cb808b007616ec02786090bee01ec380801f07320e6c1ce89cd082e179405c8a3f0afa533406588b707f610d40878421240905461cd839d0172164c48841158076007c1d580f387360e7410740cd9e923d5c2e98f22816b08441cb8399073a02d48fd85d323d1032e8fd842123d1022e108825f009e00d40658583019a21f4454801f011603cc4cf408b8422097c02780350196160c066887d1152022c079c7071855022e1ce839b0172084412f804f006a032c2c180cd10f6227c04587a1299a26c2065c08b04be08440278035073a0e6c00f89d70172291c2bb80cd10fa22a427f408b84be1e842e2803b0b7600d4027801f04220e5c1cc839b073a1bcc4eb84b90172291c2bb80cd1102022c06589b9070603cc2608557234a10d444640f3873a0e6c00f89d7017200ec01a804f0c1217dc03d87012432173c2d881450c19022e12f80350de612e4045847d02e9022e108825f009e00d41ce839b003e275c05c8a470aee033443e88a909721e8438d8a58807700d412f803b0de60454509403b8076022c39e80f313260bac0b088f905aa292a079c08b007600d402786090bee01ec380825f04220e5c08a8583019a21f4454816101e639640d491d0822b1cf44cd82eb02c20c2c48140f384be01ec1088399073a2f1c3818c2a811700ec01a804f003e097c108839b073a284c4e08a070f2e02e42c180cd140621ec44f94cc807700ec01a804f0c1217dc03d870104220e5c1cc808b02c239647188bdf28f605b410f9080811700ec01a804f0c1217dc03d8701003e097c1cd839d1426270437980b92436280c242823713fd00ee01a86090bee01ec380801f04be08441cd839d08f211b45058e591426270432886f3017248e450185d322e500d603d803507ee27ea01ac04f00f60e6c0458115073200d40c091d8806b069c027825f00f628a43cb839d0736007c4e280b914361c840458115007616dc16988d10c1217dc380838d07320fd40da86f10dde073c8f0855323ca169c48e81590d3a1a8c3528439144a221c0a9898d080220b40a888ed07423c3c1af803501e5056603d803b073a0e6c00f89c50172) (ReplayFast.packedGroup 6 0xd8e561858315b50d5e45683ec86a3006404143378a1a1be428143318b8216fc2a98d62865b184c30b8e1a86531a04343820e8647025c0b891a28617044c261848e859b009c15582cc861342bc8549086859b0b342ca82cb11c50b3601382ab059a165217bc3c7208d0bd610a817880e701cc7264231846206f2178c205017e16b412f81bc85d708b4967863f02710b861a681f505664c5216ac0bf24c505fe0bf92f7288a5122169cd0b059349647ef42c780d61232162c46128550ac630085f90cc101de03b802a855f11f49c5408596ba2c5c59f8b4f0f520804042405f8f46017c3839384855b1904a6240098012148a14ec009071d0a3e00493ae82bf00240af428380121cba135c00910e1069600481a480c3002403042618012472212fc00926fd0536004814c84b70024a4f424d801251e20a0c0090281091600493e6847f00249f4423d80123cda11bc00927d5050e0048142846b002495b414f8012053a118c009271d02c600480b0843f002493c4219801249ba10bc0090e4d0856004924684230024924402b801200aa107c0090c1d07660ec828726d50766868828b2015075e754809c83a71b942b084ae8383168411941b98372151429c8a368373293429e8a2e836b195c9b741a98f021b320c9c1e7037102a60fd80a881e7132407941178976045a0bec371258105ee45d94bc82ab37ac17840bd8c3a08d200fc091003d02d600482ab004e4c32005c037001502a63cd92e8811700e4a1a40858a720dca03ec5b9102501be7468b0880bf1e8c056402381b620f200ec147072900560138e890d2e008c00a801d050a01f4045806f010a15d402f93f70bf2181c00e82850d31017e045808500be02a4489858713d102a600e82c5004d022e03e801d036a007401382c5058e238a042c085003a009c04582c51375022e03e801d004e086c1309145085a074a042c01d004e0b14042821d04360d140c3809f1226017c05a89e50b0226840ec817b068e1dd438f807d004e0e1410c842d084a177c8b09145223a27a419482b10f36309a042c07d03a6007203ec05f003a0a1410e821b06ba0d840aa828f1225017e00e8027058a27d200ec02700be0214045894112ce51dc00e8e99017a0b34471401da8ee25041f980270556007410b8219059e0b344f688e304ca276405490bb04ae3e8403e8877222a10cc88c40a9804e085c10d82ad0496432a045c0270596009c155893303261652042c0271d12021404581a91225022e042802705560b2c2ca9477017a2412042c05f041e02140ea808b02fa07044dd408b80be065c74c820f010a075405488bf038226ec4f487230f36022a0e0c0270f3a07e41659477127e255404f93da81531f7c02f81971d32083c04281d5042e086c05489e927823c92054c7df03aa009c165947708122552042c0271d12083c02f8085014b02940eb89ed004e0aac7e540a5804e0aac2f44085832e3a64013808513760b2c49f4085842e17e410c86010422250405281c1010a15d49fb94b70cc2096a042c941010a0852052c941042e086430080a927ea15344ee89f10ac64be437980a4842b085c10c911d21c64fdc12694b71f8102160be80850fb221a499e858f13c9084601382ab0f3a07e4165859528ee4fdc04f85ee841f27d44af81d78596009a02fc02700be27d4165895e80bf087410d8345030e009c02f81d7041e087410d8345030e017c0eb821706be259c1548967004e0b3406088e283af25041af890480bf009c10881d7045e017c4994211804e2684165893a83af07540eb805f843a086c1a28187016a25044a889050f3a07e402f41d7843a086c1a28187004e075c107c2cb1225075e10c82172176086c888832f03ae447420a8427222e444c956929b1ad9075e10c82172176087410d834503b20d1c3ba80b50aea161c2c48581147a317c2ef841d222507567448026836b02fc0e9406f818e074a013c1b50432086c93981b500de009c0ea81d7090107560ea81b5041e4f7c46a420f841e07544a0420f83aa06d4174895903af086410d927c83ab06d410c821b24fa06d403793df03ae083c0ea88fb08be2822107c5f90c02085c10c865f209d075e0da93df004e292417388f683ab009c0da806f03ae075447b41d7804e06d4037846908c228120eac45d11cd07367bb8ff482ab259c4fa83571375028e2bf88c480df039435b80a2804f081c0da93fd0436086415c81dd03ca1e043bc92930c16009c011860703aa01bc205858f0ade17742a584aa80df06d49ef93fd04324a4c10d927d057203240ee81d503d607943c087790c16009c00e806f0bba15c429884ad0422055447388fb11b608fc4774155836a4ff43bc821b04320ae40ee806f0bbe0074949878103ca110c2ee85310ae203240ea821d069a1a6c0eb85b9041e07dc10a89a513f226fc50083830e1205540be857f0e4a073495042158c16009c2568c1f135e26a42bf90a2841f245c60f890a83af06d49fe82192526086c93e82b9019207740ea877900de1e040f2801d03d6177430580270ae212b41088531043a0d3434d89fd142a247c5198a2b0afe075c34b82e112dd01be0da93df27fa0864949821b24fa0ae406481dd03aa08740f28781069a07ac3bc869b0c16009c00e8575041e14c42e993410b1e12b4108821503ae240446d88df11e6)) (q (ReplayFast.packedGroup 6 0x154c198854519c904560678115079a04b4206824b1c5d04b62098efa822b092c71540638016016408a806309ee0a441f283d3025a04c420e8ee0825b04b40f081ef02f10a4642680b787d20f3c05b4063822a002c186800500b212c4148830700c50a4630b830d049e34ec02c41158c9a002c02c8abd09f614046ec809b07c60f7c05bc3111a99026e6ec85c10b863b1c75883eb1abe34ca031cdfb022a39ca005c0b70016018c30f80590aea05bc19b85fd0cc1018e00580b700b215d43c681f30b7a07842e1850d0476018c0bb829101361064160810307522aea148c00b016e15d402c850d047605dc2858d95000a1e340f981e1085e0afc0848291150d0c161e283d11a650a461538326847707cc2de81e10b8610940bb86c91299018e002800b00b212c47938ebb1c0e38cc30d804184963722005c41d08260164215800b000a12c40208dcd09f208ec7038f151b1238cc77d80390112018c2f383051cf508ee0028059096208ec1e68e3b1b263c147968063007202242f383051d0508ee1e68e0e808310ac0f081f3083a010408180b70f1a198c347822b857e2a1a113c3cd1a8504be1e88f18808302dc20e8059085615d40f985c103c216fc0bb8507088212bc083801b0919002e05b80050082033c215841d1df237fc7158ee1025e3ba42e3824b019e3b846c080390c36089c3f887ef0faa1f24449800b1b9a3b9443983151d2d002e6c08059096215d42de81e103d2170c6e081bd033e510c005412f8c36033c02c842b1b0213e426f824b1b823b940cf812e808300141158dff1c563be430d8eb100b212c4a2a88330fe601041258e248457033c05b41118e2231fa05bc00501a20cb456880590aea1e340f982bf016e08ac11d8253022237ec6b38d41025a22cc2858d951be5044614881111af90a4606880590962515441987f31aa6356211dc23b0f1a1deca16423b95a2034400281f30f1a0afc11584251daa36f42de85c315761afc06080bf0912370c14383db1bf508ae21583b901a20cb4129822b0476044614a8110847707cc2de81e10b8610741c88e06845710740f985bd03c2170c1c88d888223034402c84b11a8200e40cf8d530fe2199c3e48f54816f034419685bd0b86386c12c80b71db60ee42158da51a82067c14a929701ce03bc2408f26816f01642589455008220cc3f98d5310de369476a8e6c800b0c6c18980b71d960c0c1a5878303d20d243bd85750ec207840df8db101a200140bb811104563a741f48d2c845706840188496822315d42df85c30d0e1a3c96d82910456004411d40318ca2195457a4005869602dc6d880d100b212c40bb8031034200143e987d5105e22841488111026a3b6c309940e826b185401f83a0822334ac1f18e72806301642588eab1cde34b408880310a2604d474a87cf09be103420f800710a23a7c74d875d1aed0d2e2ba80b71d9601642868291a54a1e340f981e108561074083868f057e01ea05bc319063602dc95281518d1e198a05bc0590aea17042df850b0cc6110425780130d1e4a2a02cd2ef00b205446c3805902a2034405b8291071e3764188c1311dd1016614880590b7a16fc5a341519b46054205bc1ef03c24bbc1888179281202da188ccdb016d0b7e1f180d0852302dc6bf815103e616f40f085c30c4e1a2c14882df1d8210ac20e8f15074e0c4216fc0b71afe0a4426a84c71bde3742148c4bf09760a4425981510d1601641b780b705be10ac20e834b1a82033c18e8dcb1b8e10cc6e0434b83e616f40f085c31b263624a08831182062aea16fc4bf097612cc6dd816f1d8d0a460a88697016e1d6c02c878303d2026c20c84130696394474a8dbb1afa0c4414881a315fa39ca0a8c05905be054433e42df8b7a16fc06682df0aee15f45af42df8b7e16f40668b590b062d4a05bc0590b7a16fc16f80b706e60dbc1bc837d019a16143458cf686fb16f42df845716a50de62bb857d0afe2d7c3458b5a86df0dbc2bf85bd0b7e170c59c858519750dce16f80b70b7a16fc2e183730afe161422c8cba86e70b7c05b805908b20dbe2de85bf0b862cec2bb8b38816f0de41b78d7306e6135c05b43739bd23c9c26a837286f312f425d8f2706e7107476d436f9e7a3c54269841d1d810b7e02c85bd0b7e054433e86970d160dbc5a282df16010dbe02c81510cfa1a2c34b85bd0b7e0dbc2bd8c1319ae0b7e16f8c8686df01640a8867d0b7a1a2c66e8697182a16f416f8c8882a301642de85bf02a230ec5a141518b7a16fc2c3858119a902de05b815080b30dbc18b92ef00b102de6f484bd09a637442438dba80b3051405b80591bd205462648dd6816f15d40f481e1028a06f405f82cd018602dc1b7831306020bd41bc83730b7a16fc1c2837f1e9e0df42e085bd15820b640a8437f832e00143e9882f0aea07a40f08145037a0dfc9358381071e10ac763438f8b7a17042a2838d8a7a333a1c2c1450b862af46eb9407253236ec1e38dc087031f4c3ea882f114249ac37a861b1be10dfe36786d10da6129c73f437d99be33642bc8ce286e70dbc2de837306fa0dfc2be837506f230ba1bfc37d06de16f42df837518490df61b9836f0b7e0dd41bc837086e70dbc2df837306ea304a1b9c36f06e60df41ba8c1886fb0de41b7437386de16f42bc837518290dc62c1857718510dbe2ba81e9063d) (q (ReplayFast.packedGroup 6 0x12bc05981a5080e027203ec48d009201f4a03829d029613ac215866308fa18041048165060e02160838ea9025608da03ec6630d1e1234024817727ea0a7431d9299276218fc981847d280e18040a582f10bf608240738edd06461a2c19881e501ea392411b84270a0e120c094849d064e0d3c1bd834d0e3e01f40bf8beb010a51c4a4140858b0e15e4596808528c22ce20bfd237220e456c8299453226a092c883407d978605fc03e853d18a20b2c648407d99de330c62a8d07193a318c352879d045e01f20bfd3d10a8a14e45a78cf519d205fc64a4331820e10a40598507022a00aa196c18f031600aa191c47d03e210ac08342df8c46037c02482df081a11c422980e301050c46354845b08ca2ec2186d1e728f50c1620c826485d730dc37442e18412036402e42df9a9e52ba156c2ad08c6116453f8d4f17610ab65e68a8108ae353c5d9429d8c461982148c7ad0b4a1772038c07100da0172139c34100b9095644183931a1508ee355846f107a496472442318df60a72115c7870c8a008c1df4005800a0b82039c00500e5089e00282ac840b001419141f5800a08c20a9c00502a507ce002852683df00142d141e9800a0d920f0c0050cdd05a60028168823f001408f41ad800a10120a0c00529b10236002808c827300143704133800a5342098c0051d0904b60028808824700143714119800a4f1208ac0050245040e002937880cf001403340eb800a06b2068c005259d033e0028f10816f001408c409b800a1e4a02ec00503e901061028140805f001437092c48017001403983be800b001422a805d008200bc002805d0016170c94c83c507b205b4774402f80ba00bc002800b0b862af494c83c51b8101066d680d0805f017401f8005001617042df85c3078a0f646af8ee900823be426c926b1dea20cc73a87d71ae251647724005800a05dc005400580ba0e7c2e185c10016357c0028ee91bb2034402c8f18800b01741e3800501a20f7c02e40058016001401785c325321084770405d800a00bc213822700b9018e2348bb080bb0014017842d00c6017475d406380c63adc75d812d1afa002c0988eb108661e340f9877b0b7a07842e181070d9a03bc55c868f1dba2d044b24063800a105401740598d92198a006c53919a1002e075800d001601640f78dfa80b303ac0068d2307c6018c068400d8016026c006816f073e001401785bd0b820f8c1e5854f01a212c427984dd019e016477285151b81003611d8005005e108475d800d01a2033c081409b813608ec699409b816e026c68c81150cf102de005816f1a3d026e002802f013602dc2118d42822b001401784d90986357461c8d46816f002c04d8005005e10a4075811501a202dc1f18eba822b001401781150846381a08ac005005e10a40f4816f019e001401785bd0b820f2c2a78dc109ba3b9412b8132816f0014211802e813711543c6877b0b7a170c04d80b70d9a2aea05bc455000a00bc21480cf016e040e1488eb0816f033c22a8005005e10a41ee82911a71026e22a8dde801b0fa4699400b81363534002802f0016034405b83e31e32106c763400b801a033c09c800b1dd1026e002802f0206026c08a8d3301a2106c1f28d42822b00340678139022a34e204dc39f078e026a0f4c4231d75040e002802f07d60f541f380d10136033c6d940eb863208ac6d8831325b6001401784271b6a07840f481bb0b860014017841501a207cc6ac8e951a663adc0ce842102063aec0758a5d14ca095421987f684574b6c0f081f302021e340f9822b0536495c347807a84571e340f99301045508ee0028427005d0036067800d01363ba2113c005084200ba0f7c005005e13c49774139800a106c017409b813603440678d3907c23ac204dc3df013504be30a8d3480830014020802e825b0014216802e80b3357476d83cb1df1010627992ee800f001c428875c801b04e46a683cb1d8d002e08a812f1a9900162e085c3000a08b41e18041025a348400680d10c7e002c02c865f0d923b840b083e71c0104e61ea83c71a65016602c85750bea188c19b412d8082001402c812d07464bb406883cf07a62132096c059000a04b40208575293104b611687910f061dec17581390dfe198208ac3d5044d01060bb8005045a0104068800d022a0f5c002822d001a0f3c20e8d42822b0014116804101a218cc0064041800a002c02c85750b8216fc31f816f25da1104311850b0ebe12ba005c22d0f221e0c3bd82eb265204e2002c11502ee00140208115026237fc707800b078e37ea005c041000a04540988dff001609cc70583cd1c0e10340968e02822b0014020800b00b207bc0f08115047637ec28081788477001402081151c1e0f84691411580820014691800b00b213dc6fd82df1bf6348c031c0cf079637fa020c06301a2033c2de85c1022a010418283c7047638aa182ce270b7a170411dc24b1785010608a806301a20c14067817700823ac411d82908083018c0688115060a05dc06780411c560f2c69343059c763b1c020c61d00b212c40204291860a3aec1e58d42822b002c03180d100b213dc13981151c763cb414884131e090a460678ee90aa6092c2e085bf0b862ebc1d58bc0822b018c06880cf001609cc2de85c10b7e2f0c08a82911dca154c69f8d82852304b41258e36825b16f42e085bf0a22) (ReplayFast.packedGroup 6 0xec1cc829703c500fe7b1835b06ba2bda003c03b039e19d41828389050a00fc30f80070d921a641a5929309021eb430f86750d92108434c811704fa1cb4098865a822f1e047ac8760800f00fc003829700760c148058117200e04bc7b388c907a20474804412f80fa0a7494941178076001c14b900b022e0f747b341178076001c14b900b007e0c140b0929325320f14804403f800e0a5c01d9013022e0eb408b803b000e0a5c8098305083a401c1ef83c909da4024274816d0a3a3fdc80684c3022600fc21081350b52404208bc03b000e0a5c809830520160f6c1e783e907ca401c8048f6709da18a41d3854909d1001e00381170d92232208bc03b000e187c18281172526073c33a8015050a43740978f9107ba0f9c1e881c921ae13b486c8abb0d32109c964863d0f5a003c10b945b0ec104be94c807d21b20f1486b4007807607cc09781f30076439420e90d7079243640358305022e4a4c1de803b03e6103c86d90e5200a18541ef84ed02da147482e90df0226130c69a882d000e108487141f3807643940f1c305022e4a4c86e839b07b60f3c1f290d721b213b431483a700d615241de41178076045c1a581611f221b240e4c03b060a43741ee83d121ae436408ec41324b2535208bc03b21ca045c08e90d907920e0208ec03b21ca045c32493950a1e0474097c3850701047601d83810076073c33a8015023a083c36783df09da05b4a1c905d21be04bc97d830a823b00ec313862921ce435c1ef84ed02da50e482e90df20c23bbc9354117807643741cd83db079e0f9486b90d909da18a41d38549272903ae03e804505bd00ee1498305002a0a140e48675041a1ab408b82390122047430f86c70d9203ac981925f252610ac0f281dd01c2040c10782770c7a10b42ef803b04960c441b740eb8d921b1c30f809104721ab433a8389002a0acc31f8161041e04cc091810303c64e2c0758326823b045c212811c83c3460c1f18fb8823b0c1410686ad0d9a1dd40e481170472078492f81e5069207741428091260610ac149842d27da005402193bb023a0a3a0f0c20d060a1ab436687750392045c149828508564fb4159809104720e2400a804300d200ac0c58349024207cc07d81e1018d045e182820d0d5a072433a82950526005414282b52606535c92f9293202a09e40f2824b022e187c36386c90206083c31d863d038a531c1b98a7705ba2e7208bc1c90cea0c141068285056a535c92f81e50d5a0e4c365810305260a548198389002a1074210840f06524094818902907c60f241ef8f6b204e0cdc27482270a3a0d0c816811720450ad6182820d056a0a4c14a86c9205605847b583dd07a2409481382c988260b2215ac20d056a11f41068293052a40cc0e48675050a40ac1ed83cf204a409c209823b1fbd0ad6149829520660ad41068293052a107481283c90c22409a15ac293052a40cc182820d0d5a1b343d7830505260a5412c902b071e40ac02293bf062108361828285119203641b2834b041a109418282930392232410682b5085602441c48015050a4fb402180fb04c20de610a81f2841b0c1446480d9039219d4142820d0c3e0ab634c92e319360afa106c30511920364142836505260a5481981c9060a0ad412c88c901b20a54149820d055a3dac1f18378855b0a541498045204e232418280d904b2072415a820d083a0f24812420d81ce08348158105008a0ab21b7d17d1f760f2c8b8413f812208e49dd8187085a04fc1b2c2db057d04fe02181dd027e02d21a5c61f25c5047608e81be83930a4c14381c9085644fc1829309084a3a3c1ed8ec307ba0f147d59299228109de00a93bb028609da182d3cf07220c14364836f1daa10ac747839d06ca0a241a58045078a433a1b2c30506de10ac76a839d07224f3c3648e8f06ca0f747c84365860a0dbc76a842b073a0e449e786c91d1e01141b2436f87220c1414281cf0cea39241be8a86839f073c144829720050b0e161836e87230e442128391060a0e641d083a9052e0eb67b383e3083a401a1d4c3051f220f8c1c043a1860a0a141d08289052e400c6b2820487430c141428df5200a0a2c8658205a57e02541024391860a0e4476a842b1d1e0e741ed90e50512434a1ced0d7051243321c8c30507320e441cd829720160fa47b3439ba1ba0fa47c84399a1ca0a5c8094391860a0e6414b839120150e6618290dd07230f940bb84ec860b0a4c1c8839707323b54143842b227e4f3c3648e8f07ba0f141828faa87330a4c14281c9257e02541be4397850a2a1a1c8c391084a0e5a1c8c293052a0e5c20e902520660f8c1ef8390872f0a1c14983931daa10ac7479227228d0e4e1498295206640ac149829507d20f941c8cf6b02ee0cda1c7c3e91ed50e167c883e321c90e0620e90d686ff40947b583e320650df69e786c925190de620e902486e740a4813843320550dbe9c08b9c86cb0f1486c4305a2820c1494c434b87ba3e321a0c25f04ed05ce0b9816700b90cdea2e84a885e311f4343949a85070d0419b417fa76230820a8c2830ad501f60a8807d053a0194178817f150d0d064b2845b18190cde8e18a9286631e142b8429d8c7e0a72161c2d7058630f2191c68f25490bc692f8639057d000e01b85eb0005069692f8a8682ff01fc03e41378226067c01b80070f9e04da083c2370056))))) (q (q (q (ReplayFast.packedGroup 6 0x241c482b3007e23242378fdf02d2078a01fc2b326a500b6003831706020c54011828500120aac013810511921ab4366829d0eea00b421384130ae200fc92f827d153207740f5836b02f214c404883a509be04ac1474091820a001c1a7804f0142024201fc2850cea0414464841304761ab43668777053a001c1598fdf007e4ec408b8fd8812329d41568a7e805b008c08288c90d5a001c18a828500120aac0138057005a4a4c92f828f03ba07ac06e80e102f206fc718402d826a490c9df4023850a001c00482ab004e024411c836b00461ab4016804303e611aa016c023084a1ab43668777053a10ac20c92590616001c11c836b050a10b4155831702da497c9818a9903ba07ac07082c9005a05e42988e3102ea0ef428e85ed009e41a48558f8311322b5a0b6c6ad0832109421582b302d9008e00382390672007c142800907124f4c54a866d01b206ac192941d000a03ec011430b862a001a182cf7121990be6804828b219d0bde68d8287018e50a47b3403b801e00ea177c4450e1a083a076ca6714d229b4531857901d9078e0f182b5052a0bbc81a83d3207d0bbe1ef82f6856b0ad487483d321e50ad61ef83c721f5028615a80a120a23fec26b904c81430b7405080e9166a2cbc2c18fe2859308e41b5925a856b03bc0788f791eca135c7ba42ada4fe0d8c2bb857915950a763d794d2852f04e42854293a09241041e58f788513133c26884cb23a909e611383be84ab09548448f870796425212ac25507c60f247c042559efe0f5c83e420d842a0172037c1d900de0a1c14a902107b6406a037c06f018d078ea338295014d07269848fdf1f2a0a1c00b412f8e1e026a096c27d0575031e869828b2025022620e810480a304ac05a403f8712495c0b480098676025c9e44007800e0a1495292db1b5e52540088009007e538c13c86c9025e0a14003800904f21b246d7803f0022538ca4a92db254a0a2414b8f6920360f7480f403f80120a140038daf001e525495280890d9200fc02892932592016e1b7805b1f720f147db405b87a20f748b640518c564bb201fc285000e18ac00480890d92526c38e92db06064bb401f4009850a001c6d78011292a4b6c952800929c6078c14482970419002613c86ad000e0a146d78051005a0044007862b292a4b6c952801506360c0c0638fe1006a4fb41bf86cb00124a4c1de840f0a3a3ef4210805b1f6a3df47e28fc111663eda004c38901860954177864901364f243988008818f0a14003827906060bc435692db025a00fe15d925f04fa07940638b29007d04b6142800704f20bc46d7800f01860a4c13c86ad0712001c1428daf0022525496d862b0f5604b404d93c91c3a0722149c2790d5a001c1428daf00a2525496d92a5007e031c0e18421082a05b213cd3cf01130a140038daf002218aca4a92db06062324272827704f21a6202dc08907c6447c8cf918922c61dc402d92668113444c8b7907322ee457c02d8089097e179a13cd32d24ca4b2c9e441f387120854170412f825e07cc8a183dd051640aa13bcc9b2799085e10181ba83c704bc0f183e303e508367b4901b07c640820f9d025051644fa0f1d0330516451a0f0c1e122f20f4c8b641e1878e0f7c8c141cfa152466426a9076802f3eb40e780171f5d073e1e483cb1f65008e2158419084a008c09a41bf877e0ef42fd851d05020be4095418383063f0c0df8fba8307060c8c183d1231d060e0df818283930a2414b8d1a837f0f3c1f48fb8806b00d40f0916c83070f5c8be416d907a04d20a6d26524c504fe5358aa315ba02a45724123824640aa097cfab05163daa091c0ef01d23eea063c01503ca07740a681ba8187191c12340658316017201dc01b04c1001e0038305050a030c2a88065084a00ea032d369018e04fc03282b880770c140619293000e10ac01d8123025e1b1c981925f29aa07749c9842d0bbe0c4416b82d91c96115c553412f8246187c061800700760c14142812f05764f347ac8f38825f154430f9293085619b41b281dd01c24d049648abb2725048e003842b007605d2061c007084a030a081c1e503ba06fa061c0c300d2001c182828505b639ac08180c780860054063820302860d02081ce6b008609841c48015050a03ec1bc932c8187001c182816d0c3e18fc0e486c7025e1b1c18286ad071218fc00a83290266048c003842d1cd6187c0e781030186077403681830055073e00383050d5a39ac142939d064d07261a5816c82eb51940ba8f9307d243ca0bac3db07ba3e720b6c00708560c1420c9259026b3f7c7184117822e0b7416c8ba5175214ec5d04117850a14640ba82d7061d00fe01f82d705b2045a081c6ad002a4c440048239030e040a097c01501b204bc004411d823a0d741ad8b48825f1ab4995938b020608e208ecc8d06c22caa08bca6306c22aca003c007022e11f408b8305000e036401d828506ca0d2c1cc841d023a401c09783e31ecd04be01d8285022e107408e9007060a001c06c836506960e641e4804520110476142803b022e1074182800701b20d941a58399052e04741c290d6823b00ec14b8117083a435c1e4804521b1045e0038305020a045c08e81612605047601d81170c3e001c18280d9039e19d414282ac822f001c18280d9020a00ec1cc811720160f6c1e79007201201ac16485b2822f) (ReplayFast.packedGroup 6 0x2db45bd87970e0e017c5bb93f50f5e152c298924516e602b47148b6e80bf08042a29405261e4e345b88ae7069e08e2020c007000a2df45bd80410f5e097a020c005000e2db44998b6916ee08042a29405261e010202dc35901510106573804116e1001e037800700b618fc08d847d045a0664104938b0391016e981806f0c9a001c002805b02e6041422a847f00be0b2c5f28be927362f5a02fcbed17b6301c09d8c0280b74c0c003806f0d92041421586c30d8e0894a6e82b11daa0554104809f0c3e19340ac80050d16302405f80930516017c02d813504ee115c5f68bdb0276301a09ac22f1805017e145834f026a017c108828f28be2ef457f406f800e0ecc09c822d0332082400382af00dd04e613d80078d16001a049cc2102fe1dfc177400781260594a01808100fe091c12085fb2656001c170409395f6057409c800502ee082403f80931dba4c0c23e8b3d0516115c99f4139800a05dc0ae816b041201fc04981ed25920594a6e82b108823b7404081f5184205fc09c826b046e00ac310805d03b60832049c2b101b6099472184770b1a162c92287770efa024a0aec005030a0bc40bb8475000a44dc610828d008a0572146c209000a05dc89b8c211e4237b423e828c851f30041658be285172fec1658bdc803f007c7d3824b1f350a1e8708c5f22e909fe12e82591f3109ee1788a9884f3138491a41178312045a13bc2cb17d64c3c57c425f800a0614366404188fa010211fc18f10ad07d60fa853f0a8630b211dcb0b06be30d211cc0bf282908be93a8c2e830f2c0c1af8c22822f079c0c98187022d088e7df919b07d2462a108cc071822517c616420d864e063c17f418b831609120bfc53102fd076612f81d880bf300c5f28b7717e230b4117805e83db1e2c0f68001253205fa0facc170a8a30520f9cb0506e23062032c04300ca00aa0f7c1e7066104de83b9199232640bc8c384bf026d06462fe81910aca00ac0c592a2832306440c78738810b4b34042413382661c020f1c30d03c60ebc8d483cf239d078e89083cd086105060a094df041d0576386864a8273057409c41db8102076c42b41df8aee2d620edc07f047e0766196837a83a717c42fe870083930b84863413586f60c0409a40af815e0f341ec90e8838b43dc87541ab87760ef42f8827a82c31524432402383a61422003c097050209fc0c586ad04c1001600288c90356008c30f8007050a0584976927c82c319d40e2833d02c107161c481bf8d8e04c497c41ab800a0e5a0bac1eb02360afa0b0c28129ae18fca6d400982660a5a002c023050a001430f92e30abd0016002802300124c0c3648161020900ee04b82808013001401186c9020a0114721807d050a187ca4d92cd000e0824004803a82731264294401f84ae0944862400584120a14011800702724f3c1c482db0446157c9968d6b0c7e046c00f833b0672001209cc02302ea02fc3458285000e0dec20c826505860e1c76a80230d861b1c364828503aa08240b9800725f210ac1128131017602cc216833f042a4c8c02e947101ea115c09c41a984a241a20bac0d90c3e1c7497682be82e718949444167846e44ca0afc289216d04e69c982871f6104ae09981390a1103b627a85870af22d52063c47b03b502be87783c521f100ee07680c7078a0762011c285004600ec5434065842a0192050c0f501f6010c11f80af041900ee01193cf014200ec21680fd008a390c9fb828500765254050842b00463b5402282c328e2115c62340a180460a14543812b04120a1401d9495008a008c00381e301421074966800882570824142803b292a0114011800702ce0284004d2bf00124db406a805c81430284076812b079e10740ec40938086024c0af8211022a14aa0b6d43f0a1504d639b94248257028406383c901d9045e0f7873881db0be41438295203900ee142802300762a1a063c305050e0a5480d40a1818e0a1c14a9020807700eca4980bf00760284a4940d183be07c408040a1850a008c76a803b000e11f4345938b00e202461bd8301069901c63ba81a880df01c4120403b80464f3a016c70706cd008e068802301224cac93e914f0d5a00640418043008a123403786cb08aa078c2988007014200b4009931101ba07740f282ab004e0e241a7828525a2033c323871f053a108401d81f50cb20dec0e280ed05ba0b6457640d180460a1454a82db265902863d5874d019d02460508023000e0a1454a932d24e6220c18980908143008c984927d1fbe0a1405092a525b6005c145803e8143008c93e93091fbe02460e4842b05ee0a5414580c705f20f5c7c6403b8b360b5c16c8aac8033006401d403f807e3dbc1f1948880e701cc1de402d805a0b5c16c8ab28047001c1898022805b2eac16e8a8480470e24003828500460db43aa868b0e9a1a449e48277003209f4068824680470a14048832501b203840168045004612340bb81e2812300b40228023050a001c00483890566024420e817303c502460168069056601140118285000e00241c4928d02e612340f1403fa06a40fc1eb8f6c805b008c142800700120aac0138389062a0c0418b802d083a015c01f9293064a2a640f580d901ba038415b80b511924edc086812b053a1b2c04d813904f20ca412a8f9503c61c3414a854f052612c4a0c403f805a10740038023050a)) (q (ReplayFast.packedGroup 6 0x49940688d9b0412388c15186a7126a0ef423d87b1044e19149328d9b01a20c541b48301010e015c951851d06560cca005c425006e082400a86971b36314c005803902f204f40a48332801749949a980d501ae050c10480d11b36388c00a800b077a1914210847b081e021c5c5827b02de14742a482af0ada077c1614087841205e40a48209023e05e201cc16f04aa00d49328217007e067413d40378cc600dc14f80391c6208a403d403980f600dc14f82a705460a1415586950842103c19d8f95062a0c0418b8039064a0cf412b8f76807300fc00b808700720c5418b82210116095419287f11dbe02aa150c33914d900de331803700f508a6984834a806f08a401b8e3105c2152c070ce4701c203941de421984320bf412640378452081c15582850d2e0a84152862b05360c6419d8255006a00fc00b819d006e508c17387c3065e4aea150c2290d2e109423682a904de0d1c17380350a960ef40708e46845301ec19f834d05360a8434b826f27da38c4921828915322aec6498451061e03a47f282290ca203cc1aa8b98867f0cfc21087c0867f0cfc1a6807a84a33fc4128913a869b4c242408e3106970cec7ef85f11ee50cfe03d826f0d2e06c417393ec83630cfc0d88480868f0b9c7f0426b84d64ec2194c25104963e5a028c32900a10cc61738331007906a60d48f828347067c0d190788653086424f824d816a0ae2109c24d1a0d05760ae8f8504ba0ca2054c0a9266a0cd2055c7e90fe21fe43e480ab2036084c81b40ab81d202ac7c58fce8683097412c8f9283371bcc2f1417d833605f219fc481081e1482071c44d0896038c7c4433d84b209747bd42e7892e046c01982e715410cee9848fdf043252c415c4051857207940f58050837707940ee81ba866708dc9a942e185c20ccc19d83df07d63f2219dc33323820f847f2433996c60ba459a424388ba11a4553406d9a160904121806d08a50cde2328463150100762d6801c866b2eb419342df85be070c14b400d801a150c29a8cee865b0cb4295421782de085a199c3e707b20f947e842eb864e0bac087433186620cca157cf85055e0ad41f18329a16a067482c40bd817a186c30b91d6855f3f048bb83e3233d03ce5ea8bd281a703cc06982af09a60ca2157c0d3055e4742198c331098e13248bd4331a33a134c8ba415b82b614ac3bb833081e71b9c07991d5096a48c2199d199234213348bb42c1802a03fc1a2823505810cc63bf878700810cb63bf87870f1601020aac00d02a90ca625e91c485d70baca1f4325a7ba3e3c8d783d723ad04d61c48a86824704d40918c9f06c22cba091c35d06b62d7a078c12301de03c47b5430f950a29d41aa8a72861b13547f8430b94fe2974542805b14e50c2653a92e714fd09362c08cf8813b2b0404e8acf0a6e2b7a04ec5410a662b4a03bc09d049a01da182c65518610be621394e685ef02cc9a9424782b6537c12342f1a6222a1a177c62325c50b8682182e11fde0f6c7e642e187d20f748e742c183ca0b0216ed41d0a590b2608d849705ba194c16441df819a160c0ef42c9859231ac1ac8ca485bf42a416f84cb088d0b7e85484910611073e0e7917482bf057c0f642958c060a5216cc1a11ffd0a5e16c8297191a0d6463242dd8236125c3298b2685b30a5c1af835318e5049609282d915c2118466242d988ba11a455f42d789961324852421f8242087a168c11d18320b3e5fe835f16010ad615a903d03423fe2164cb2716650ad60d1819d210d009e00280268367001c2a88be6835f06cc0d7805c824b2b94682845f1991009e0138933059e25e2090c121024906960d28a94814f0ad405342c5849644aa145c28b059109de9e182c504ed050699981408517195c1458ca08597128c12c824b223d0b261458ba6858b4f0c72084d524750a260d893be8503414c0ce90ae84f70a2413d82e515d1024e33d93b701260a0213ac2e704e90b0e19a8fea857b1e0464d80908563427c825819d23150a261448b30855f12ec916415189360542156c421038509d61728aac8253086c094943f04ea00aa14bcb2116920d5459542958bea1a62018c03116c2195c579429395e62f4c5e6805b1731018ea19849328660b14031428f8efe1e04325428d8ace1584217428b8caa19445d4428995d20b2c58a427b95d20b3c5884277a3ae135c8e94267a80601a4a0080d90579099602281e284b710840f140ed8b8a03b2030c01500c1069e00a825a80531e8c014419b834e066a10cc239043103fe39880fe83f707ec940407d85be01f212fc38905c108ee1948007059908e69ef82cc845f1e7c3b74211800e1ae2106c38304cd080610194c083f308ec6034187830e2ffa0afc4c702bd07b60f68289086d07b68e691d109ae42120afc4cd02bd076e877824b2249075e1998b9f14f20b445c341c98f5e175a0e2c01106a106160e290fe828700540a1821682e752147f7416d805608dc0eb415d9f8209748cf41598f2e0ffa092c12500b905561c68cde8273056c9d8878b0281046e09c811a827707e49c6914b0e0a2e4a09cd4a306be0d4c5cd411b95ee423457640ff85f60d1a056c1f90f3a2b62054c16d064d024e1a18326801b14fc2a2800c8047008c28640078d1e001a037d43f064d017e07f80f900b90106177809a800f1a2c23e80410c9a001c0028b6916fa) (ReplayFast.packedGroup 6 0x15432b8030812f02cc04c8097083a05b2039c165018e01cc1bb836d007706cca0092d104ce097c2fd803a80e70c4c003866300e600045e180ed023a104c0f74073800e02940b2806b0a0e001c33183130602047c09084b1010a0e8c003808b010201fc1048007050a01cc89b8031216244241db9168806303cc0758030824306e4042811c823f141c258811f215e441c91a916704b2387a08fc08100fe08245e180e900e6044e089910d049644ea089c25904a64312039d2d10c8601cc13340ff843a35c4042c209093a231c122406b80d6140405f83172721015e02b8b8a80f3063c0c5406b89ee031c18b8015000e198c18d83070dfa13dc27e84eb0a0218b437684b10f6203fc0b2806b00f2021406080e881db0664708824f1ea1022e9e693d3011503a60028c2080f3005400080e900f209e4089406b8bda01ac3a540e98412231c195824480f301e4003839f00aa03b404280c10246001425080e8810b020400a8209083a021207fc317002a03fa08ec05527a214f4678889d19c903b608e80ec822742bc9149107246a044ca0d40ff89ee14041049349074a03fa035c32d0e1a49840358471080608aa08ec4630ca20fc438c40ff85ee0bd207dc5d109c621f45c988a9030103be5be858716ed03ae2c08587179101a6034815c81d32dd45bb857916f9035e06b8a5e81c70d04a3640e184a209741298fa681af2a245488a93151e083454b402d96da2da45738b7d005a2dea06ac28d095d03365fe92e7182902f6313813281631074057c68f001502b63478024807b19dc01e4065870e0192053d36d04090276057818481170a54a5387b1025d021e0f980cd160d015602a8b5d16ca15e45ab406f98322c046098bfd00de1604056406f823a0b3a034cf8504ba068c16c903280c70afc09681e52595015610985870af63402028c7ad0b22071a01ec2b71c9100e624b846728fa2a84552835314d900ce860811a804b002c213803904921a5c20e803302ee05c42ed87b102ca0b1c07586850856104c1668629050a01ec22882ab07120a240a0802505460a7c1b4830100a200f40348063024a1bcc037805501de415a034c4ef05ae022a028c04900a200de034848c804b114403d8249059a00941738abb006d01be97982e3013900de8c5918f0e224642019c00b084e00e41248663006e0a7c151869708561074209828500f61144155828900de0704114803280df002c20e807b0512114401b8369084e00e4124806f0cc614c4151834f0d2e46f455d946906120a4c32882e9045e4f845d2406f80161074213914900724d2401b829f054601ec14482b924ae0bbc92187870d6a0b7455d8fd928d22f0a01bc0390016109c34b842b083a18a401b8663072a0b3403d828900de009613780ff055208d4181802480df01ec29882e701e202f402a854b01c2021a02ac2e7061604fc172824304e900de00580370cc6109c01c8507255e0e5434b842b083a01ec02a82a904520c0c1a2808680ab0a6c137806e806f002c215803700aa0aa201bc00b083a109c8a4803905360c9c03d8451007a0a241378abb0a8650fc01b408ba44a1c44911406da48614840364033807a022c06a80330b121bcc0534033806602c465182e317a5035601882a1039a1bcc1e891fc811751a40cd808a8197496468580e2817b463c7dd80cb04ba2972058cabf08b22b92045cfe720a2456488180e9011502ae8359139116a44c2053cff307d248ea01cc14b0071021e173818280731ee40054037a43a488425e92168017198c005817702e205ac01b8697050a00e418d8317002a021c34280c1034e0aa405580bd03c6029c210847b04f62e2c05882b518be161429f93d4817b03041548685002a189c142826d01b209bc35a8235042208c436e842101620b7c05e40ab80fe02040bb817102ca05ac061824125a243b403983f904be074c28287b10322064a043c039062e002c18d817702d600dc34b828503c6109421082ad00f60aa4058804784de0b9a01cc00b02ee05ac01b8285008e00e4151829f04ce49cc0f180a70842526404382c28073002c023807f010205dc0b8816b006e1a5c060806100720a6c133927303c6108423d827b29322e2c161858502be4f5201cc16b02e2020403f806102ee0a1419382a90252142408780d501560bec01c829703c1035603f80812806090487682b3024209c413040ab802a01fc040817702e205ac19380ab055204a4284810f03c603e4161838904da1e0410f4047801605dc0b8816b006e011c14f80d503c6108403d82bb0ef217740d840d580d2091c96880830bfa004c14c84ab021e00f2023c00b02ee05ac01b804704b60e52023c00b02d603540bb80370d2e035c023829b0106006c126807a81af01ec0f1842508420aa4a4c826f06610356034914f04824b4404183270bfa004c021876705fd0346147820e816302c40f0828720ee13548ba40bd8072073c16492ea816346048cf83c922ed02ae04f80fb01ea02c40db8120810f09dc0f6815f07924f5458f909080e7500c12082b3022a08f202bc46301d900fe138824c8007427c82582b1000500e61f782c9050d00de022800a802f388c039400b806e317433180370d2e002c15182a7053e00e400b8f95007e4d4c06b92651b36097c0738317048202f454c9286807300dc153935301ae))) (q (q (ReplayFast.packedGroup 6 0x14141402f800a005c06b80b901e2048c0c384e303f100ae14d8a95053636bc00893c9060618ac3368b29292a4b6c9324027801202c409a400980b2109400480272526103c036402781622a1a004c0b1001200bc18d831d060e0c5c376802b09022d4421086810d8a05dc5438019009600140e180530062490c0bf8027002d00c6a6b811305961c2c58681228037004c00d8082805f002420e802f006200ac5a880350e9a1d540679293150d00d6004841d005600bc5a88031292a07140b2816b02e20c9c01a930901ca09cc9e44035883a2a1c018c68d001500be0588a9508de02c40158009083a11542408421081e1a0434386cb0d8a05dc0b8816b29320714017803106d606f49e481e505e100c61a782cd06f64cd454380190106004c0f4815b01a6055400280cc805f5254a4c816b059a0c9c0e1802f0032020c00981ad266a1ba40ad80d302aa0b4409b402fa92a029c17581d6805702c423c8a94801310940158009006a02c431382cd005e1bf43a787490a9e2a54362867f008100be00480b1006a00ac313831d062e1bb454a81530e0213cc0e1802f00d2005a017c00500a500ae015868b006100ae004803102a6189c058803506360c5c3768701047650540028053153201ac921864702fd002621280350062002402680b10a6200ec22a8421083a11bc7ef802b069e0c4c0028f9f00aa0342015c4210076070c018868b083a00d40588005002e01a402f4017800a013a004c04d016214c422a802b00120d3c1898a99000a3e7a004c02b00ae1b14365804d016214c401d841d00c20c0c21081c30d161a042378009000a2a1c017812d01c2005c3858086801336bc007862b059a152400481ab041e192c0258a8680c300ec05880570056107454c842103861a2c0028ae700bf03bc157402b8056015e058855e80ab0c9412a84d909ae1aba026c0310d8a1b2c058805524860b3420e84790d021a1c09c804c80ab02c401d93490349013e3398ae680971dfc06182bf025a07941a4403b863202c40b780350062052c0a2800503ea01ac345802e806b00ac018c0b1152900ae362829c804f009c7fe8280804f41dc817819f23310056314800a800300040a2801503ce000416a8015033208b4000837503650056013800102ca00ac07a80a1035e0052015c02702ca05ac040807f0002082403093c706ea00ea013c02700020514000814d041200041ba8056804f02fc0004003865222e2000c001000e198a000c0270102000c2aa8027000200c41324027804e005400081050056012c09e8166804f08240008031062a009a015c00100620824013cc0f02f100060138031000e00041c48003058614fc0038636804f107401a802b02ca017c003802700f100ae003866308f6026407b80350062000c104800700aa058c05b804b011a013c00a802b000a06cc0fa8075248101560188035013208240bc8007004e0152027c315014a0bd201ac007001500c60bb8031000e002c2158088806305dc1048073012e4b6c0184017982a302c5808c17002e2fba018c003012e107c003866302de108c00280910366490c0188277062e3e5412a8035009e038c12b830c809f2dec5738b790342023a018c0d116e100be016804e802f1c1c0da4003806202fc0038663000600c400b80fd02ee099200bc0310182052c018802f002e0054104817900ab02cc05d8214809b03a4920402f841201cc0178031009a36ba017c5490a9a001c01880f70006027c0a581b702d2005c04584230109005e01880c1029600c401780f701ea07c40f581e5000608240038161002e198c718402f8062027c0018209000e00bc0bb816b02ca01fc18981b7011a031c0528064805f00c4059814b0062027c001820902c20c4c0db805502f24abc0ab83172932142401180a9005d0156001820902c20c4c1a784b1000e14c42a686630212115402a8a99272a03467ca800518be038a054c21b01760bd2045c6270dfa022a048cf5f263a0c12018c003000e002c0548165000e00c404880150152059403cc07900750246054808100fe05940b581770006001c18b83fd014a0764018402f81220af43ab8597005d031e18b83fd06f502a60018099800e002c04bc20900ad021628583350ad202a2001c003017e10740018ea9267101ae13f81728007052c001817700d6107462e406b800605dc104806b041201ce003928317cd01ae20f8057800e4ef202ac05700aa46f4856405780aa3ea4973828b01f62ea202acbcf15e22e945e686510275000e104800326924e9c0804003884e000a018c25f17cd000e040816500d6082400385070cc601cc00a8003092a12640638237048a021419392a501a21a5c134800100ae0154018854516463a9a042d441047e50fa001c06b0a0e025c19392a50d2e01ac28380c7002a020403f80070006000402b811d03de126c24e8e39020d015e1c38ea305923d42001d2a501820a14317806b0a0e025c063801500fe12c4104800701ce0214068810d022a026406c80f9023a015c00140d1a54a030400a8081041208dc02e841d1d510266003849f022a049c06c80f901b6005c120809901a248d48fc83cd244503461649199234204448c64099802a0d240e880d0812f510407f407380d6141c0398499000e02941228081046e082403f809710ae1e2c02293b08063) (ReplayFast.packedGroup 5 0xc54a8a87000a4be401182890505000e00380031529001e0008a87152a0bb401181d5000a0024009946916da29bc5be8b7b16d22ddc0fe932706be50141a78b6b002e2dc41018147029e00d408c4003801a14c40038a870d8e1a2c30f82db000a4be401892ed088218ec021927d025a007c1a18177001205bc001804f00762db45be8055002e4c3c02e401385b6004c00c8045091a009c0bb81e280bb2a4c1718b7680971d6402586c70d86017201fc001059a02d41388215007d00c601881be80bb00c405e4059806204ca02bc031026100fe018805c80430cdc53f8467179900460088021007d01562a6870080a7015402980090641014e029800900b1015602980550012072a02ac05300aa01141e3800900ad0166022805500ae072c1e6841d209d015e16290fa80ab094c12c8053008a00240e583d3217d014e0048a98809713cc025404f80120c9a026c26f043100c61c4800100f60664116868f00610026000804d015e0c4c0048a86809b0c6c95283230049012e0068662803f07c400f40418bfa0102021c1b3034900563448014808317d40a8403d8856002a01dc103085a06ea01ac5ad020500be9498649277d00ae00c802a80471ebc98c401f812a00ba009c001150d0036347801300761b2436386c30c3e001c166868b0d0206fc3bf801f006a006c0e4800d096205ac095823b007a18fc31e8139013a008c06a80050dda14140bf85ad18be076c029400d8d92001c01a801b003e00ec340868b00261b1c361861f059a4bb42208225026604e4255800d013a00140b5810f0cba02aa01ec1c500864eec01581170406019a01ac0130d9219a4085400d8392003200fc6691dba004c364810a80271b2419182f9000e00d433486c90856007c722839f0c3e193401e92ed0b5e104c53d8a7f15061ca418887a1002629da01ec0070cd2187c16694dd04d5007e003861f059a1a04334826b000e00d434786690d161b0c16692a50826109c215861f25da2f0c006801f074a052c0069349255e080408e9335031a09f403b403b8d1e0e240cc822d006100d6163807c806306cc543402fa76e00f404d4009805e18ac0138009292a4a949848fdf25da38c2017c02f05b604b2017c3130c560c0c00482c0805b082c2a58290802f000400b402b8002020a009c53d0e0a0eac1ab400d801a0552004c29b1b5e00449e4802b0c560c6496d92a5292a0c6c1818daf0022004c1c48007001200b4038897d03ca497c9218e30805b001c356870b071219343638661044a1104976817502624efc15f80630e3e03240ee81bb02f214c4017854d095a001403781a9005900be2a38161005e)) (q (ReplayFast.packedGroup 4 0x8e0578002803f082c2a58864803b070c08d40139f76463c1f58222800f139c003400580262eec00e8af3040e2f3400f8bcb0aee000454081ff174e00145e98017119a1504379887d115200a45ca401f803a2bcc0c4801f0b3a0c7a00fc01d15e60dd4001401d80262eec00e8bc5002e14dc00f8b9900562f3402d80228057005c5d387a3032e007c8978b99003a2f143828013177614dc0008a8103ee0e2c1b38263104e2f4c376883b0056028c5e5402b80a20ddc001401f803e2f4c00e8bc5002e1c140098bbb0a6e0d9c5d3401f8006000400f401d802e000454081f7174e00745e9801317761624379835f02b21dac2a18262803b00b400e8023800a2f4a00fc17d00f50016002869716f100765e6801d03f622144149449174d00765e680130a7e2eea009c01d179a005c2a2801300322f4c5d3801d261e2f32009c00315e616b4009401d8036000a009c0c50025006e2d080b10465006634b8002802f0044000845080270dd4a1840118d1e000a006c0030022000411c801b02e2005400686ad046a002c0248413084e1554126804d007e010414f801d03290036001802b009202ba003c0df0895000e0008027150e001c0178003000a0a0c0038a95150e0b6c14e87af001a18fc02b804324fa00240ee80dd0bbe05bc0258092800f) (q (ReplayFast.packedGroup 3 0x4e0c1803900650036001801b0009001e0088001004900160088001001a000c00580370042002400380b128d2001401e8697084e104c0bd82d300390036000802700260044010800100a600349194013800e002401090c10026000c34b8011001600542988005000e000405686ed09ee1ec400b80590d3630ca009c0070022002401090c10026008c213842b00061a5c002800102f600760129389062e0aa40c181c3008d004e0008011000e0084860800500060b840bd86970856109c0088021000e00041148025053e09bc9c4801d002500860088662800f000c00a8455000202bc347841315760084065800700a5) (ReplayFast.packedGroup 1 0x640088009000a00041038003002a002c00680071b16493ca0583a70cc611240e983170162003c00f86db05e60f0400988c300f5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32185 : (runProg 6 (evenMask 217) (s32185,get4 s32185 0) p32185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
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
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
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
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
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
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h88 h90 h92 h100 h102 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u76 Z1423 76) 90) 92)
  have u96 := (R u92 (R u90 (R u76 Z1432 76) 90) 92)
  have u84 := (R u92 (R u90 (R u76 Z1434 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1436 76) 90) 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32185 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3546,Z6901,(R u1 Z3 1)⟩,⟨(R u15 Z768 15),Z4630,Z7798,(R u15 Z768 15)⟩,⟨(R u102 Z1899 102),(R Z5368 u96 96),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2533 113),Z6202,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3762,Z7130,(R u76 Z178 76)⟩,⟨Z1074,(R Z4781 u84 84),Z1074,Z1074⟩,⟨(R Z2081 u100 100),(R Z5726 u96 96),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u118 (R u102 Z2782 102) 118),Z6430,(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩⟩,⟨⟨(R Z400 u88 88),Z4046,Z7275,(R Z400 u88 88)⟩,⟨(R u92 (R u90 Z1315 90) 92),Z5081,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2182,(R Z5868 u124 124),Z2182,Z2182⟩,⟨(R Z3012 u124 124),Z6610,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u15 Z634 15),Z4312,Z7701,(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5210 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2358,Z6068,Z2358,Z2358⟩,⟨(R u127 Z3254 127),Z6739,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,Z6943,(R u65 Z28 65)⟩,⟨(R Z885 u26 26),Z4660,Z7826,(R Z885 u26 26)⟩,⟨(R u118 (R u102 Z1964 102) 118),(R Z5406 u124 124),(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R u113 Z2569 113),Z6244,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z261,Z3848,Z7154,Z261⟩,⟨(R u118 Z1112 118),(R Z4838 u96 96),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2121,(R (R Z5750 u96 96) u124 124),Z2121,Z2121⟩,⟨(R u63 Z2820 63),Z6514,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4168,Z7352,(R u65 Z446 65)⟩,⟨(R u90 Z1332 90),Z5131,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2224,Z5962,Z2224,Z2224⟩,⟨(R u63 Z3127 63),Z6644,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z690,(R (R Z4426 u91 91) u96 96),Z7729,Z690⟩,⟨(R Z1737 u38 38),(R (R Z5262 u84 84) u96 96),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u102 Z2385 102),Z6098,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u63 Z3270 63),Z6768,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3666,Z7000,(R u1 Z45 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z4698,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2004,(R Z5460 u96 96),Z2004,Z2004⟩,⟨(R u113 Z2632 113),Z6282,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3879,Z7181,(R u102 Z289 102)⟩,⟨Z1181,Z4883,Z1181,Z1181⟩,⟨Z2144,Z5832,Z2144,Z2144⟩,⟨(R Z2880 u54 54),Z6548,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z492,(R (R Z4210 u84 84) u96 96),Z7435,Z492⟩,⟨Z1490,Z5173,Z1490,Z1490⟩,⟨Z2254,Z6002,Z2254,Z2254⟩,⟨(R Z3199 u54 54),Z6675,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z721,Z4484,Z7751,Z721⟩,⟨(R Z1815 u100 100),(R Z5298 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6136,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3352,Z6835,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3718,Z7047,(R u1 Z102 1)⟩,⟨Z1025,Z4756,Z1025,Z1025⟩,⟨Z2040,(R Z5643 u91 91),Z2040,Z2040⟩,⟨(R (R (R Z2697 u84 84) u100 100) u124 124),Z6330,(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R (R Z2697 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u79 Z343 79),Z4004,Z7243,(R u79 Z343 79)⟩,⟨(R u24 Z1198 24),Z4900,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2165,Z5849,Z2165,Z2165⟩,⟨(R u113 Z2952 113),Z6576,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4252 u84 84),Z7584,(R u76 Z593 76)⟩,⟨Z1520,(R Z5190 u124 124),Z1520,Z1520⟩,⟨Z2327,Z6031,Z2327,Z2327⟩,⟨Z3226,Z6707,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z746 79),(R Z4530 u96 96),Z7776,(R u79 Z746 79)⟩,⟨(R u36 Z1833 36),Z5321,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2505,Z6159,Z2505,Z2505⟩,⟨Z3458,Z6864,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3557,Z6908,(R u1 Z9 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4638,Z7804,(R u79 (R u76 Z789 76) 79)⟩,⟨Z1911,(R Z5372 u96 96),Z1911,Z1911⟩,⟨(R u113 Z2537 113),Z6210,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3767,Z7134,(R u1 Z201 1)⟩,⟨(R u24 Z1078 24),(R Z4786 u91 91),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2096,(R Z5734 u96 96),Z2096,Z2096⟩,⟨(R u118 Z2792 118),Z6438,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨(R Z404 u88 88),Z4132,Z7284,(R Z404 u88 88)⟩,⟨(R u90 Z1320 90),Z5085,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2186,Z5883,Z2186,Z2186⟩,⟨(R u63 Z3037 63),Z6616,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4340,Z7709,(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5216 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2367,Z6076,Z2367,Z2367⟩,⟨(R u127 Z3258 127),Z6747,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,Z6984,(R u65 Z32 65)⟩,⟨(R Z889 u26 26),Z4672,Z7833,(R Z889 u26 26)⟩,⟨(R u102 Z1968 102),Z5411,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6258,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R Z271 u38 38),Z3860,Z7159,(R Z271 u38 38)⟩,⟨(R Z1123 u88 88),(R Z4852 u96 96),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2131,Z5818,Z2131,Z2131⟩,⟨(R u127 Z2837 127),Z6524,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4176,Z7361,(R u65 Z452 65)⟩,⟨Z1356,Z5137,Z1356,Z1356⟩,⟨Z2237,Z5970,Z2237,Z2237⟩,⟨(R u127 Z3152 127),Z6654,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z696,(R Z4442 u91 91),Z7736,Z696⟩,⟨Z1765,(R (R (R Z5266 u84 84) u96 96) u124 124),Z1765,Z1765⟩,⟨Z2390,Z6104,Z2390,Z2390⟩,⟨(R u63 Z3274 63),Z6776,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,Z7008,(R u65 Z65 65)⟩,⟨(R Z969 u91 91),Z4710,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2022,Z5484,Z2022,Z2022⟩,⟨(R u113 Z2636 113),Z6298,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z300,Z3883,Z7187,Z300⟩,⟨(R u24 Z1186 24),(R Z4887 u124 124),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2148,Z5836,Z2148,Z2148⟩,⟨(R u118 Z2897 118),Z6553,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R Z4229 u84 84),Z7444,(R u90 (R u76 Z499 76) 90)⟩,⟨Z1496,Z5177,Z1496,Z1496⟩,⟨(R u76 Z2272 76),Z6010,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u118 Z3208 118),Z6685,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u15 Z727 15),Z4494,Z7756,(R u15 Z727 15)⟩,⟨(R u36 Z1821 36),(R Z5303 u84 84),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2475,Z6142,Z2475,Z2475⟩,⟨Z3378,Z6841,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,Z7062,(R u65 Z117 65)⟩,⟨Z1045,Z4764,Z1045,Z1045⟩,⟨Z2050,(R Z5660 u96 96),Z2050,Z2050⟩,⟨(R u49 Z2713 49),Z6339,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u24 Z365 24),Z4020,Z7248,(R u24 Z365 24)⟩,⟨(R u24 Z1202 24),(R Z5058 u84 84),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2169,(R Z5855 u124 124),Z2169,Z2169⟩,⟨(R u113 Z2958 113),Z6584,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u92 (R u76 Z601 76) 92),(R Z4272 u96 96),Z7624,(R u92 (R u76 Z601 76) 92)⟩,⟨(R u90 Z1531 90),(R (R Z5195 u84 84) u91 91),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2339,Z6038,Z2339,Z2339⟩,⟨(R u63 Z3235 63),Z6716,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4538 u96 96),Z7781,(R u79 Z750 79)⟩,⟨(R u36 Z1837 36),(R Z5325 u124 124),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2514 49),Z6168,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3488,Z6870,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,Z6913,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4646,Z7812,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1955 102),(R Z5395 u124 124),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2541,Z6218,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z226 65),Z3808,Z7140,(R u65 Z226 65)⟩,⟨Z1084,Z4794,Z1084,Z1084⟩,⟨Z2108,(R Z5739 u96 96),Z2108,Z2108⟩,⟨(R u118 (R u102 Z2796 102) 118),Z6494,(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩⟩,⟨⟨(R u1 Z414 1),Z4144,Z7296,(R u1 Z414 1)⟩,⟨(R u90 Z1324 90),(R Z5091 u96 96),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2191,Z5935,Z2191,Z2191⟩,⟨Z3085,Z6626,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z659 79),Z4354,Z7717,(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5221 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2377,Z6083,Z2377,Z2377⟩,⟨(R u127 Z3262 127),Z6753,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,Z6988,(R u1 Z37 1)⟩,⟨Z925,Z4680,Z7839,Z925⟩,⟨Z1977,(R Z5415 u124 124),Z1977,Z1977⟩,⟨Z2594,Z6266,Z2594,Z2594⟩⟩,⟨⟨Z276,Z3864,Z7164,Z276⟩,⟨Z1142,(R (R Z4857 u96 96) u124 124),Z1142,Z1142⟩,⟨Z2136,Z5823,Z2136,Z2136⟩,⟨(R u127 Z2847 127),Z6536,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4188,Z7383,(R Z481 u12 12)⟩,⟨Z1452,(R Z5145 u96 96),Z1452,Z1452⟩,⟨Z2242,Z5991,Z2242,Z2242⟩,⟨(R u127 Z3163 127),Z6659,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z708,(R Z4452 u91 91),Z7741,Z708⟩,⟨(R u36 Z1774 36),(R Z5288 u84 84),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2397,Z6118,Z2397,Z2397⟩,⟨(R (R Z3316 u96 96) u124 124),Z6786,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3697,Z7021,(R u65 Z69 65)⟩,⟨(R u24 Z976 24),Z4718,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2028,Z5495,Z2028,Z2028⟩,⟨(R u36 Z2664 36),Z6312,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u15 Z318 15),Z3946,Z7195,(R u15 Z318 15)⟩,⟨(R u24 Z1190 24),Z4891,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2152,(R Z5841 u124 124),Z2152,Z2152⟩,⟨(R u49 Z2920 49),Z6558,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4234 u84 84),Z7454,(R u90 Z504 90)⟩,⟨Z1502,Z5182,Z1502,Z1502⟩,⟨Z2295,Z6016,Z2295,Z2295⟩,⟨Z3215,Z6690,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z734 15),Z4504,Z7762,(R u15 Z734 15)⟩,⟨(R u36 Z1825 36),(R (R Z5310 u84 84) u124 124),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2479,Z6148,Z2479,Z2479⟩,⟨Z3415,Z6845,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3742,Z7102,(R u65 Z128 65)⟩,⟨Z1052,(R Z4769 u84 84),Z1052,Z1052⟩,⟨(R u102 Z2060 102),Z5689,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6410,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u24 Z372 24),Z4028,Z7253,(R u24 Z372 24)⟩,⟨Z1247,(R Z5069 u84 84),Z1247,Z1247⟩,⟨Z2173,Z5859,Z2173,Z2173⟩,⟨Z2976,Z6591,Z2976,Z2976⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4292,Z7690,(R u92 (R u76 Z608 76) 92)⟩,⟨Z1535,(R Z5201 u84 84),Z1535,Z1535⟩,⟨Z2345,Z6050,Z2345,Z2345⟩,⟨(R u63 Z3242 63),Z6724,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4546 u96 96) u124 124),Z7786,(R u79 Z754 79)⟩,⟨(R u36 Z1844 36),(R Z5348 u91 91),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u113 Z2525 113),Z6182,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3495,Z6878,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,Z6935,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4654,Z7819,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u118 (R u102 Z1960 102) 118),Z5402,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R u49 Z2549 49),Z6230,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3830,Z7146,(R u65 Z238 65)⟩,⟨Z1093,(R Z4802 u96 96),Z1093,Z1093⟩,⟨Z2113,(R Z5744 u96 96),Z2113,Z2113⟩,⟨(R u118 Z2801 118),Z6502,(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨(R u65 Z434 65),Z4160,Z7346,(R u65 Z434 65)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z5101,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨Z2212,Z5956,Z2212,Z2212⟩,⟨(R Z3095 u28 28),Z6636,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z677,(R Z4364 u124 124),Z7723,Z677⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5255 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2381,Z6088,Z2381,Z2381⟩,⟨(R u63 Z3266 63),Z6759,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,Z6994,(R u1 Z41 1)⟩,⟨Z937,(R Z4688 u124 124),Z7847,Z937⟩,⟨Z1993,(R Z5443 u96 96),Z1993,Z1993⟩,⟨(R u113 Z2621 113),Z6274,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z285,Z3874,Z7171,Z285⟩,⟨(R Z1176 u88 88),Z4879,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2140,Z5827,Z2140,Z2140⟩,⟨Z2855,Z6542,Z2855,Z2855⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z4196 u84 84),Z7391,(R (R Z485 u12 12) u26 26)⟩,⟨Z1478,Z5167,Z1478,Z1478⟩,⟨(R u36 Z2247 36),Z5996,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3175,Z6670,Z3175,Z3175⟩⟩,⟨⟨Z717,(R Z4468 u91 91),Z7747,Z717⟩,⟨Z1810,(R Z5294 u84 84),Z1810,Z1810⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6131,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3323,Z6830,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z88,Z3704,Z7031,Z88⟩,⟨(R u24 Z983 24),Z4728,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u36 Z2036 36),Z5507,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2669,Z6320,Z2669,Z2669⟩⟩,⟨⟨(R u79 Z334 79),Z3992,Z7239,(R u79 Z334 79)⟩,⟨(R u24 Z1194 24),(R Z4896 u124 124),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2156,(R Z5845 u124 124),Z2156,Z2156⟩,⟨(R u113 Z2940 113),Z6567,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4242 u84 84),Z7473,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1510,Z5186,Z1510,Z1510⟩,⟨Z2316,Z6026,Z2316,Z2316⟩,⟨(R u118 Z3220 118),Z6698,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4522 u96 96),Z7769,(R u79 Z742 79)⟩,⟨(R u36 Z1829 36),Z5315,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2501,Z6154,Z2501,Z2501⟩,⟨Z3451,Z6851,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3758,Z7125,Z141⟩,⟨Z1063,(R Z4777 u84 84),Z1063,Z1063⟩,⟨(R u102 Z2070 102),Z5698,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u113 Z2743 113),Z6422,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z386,Z4036,Z7260,Z386⟩,⟨(R u90 Z1267 90),Z5073,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2177,(R Z5864 u124 124),Z2177,Z2177⟩,⟨(R Z2991 u26 26),Z6600,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u76 Z613 76),Z4302,Z7694,(R u76 Z613 76)⟩,⟨(R u90 Z1545 90),(R Z5205 u84 84),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2351,Z6062,Z2351,Z2351⟩,⟨(R u127 Z3250 127),Z6730,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4622,Z7791,(R u15 Z761 15)⟩,⟨(R Z1893 u38 38),Z5362,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2529 113),Z6194,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3517,Z6891,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3547,Z6902,(R u1 Z4 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4632,Z7799,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u102 Z1900 102),(R Z5369 u96 96),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2534 113),Z6204,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3763,Z7131,(R (R Z190 u84 84) u100 100)⟩,⟨Z1075,(R (R Z4782 u84 84) u124 124),Z1075,Z1075⟩,⟨Z2083,(R Z5728 u96 96),Z2083,Z2083⟩,⟨(R u118 (R u102 Z2787 102) 118),Z6432,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩⟩,⟨⟨Z401,Z4048,Z7277,Z401⟩,⟨(R u92 (R u90 Z1316 90) 92),Z5082,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2183,(R Z5869 u124 124),Z2183,Z2183⟩,⟨Z3018,Z6611,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z645 79),(R Z4320 u91 91),Z7702,(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5211 u84 84) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2360,Z6070,Z2360,Z2360⟩,⟨(R u127 Z3255 127),Z6742,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,Z6960,(R u65 Z29 65)⟩,⟨(R Z886 u26 26),Z4662,Z7827,(R Z886 u26 26)⟩,⟨(R u102 Z1965 102),Z5407,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u113 Z2570 113),Z6250,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z268,Z3854,Z7155,Z268⟩,⟨(R u118 Z1120 118),Z4846,(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2122,(R Z5751 u96 96),Z2122,Z2122⟩,⟨(R u63 Z2823 63),Z6518,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4169,Z7356,(R u65 Z447 65)⟩,⟨(R u90 Z1333 90),Z5134,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2229,Z5964,Z2229,Z2229⟩,⟨(R u63 Z3128 63),Z6649,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z691,(R (R Z4428 u91 91) u96 96),Z7731,Z691⟩,⟨(R u102 Z1755 102),(R (R Z5263 u84 84) u96 96),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2386,Z6099,Z2386,Z2386⟩,⟨(R u63 Z3271 63),Z6772,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,Z7002,(R u65 Z62 65)⟩,⟨(R (R Z965 u84 84) u91 91),Z4700,(R (R Z965 u84 84) u91 91),(R (R Z965 u84 84) u91 91)⟩,⟨Z2009,(R Z5461 u96 96),Z2009,Z2009⟩,⟨(R u113 Z2633 113),Z6284,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3880,Z7183,(R u102 Z291 102)⟩,⟨(R u24 Z1183 24),Z4884,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2145,(R Z5833 u124 124),Z2145,Z2145⟩,⟨(R u118 Z2886 118),Z6550,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4212 u84 84) u96 96),Z7437,(R u76 Z496 76)⟩,⟨Z1491,Z5174,Z1491,Z1491⟩,⟨(R u36 Z2256 36),Z6004,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3200,Z6676,Z3200,Z3200⟩⟩,⟨⟨Z722,Z4486,Z7753,Z722⟩,⟨Z1817,(R Z5299 u84 84),Z1817,Z1817⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6138,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3372,Z6836,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,Z7048,(R u1 Z104 1)⟩,⟨Z1031,(R Z4757 u96 96),Z1031,Z1031⟩,⟨(R u36 Z2047 36),(R (R Z5648 u91 91) u124 124),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R (R Z2698 u84 84) u100 100) u124 124),Z6334,(R (R (R Z2698 u84 84) u100 100) u124 124),(R (R (R Z2698 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4006 u96 96),Z7244,(R u79 Z344 79)⟩,⟨(R u24 Z1199 24),(R Z4901 u124 124),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2166,(R Z5852 u124 124),Z2166,Z2166⟩,⟨(R u113 Z2953 113),Z6578,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4254,Z7585,(R u92 (R u76 Z594 76) 92)⟩,⟨(R Z1521 u26 26),Z5191,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2328,Z6032,Z2328,Z2328⟩,⟨(R u63 Z3232 63),Z6708,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4532 u96 96),Z7777,(R u79 Z747 79)⟩,⟨(R u36 Z1834 36),Z5322,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2509 49),Z6160,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3460,Z6865,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3560,Z6910,(R u1 Z12 1)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4640,Z7808,(R u79 (R u76 Z791 76) 79)⟩,⟨Z1923,Z5390,Z1923,Z1923⟩,⟨(R u113 Z2538 113),Z6212,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3773,Z7136,(R u1 Z213 1)⟩,⟨(R u24 Z1079 24),(R Z4788 u96 96),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2104,(R Z5735 u96 96),Z2104,Z2104⟩,⟨(R u118 (R u102 Z2793 102) 118),Z6439,(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4138 u91 91),Z7286,(R Z405 u88 88)⟩,⟨(R u90 Z1321 90),(R Z5086 u124 124),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2187,Z5891,Z2187,Z2187⟩,⟨(R u127 Z3056 127),Z6618,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4343,Z7713,(R u79 Z656 79)⟩,⟨(R Z1629 u28 28),(R Z5218 u84 84),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R Z2370 u38 38),Z6078,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3259 127),Z6748,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,Z6985,(R u65 Z34 65)⟩,⟨(R Z913 u84 84),Z4674,Z7834,(R Z913 u84 84)⟩,⟨(R u118 (R u102 Z1969 102) 118),Z5412,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6260,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R Z272 u38 38),Z3861,Z7160,(R Z272 u38 38)⟩,⟨Z1129,(R Z4853 u96 96),Z1129,Z1129⟩,⟨Z2133,Z5819,Z2133,Z2133⟩,⟨(R u127 Z2840 127),Z6532,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z455,Z4180,Z7367,Z455⟩,⟨(R Z1364 u28 28),(R Z5141 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2238,Z5980,Z2238,Z2238⟩,⟨(R u127 Z3153 127),Z6655,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z697,(R Z4444 u91 91),Z7737,Z697⟩,⟨(R u36 Z1770 36),(R (R Z5267 u84 84) u96 96),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u102 Z2391 102),Z6106,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3292 127),Z6782,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3686,Z7017,(R u65 Z66 65)⟩,⟨(R u24 Z971 24),Z4712,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2024,Z5485,Z2024,Z2024⟩,⟨Z2645,Z6300,Z2645,Z2645⟩⟩,⟨⟨(R u15 Z308 15),Z3885,Z7191,(R u15 Z308 15)⟩,⟨(R u24 Z1187 24),Z4888,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2149,(R Z5837 u124 124),Z2149,Z2149⟩,⟨(R u118 Z2899 118),Z6554,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),(R Z4230 u84 84),Z7446,(R u90 (R u76 Z501 76) 90)⟩,⟨Z1497,Z5178,Z1497,Z1497⟩,⟨(R u76 Z2275 76),Z6011,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u118 Z3211 118),Z6686,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u15 Z728 15),Z4496,Z7758,(R u15 Z728 15)⟩,⟨(R u36 Z1822 36),(R Z5304 u84 84),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2476,Z6144,Z2476,Z2476⟩,⟨Z3380,Z6842,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,Z7063,(R u65 Z118 65)⟩,⟨Z1046,Z4765,Z1046,Z1046⟩,⟨(R Z2054 u38 38),(R (R Z5661 u96 96) u124 124),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u49 Z2719 49),Z6346,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z366,Z4022,Z7250,Z366⟩,⟨(R u24 Z1203 24),(R Z5061 u84 84),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2170,Z5856,Z2170,Z2170⟩,⟨Z2961,Z6586,Z2961,Z2961⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4284,Z7629,(R u92 (R u76 Z605 76) 92)⟩,⟨(R u90 Z1532 90),(R Z5196 u84 84),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2342,Z6040,Z2342,Z2342⟩,⟨(R u63 Z3237 63),Z6720,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4540 u96 96),Z7782,(R u79 Z751 79)⟩,⟨(R u36 Z1838 36),Z5326,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u49 Z2515 49),Z6170,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3489,Z6873,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,Z6914,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4648,Z7814,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u118 (R u102 Z1956 102) 118),Z5398,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u49 Z2543 49),Z6220,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,Z7141,(R u65 Z227 65)⟩,⟨(R u24 Z1087 24),Z4795,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2109,(R Z5740 u96 96),Z2109,Z2109⟩,⟨(R u118 Z2797 118),Z6495,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4146 u96 96),Z7343,(R u1 Z415 1)⟩,⟨(R u92 (R u90 Z1325 90) 92),Z5095,(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨Z2203,Z5939,Z2203,Z2203⟩,⟨Z3092,Z6627,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z660 79),Z4356,Z7718,(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5241 u84 84) u91 91),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2378,Z6084,Z2378,Z2378⟩,⟨(R u127 Z3263 127),Z6754,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,Z6989,(R u1 Z38 1)⟩,⟨Z926,Z4682,Z7841,Z926⟩,⟨Z1978,Z5416,Z1978,Z1978⟩,⟨(R u49 Z2597 49),Z6268,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3866,Z7166,(R u102 Z277 102)⟩,⟨Z1167,(R Z4858 u96 96),Z1167,Z1167⟩,⟨Z2137,Z5824,Z2137,Z2137⟩,⟨(R u127 Z2849 127),Z6538,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z4190 u84 84),Z7387,(R (R Z482 u12 12) u26 26)⟩,⟨Z1465,(R (R Z5146 u96 96) u124 124),Z1465,Z1465⟩,⟨Z2243,Z5992,Z2243,Z2243⟩,⟨(R u127 Z3164 127),Z6660,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z711,(R Z4456 u91 91),Z7742,Z711⟩,⟨Z1783,(R Z5289 u84 84),Z1783,Z1783⟩,⟨Z2401,Z6120,Z2401,Z2401⟩,⟨Z3317,Z6790,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3699,Z7027,(R u65 Z70 65)⟩,⟨(R u24 Z977 24),Z4720,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2029,Z5503,Z2029,Z2029⟩,⟨Z2665,Z6314,Z2665,Z2665⟩⟩,⟨⟨(R u15 Z320 15),Z3980,Z7199,(R u15 Z320 15)⟩,⟨(R u24 Z1191 24),(R Z4892 u124 124),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2153,Z5842,Z2153,Z2153⟩,⟨(R u49 Z2921 49),Z6559,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z512,(R Z4236 u84 84),Z7458,Z512⟩,⟨Z1503,Z5183,Z1503,Z1503⟩,⟨Z2300,Z6018,Z2300,Z2300⟩,⟨(R u118 Z3217 118),Z6691,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4508 u124 124),Z7763,(R u15 Z735 15)⟩,⟨(R u36 Z1826 36),(R Z5311 u84 84),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2491,Z6150,Z2491,Z2491⟩,⟨Z3417,Z6847,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3745,Z7118,(R u65 Z129 65)⟩,⟨Z1053,(R Z4772 u84 84),Z1053,Z1053⟩,⟨Z2064,Z5692,Z2064,Z2064⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6412,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z375,Z4030,Z7254,Z375⟩,⟨Z1248,(R Z5070 u84 84),Z1248,Z1248⟩,⟨Z2174,(R Z5860 u124 124),Z2174,Z2174⟩,⟨Z2977,Z6592,Z2977,Z2977⟩⟩,⟨⟨(R u76 Z609 76),Z4296,Z7691,(R u76 Z609 76)⟩,⟨Z1536,(R Z5202 u84 84),Z1536,Z1536⟩,⟨Z2347,Z6058,Z2347,Z2347⟩,⟨(R u63 Z3247 63),Z6726,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4548 u96 96) u124 124),Z7787,(R u79 Z755 79)⟩,⟨Z1871,(R Z5349 u91 91),Z1871,Z1871⟩,⟨(R u113 Z2526 113),Z6184,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3496,Z6880,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,Z6936,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4656,Z7822,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1961 102),Z5403,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u49 Z2550 49),Z6232,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3831,Z7147,(R u65 Z239 65)⟩,⟨(R u118 Z1109 118),Z4806,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2115,(R Z5747 u96 96),Z2115,Z2115⟩,⟨Z2806,Z6504,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z437 65),Z4162,Z7348,(R u65 Z437 65)⟩,⟨(R u92 (R u90 Z1329 90) 92),(R Z5115 u91 91),(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨Z2214,Z5958,Z2214,Z2214⟩,⟨(R Z3096 u28 28),Z6637,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨Z683,Z4368,Z7724,Z683⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5257 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u102 Z2382 102),Z6090,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3267 63),Z6760,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3658,Z6996,(R u1 Z42 1)⟩,⟨Z938,Z4692,Z7850,Z938⟩,⟨Z1999,Z5447,Z1999,Z1999⟩,⟨(R u113 Z2622 113),Z6276,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3875,Z7177,(R u102 Z286 102)⟩,⟨(R Z1177 u88 88),Z4880,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2141,Z5828,Z2141,Z2141⟩,⟨Z2859,Z6544,Z2859,Z2859⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4202 u84 84) u91 91),Z7392,(R u76 Z486 76)⟩,⟨Z1481,Z5168,Z1481,Z1481⟩,⟨Z2248,Z5998,Z2248,Z2248⟩,⟨Z3177,Z6671,Z3177,Z3177⟩⟩,⟨⟨Z718,(R Z4470 u96 96),Z7748,Z718⟩,⟨(R Z1812 u100 100),(R Z5295 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6132,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3324,Z6832,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3706,Z7037,(R u1 Z91 1)⟩,⟨Z986,(R Z4732 u124 124),Z986,Z986⟩,⟨(R u36 Z2037 36),(R (R Z5587 u91 91) u96 96),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6322,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R u79 Z335 79),(R Z3998 u91 91),Z7240,(R u79 Z335 79)⟩,⟨(R u24 Z1195 24),Z4897,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2158,Z5846,Z2158,Z2158⟩,⟨(R u113 Z2943 113),Z6568,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4244 u84 84),Z7479,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1514,Z5187,Z1514,Z1514⟩,⟨Z2318,Z6027,Z2318,Z2318⟩,⟨(R u118 Z3221 118),Z6699,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4524 u96 96),Z7770,(R u79 Z743 79)⟩,⟨(R u36 Z1830 36),(R Z5316 u96 96),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2502,Z6155,Z2502,Z2502⟩,⟨Z3452,Z6853,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3759,Z7127,(R u36 Z160 36)⟩,⟨Z1070,(R Z4778 u84 84),Z1070,Z1070⟩,⟨(R u102 Z2071 102),Z5704,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u113 Z2744 113),Z6424,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z390,Z4038,Z7262,Z390⟩,⟨(R u90 Z1268 90),(R Z5075 u91 91),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2178,Z5865,Z2178,Z2178⟩,⟨(R u90 Z3001 90),Z6604,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z618,Z4304,Z7696,Z618⟩,⟨(R Z1550 u96 96),(R (R Z5206 u84 84) u124 124),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2352,Z6063,Z2352,Z2352⟩,⟨(R u127 Z3251 127),Z6731,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4624,Z7793,(R u15 Z762 15)⟩,⟨(R Z1894 u38 38),(R Z5365 u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2530 113),Z6196,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3519,Z6894,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3553,Z6906,(R u1 Z5 1)⟩,⟨(R u79 Z786 79),Z4634,Z7802,(R u79 Z786 79)⟩,⟨(R u102 Z1905 102),(R Z5370 u96 96),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2535 113),Z6206,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z194,Z3764,Z7132,Z194⟩,⟨Z1076,(R Z4783 u84 84),Z1076,Z1076⟩,⟨Z2084,(R Z5729 u96 96),Z2084,Z2084⟩,⟨(R u118 (R u102 Z2789 102) 118),Z6434,(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4122 u84 84),Z7278,(R Z402 u88 88)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z5083,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2184,Z5870,Z2184,Z2184⟩,⟨(R u63 Z3024 63),Z6612,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4326 u96 96),Z7704,(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5214 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2361,Z6071,Z2361,Z2361⟩,⟨(R u127 Z3256 127),Z6744,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,Z6982,(R u65 Z30 65)⟩,⟨Z887,Z4664,Z7829,Z887⟩,⟨(R u118 (R u102 Z1966 102) 118),Z5408,(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨(R u113 Z2571 113),Z6254,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3858,Z7157,(R Z269 u38 38)⟩,⟨(R u118 Z1121 118),Z4848,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2125,(R (R Z5752 u96 96) u124 124),Z2125,Z2125⟩,⟨(R u63 Z2826 63),Z6520,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4170,Z7357,(R u65 Z449 65)⟩,⟨(R u90 Z1334 90),Z5135,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2230,Z5966,Z2230,Z2230⟩,⟨(R u63 Z3140 63),Z6650,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z694,(R Z4438 u91 91),Z7734,Z694⟩,⟨(R u102 Z1756 102),(R (R Z5264 u84 84) u96 96),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u102 Z2388 102),Z6100,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3272 63),Z6774,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3682,Z7004,(R u65 Z63 65)⟩,⟨(R Z966 u84 84),(R Z4704 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2015,(R (R Z5462 u96 96) u124 124),Z2015,Z2015⟩,⟨(R u113 Z2634 113),Z6290,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3881,Z7184,(R u102 Z293 102)⟩,⟨(R u24 Z1184 24),Z4885,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2146,Z5834,Z2146,Z2146⟩,⟨(R u118 Z2888 118),Z6551,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R Z4224 u84 84),Z7440,(R u90 (R u76 Z497 76) 90)⟩,⟨Z1494,Z5175,Z1494,Z1494⟩,⟨(R u36 Z2259 36),Z6007,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R Z3201 u54 54),Z6679,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z723,Z4488,Z7754,Z723⟩,⟨(R u36 Z1819 36),(R Z5300 u84 84),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2454,Z6139,Z2454,Z2454⟩,⟨Z3375,Z6838,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3721,Z7050,(R u65 Z115 65)⟩,⟨Z1032,Z4760,Z1032,Z1032⟩,⟨(R u36 Z2048 36),(R Z5656 u96 96),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u124 124),Z6336,(R (R (R Z2699 u84 84) u100 100) u124 124),(R (R (R Z2699 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4008 u96 96),Z7245,(R u79 Z346 79)⟩,⟨(R u24 Z1200 24),Z4902,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2167,Z5853,Z2167,Z2167⟩,⟨(R u113 Z2955 113),Z6580,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4256,Z7592,(R u92 (R u76 Z599 76) 92)⟩,⟨(R Z1525 u26 26),(R Z5192 u124 124),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2331,Z6034,Z2331,Z2331⟩,⟨(R u63 Z3233 63),Z6713,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4534 u96 96),Z7778,(R u79 Z748 79)⟩,⟨(R u36 Z1835 36),Z5323,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u49 Z2510 49),Z6166,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3465,Z6866,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,Z6911,(R u1 Z18 1)⟩,⟨(R u79 Z793 79),(R Z4642 u124 124),Z7809,(R u79 Z793 79)⟩,⟨(R u102 Z1951 102),Z5393,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2539 113),Z6214,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3774,Z7138,(R u65 Z221 65)⟩,⟨Z1081,Z4791,Z1081,Z1081⟩,⟨Z2105,(R Z5737 u96 96),Z2105,Z2105⟩,⟨(R u118 Z2794 118),Z6440,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨Z406,(R Z4140 u91 91),Z7287,Z406⟩,⟨(R u90 Z1322 90),Z5087,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2188,Z5915,Z2188,Z2188⟩,⟨(R u127 Z3061 127),Z6619,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4344,Z7714,(R u79 Z657 79)⟩,⟨Z1659,(R Z5219 u84 84),Z1659,Z1659⟩,⟨Z2375,Z6079,Z2375,Z2375⟩,⟨(R u127 Z3260 127),Z6749,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z35,Z3632,Z6986,Z35⟩,⟨Z917,Z4676,Z7836,Z917⟩,⟨(R u118 (R u102 Z1970 102) 118),(R Z5413 u124 124),(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R u113 Z2575 113),Z6262,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3862,Z7162,(R Z273 u38 38)⟩,⟨(R u24 Z1130 24),(R Z4855 u96 96),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2134,Z5820,Z2134,Z2134⟩,⟨(R u127 Z2841 127),Z6534,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z459,(R Z4184 u124 124),Z7378,Z459⟩,⟨(R Z1366 u28 28),(R Z5143 u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2240,Z5988,Z2240,Z2240⟩,⟨(R u127 Z3154 127),Z6656,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z702,(R Z4448 u91 91),Z7738,Z702⟩,⟨(R u36 Z1772 36),(R Z5286 u84 84),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u102 Z2392 102),Z6108,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3293 127),Z6783,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3688,Z7018,(R u65 Z67 65)⟩,⟨Z973,(R Z4714 u124 124),Z973,Z973⟩,⟨Z2025,Z5491,Z2025,Z2025⟩,⟨Z2647,Z6306,Z2647,Z2647⟩⟩,⟨⟨(R u15 Z309 15),Z3886,Z7192,(R u15 Z309 15)⟩,⟨(R u24 Z1188 24),Z4889,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2150,Z5838,Z2150,Z2150⟩,⟨(R Z2910 u88 88),Z6555,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4231 u84 84),Z7448,(R u90 Z502 90)⟩,⟨Z1499,Z5179,Z1499,Z1499⟩,⟨(R u76 Z2281 76),Z6012,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u118 Z3212 118),Z6687,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u15 Z730 15),Z4500,Z7759,(R u15 Z730 15)⟩,⟨(R u36 Z1823 36),(R Z5307 u84 84),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2477,Z6146,Z2477,Z2477⟩,⟨Z3395,Z6843,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,Z7065,(R u65 Z126 65)⟩,⟨Z1048,Z4767,Z1048,Z1048⟩,⟨(R u102 Z2058 102),(R Z5662 u96 96),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2724 u54 54),Z6348,(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R u24 Z367 24),Z4024,Z7251,(R u24 Z367 24)⟩,⟨(R u24 Z1205 24),(R (R Z5062 u84 84) u96 96),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2171,Z5857,Z2171,Z2171⟩,⟨Z2965,Z6588,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z606 76),Z4288,Z7688,(R u76 Z606 76)⟩,⟨(R u90 Z1533 90),(R (R Z5197 u84 84) u96 96),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2343,Z6042,Z2343,Z2343⟩,⟨(R u63 Z3239 63),Z6721,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4542 u96 96),Z7783,(R u79 Z752 79)⟩,⟨(R u36 Z1839 36),(R (R Z5341 u91 91) u96 96),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u49 Z2518 49),Z6172,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3491,Z6874,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,Z6921,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4650,Z7816,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u118 (R u102 Z1958 102) 118),Z5399,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u49 Z2544 49),Z6222,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3828,Z7142,(R u65 Z232 65)⟩,⟨(R u24 Z1088 24),Z4796,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2110,(R (R Z5741 u96 96) u124 124),Z2110,Z2110⟩,⟨(R u118 (R u102 Z2798 102) 118),Z6496,(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4148 u96 96),Z7344,(R u1 Z424 1)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z5099,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2204,Z5954,Z2204,Z2204⟩,⟨(R Z3093 u28 28),Z6632,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z669,Z4358,Z7720,Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5244 u84 84) u91 91),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u102 Z2379 102),Z6086,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3264,Z6755,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3652,Z6992,(R u1 Z39 1)⟩,⟨Z934,Z4684,Z7843,Z934⟩,⟨Z1989,(R Z5417 u124 124),Z1989,Z1989⟩,⟨(R u49 Z2598 49),Z6270,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z281,Z3868,Z7167,Z281⟩,⟨Z1168,Z4876,Z1168,Z1168⟩,⟨Z2138,Z5825,Z2138,Z2138⟩,⟨(R u127 Z2850 127),Z6539,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4192 u84 84),Z7388,(R (R Z483 u12 12) u26 26)⟩,⟨Z1470,(R Z5147 u96 96),Z1470,Z1470⟩,⟨(R u36 Z2244 36),Z5994,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3165 127),Z6663,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z714,(R Z4458 u91 91),Z7743,Z714⟩,⟨Z1808,(R Z5292 u84 84),Z1808,Z1808⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6128,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3320,Z6807,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3701,Z7028,(R u65 Z71 65)⟩,⟨Z980,(R Z4724 u124 124),Z980,Z980⟩,⟨Z2030,(R Z5504 u124 124),Z2030,Z2030⟩,⟨(R u36 Z2666 36),Z6316,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u79 Z328 79),(R Z3982 u84 84),Z7224,(R u79 Z328 79)⟩,⟨(R u24 Z1192 24),Z4894,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2154,Z5843,Z2154,Z2154⟩,⟨(R u49 Z2926 49),Z6560,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4238 u84 84),Z7469,(R u15 Z531 15)⟩,⟨Z1504,Z5184,Z1504,Z1504⟩,⟨Z2301,Z6019,Z2301,Z2301⟩,⟨(R u118 Z3218 118),Z6692,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u15 Z737 15),Z4510,Z7765,(R u15 Z737 15)⟩,⟨(R u36 Z1827 36),(R (R Z5312 u84 84) u124 124),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2494,Z6151,Z2494,Z2494⟩,⟨Z3418,Z6849,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3746,Z7121,(R u65 Z130 65)⟩,⟨Z1057,(R (R Z4773 u84 84) u96 96),Z1057,Z1057⟩,⟨Z2065,Z5693,Z2065,Z2065⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6416,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z380,Z4032,Z7256,Z380⟩,⟨(R Z1259 u26 26),(R (R Z5071 u84 84) u124 124),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2175,(R Z5862 u124 124),Z2175,Z2175⟩,⟨(R Z2989 u26 26),Z6598,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4298,Z7692,(R u92 (R u76 Z610 76) 92)⟩,⟨(R u90 Z1543 90),(R Z5203 u84 84),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨Z2348,Z6059,Z2348,Z2348⟩,⟨(R u127 Z3248 127),Z6727,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4550 u96 96),Z7788,(R u79 Z757 79)⟩,⟨Z1885,(R Z5352 u96 96),Z1885,Z1885⟩,⟨(R u113 Z2527 113),Z6190,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3498,Z6882,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3602,Z6937,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4657,Z7823,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u118 (R u102 Z1962 102) 118),Z5404,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨(R u49 Z2551 49),Z6234,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z244,Z3842,Z7152,Z244⟩,⟨Z1110,Z4809,Z1110,Z1110⟩,⟨Z2116,(R (R Z5748 u96 96) u124 124),Z2116,Z2116⟩,⟨(R u63 Z2814 63),Z6508,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4164,Z7349,(R u65 Z440 65)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R (R Z5116 u91 91) u96 96),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2217,Z5959,Z2217,Z2217⟩,⟨(R Z3097 u28 28),Z6640,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨Z688,(R Z4422 u91 91),Z7726,Z688⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5260 u84 84) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u102 Z2383 102),Z6091,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3268 63),Z6761,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,Z6997,(R u1 Z43 1)⟩,⟨Z939,Z4694,Z939,Z939⟩,⟨Z2001,(R Z5456 u96 96),Z2001,Z2001⟩,⟨(R u113 Z2623 113),Z6278,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z287,Z3876,Z7178,Z287⟩,⟨(R Z1179 u88 88),(R Z4881 u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2142,(R Z5830 u124 124),Z2142,Z2142⟩,⟨(R u24 Z2866 24),Z6546,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R (R Z4204 u84 84) u91 91),Z7396,(R u90 (R u76 Z488 76) 90)⟩,⟨Z1482,Z5169,Z1482,Z1482⟩,⟨(R u36 Z2250 36),Z5999,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3196,Z6672,Z3196,Z3196⟩⟩,⟨⟨Z719,(R Z4472 u96 96),Z7749,Z719⟩,⟨(R Z1813 u100 100),(R (R Z5296 u84 84) u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6134,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3325,Z6833,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,Z7042,(R u1 Z92 1)⟩,⟨(R u24 Z989 24),(R Z4751 u84 84),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2038,(R (R Z5605 u91 91) u96 96),Z2038,Z2038⟩,⟨(R (R Z2695 u84 84) u124 124),Z6326,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4000 u91 91),Z7241,(R u79 Z340 79)⟩,⟨(R u24 Z1196 24),Z4898,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2163,Z5847,Z2163,Z2163⟩,⟨(R u113 Z2946 113),Z6572,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4248 u84 84) u124 124),Z7485,(R u79 Z551 79)⟩,⟨Z1515,(R Z5188 u124 124),Z1515,Z1515⟩,⟨Z2319,Z6028,Z2319,Z2319⟩,⟨Z3222,Z6700,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z744 79),(R Z4526 u96 96),Z7771,(R u79 Z744 79)⟩,⟨(R u36 Z1831 36),Z5319,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2503,Z6156,Z2503,Z2503⟩,⟨Z3455,Z6855,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3760,Z7128,(R Z162 u12 12)⟩,⟨Z1071,(R Z4779 u84 84),Z1071,Z1071⟩,⟨(R u102 Z2072 102),Z5706,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u113 Z2745 113),Z6426,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z392,Z4040,Z7267,Z392⟩,⟨Z1280,Z5076,Z1280,Z1280⟩,⟨Z2179,(R Z5866 u124 124),Z2179,Z2179⟩,⟨(R u90 Z3010 90),Z6607,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4306 u124 124),Z7698,(R u15 Z621 15)⟩,⟨Z1553,(R Z5207 u84 84),Z1553,Z1553⟩,⟨Z2354,Z6064,Z2354,Z2354⟩,⟨(R u127 Z3252 127),Z6737,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4626,Z7795,(R u15 Z766 15)⟩,⟨(R Z1896 u38 38),(R Z5366 u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2531 113),Z6198,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3521,Z6896,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3555,Z6907,(R u1 Z6 1)⟩,⟨(R u79 Z788 79),Z4636,Z7803,(R u79 Z788 79)⟩,⟨(R u102 Z1906 102),(R (R Z5371 u96 96) u124 124),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2536 113),Z6208,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3765,Z7133,(R u1 Z200 1)⟩,⟨(R u24 Z1077 24),Z4784,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2095,(R Z5733 u96 96),Z2095,Z2095⟩,⟨(R u118 (R u102 Z2791 102) 118),Z6436,(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4124 u84 84),Z7283,(R Z403 u88 88)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z5084,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2185,(R Z5871 u124 124),Z2185,Z2185⟩,⟨(R u63 Z3025 63),Z6615,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4328 u96 96),Z7707,(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5215 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2364,Z6074,Z2364,Z2364⟩,⟨(R u127 Z3257 127),Z6745,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,Z6983,(R u65 Z31 65)⟩,⟨(R Z888 u26 26),(R Z4668 u124 124),Z7831,(R Z888 u26 26)⟩,⟨(R u118 (R u102 Z1967 102) 118),Z5409,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6256,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R Z270 u38 38),Z3859,Z7158,(R Z270 u38 38)⟩,⟨(R u118 Z1122 118),(R Z4851 u96 96),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2130,Z5817,Z2130,Z2130⟩,⟨(R u127 Z2834 127),Z6522,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4172,Z7359,(R u65 Z450 65)⟩,⟨(R u90 Z1339 90),(R Z5136 u124 124),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2236,Z5968,Z2236,Z2236⟩,⟨(R u127 Z3151 127),Z6652,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z695,(R Z4440 u91 91),Z7735,Z695⟩,⟨(R Z1762 u100 100),(R (R Z5265 u84 84) u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u102 Z2389 102),Z6102,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3273 63),Z6775,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3683,Z7006,(R u65 Z64 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z4708,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2016,(R Z5463 u96 96),Z2016,Z2016⟩,⟨(R u113 Z2635 113),Z6292,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z294,Z3882,Z7185,Z294⟩,⟨(R u24 Z1185 24),Z4886,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2147,(R Z5835 u124 124),Z2147,Z2147⟩,⟨(R u118 Z2896 118),Z6552,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4228 u84 84),Z7441,(R u76 Z498 76)⟩,⟨Z1495,(R Z5176 u124 124),Z1495,Z1495⟩,⟨Z2269,Z6008,Z2269,Z2269⟩,⟨(R Z3203 u54 54),Z6680,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z726 15),Z4492,Z7755,(R u15 Z726 15)⟩,⟨(R u36 Z1820 36),(R (R Z5301 u84 84) u124 124),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2465,Z6140,Z2465,Z2465⟩,⟨Z3376,Z6839,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,Z7058,(R u65 Z116 65)⟩,⟨Z1044,Z4763,Z1044,Z1044⟩,⟨(R u36 Z2049 36),(R Z5659 u96 96),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2700,Z6338,Z2700,Z2700⟩⟩,⟨⟨Z353,Z4018,Z7247,Z353⟩,⟨(R u24 Z1201 24),(R Z5057 u84 84),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2168,Z5854,Z2168,Z2168⟩,⟨(R u113 Z2956 113),Z6583,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4270 u96 96),Z7623,(R u76 Z600 76)⟩,⟨(R Z1526 u26 26),(R Z5193 u84 84),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨Z2338,Z6036,Z2338,Z2338⟩,⟨(R u63 Z3234 63),Z6714,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4536 u96 96),Z7779,(R u79 Z749 79)⟩,⟨(R u36 Z1836 36),Z5324,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u49 Z2511 49),Z6167,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3467,Z6868,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,Z6912,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4644 u124 124),Z7811,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u118 (R u102 Z1953 102) 118),Z5394,(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨(R u113 Z2540 113),Z6216,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3794,Z7139,(R u65 Z225 65)⟩,⟨Z1082,Z4793,Z1082,Z1082⟩,⟨Z2107,(R Z5738 u96 96),Z2107,Z2107⟩,⟨(R u118 (R u102 Z2795 102) 118),Z6446,(R u118 (R u102 Z2795 102) 118),(R u118 (R u102 Z2795 102) 118)⟩⟩,⟨⟨(R u1 Z408 1),Z4142,Z7291,(R u1 Z408 1)⟩,⟨(R u90 Z1323 90),Z5090,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2189,Z5931,Z2189,Z2189⟩,⟨(R (R Z3068 u91 91) u124 124),Z6620,(R (R Z3068 u91 91) u124 124),(R (R Z3068 u91 91) u124 124)⟩⟩,⟨⟨(R u79 Z658 79),Z4348,Z7715,(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5220 u84 84) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u102 Z2376 102),Z6082,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3261 127),Z6751,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,Z6987,(R u1 Z36 1)⟩,⟨Z922,Z4678,Z7837,Z922⟩,⟨(R u102 Z1972 102),Z5414,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2577 113),Z6264,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z275,Z3863,Z7163,Z275⟩,⟨(R u24 Z1132 24),(R Z4856 u96 96),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2135,(R Z5821 u124 124),Z2135,Z2135⟩,⟨(R u127 Z2846 127),Z6535,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4186,Z7380,(R (R Z480 u12 12) u26 26)⟩,⟨Z1447,(R Z5144 u96 96),Z1447,Z1447⟩,⟨Z2241,Z5990,Z2241,Z2241⟩,⟨(R u127 Z3162 127),Z6658,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z705,(R Z4450 u91 91),Z7740,Z705⟩,⟨(R u36 Z1773 36),(R Z5287 u84 84),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u102 Z2394 102),Z6110,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3298 127),Z6784,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3690,Z7019,(R u65 Z68 65)⟩,⟨Z974,(R Z4716 u124 124),Z974,Z974⟩,⟨Z2027,Z5493,Z2027,Z2027⟩,⟨(R u36 Z2653 36),Z6310,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R u15 Z315 15),(R Z3930 u96 96),Z7193,(R u15 Z315 15)⟩,⟨(R u24 Z1189 24),Z4890,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2151,Z5839,Z2151,Z2151⟩,⟨Z2912,Z6556,Z2912,Z2912⟩⟩,⟨⟨Z503,(R Z4232 u84 84),Z7450,Z503⟩,⟨Z1500,(R Z5181 u124 124),Z1500,Z1500⟩,⟨(R (R Z2289 u100 100) u124 124),Z6015,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u118 Z3214 118),Z6688,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u15 Z732 15),Z4502,Z7760,(R u15 Z732 15)⟩,⟨(R u36 Z1824 36),(R (R Z5308 u84 84) u124 124),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2478,Z6147,Z2478,Z2478⟩,⟨Z3412,Z6844,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,Z7067,(R u65 Z127 65)⟩,⟨Z1051,(R Z4768 u84 84),Z1051,Z1051⟩,⟨(R u102 Z2059 102),Z5683,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6408,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u24 Z369 24),Z4026,Z7252,(R u24 Z369 24)⟩,⟨Z1235,(R Z5066 u84 84),Z1235,Z1235⟩,⟨Z2172,(R Z5858 u124 124),Z2172,Z2172⟩,⟨Z2966,Z6590,Z2966,Z2966⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4290,Z7689,(R u92 (R u76 Z607 76) 92)⟩,⟨Z1534,(R Z5200 u84 84),Z1534,Z1534⟩,⟨Z2344,Z6043,Z2344,Z2344⟩,⟨(R u63 Z3241 63),Z6722,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4544 u96 96),Z7784,(R u79 Z753 79)⟩,⟨(R u36 Z1843 36),(R Z5345 u91 91),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u49 Z2524 49),Z6174,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3493,Z6875,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,Z6929,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4652,Z7818,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1959 102),(R Z5401 u124 124),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2545 49),Z6224,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3829,Z7144,(R u65 Z237 65)⟩,⟨(R u24 Z1090 24),(R Z4797 u124 124),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2112,(R Z5743 u96 96),Z2112,Z2112⟩,⟨(R u118 (R u102 Z2799 102) 118),Z6500,(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩⟩,⟨⟨(R u1 Z426 1),Z4158,Z7345,(R u1 Z426 1)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z5100 u124 124),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2209,Z5955,Z2209,Z2209⟩,⟨(R Z3094 u28 28),Z6634,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨Z671,Z4360,Z7722,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5247 u84 84) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2380,Z6087,Z2380,Z2380⟩,⟨(R u63 Z3265 63),Z6757,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3654,Z6993,(R u1 Z40 1)⟩,⟨Z935,(R Z4686 u124 124),Z7845,Z935⟩,⟨Z1990,(R Z5436 u91 91),Z1990,Z1990⟩,⟨(R u49 Z2610 49),Z6272,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3873,Z7169,(R u102 Z282 102)⟩,⟨Z1171,Z4877,Z1171,Z1171⟩,⟨Z2139,(R Z5826 u124 124),Z2139,Z2139⟩,⟨(R u127 Z2852 127),Z6540,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4194 u84 84),Z7389,(R Z484 u26 26)⟩,⟨Z1471,Z5166,Z1471,Z1471⟩,⟨Z2245,Z5995,Z2245,Z2245⟩,⟨(R u127 Z3166 127),Z6664,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z715,(R Z4460 u91 91),Z7744,Z715⟩,⟨Z1809,(R Z5293 u84 84),Z1809,Z1809⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6130,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3321,Z6829,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z87,Z3703,Z7030,Z87⟩,⟨(R u24 Z982 24),Z4726,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u36 Z2035 36),(R Z5506 u124 124),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u36 Z2667 36),Z6318,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3984 u84 84),Z7238,(R u79 Z331 79)⟩,⟨(R u24 Z1193 24),Z4895,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2155,Z5844,Z2155,Z2155⟩,⟨(R u49 Z2932 49),Z6566,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4240 u84 84),Z7471,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1509,(R Z5185 u124 124),Z1509,Z1509⟩,⟨Z2312,Z6020,Z2312,Z2312⟩,⟨Z3219,Z6697,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z741 15),Z4512,Z7767,(R u15 Z741 15)⟩,⟨(R u36 Z1828 36),(R Z5314 u91 91),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2496,Z6152,Z2496,Z2496⟩,⟨Z3420,Z6850,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z139,Z3756,Z7123,Z139⟩,⟨Z1058,(R Z4776 u84 84),Z1058,Z1058⟩,⟨Z2066,Z5694,Z2066,Z2066⟩,⟨(R u113 Z2739 113),Z6420,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z383,Z4034,Z7258,Z383⟩,⟨(R Z1260 u26 26),(R Z5072 u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2176,Z5863,Z2176,Z2176⟩,⟨(R Z2990 u26 26),Z6599,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4300,Z7693,(R u92 (R u76 Z611 76) 92)⟩,⟨(R u90 Z1544 90),(R Z5204 u84 84),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2349,Z6060,Z2349,Z2349⟩,⟨(R u127 Z3249 127),Z6728,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4552 u96 96),Z7790,(R u15 Z760 15)⟩,⟨Z1891,Z5356,Z1891,Z1891⟩,⟨(R u113 Z2528 113),Z6192,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3500,Z6884,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,Z6939,(R u65 Z27 65)⟩,⟨Z864,Z4658,Z7824,Z864⟩,⟨(R u102 Z1963 102),Z5405,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6242,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨Z247,Z3847,Z7153,Z247⟩,⟨(R u118 Z1111 118),Z4810,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2119,(R Z5749 u96 96),Z2119,Z2119⟩,⟨(R u63 Z2815 63),Z6512,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4166,Z7350,(R u65 Z441 65)⟩,⟨(R u90 Z1331 90),(R Z5127 u96 96),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2223,Z5960,Z2223,Z2223⟩,⟨Z3124,Z6642,Z3124,Z3124⟩⟩,⟨⟨Z689,(R Z4424 u91 91),Z7727,Z689⟩,⟨Z1712,(R (R Z5261 u84 84) u96 96),Z1712,Z1712⟩,⟨Z2384,Z6092,Z2384,Z2384⟩,⟨(R u63 Z3269 63),Z6763,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,Z6998,(R u1 Z44 1)⟩,⟨Z940,Z4696,Z940,Z940⟩,⟨Z2002,(R Z5457 u96 96),Z2002,Z2002⟩,⟨(R u113 Z2624 113),Z6280,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3878,Z7179,(R u102 Z288 102)⟩,⟨(R Z1180 u88 88),Z4882,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2143,Z5831,Z2143,Z2143⟩,⟨(R u24 Z2878 24),Z6547,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4206 u84 84),Z7434,(R u90 Z491 90)⟩,⟨Z1483,(R Z5170 u124 124),Z1483,Z1483⟩,⟨(R u36 Z2253 36),Z6000,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R Z3198 u54 54),Z6674,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z720,Z4482,Z7750,Z720⟩,⟨(R Z1814 u100 100),(R Z5297 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6135,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3327,Z6834,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,Z7043,(R u1 Z100 1)⟩,⟨Z1023,Z4752,Z1023,Z1023⟩,⟨Z2039,(R (R Z5607 u91 91) u96 96),Z2039,Z2039⟩,⟨(R (R Z2696 u84 84) u100 100),Z6328,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u79 Z341 79),Z4002,Z7242,(R u79 Z341 79)⟩,⟨(R u24 Z1197 24),(R Z4899 u124 124),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2164,(R Z5848 u124 124),Z2164,Z2164⟩,⟨(R u113 Z2947 113),Z6574,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4250 u84 84),Z7578,(R u79 Z556 79)⟩,⟨Z1516,Z5189,Z1516,Z1516⟩,⟨Z2326,Z6030,Z2326,Z2326⟩,⟨(R u118 Z3223 118),Z6706,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4528 u96 96),Z7775,(R u79 Z745 79)⟩,⟨(R u36 Z1832 36),Z5320,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2504,Z6158,Z2504,Z2504⟩,⟨Z3456,Z6860,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3761,Z7129,(R u76 Z172 76)⟩,⟨Z1072,(R Z4780 u84 84),Z1072,Z1072⟩,⟨Z2076,(R Z5707 u124 124),Z2076,Z2076⟩,⟨(R u118 Z2781 118),Z6428,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z397,(R Z4044 u124 124),Z7273,Z397⟩,⟨(R Z1287 u91 91),(R Z5077 u96 96),(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨Z2181,Z5867,Z2181,Z2181⟩,⟨(R u90 Z3011 90),Z6608,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4308 u124 124),Z7700,(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5209 u84 84) u91 91),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2355,Z6066,Z2355,Z2355⟩,⟨(R u127 Z3253 127),Z6738,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4628,Z7797,(R u15 Z767 15)⟩,⟨Z1897,(R Z5367 u96 96),Z1897,Z1897⟩,⟨(R u113 Z2532 113),Z6200,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3524,Z6898,Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32185 ok32185)
