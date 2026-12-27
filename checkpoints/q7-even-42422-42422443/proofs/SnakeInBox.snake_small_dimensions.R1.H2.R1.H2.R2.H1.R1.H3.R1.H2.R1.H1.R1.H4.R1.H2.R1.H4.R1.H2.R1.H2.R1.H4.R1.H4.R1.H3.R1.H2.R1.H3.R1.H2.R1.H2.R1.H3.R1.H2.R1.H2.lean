import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s20165 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123154966773776) (lf 90117) (lf 90117)) (node (lf 33538930286643) (lf 900822184887844922) (lf 33538930286643) (lf 33538930286643)) (node (lf 12986944728738600517664) (lf 7305739390291907379208) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3326211)) (node (node (lf 5301723143) (lf 8265042150715703230492) (lf 5301723143) (lf 5301723143)) (node (lf 35738221977629) (lf 1135026961187209306) (lf 35738221977629) (lf 35738221977629)) (node (lf 7449960523) (lf 97860561813540) (lf 7449960523) (lf 7449960523)) (lf 3277139)) (node (node (lf 14698127515) (lf 13422362688) (lf 14698127515) (lf 14698127515)) (node (lf 57730333745161) (lf 105014501015590) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104664576181) (lf 891810587452407858) (lf 139104664576181) (lf 139104664576181)) (lf 963877532305375248)) (node (node (lf 56628540203047) (lf 9150485875051465343020) (lf 56628540203047) (lf 56628540203047)) (node (lf 103367511432038939215151126) (lf 134155384815684) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599027) (lf 1098987168514752580) (lf 16980599027) (lf 16980599027)) (lf 878304194132918326))) (node (node (node (lf 7158066364012550996100) (lf 1008885487811330064) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339772796967) (lf 117653516222528) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876163) (lf 972852292208853000) (lf 1876163) (lf 1876163)) (lf 3359007)) (node (node (lf 1187977) (lf 1134992876326748188) (lf 1187977) (lf 1187977)) (node (lf 516143) (lf 105012487749640) (lf 516143) (lf 516143)) (node (lf 2072749) (lf 127550328635428) (lf 2072749) (lf 2072749)) (lf 3473761)) (node (node (lf 10738704538) (lf 117661569302606) (lf 10738704538) (lf 10738704538)) (node (lf 43435743043599) (lf 105014769516586) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130775) (lf 972878680487854136) (lf 16712130775) (lf 16712130775)) (lf 13087637548)) (node (node (lf 102816082665643) (lf 837768491032854580) (lf 102816082665643) (lf 102816082665643)) (node (lf 66526426882121) (lf 122609640112210) (lf 66526426882121) (lf 66526426882121)) (node (lf 14020102025499227422780) (lf 8560262136579375169606) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 109964249694280))) (node (node (node (lf 11208351879) (lf 123155772080156) (lf 11208351879) (lf 11208351879)) (node (lf 35737953558581) (lf 1008916274136907848) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852564517) (lf 101158828146700) (lf 7852564517) (lf 7852564517)) (lf 3277107)) (node (node (lf 1482899) (lf 11677630510) (lf 1482899) (lf 1482899)) (node (lf 55531042054213) (lf 105015708942348) (lf 55531042054213) (lf 55531042054213)) (node (lf 202317723713640) (lf 1044953867785797668) (lf 202317723713640) (lf 202317723713640)) (lf 3539313)) (node (node (lf 1564827) (lf 123159932829786) (lf 1564827) (lf 1564827)) (node (lf 123159128375440) (lf 105015709040696) (lf 123159128375440) (lf 123159128375440)) (node (lf 66527500640313) (lf 945857082992246840) (lf 66527500640313) (lf 66527500640313)) (lf 14362632278)) (node (node (lf 1433647) (lf 8043681235024925491252) (lf 1433647) (lf 1433647)) (node (lf 67626206978131) (lf 828737101985054728) (lf 67626206978131) (lf 67626206978131)) (node (lf 2056439) (lf 1098997064119582808) (lf 2056439) (lf 2056439)) (lf 123151745450019))) (node (node (node (lf 13490069641) (lf 8264952078723155656732) (lf 13490069641) (lf 13490069641)) (node (lf 138001260044443) (lf 1008923970718318676) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577781927) (lf 6174507020) (lf 16577781927) (lf 16577781927)) (lf 3506497)) (node (node (lf 14429905047) (lf 12214337590) (lf 14429905047) (lf 14429905047)) (node (lf 127008023044231) (lf 105015708942372) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846315699) (lf 891806189405896746) (lf 16846315699) (lf 16846315699)) (lf 3506557)) (node (node (lf 1843361) (lf 810742498443296812) (lf 1843361) (lf 1843361)) (node (lf 64327403610195) (lf 12818546748) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905641107641) (lf 108857825738812) (lf 136905641107641) (lf 136905641107641)) (lf 1008900885470511148)) (node (node (lf 1466419) (lf 9298122882434240004148) (lf 1466419) (lf 1466419)) (node (lf 53332555767837) (lf 747672308961034248) (lf 53332555767837) (lf 53332555767837)) (lf 8658034785) (lf 1135030264486920288)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6641602564839673528336) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64325524299827) (lf 1116994970222854202) (lf 64325524299827) (lf 64325524299827)) (node (lf 17248821465) (lf 828737104401334280) (lf 17248821465) (lf 17248821465)) (lf 3178765)) (node (node (lf 11745239183) (lf 981870486714220572) (lf 11745239183) (lf 11745239183)) (node (lf 68723839311901) (lf 1135043453861691504) (lf 68723839311901) (lf 68723839311901)) (node (lf 7181262891) (lf 97862709297188) (lf 7181262891) (lf 7181262891)) (lf 3424599)) (node (node (lf 14698111115) (lf 15033172032) (lf 14698111115) (lf 14698111115)) (node (lf 128107668906183) (lf 122606687174694) (lf 128107668906183) (lf 128107668906183)) (node (lf 1135043461982863588) (lf 1044932977064706098) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 10940022812)) (node (node (lf 127005875364007) (lf 1008900880974118956) (lf 127005875364007) (lf 127005875364007)) (node (lf 135804116066455) (lf 122608834805830) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315739) (lf 115454895603780) (lf 16846315739) (lf 16846315739)) (lf 1008913531129298998))) (node (node (node (lf 2483134469) (lf 981863891120898064) (lf 2483134469) (lf 2483134469)) (node (lf 65424767508519) (lf 138546787287104) (lf 65424767508519) (lf 65424767508519)) (node (lf 1892547) (lf 7969885227341442498568) (lf 1892547) (lf 1892547)) (lf 3178789)) (node (node (lf 5570256915) (lf 102266124582956) (lf 5570256915) (lf 5570256915)) (node (lf 70922862567481) (lf 891817738707189768) (lf 70922862567481) (lf 70922862567481)) (node (lf 7584211047) (lf 118753161936932) (lf 7584211047) (lf 7584211047)) (lf 3162467)) (node (node (lf 221207) (lf 138552290541646) (lf 221207) (lf 221207)) (node (lf 16040714439) (lf 122607492366386) (lf 16040714439) (lf 16040714439)) (node (lf 16577781975) (lf 891813885987291192) (lf 16577781975) (lf 16577781975)) (lf 13087703092)) (node (node (lf 129205167055019) (lf 8264979113515059462196) (lf 129205167055019) (lf 129205167055019)) (node (lf 66526963769417) (lf 122610042765400) (lf 66526963769417) (lf 66526963769417)) (node (lf 140754468946164) (lf 9003056051943247773766) (lf 140754468946164) (lf 140754468946164)) (lf 109964249923656))) (node (node (node (lf 13356032135) (lf 6641602571436743295004) (lf 13356032135) (lf 13356032135)) (node (lf 11511308769138242404404) (lf 8265105225299742343240) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 2007269) (lf 6174310412) (lf 2007269) (lf 2007269)) (lf 3359031)) (node (node (lf 98966516678788) (lf 102266661453876) (lf 98966516678788) (lf 98966516678788)) (node (lf 97926681115941660810297348) (lf 122608834625548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990771) (lf 1099005860212703268) (lf 1990771) (lf 1990771)) (lf 3252619)) (node (node (lf 1826967) (lf 138553498501216) (lf 1826967) (lf 1826967)) (node (lf 50033618214931) (lf 1044940129259290680) (lf 50033618214931) (lf 50033618214931)) (node (lf 113643749955258445145505848) (lf 8560262128882793775160) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 15033720928)) (node (node (lf 11745452199) (lf 927840484922605620) (lf 11745452199) (lf 11745452199)) (node (lf 138003407855771) (lf 972852292208394248) (lf 138003407855771) (lf 138003407855771)) (lf 2023663) (lf 138551552344148))) (node (node (node (lf 5033271307) (lf 837755298235498524) (lf 5033271307) (lf 5033271307)) (node (lf 1126004372998013082) (lf 1117012562409111636) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66528037642313) (lf 118753161936908) (lf 66528037642313) (lf 66528037642313)) (lf 3195205)) (node (node (lf 1777825) (lf 123157516910646) (lf 1777825) (lf 1777825)) (node (lf 8486466154191170060422) (lf 14965833764) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727329415221) (lf 972870984175124522) (lf 68727329415221) (lf 68727329415221)) (lf 3408255)) (node (node (lf 352291) (lf 837764094328520748) (lf 352291) (lf 352291)) (node (lf 51133264076869) (lf 12818399300) (lf 51133264076869) (lf 51133264076869)) (node (lf 9445854497302812360920) (lf 972892974139195452) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 107214061338670)) (node (node (lf 92487031319405306755432466) (lf 1008905280094470196) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1826911) (lf 7305676339897124077576) (lf 1826911) (lf 1826911)) (lf 8657838145) (lf 85771570872336)))) (node (node (node (node (lf 1597573) (lf 7600869285471334072336) (lf 1597573) (lf 1597573)) (node (lf 64325255864357) (lf 9298059835337991585850) (lf 64325255864357) (lf 64325255864357)) (node (lf 942181) (lf 891787497708158984) (lf 942181) (lf 942181)) (lf 3375377)) (node (node (lf 13892706439) (lf 1134992876326518812) (lf 13892706439) (lf 13892706439)) (node (lf 68723570745373) (lf 134155384815679) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925291) (lf 891813885987192868) (lf 1925291) (lf 1925291)) (lf 3359067)) (node (node (lf 33537319477261) (lf 113263120072776) (lf 33537319477261) (lf 33537319477261)) (node (lf 15638012041) (lf 1004421475300212774) (lf 15638012041) (lf 15638012041)) (node (lf 1135041812513980596) (lf 7969939293626715226162) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 927848736091652124)) (node (node (lf 1035923583015338118) (lf 9150593961442522431532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9076798002144061472918) (lf 1099000917913403462) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846119099) (lf 1044953867785797700) (lf 16846119099) (lf 16846119099)) (lf 927848738104918074))) (node (node (node (lf 1105927) (lf 100066027552796) (lf 1105927) (lf 1105927)) (node (lf 100617327796375) (lf 123152819290176) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990851) (lf 945830694713180168) (lf 1990851) (lf 1990851)) (lf 3309861)) (node (node (lf 1466515) (lf 11543412780) (lf 1466515) (lf 1466515)) (node (lf 11806492703664705568800) (lf 122604674056200) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449731119) (lf 972886377069330468) (lf 7449731119) (lf 7449731119)) (lf 3309929)) (node (node (lf 86441664369572614215221262) (lf 917588) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1843407) (lf 945860937054306354) (lf 1843407) (lf 1843407)) (node (lf 66528440393833) (lf 1044936275599589432) (lf 66528440393833) (lf 66528440393833)) (lf 1335360)) (node (node (lf 8633913990596238000266) (lf 98961684168756) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 136903762043081) (lf 1099000919121363032) (lf 136903762043081) (lf 136903762043081)) (node (lf 1007727) (lf 1099005860212703306) (lf 1007727) (lf 1007727)) (lf 963883583041880142))) (node (node (node (lf 1188959098322862084) (lf 774704903452196892) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16711622837) (lf 9298276015816687157320) (lf 16711622837) (lf 16711622837)) (node (lf 6912794663) (lf 1044928579017981964) (lf 6912794663) (lf 6912794663)) (lf 3391803)) (node (node (lf 1237139) (lf 12080283700) (lf 1237139) (lf 1237139)) (node (lf 56630687948871) (lf 122610042732556) (lf 56630687948871) (lf 56630687948871)) (node (lf 7718199347) (lf 891803990382575654) (lf 7718199347) (lf 7718199347)) (lf 3473785)) (node (node (lf 6509830173) (lf 6715425585324827770924) (lf 6509830173) (lf 6509830173)) (node (lf 102158438020455122562727954) (lf 12818350140) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136905775554745) (lf 9003056044246666379320) (lf 136905775554745) (lf 136905775554745)) (lf 16644333688)) (node (node (lf 16040452239) (lf 9298086853637220974644) (lf 16040452239) (lf 16040452239)) (node (lf 137453853434010) (lf 828737101985251336) (lf 137453853434010) (lf 137453853434010)) (lf 1958079) (lf 1117010368419266646))) (node (node (node (lf 24740957921293) (lf 9297996768450533867548) (lf 24740957921293) (lf 24740957921293)) (node (lf 35738222026781) (lf 1135030259721961556) (lf 35738222026781) (lf 35738222026781)) (node (lf 136904835899593) (lf 118753430536204) (lf 136904835899593) (lf 136904835899593)) (lf 3162439)) (node (node (lf 972878685320429704) (lf 12482773050) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 57729259987013) (lf 122609640030244) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528305913909) (lf 7748461271151486107698) (lf 66528305913909) (lf 66528305913909)) (lf 878287698908119056)) (node (node (lf 1466531) (lf 94563637657644) (lf 1466531) (lf 1466531)) (node (lf 12544308438262711230546) (lf 118753161936959) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9445854497302006923448) (lf 1044953867785797692) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 1135014320159031342)) (node (node (lf 133603213615283) (lf 100063074844726) (lf 133603213615283) (lf 133603213615283)) (node (lf 778319) (lf 801715505026449416) (lf 778319) (lf 778319)) (lf 141304157634784) (lf 94567664025616)))) (node (node (node (node (lf 1597575) (lf 1008885487811166224) (lf 1597575) (lf 1597575)) (node (lf 16443154611) (lf 9298167921729048674362) (lf 16443154611) (lf 16443154611)) (node (lf 106994141370981130044981282) (lf 1044909887320457224) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375389)) (node (node (lf 18143082815497) (lf 9298140883638609985564) (lf 18143082815497) (lf 18143082815497)) (node (lf 1564735) (lf 860278797419986952) (lf 1564735) (lf 1564735)) (node (lf 1925293) (lf 1098979471933243428) (lf 1925293) (lf 1925293)) (lf 3318163)) (node (node (lf 10478164982626875817996) (lf 13422690376) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12175256455500754599946) (lf 1044957720237375526) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121147447) (lf 1098976173398655026) (lf 8121147447) (lf 8121147447)) (lf 1008913529384468508)) (node (node (lf 58827831894059) (lf 6863008549512073887796) (lf 58827831894059) (lf 58827831894059)) (node (lf 48934106603593) (lf 127558314950730) (lf 48934106603593) (lf 48934106603593)) (node (lf 68727329235005) (lf 1099005860212703300) (lf 68727329235005) (lf 68727329235005)) (lf 1008913531397734458))) (node (node (node (lf 9597689991) (lf 113260167282716) (lf 9597689991) (lf 9597689991)) (node (lf 9076653869361651925142) (lf 1135043453861691456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852597349) (lf 9002983960264349253640) (lf 7852597349) (lf 7852597349)) (lf 3244331)) (node (node (lf 12013756563) (lf 136350985551916) (lf 12013756563) (lf 12013756563)) (node (lf 614467) (lf 12818087948) (lf 614467) (lf 614467)) (node (lf 16040911023) (lf 972892974139195428) (lf 16040911023) (lf 16040911023)) (lf 3441009)) (node (node (lf 1564833) (lf 123159664394326) (lf 1564833) (lf 1564833)) (node (lf 1843401) (lf 1044940128856637490) (lf 1843401) (lf 1843401)) (node (lf 66528306077785) (lf 8560181064089500958776) (lf 66528306077785) (lf 66528306077785)) (lf 13825761358)) (node (node (lf 24741897609229) (lf 1135006070465888308) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711950553) (lf 1099005865245966440) (lf 16711950553) (lf 16711950553)) (node (lf 2105591) (lf 1044950569250947154) (lf 2105591) (lf 2105591)) (lf 1135020368882270286))) (node (node (node (lf 1188989885118226436) (lf 6862999529118679597084) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 94905178124558541550665754) (lf 1117005965339295822) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638257831) (lf 101159096745996) (lf 15638257831) (lf 15638257831)) (lf 3375425)) (node (node (lf 12282159251) (lf 12080513076) (lf 12282159251) (lf 12282159251)) (node (lf 118211393167559) (lf 134153237331980) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443662515) (lf 828755793951522858) (lf 16443662515) (lf 16443662515)) (lf 3375485)) (node (node (lf 1319069) (lf 7600869300864496861228) (lf 1319069) (lf 1319069)) (node (lf 1089988771729391762) (lf 14965882940) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303956283609) (lf 6174572604) (lf 141303956283609) (lf 141303956283609)) (lf 900814494413422636)) (node (node (lf 1425580) (lf 98963563380788) (lf 1425580) (lf 1425580)) (node (lf 68725718605909) (lf 972852292208590856) (lf 68725718605909) (lf 68725718605909)) (lf 8658067569) (lf 1117012567442522202))) (node (node (node (lf 9887652997285959254020) (lf 1008892084880932892) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 68723570860085) (lf 8265123247394833252438) (lf 68723570860085) (lf 68723570860085)) (node (lf 1117020816129425608) (lf 972870983906312228) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3457359)) (node (node (lf 6107389979) (lf 117660227125306) (lf 6107389979) (lf 6107389979)) (node (lf 57729259986953) (lf 127556167467044) (lf 57729259986953) (lf 57729259986953)) (node (lf 112434676557187077582389300) (lf 97861098766386) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 878304191582781456)) (node (node (lf 10773348927598900822020) (lf 7600959372857044434988) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48934106587159) (lf 14966030404) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389615675) (lf 1099005860212703292) (lf 8389615675) (lf 8389615675)) (lf 963877534721294388)) (node (node (lf 8929043885775664726162) (lf 1008906378532257846) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827023) (lf 8560090965708674318344) (lf 1827023) (lf 1827023)) (lf 3219847) (lf 109960827043856))))) (node (node (node (node (node (lf 155653) (lf 9664593936) (lf 155653) (lf 155653)) (node (lf 31339638579237) (lf 102260219052090) (lf 31339638579237) (lf 31339638579237)) (node (lf 106390194929471084095537184) (lf 828737103193374728) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3211529)) (node (node (lf 5301985295) (lf 9150485866255372320796) (lf 5301985295) (lf 5301985295)) (node (lf 68723839311925) (lf 1117015860944175200) (lf 68723839311925) (lf 68723839311925)) (node (lf 7449960491) (lf 97861098684452) (lf 7449960491) (lf 7449960491)) (lf 3424597)) (node (node (lf 12550627475) (lf 13825065024) (lf 12550627475) (lf 12550627475)) (node (lf 14564270279) (lf 122606687060006) (lf 14564270279) (lf 14564270279)) (node (lf 139104933028069) (lf 945853783786160178) (lf 139104933028069) (lf 139104933028069)) (lf 981891930814890000)) (node (node (lf 10847144907794593103878) (lf 9298059827641410191404) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 103367511432038939215052822) (lf 122608834658374) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599019) (lf 118753161986116) (lf 16980599019) (lf 16980599019)) (lf 900827140072210486))) (node (node (node (lf 872488965) (lf 1116971880478834704) (lf 872488965) (lf 872488965)) (node (lf 31339772796951) (lf 119852807913536) (lf 31339772796951) (lf 31339772796951)) (node (lf 1876131) (lf 74772965261320) (lf 1876131) (lf 1876131)) (lf 3440927)) (node (node (lf 1319057) (lf 9298275991627431346204) (lf 1319057) (lf 1319057)) (node (lf 1564859) (lf 122604673794056) (lf 1564859) (lf 1564859)) (node (lf 138554170441900) (lf 134148203708452) (lf 138554170441900) (lf 138554170441900)) (lf 3490145)) (node (node (lf 270363) (lf 123159127523406) (lf 270363) (lf 270363)) (node (lf 12322848423038629232654) (lf 1044940128319766570) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16712130743) (lf 101161244262456) (lf 16712130743) (lf 16712130743)) (lf 11678277678)) (node (node (lf 96218878664843) (lf 7379535397975390371892) (lf 96218878664843) (lf 96218878664843)) (node (lf 53332287332425) (lf 1044957723190165586) (lf 53332287332425) (lf 53332287332425)) (node (lf 14020102025498824769596) (lf 9002983994349209714758) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 963880284506996808))) (node (node (node (lf 13355835527) (lf 10469900316) (lf 13355835527) (lf 13355835527)) (node (lf 66524279136309) (lf 109958679658568) (lf 66524279136309) (lf 66524279136309)) (node (lf 6778560549) (lf 4026826764) (lf 6778560549) (lf 6778560549)) (lf 3326259)) (node (node (lf 1286277) (lf 123156980039726) (lf 1286277) (lf 1286277)) (node (lf 11953940565910847266882) (lf 14965768204) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 202318730371182) (lf 1098997064119549988) (lf 202318730371182) (lf 202318730371182)) (lf 3277173)) (node (node (lf 1826971) (lf 14630649946) (lf 1826971) (lf 1826971)) (node (lf 1728595) (lf 122607895085112) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950943320) (lf 8560235107285029503032) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 14362894422)) (node (node (lf 25841409253391) (lf 8265042163909842763828) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133398278171) (lf 74770817318920) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056431) (lf 9003056061838852423768) (lf 2056431) (lf 2056431)) (lf 123158389325908))) (node (node (node (lf 900799099506311300) (lf 810733702350274588) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 855786745484361882) (lf 1135024762163740756) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15503777959) (lf 127550328635404) (lf 15503777959) (lf 15503777959)) (lf 3522881)) (node (node (lf 1237129) (lf 109963377180726) (lf 1237129) (lf 1237129)) (node (lf 8486466157489772093634) (lf 12818284580) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16309182643) (lf 972870983906525226) (lf 16309182643) (lf 16309182643)) (lf 3539325)) (node (node (lf 15100813457) (lf 9297969755648862617644) (lf 15100813457) (lf 15100813457)) (node (lf 51132995625029) (lf 14966030396) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956185305) (lf 1044943972181000252) (lf 141303956185305) (lf 141303956185305)) (lf 1008913530458210348)) (node (node (lf 32439284441139) (lf 8265123228703135580212) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725987057693) (lf 6789167505832317108232) (lf 68725987057693) (lf 68725987057693)) (lf 8658034753) (lf 136352529055856)))) (node (node (node (node (lf 1106053) (lf 8264916043329066860560) (lf 1106053) (lf 1106053)) (node (lf 64324987412517) (lf 1135009369000771642) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101272225) (lf 8560117987306438590472) (lf 15101272225) (lf 15101272225)) (lf 3244301)) (node (node (lf 11745222795) (lf 1008892084881096732) (lf 11745222795) (lf 11745222795)) (node (lf 33538661785629) (lf 12818571332) (lf 33538661785629) (lf 33538661785629)) (node (lf 13355992209000575352874) (lf 1098976173398310948) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3490135)) (node (node (lf 14698373275) (lf 917568) (lf 14698373275) (lf 14698373275)) (node (lf 128106595147913) (lf 945860936248999974) (lf 128106595147913) (lf 128106595147913)) (node (lf 9298276040563618513076) (lf 1098976173398458418) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 13087506460)) (node (node (lf 127005875298439) (lf 1135001672419541036) (lf 127005875298439) (lf 127005875298439)) (node (lf 9076798002144061571270) (lf 1044943978019749958) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315707) (lf 1044950569250865220) (lf 16846315707) (lf 16846315707)) (lf 107214598438966))) (node (node (node (lf 4630618117) (lf 94568469331996) (lf 4630618117) (lf 4630618117)) (node (lf 65424633258023) (lf 1008923970718318656) (lf 65424633258023) (lf 65424633258023)) (node (lf 1892515) (lf 891787499184635912) (lf 1892515) (lf 1892515)) (lf 3195173)) (node (node (lf 5570453523) (lf 11543248940) (lf 5570453523) (lf 5570453523)) (node (lf 11806492703664705601592) (lf 122604673908744) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7584211023) (lf 6174572580) (lf 7584211023) (lf 7584211023)) (lf 3309923)) (node (node (lf 221199) (lf 14362001492) (lf 221199) (lf 221199)) (node (lf 13893165199) (lf 105015306387506) (lf 13893165199) (lf 13893165199)) (node (lf 16577781943) (lf 945857082321043512) (lf 16577781943) (lf 16577781943)) (lf 13087719478)) (node (node (lf 6862972516324592599178) (lf 9297996781644673400884) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12691792317210438565960) (lf 1044953873624399960) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1056887) (lf 115454895603786) (lf 1056887) (lf 1056887)) (lf 1117002671837872200))) (node (node (node (lf 7305658333200028598407) (lf 6862963500321660567580) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416639157) (lf 8265123239698251857992) (lf 12416639157) (lf 12416639157)) (node (lf 1892455) (lf 127550328438796) (lf 1892455) (lf 1892455)) (lf 3424567)) (node (node (lf 1237015) (lf 12080119860) (lf 1237015) (lf 1237015)) (node (lf 11953940565910645915652) (lf 115461539381260) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852679251) (lf 7969822193439333613606) (lf 7852679251) (lf 7852679251)) (lf 3408249)) (node (node (lf 8191210140627507527822) (lf 16643981424) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 63228026183699) (lf 1044957721445335096) (lf 63228026183699) (lf 63228026183699)) (node (lf 113643749955257345633878072) (lf 9002983986652628320312) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 15033983072)) (node (node (lf 16040452267) (lf 8043708256622689763380) (lf 16040452267) (lf 16040452267)) (node (lf 137453853434066) (lf 1044909887320064008) (lf 137453853434066) (lf 137453853434066)) (lf 2023647) (lf 981902379597906006))) (node (node (node (lf 5033517067) (lf 8043618171436002656284) (lf 5033517067) (lf 5033517067)) (node (lf 9224227823600260169882) (lf 1135026961187029076) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282160193960349040712) (lf 127550328700940) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3260741)) (node (node (lf 1515657) (lf 12214730806) (lf 1515657) (lf 1515657)) (node (lf 8486466157489704943750) (lf 108864469516324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727597867093) (lf 828760191998033970) (lf 68727597867093) (lf 68727597867093)) (lf 3506559)) (node (node (lf 417827) (lf 8043618180232095678508) (lf 417827) (lf 417827)) (node (lf 64327672078421) (lf 14965882948) (lf 64327672078421) (lf 64327672078421)) (node (lf 9445854497302812360888) (lf 115454895603772) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 963877534318641198)) (node (node (lf 102816619602099) (lf 9298167918430513791028) (lf 102816619602099) (lf 102816619602099)) (node (lf 794719) (lf 8560054936911655288840) (lf 794719) (lf 794719)) (lf 17249050873) (lf 6641530507245635469328)))) (node (node (node (node (lf 1138823) (lf 810727103401459728) (lf 1138823) (lf 1138823)) (node (lf 64325524299813) (lf 1008908577555513402) (lf 64325524299813) (lf 64325524299813)) (node (lf 876647) (lf 945830694041911304) (lf 876647) (lf 876647)) (lf 3457297)) (node (node (lf 13892968591) (lf 8043744272225569259548) (lf 13892968591) (lf 13892968591)) (node (lf 95507501207548606221221916) (lf 105012487356424) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16040943787) (lf 972878680487821348) (lf 16040943787) (lf 16040943787)) (lf 3391835)) (node (node (lf 51129505521677) (lf 13422461000) (lf 51129505521677) (lf 51129505521677)) (node (lf 128107668906121) (lf 105014501277734) (lf 128107668906121) (lf 128107668906121)) (node (lf 1135043461982748852) (lf 9002956961756329164850) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 107212853379100)) (node (node (lf 1035927981061849222) (lf 9298167914032467279916) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9076798001593970114710) (lf 122609640030282) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 1098997064119550020) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 107214866645050))) (node (node (node (lf 2617319431) (lf 102265050841116) (lf 2617319431) (lf 2617319431)) (node (lf 135801968418983) (lf 1135030259721961536) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990819) (lf 9002956938666584981512) (lf 1990819) (lf 1990819)) (lf 3326245)) (node (node (lf 1728659) (lf 117659287601196) (lf 1728659) (lf 1728659)) (node (lf 1597507) (lf 1044940126038065160) (lf 1597507) (lf 1597507)) (node (lf 16040943823) (lf 1044943972181000228) (lf 16040943823) (lf 16040943823)) (lf 3506539)) (node (node (lf 1319067) (lf 16643981396) (lf 1319067) (lf 1319067)) (node (lf 1695889) (lf 972882534818578482) (lf 1695889) (lf 1695889)) (node (lf 66528440295513) (lf 1098979471933341752) (lf 66528440295513) (lf 66528440295513)) (lf 1597504)) (node (node (lf 8633913991695749628042) (lf 963869282075672628) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14564384969) (lf 127558314950748) (lf 14564384969) (lf 14564384969)) (node (lf 974959) (lf 972892974407680082) (lf 974959) (lf 974959)) (lf 981897981551394894))) (node (node (node (lf 9740205138888510980100) (lf 8043555121041219354652) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 136351858475188) (lf 963883575726997582) (lf 136351858475188) (lf 136351858475188)) (node (lf 16040927463) (lf 97860561813516) (lf 16040927463) (lf 16040927463)) (lf 3440955)) (node (node (lf 1237127) (lf 117659824472116) (lf 1237127) (lf 1237127)) (node (lf 47834057990151) (lf 14966030348) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577896691) (lf 801734196187250730) (lf 16577896691) (lf 16577896691)) (lf 3539321)) (node (node (lf 4362346513) (lf 6862999537914772619308) (lf 4362346513) (lf 4362346513)) (node (lf 133605092909203) (lf 14965833788) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905775456473) (lf 108856349327420) (lf 136905775456473) (lf 136905775456473)) (lf 16644595832)) (node (node (lf 96218744414351) (lf 963869282075836468) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332555817045) (lf 74770817515528) (lf 53332555817045) (lf 53332555817045)) (lf 9445859000902036996286) (lf 1135024766928781398))) (node (node (node (lf 80999653353768227677749252) (lf 900805692213428252) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 68723839311931) (lf 136347495825492) (lf 68723839311931) (lf 68723839311931)) (node (lf 1117020816129425608) (lf 1044953867785797644) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3162443)) (node (node (lf 1269787) (lf 109963645616186) (lf 1269787) (lf 1269787)) (node (lf 40136939708425) (lf 118760074313764) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727329300533) (lf 7969822200036403380274) (lf 68727329300533) (lf 68727329300533)) (lf 13087408144)) (node (node (lf 10773132750418740527108) (lf 981879282807078956) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12544308438262711230532) (lf 118760074313796) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9445854496202495295672) (lf 1098997064119550012) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 878304193998700596)) (node (node (lf 133603213631667) (lf 1135007169977516086) (lf 133603213631667) (lf 133603213631667)) (node (lf 1843423) (lf 7305712368694143107080) (lf 1843423) (lf 1843423)) (lf 3162371) (lf 98965710602256)))) (node (node (node (node (lf 1204363) (lf 900799095949033488) (lf 1204363) (lf 1204363)) (node (lf 16443187381) (lf 9298276008120105762874) (lf 16443187381) (lf 16443187381)) (node (lf 1892581) (lf 1098953083654209544) (lf 1892581) (lf 1892581)) (lf 3391773)) (node (node (lf 1224996691971784716) (lf 1008892085954936860) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 532543) (lf 860280996443275272) (lf 532543) (lf 532543)) (node (lf 2072805) (lf 4563894308) (lf 2072805) (lf 2072805)) (lf 3375457)) (node (node (lf 10478164998020239958042) (lf 136352864600136) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12175328513094792527882) (lf 1098983323579875366) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986667575) (lf 9003056040948131495986) (lf 7986667575) (lf 7986667575)) (lf 107212853608476)) (node (node (lf 90067113590792198824411146) (lf 7896026217641687826484) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 66526426882133) (lf 134155384815690) (lf 66526426882133) (lf 66526426882133)) (node (lf 14020102025499227619420) (lf 7969939304621831503942) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 107214866874426))) (node (node (node (lf 10134560903) (lf 10469670940) (lf 10134560903) (lf 10134560903)) (node (lf 9076653869361651826838) (lf 8043708267617806041160) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047258181) (lf 1044909887320719368) (lf 7047258181) (lf 7047258181)) (lf 3522863)) (node (node (lf 14161240211) (lf 138550008840236) (lf 14161240211) (lf 14161240211)) (node (lf 680003) (lf 14965571596) (lf 680003) (lf 680003)) (node (lf 16040714415) (lf 115454895603748) (lf 16040714415) (lf 16040714415)) (lf 3457393)) (node (node (lf 1826977) (lf 14362214486) (lf 1826977) (lf 1826977)) (node (lf 1646737) (lf 1044957721042681906) (lf 1646737) (lf 1646737)) (node (lf 66528306077753) (lf 9002902921859335503928) (lf 66528306077753) (lf 66528306077753)) (lf 13826023502)) (node (node (lf 33538124898317) (lf 7600959377255090946100) (lf 33538124898317) (lf 33538124898317)) (node (lf 16711885001) (lf 1099005867393450088) (lf 16711885001) (lf 16711885001)) (node (lf 2105583) (lf 1098993765584699474) (lf 2105583) (lf 2105583)) (lf 117658683621460))) (node (node (node (lf 9731907719) (lf 810733699129049116) (lf 9731907719) (lf 9731907719)) (node (lf 94905178124558541550600218) (lf 1135020364117213262) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040911047) (lf 101159633616908) (lf 16040911047) (lf 16040911047)) (lf 3408193)) (node (node (lf 14429642899) (lf 136351522422836) (lf 14429642899) (lf 14429642899)) (node (lf 127008023060679) (lf 134155384815628) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577880275) (lf 828755794488393770) (lf 16577880275) (lf 16577880275)) (lf 3391869)) (node (node (lf 10805813393) (lf 810742496564248620) (lf 10805813393) (lf 10805813393)) (node (lf 1089990970752647314) (lf 122609640030268) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 141303956283577) (lf 127550328700988) (lf 141303956283577) (lf 141303956283577)) (lf 900827139401121836)) (node (node (lf 11678351504) (lf 1135006070466052148) (lf 11678351504) (lf 11678351504)) (node (lf 51133398294557) (lf 74772964999176) (lf 51133398294557) (lf 51133398294557)) (lf 8658067553) (lf 1135026965952036954))) (node (node (node (lf 3154255887) (lf 1116978477548437532) (lf 3154255887) (lf 3154255887)) (node (lf 33539064438813) (lf 981902374027870294) (lf 33539064438813) (lf 33539064438813)) (node (lf 136355080093896) (lf 93464662720548) (lf 136355080093896) (lf 136355080093896)) (lf 3490127)) (node (node (lf 10537361555) (lf 123157785346106) (lf 10537361555) (lf 10537361555)) (node (lf 57730333745221) (lf 860280998456541222) (lf 57730333745221) (lf 57730333745221)) (node (lf 112434528969722038816768052) (lf 972875381952970802) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 900827137522073616)) (node (node (lf 88255274414894044026257412) (lf 900814489111822380) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 65426781003847) (lf 127556167467076) (lf 65426781003847) (lf 65426781003847)) (node (lf 8255332443) (lf 972886377069330500) (lf 8255332443) (lf 8255332443)) (lf 981891933230809140)) (node (node (lf 8929061900174174208146) (lf 1135007169977679926) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1843297) (lf 9002812823478508863496) (lf 1843297) (lf 1843297)) (lf 3285391) (lf 113259361976336))))) (node (node (node (node (node (lf 155655) (lf 136349106503696) (lf 155655) (lf 155655)) (node (lf 64325255864371) (lf 981886979388473402) (lf 64325255864371) (lf 64325255864371)) (node (lf 12987084341976450695200) (lf 7748461248061741924360) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3293449)) (node (node (lf 9731956875) (lf 9298059818845317169180) (lf 9731956875) (lf 9731956875)) (node (lf 35738221912093) (lf 1135030259722092640) (lf 35738221912093) (lf 35738221912093)) (node (lf 8255266891) (lf 891810587452260388) (lf 8255266891) (lf 8255266891)) (lf 3359063)) (node (node (lf 14698111123) (lf 688192) (lf 14698111123) (lf 14698111123)) (node (lf 15638012103) (lf 105014501081126) (lf 15638012103) (lf 15638012103)) (node (lf 139104933028021) (lf 972875381953036338) (lf 139104933028021) (lf 139104933028021)) (lf 1008913528579162128)) (node (node (lf 10847144912192639614982) (lf 963864884029325356) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119311441748167) (lf 1004418178912763974) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599003) (lf 6174621764) (lf 16980599003) (lf 16980599003)) (lf 927848737836482614))) (node (node (node (lf 2483101701) (lf 1134986279256752144) (lf 2483101701) (lf 2483101701)) (node (lf 65424767508531) (lf 123151745450048) (lf 65424767508531) (lf 65424767508531)) (node (lf 1925351) (lf 1044909887320522760) (lf 1925351) (lf 1925351)) (lf 3490079)) (node (node (lf 1204243) (lf 98967589650476) (lf 1204243) (lf 1204243)) (node (lf 1564855) (lf 105012487815176) (lf 1564855) (lf 1564855)) (node (lf 1957999) (lf 108856349327396) (lf 1957999) (lf 1957999)) (lf 3514795)) (node (node (lf 270359) (lf 13825343566) (lf 270359) (lf 270359)) (node (lf 12322920488879339945998) (lf 860288695843356722) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880279) (lf 1044936275599523896) (lf 16577880279) (lf 16577880279)) (lf 13087653934)) (node (node (lf 129204361732267) (lf 837768492375031860) (lf 129204361732267) (lf 129204361732267)) (node (lf 66526963769429) (lf 1099000918718709842) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980599029) (lf 1044943972181180486) (lf 16980599029) (lf 16980599029)) (lf 981894683016511560))) (node (node (node (lf 11208417415) (lf 136349911810076) (lf 11208417415) (lf 11208417415)) (node (lf 66524816023607) (lf 1117002666804412488) (lf 66524816023607) (lf 66524816023607)) (node (lf 1908965) (lf 4563697676) (lf 1908965) (lf 1908965)) (lf 3375413)) (node (node (lf 1482909) (lf 138550143057966) (lf 1482909) (lf 1482909)) (node (lf 11953868501719538221060) (lf 12818350092) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1657395039200723048) (lf 127550328897572) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3309941)) (node (node (lf 1237135) (lf 15033303136) (lf 1237135) (lf 1237135)) (node (lf 50033618231379) (lf 972882535221231672) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445950812216) (lf 9002956965054864048184) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 14631067738)) (node (node (lf 61026049810471) (lf 900818889037381684) (lf 61026049810471) (lf 61026049810471)) (node (lf 104575551798932480008470554) (lf 74771354189832) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056415) (lf 1099005860212703324) (lf 2056415) (lf 2056415)) (lf 13087146068))) (node (node (node (lf 1812045835) (lf 9297969746852769595420) (lf 1812045835) (lf 1812045835)) (node (lf 1126004372998078634) (lf 1008926169741606996) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9076870068535266164902) (lf 134148203708428) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3547567)) (node (node (lf 1515671) (lf 12214501430) (lf 1515671) (lf 1515671)) (node (lf 7896134315035445444742) (lf 14965768228) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9224480056519836713138) (lf 1044928579018194986) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3359103)) (node (node (lf 303139) (lf 7379517379178834346028) (lf 303139) (lf 303139)) (node (lf 64327672045651) (lf 127556167467068) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303956185273) (lf 1098987168514752572) (lf 141303956185273) (lf 141303956185273)) (lf 878301994572759086)) (node (node (lf 92484965266054652776169490) (lf 981883682330198068) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 68725718556701) (lf 765686707470549000) (lf 68725718556701) (lf 68725718556701)) (lf 8657969249) (lf 138551552344176)))) (node (node (node (node (lf 1138821) (lf 810727102059282448) (lf 1138821) (lf 1138821)) (node (lf 33538930286629) (lf 900822185693216826) (lf 33538930286629) (lf 33538930286629)) (node (lf 1153045214564909216) (lf 9002839845076273135624) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3293453)) (node (node (lf 13892706443) (lf 85769423847452) (lf 13892706443) (lf 13892706443)) (node (lf 68723570810925) (lf 14965882943) (lf 68723570810925) (lf 68723570810925)) (node (lf 1958123) (lf 101159096746020) (lf 1958123) (lf 1958123)) (lf 3277145)) (node (node (lf 8043618171440365453450) (lf 16643981376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15638143177) (lf 1004418176765280294) (lf 15638143177) (lf 15638143177)) (node (lf 1135043461982863540) (lf 8560181060790966075442) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 878304192388087836)) (node (node (lf 819750800901554310) (lf 8265123224305089069100) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8191327264458147414166) (lf 1044957722384859206) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846250203) (lf 1098993765584617540) (lf 16846250203) (lf 16846250203)) (lf 1135014320695902262))) (node (node (node (lf 4630814725) (lf 95667980976156) (lf 4630814725) (lf 4630814725)) (node (lf 93696104730989123407855638) (lf 1008926169741606976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990891) (lf 8560181037701221892104) (lf 1990891) (lf 1990891)) (lf 3227941)) (node (node (lf 1237139) (lf 109962706092076) (lf 1237139) (lf 1237139)) (node (lf 96718788228421268288241696) (lf 1004418174752014344) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584210991) (lf 127550328700964) (lf 7584210991) (lf 7584210991)) (lf 3342691)) (node (node (lf 188431) (lf 14630469716) (lf 188431) (lf 188431)) (node (lf 1071978770998018190) (lf 891817741525762098) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577650871) (lf 972878680487919672) (lf 16577650871) (lf 16577650871)) (lf 12483584058)) (node (node (lf 8633913991695816810658) (lf 900818886352961588) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 136904298930391) (lf 1044957723592818776) (lf 136904298930391) (lf 136904298930391)) (node (lf 1056879) (lf 1044953867785797706) (lf 1056879) (lf 1056879)) (lf 1135017070347386952))) (node (node (node (lf 1122313) (lf 774704902110019612) (lf 1122313) (lf 1122313)) (node (lf 136901614297269) (lf 9150593976835685220424) (lf 136901614297269) (lf 136901614297269)) (node (lf 7047274567) (lf 828755793682972684) (lf 7047274567) (lf 7047274567)) (lf 3277113)) (node (node (lf 5838659603) (lf 109963242962996) (lf 5838659603) (lf 5838659603)) (node (lf 1630279) (lf 122609640030220) (lf 1630279) (lf 1630279)) (node (lf 7852679219) (lf 8560118003799113007142) (lf 7852679219) (lf 7852679219)) (lf 3424633)) (node (node (lf 2214830097) (lf 16912449648) (lf 2214830097) (lf 2214830097)) (node (lf 102158438020456222141603906) (lf 1098983324787834936) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905775554793) (lf 1044936275599786040) (lf 136905775554793) (lf 136905775554793)) (lf 1335408)) (node (node (lf 11745419407) (lf 8265069185507607035956) (lf 11745419407) (lf 11745419407)) (node (lf 122060489244826) (lf 765686706262540296) (lf 122060489244826) (lf 122060489244826)) (lf 2023615) (lf 1008923977362178134))) (node (node (node (lf 11476885643) (lf 8264979100320919928860) (lf 11476885643) (lf 11476885643)) (node (lf 35738222026805) (lf 123152819290196) (lf 35738222026805) (lf 35738222026805)) (node (lf 13282196222757368004680) (lf 1044943972181000204) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3293509)) (node (node (lf 1777801) (lf 136351656640566) (lf 1777801) (lf 1777801)) (node (lf 1646665) (lf 14965882916) (lf 1646665) (lf 1646665)) (node (lf 68727597867061) (lf 828760192534904882) (lf 68727597867061) (lf 68727597867061)) (lf 3539327)) (node (node (lf 1368227) (lf 8264979109117012951084) (lf 1368227) (lf 1368227)) (node (lf 64327403610181) (lf 115461539381316) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445854497302812229816) (lf 1044950569250865212) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 981891932828155950)) (node (node (lf 133602945179827) (lf 1135006070466281524) (lf 133602945179827) (lf 133602945179827)) (node (lf 778331) (lf 6789203534629336137736) (lf 778331) (lf 778331)) (lf 17249050849) (lf 702640712344371216)))) (node (node (node (node (lf 1204359) (lf 810727105280507920) (lf 1204359) (lf 1204359)) (node (lf 11363716799950966136882) (lf 1135009369000935482) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 942187) (lf 972852292208787464) (lf 942187) (lf 942187)) (lf 3490065)) (node (node (lf 1187857) (lf 8265123215508996046876) (lf 1187857) (lf 1187857)) (node (lf 95509714830349899919687724) (lf 122604673400840) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 2072811) (lf 101161244229668) (lf 2072811) (lf 2072811)) (lf 3490139)) (node (node (lf 51131384569869) (lf 117661166649416) (lf 51131384569869) (lf 51131384569869)) (node (lf 1044953874296258696) (lf 122606687322150) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2023543) (lf 972875382221635634) (lf 2023543) (lf 2023543)) (lf 963877533110681628)) (node (node (lf 8486322024707295297670) (lf 6715425586424339398702) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1777753) (lf 122610042732618) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 127550328897604) (lf 2072701) (lf 2072701)) (lf 963877535123947578))) (node (node (node (lf 4764803079) (lf 10469507100) (lf 4764803079) (lf 4764803079)) (node (lf 7010591510958326464662) (lf 136347495825472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8929278100447367282850) (lf 972852292477452296) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407)) (node (node (lf 12013723795) (lf 123156845821996) (lf 12013723795) (lf 12013723795)) (node (lf 565315) (lf 1044957718224109576) (lf 565315) (lf 565315)) (node (lf 16040943791) (lf 1098987168514752548) (lf 16040943791) (lf 16040943791)) (lf 3285391)) (node (node (lf 1319063) (lf 16912449620) (lf 1319063) (lf 1319063)) (node (lf 15101190345) (lf 105015306584114) (lf 15101190345) (lf 15101190345)) (node (lf 66528440295481) (lf 7969885253729721565240) (lf 66528440295481) (lf 66528440295481)) (lf 13423108168)) (node (node (lf 1417261) (lf 1008905279020466228) (lf 1417261) (lf 1417261)) (node (lf 16711885015) (lf 134148203970623) (lf 16711885015) (lf 16711885015)) (node (lf 115457138689183988937637950) (lf 8560262143176444936274) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 1008919579315667022))) (node (node (node (lf 9740205138888510980100) (lf 8264916049926136627228) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1531963) (lf 981897974504915022) (lf 1531963) (lf 1531963)) (node (lf 16577798375) (lf 972875381952888844) (lf 16577798375) (lf 16577798375)) (lf 3277117)) (node (node (lf 1499287) (lf 119858847760436) (lf 1499287) (lf 1499287)) (node (lf 98531217785703672605851654) (lf 127556167467020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846332147) (lf 7969795174040592597034) (lf 16846332147) (lf 16846332147)) (lf 3187075)) (node (node (lf 6509830161) (lf 810742495222071340) (lf 6509830161) (lf 6509830161)) (node (lf 1089990970954113218) (lf 108864469516348) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775456441) (lf 115454224400444) (lf 136905775456441) (lf 136905775456441)) (lf 16912769148)) (node (node (lf 8781505959233624260750) (lf 981883680853753908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725987057755) (lf 74771354386440) (lf 68725987057755) (lf 68725987057755)) (lf 2105473) (lf 1008926176385433690))) (node (node (node (lf 9887580933094851559428) (lf 85767544635420) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33539064504365) (lf 138546787516500) (lf 33539064504365) (lf 33539064504365)) (node (lf 136355080093924) (lf 127550328897548) (lf 136355080093924) (lf 136355080093924)) (lf 3359055)) (node (node (lf 3959660571) (lf 113262180548666) (lf 3959660571) (lf 3959660571)) (node (lf 57730333745223) (lf 12818546724) (lf 57730333745223) (lf 57730333745223)) (node (lf 68727329169461) (lf 8560118010396182773810) (lf 68727329169461) (lf 68727329169461)) (lf 878297594512916496)) (node (node (lf 10773348927599370608674) (lf 1008900880973955116) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1761367) (lf 118753631862852) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 127550328897596) (lf 2056315) (lf 2056315)) (lf 900827139937992756)) (node (node (lf 6863008549520194945170) (lf 900819986669961270) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1827035) (lf 7969795155348894924808) (lf 1827035) (lf 1827035)) (lf 3187075) (lf 100065222246416)))) (node (node (node (node (lf 1597579) (lf 927820693713305616) (lf 1597579) (lf 1597579)) (node (lf 134152768102578) (lf 109956800512064) (lf 134152768102578) (lf 134152768102578)) (node (lf 1925349) (lf 891787497708224520) (lf 1925349) (lf 1925349)) (lf 3490077)) (node (node (lf 1224996691971784712) (lf 9150593952646429409308) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 516155) (lf 860285394489851912) (lf 516155) (lf 516155)) (node (lf 16980418733) (lf 118753161871396) (lf 16980418733) (lf 16980418733)) (lf 3408225)) (node (node (lf 10478164998020038606860) (lf 138551887888456) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12175328519691862294538) (lf 1099000915765919782) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16712130803) (lf 101159633649720) (lf 16712130803) (lf 16712130803)) (lf 1135014318951071772)) (node (node (lf 90068884478223274941366282) (lf 819754095744565300) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53332287348809) (lf 972892981051457618) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020102025499227619388) (lf 945864779573641286) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 1135014320964337722))) (node (node (node (lf 11208302727) (lf 117658213859356) (lf 11208302727) (lf 11208302727)) (node (lf 9076653868811560468630) (lf 963880277192114248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047258149) (lf 1098953083654471688) (lf 7047258149) (lf 7047258149)) (lf 3162419)) (node (node (lf 14161436819) (lf 98967723868206) (lf 14161436819) (lf 14161436819)) (node (lf 1630403) (lf 122606686879756) (lf 1630403) (lf 1630403)) (node (lf 1076488969238724782) (lf 1098993765584617508) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3482023)) (node (node (lf 1269911) (lf 136353804124246) (lf 1269911) (lf 1269911)) (node (lf 1843345) (lf 1098983324385181746) (lf 1843345) (lf 1843345)) (node (lf 66528305946681) (lf 972878680487968824) (lf 66528305946681) (lf 66528305946681)) (lf 1335380)) (node (node (lf 33538124849165) (lf 900818887158333492) (lf 33538124849165) (lf 33538124849165)) (node (lf 1117015867454570696) (lf 74769206706184) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2105567) (lf 9003056058540317540434) (lf 2105567) (lf 2105567)) (lf 117660831105108))) (node (node (node (lf 13490004103) (lf 7379508363183486566428) (lf 13490004103) (lf 13490004103)) (node (lf 102816351084699) (lf 8265123242996786741326) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911015) (lf 972878680487821324) (lf 16040911015) (lf 16040911015)) (lf 3440961)) (node (node (lf 12282159239) (lf 138550545711156) (lf 12282159239) (lf 12282159239)) (node (lf 118210990497927) (lf 105014500835364) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577880243) (lf 93464662868010) (lf 16577880243) (lf 16577880243)) (lf 3416479)) (node (node (lf 15100813469) (lf 7896017206044386557996) (lf 15100813469) (lf 15100813469)) (node (lf 51133264076883) (lf 118760074313788) (lf 51133264076883) (lf 51133264076883)) (node (lf 136905641238745) (lf 134148203774012) (lf 136905641238745) (lf 136905641238745)) (lf 963877534184423468)) (node (node (lf 1425552) (lf 8043744285419708792884) (lf 1425552) (lf 1425552)) (node (lf 68725718605853) (lf 1044909887320260616) (lf 68725718605853) (lf 68725718605853)) (lf 8658067521) (lf 123158389456992))) (node (node (node (lf 5301739535) (lf 1134992876326354972) (lf 5301739535) (lf 5301739535)) (node (lf 68723570860061) (lf 1008926170815397978) (lf 68723570860061) (lf 68723570860061)) (node (lf 136355080077512) (lf 1044928579017981988) (lf 136355080077512) (lf 136355080077512)) (lf 3539279)) (node (node (lf 10537361547) (lf 12483166266) (lf 10537361547) (lf 10537361547)) (node (lf 48933166948361) (lf 860285396503117862) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104933028083) (lf 97862709379122) (lf 139104933028083) (lf 139104933028083)) (lf 927848735286345744)) (node (node (lf 1368103) (lf 8265042159511796252716) (lf 1368103) (lf 1368103)) (node (lf 47834326425623) (lf 127558314950724) (lf 47834326425623) (lf 47834326425623)) (node (lf 8255266907) (lf 108857825738820) (lf 8255266907) (lf 8255266907)) (lf 1008913530995081268)) (node (node (lf 8929061901273685835922) (lf 1116992771199991862) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555800609) (lf 828737102253850632) (lf 53332555800609) (lf 53332555800609)) (lf 3293443) (lf 9664364560))))) (node (node (node (node (node (lf 155659) (lf 138548129792016) (lf 155659) (lf 155659)) (node (lf 33538661834789) (lf 1008908577555349562) (lf 33538661834789) (lf 33538661834789)) (node (lf 12987084341976450662432) (lf 7969822176946659196936) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3326217)) (node (node (lf 9731956871) (lf 927827290783072284) (lf 9731956871) (lf 9731956871)) (node (lf 68723839311917) (lf 9298276029010826690656) (lf 68723839311917) (lf 68723839311917)) (node (lf 8255266859) (lf 972875381952888868) (lf 8255266859) (lf 8255266859)) (lf 3408215)) (node (node (lf 12550627467) (lf 14362001472) (lf 12550627467) (lf 12550627467)) (node (lf 13490512009) (lf 891817740720455718) (lf 13490512009) (lf 13490512009)) (node (lf 136905641205941) (lf 97862709444658) (lf 136905641205941) (lf 136905641205941)) (lf 1135014318145765392)) (node (node (lf 100617059360903) (lf 981879282807242796) (lf 100617059360903) (lf 100617059360903)) (node (lf 119311441649815) (lf 1004421477447696454) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980598971) (lf 972892974139195460) (lf 16980598971) (lf 16980598971)) (lf 107214598209590))) (node (node (node (lf 4630585349) (lf 8265123208911926280208) (lf 4630585349) (lf 4630585349)) (node (lf 31339772698647) (lf 136347495596096) (lf 31339772698647) (lf 31339772698647)) (node (lf 1990887) (lf 1098953083654275080) (lf 1990887) (lf 1990887)) (lf 3522847)) (node (node (lf 5570224147) (lf 100067101294636) (lf 5570224147) (lf 5570224147)) (node (lf 1564847) (lf 122604673859592) (lf 1564847) (lf 1564847)) (node (lf 7584211051) (lf 115454224400420) (lf 7584211051) (lf 7584211051)) (lf 3539297)) (node (node (lf 270351) (lf 136353267253326) (lf 270351) (lf 270351)) (node (lf 12322920488879339913230) (lf 105015306321970) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880247) (lf 1098979471933276216) (lf 16577880247) (lf 16577880247)) (lf 12080930868)) (node (node (lf 102815948431499) (lf 7896044232040197341236) (lf 102815948431499) (lf 102815948431499)) (node (lf 66526426865737) (lf 118760074346584) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249050869) (lf 1098987168514932806) (lf 17249050869) (lf 17249050869)) (lf 1008916280780783688))) (node (node (node (lf 13355901063) (lf 138548935098396) (lf 13355901063) (lf 13355901063)) (node (lf 66524816023605) (lf 1135017065582329928) (lf 66524816023605) (lf 66524816023605)) (node (lf 16443580645) (lf 118753161674764) (lf 16443580645) (lf 16443580645)) (lf 3424565)) (node (node (lf 1482885) (lf 100067638165556) (lf 1482885) (lf 1482885)) (node (lf 11953940559313576148996) (lf 14965833740) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 202318730371176) (lf 134148203970596) (lf 202318730371176) (lf 202318730371176)) (lf 3342709)) (node (node (lf 1564823) (lf 136354475212896) (lf 1564823) (lf 1564823)) (node (lf 63228026216531) (lf 1004421476508172344) (lf 63228026216531) (lf 63228026216531)) (node (lf 113643491687329514818043960) (lf 972878680756518968) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 14631329882)) (node (node (lf 11142328850567594852366) (lf 9298059832039456702516) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104576584825608357357961242) (lf 891787497707765768) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2056383) (lf 136352529055828))) (node (node (node (lf 2885787659) (lf 837755296893321244) (lf 2885787659) (lf 2885787659)) (node (lf 1126004372998078618) (lf 119854284357716) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1908841) (lf 108856349327372) (lf 1908841) (lf 1908841)) (lf 3178821)) (node (node (lf 1777815) (lf 117659958689846) (lf 1777815) (lf 1777815)) (node (lf 8486430125394151096454) (lf 12818350116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007157) (lf 8560181056392919564330) (lf 2007157) (lf 2007157)) (lf 3383707)) (node (node (lf 319523) (lf 837764092986343468) (lf 319523) (lf 319523)) (node (lf 64327135158341) (lf 108864469516356) (lf 64327135158341) (lf 64327135158341)) (node (lf 136904835801273) (lf 127550328750140) (lf 136904835801273) (lf 136904835801273)) (lf 878304193596047406)) (node (node (lf 92487031319406406334308386) (lf 9298140896832749518900) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12839492372788973043740) (lf 765686708007419912) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8657969217) (lf 1135043458626453624)))) (node (node (node (node (lf 1204357) (lf 7379508356586416799760) (lf 1204357) (lf 1204357)) (node (lf 64325524332597) (lf 9150485882748046737466) (lf 64325524332597) (lf 64325524332597)) (node (lf 876645) (lf 74771354583048) (lf 876645) (lf 876645)) (lf 3326221)) (node (node (lf 11745222791) (lf 1116978477548601372) (lf 11745222791) (lf 11745222791)) (node (lf 68723570810909) (lf 127558314950719) (lf 68723570810909) (lf 68723570810909)) (node (lf 2056427) (lf 101159633616932) (lf 2056427) (lf 2056427)) (lf 3342681)) (node (node (lf 1286173) (lf 16912449600) (lf 1286173) (lf 1286173)) (node (lf 14564270217) (lf 972882534013272102) (lf 14564270217) (lf 14564270217)) (node (lf 1117027414004498612) (lf 972875381953085490) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 900827138327379996)) (node (node (lf 1035927981531652258) (lf 1008900882047959084) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 9076798002144061571222) (lf 1098987173548294214) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846250171) (lf 118753430536260) (lf 16846250171) (lf 16846250171)) (lf 900827140340645946))) (node (node (node (lf 1122437) (lf 98966515908636) (lf 1122437) (lf 1122437)) (node (lf 101717107957927) (lf 119854284357696) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925315) (lf 9002902895471056437256) (lf 1925315) (lf 1925315)) (lf 3260709)) (node (node (lf 1269907) (lf 113261241024556) (lf 1269907) (lf 1269907)) (node (lf 11806492703664705601568) (lf 1004421473286946824) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449960527) (lf 134148203773988) (lf 7449960527) (lf 7449960527)) (lf 3211625)) (node (node (lf 778263) (lf 15033172052) (lf 778263) (lf 778263)) (node (lf 1695945) (lf 122607492481074) (lf 1695945) (lf 1695945)) (node (lf 2039929) (lf 101161244327992) (lf 2039929) (lf 2039929)) (lf 13087752250)) (node (node (lf 8633859947400709554314) (lf 927840484519837748) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15101272279) (lf 1098997069152944216) (lf 15101272279) (lf 15101272279)) (node (lf 1007735) (lf 134148203970634) (lf 1007735) (lf 1007735)) (lf 113262784577614))) (node (node (node (lf 40133315338247) (lf 7379472334386467536924) (lf 40133315338247) (lf 40133315338247)) (node (lf 16711622839) (lf 9298167929425630068808) (lf 16711622839) (lf 16711622839)) (node (lf 7047274535) (lf 93464662720524) (lf 7047274535) (lf 7047274535)) (lf 3359035)) (node (node (lf 5838921751) (lf 113261777895476) (lf 5838921751) (lf 5838921751)) (node (lf 47834058006599) (lf 118760074313740) (lf 47834058006599) (lf 47834058006599)) (node (lf 8255332435) (lf 91264028999718) (lf 8255332435) (lf 8255332435)) (lf 3449251)) (node (node (lf 4362346525) (lf 138555109113976) (lf 4362346525) (lf 4362346525)) (node (lf 102158438002440724053245970) (lf 1099000916973879352) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905775554777) (lf 1098979471933538360) (lf 136905775554777) (lf 136905775554777)) (lf 1597552)) (node (node (lf 16040452263) (lf 927840486801653812) (lf 16040452263) (lf 16040452263)) (node (lf 1126021967331868826) (lf 801715503818375176) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 1958111) (lf 117660831318102))) (node (node (node (lf 93468824289419) (lf 9150422815860589019164) (lf 93468824289419) (lf 93468824289419)) (node (lf 35738222026797) (lf 1117015860944044116) (lf 35738222026797) (lf 35738222026797)) (node (lf 136904835915977) (lf 115454895603724) (lf 136904835915977) (lf 136904835915977)) (lf 3342661)) (node (node (lf 1777849) (lf 138550679928886) (lf 1777849) (lf 1777849)) (node (lf 48933166964805) (lf 115461539381284) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528306045013) (lf 7305739413381651562546) (lf 66528306045013) (lf 66528306045013)) (lf 13086916643)) (node (node (lf 1400995) (lf 900814488306450476) (lf 1400995) (lf 1400995)) (node (lf 64327672045637) (lf 122609640030276) (lf 64327672045637) (lf 64327672045637)) (node (lf 9187586568371679461560) (lf 118753430536252) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 1008913530592428078)) (node (node (lf 102816485367955) (lf 1008906378532094006) (lf 102816485367955) (lf 102816485367955)) (node (lf 778327) (lf 801715504489578504) (lf 778327) (lf 778327)) (lf 17249018081) (lf 8264843985735028801552)))) (node (node (node (node (lf 1335431) (lf 9297969740255699828752) (lf 1335431) (lf 1335431)) (node (lf 12416622771) (lf 8265123232001670463546) (lf 12416622771) (lf 12416622771)) (node (lf 876579) (lf 74772965195784) (lf 876579) (lf 876579)) (lf 3522833)) (node (node (lf 9346855575561) (lf 981870488190664732) (lf 9346855575561) (lf 9346855575561)) (node (lf 95509714816837451367415836) (lf 105012487553032) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16980467885) (lf 1044936275599491108) (lf 16980467885) (lf 16980467885)) (lf 3277149)) (node (node (lf 10478020867438799962124) (lf 123158724870216) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 58829979639883) (lf 1044940128051331110) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121147479) (lf 9002983983354093436978) (lf 8121147479) (lf 8121147479)) (lf 981891931620196380)) (node (node (lf 32438747504683) (lf 9297969756748374245422) (lf 32438747504683) (lf 32438747504683)) (node (lf 53332287348821) (lf 14966030410) (lf 53332287348821) (lf 53332287348821)) (node (lf 70926889558077) (lf 134148203970628) (lf 70926889558077) (lf 70926889558077)) (lf 981891933633462330))) (node (node (node (lf 4765048839) (lf 109961632350236) (lf 4765048839) (lf 4765048839)) (node (lf 9076653869361651925158) (lf 138546787516480) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876069) (lf 8560262102494514708488) (lf 1876069) (lf 1876069)) (lf 3162411)) (node (node (lf 14161207443) (lf 11543642156) (lf 14161207443) (lf 14161207443)) (node (lf 581699) (lf 1099000913752653832) (lf 581699) (lf 581699)) (node (lf 16040911055) (lf 118753161986084) (lf 16040911055) (lf 16040911055)) (lf 3375473)) (node (node (lf 1319055) (lf 119861129461846) (lf 1319055) (lf 1319055)) (node (lf 15101190289) (lf 122607492628530) (lf 15101190289) (lf 15101190289)) (node (lf 70926621122665) (lf 891813887463702584) (lf 70926621122665) (lf 70926621122665)) (lf 13423370312)) (node (node (lf 33538124898341) (lf 98963563216948) (lf 33538124898341) (lf 33538124898341)) (node (lf 15101272265) (lf 134155384815708) (lf 15101272265) (lf 15101272265)) (node (lf 2105595) (lf 9002984000946279481426) (lf 2105595) (lf 2105595)) (lf 113262784806990))) (node (node (node (lf 1188989884648439812) (lf 9297933718055750565916) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 33539064487979) (lf 1008919572671791182) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638257863) (lf 1098976173398310924) (lf 15638257863) (lf 15638257863)) (lf 3350935)) (node (node (lf 1761431) (lf 123157382692916) (lf 1761431) (lf 1761431)) (node (lf 98531217821732469624815622) (lf 127558314950668) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443662547) (lf 9002812842170206535722) (lf 16443662547) (lf 16443662547)) (lf 3219847)) (node (node (lf 6510092321) (lf 7379508371979579588652) (lf 6510092321) (lf 6510092321)) (node (lf 981902380672499858) (lf 122608834625596) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 141303956283625) (lf 118753161936956) (lf 141303956283625) (lf 141303956283625)) (lf 16913031292)) (node (node (lf 11745468561) (lf 1008905279020630068) (lf 11745468561) (lf 11745468561)) (node (lf 53332555816989) (lf 891787497707962376) (lf 53332555816989) (lf 53332555816989)) (lf 8658067577) (lf 119859854573658))) (node (node (node (lf 9887652990688889487364) (lf 981870486714056732) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33539064504349) (lf 1135043453861691476) (lf 33539064504349) (lf 33539064504349)) (node (lf 128108541542600) (lf 828755793682972708) (lf 128108541542600) (lf 128108541542600)) (lf 3440975)) (node (node (lf 6107144219) (lf 12482936890) (lf 6107144219) (lf 6107144219)) (node (lf 48933166964745) (lf 14966030372) (lf 48933166964745) (lf 48933166964745)) (node (lf 112434676557187077582389332) (lf 9002839868166017318962) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 878301992559493136)) (node (node (lf 10773348923200854310916) (lf 1135001672419377196) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48934106587207) (lf 122610042732612) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615707) (lf 134148203970620) (lf 8389615707) (lf 8389615707)) (lf 107214463991860)) (node (node (lf 8929061901273753084066) (lf 981884780365381686) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1827031) (lf 801715506637062152) (lf 1827031) (lf 1827031)) (lf 3195139) (lf 9664200720)))) (node (node (node (node (lf 1597587) (lf 981863889644453904) (lf 1597587) (lf 1597587)) (node (lf 1499191) (lf 1135017065582231616) (lf 1499191) (lf 1499191)) (node (lf 1990885) (lf 945830694041976840) (lf 1990885) (lf 1990885)) (lf 3522845)) (node (node (lf 1187983) (lf 9298167905236374257692) (lf 1187983) (lf 1187983)) (node (lf 516151) (lf 1004403881100640264) (lf 516151) (lf 516151)) (node (lf 1876141) (lf 6174507044) (lf 1876141) (lf 1876141)) (lf 3440993)) (node (node (lf 10478164998020239958028) (lf 13825114190) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 61028197556295) (lf 860285396771553322) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130791) (lf 945857082320977976) (lf 16712130791) (lf 16712130791)) (lf 11544059948)) (node (node (lf 90068884532266470469812234) (lf 9297978767246163886132) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 66526963769431) (lf 1004421478253002834) (lf 66526963769431) (lf 66526963769431)) (node (lf 114852675792889672658288700) (lf 8560235114981610897478) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 927851487487967304))) (node (node (node (lf 13355786375) (lf 119857237147676) (lf 13355786375) (lf 13355786375)) (node (lf 1515577) (lf 981894675970031688) (lf 1515577) (lf 1515577)) (node (lf 7852564549) (lf 9003056017858387312648) (lf 7852564549) (lf 7852564549)) (lf 3227955)) (node (node (lf 1286291) (lf 11677466670) (lf 1286291) (lf 1286291)) (node (lf 1728707) (lf 122607492284428) (lf 1728707) (lf 1728707)) (node (lf 1657395039200723048) (lf 118753430536228) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3506545)) (node (node (lf 1269903) (lf 138552827412566) (lf 1269903) (lf 1269903)) (node (lf 15101141137) (lf 105015708975160) (lf 15101141137) (lf 15101141137)) (node (lf 70926621024345) (lf 7969939296925250109496) (lf 70926621024345) (lf 70926621024345)) (lf 1597524)) (node (node (lf 1417387) (lf 7896107282434980642868) (lf 1417387) (lf 1417387)) (node (lf 51133398278219) (lf 765686706262343688) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105535) (lf 1044953867785830488) (lf 2105535) (lf 2105535)) (lf 119859854393428))) (node (node (node (lf 13490004101) (lf 810733700471226396) (lf 13490004101) (lf 13490004101)) (node (lf 138001260109979) (lf 981902372551442516) (lf 138001260109979) (lf 138001260109979)) (node (lf 16577781959) (lf 1044936275599491084) (lf 16577781959) (lf 16577781959)) (lf 3473729)) (node (node (lf 14429642887) (lf 102266795671606) (lf 14429642887) (lf 14429642887)) (node (lf 127008023109831) (lf 105015306240036) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846315731) (lf 1044928579018129450) (lf 16846315731) (lf 16846315731)) (lf 3441021)) (node (node (lf 1319057) (lf 8264952087519248678956) (lf 1319057) (lf 1319057)) (node (lf 48933972369477) (lf 122610042732604) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905641238713) (lf 972886377069330492) (lf 136905641238713) (lf 136905641238713)) (lf 981891932693938220)) (node (node (lf 1409168) (lf 8265105214304626065460) (lf 1409168) (lf 1409168)) (node (lf 68725987057749) (lf 1098953083654012936) (lf 68725987057749) (lf 68725987057749)) (lf 8658034801) (lf 1117015865977405536))) (node (node (node (lf 5301723147) (lf 8043681221830785957916) (lf 5301723147) (lf 5301723147)) (node (lf 35738221977645) (lf 9298167939321234718810) (lf 35738221977645) (lf 35738221977645)) (node (lf 1925227) (lf 828760191729549348) (lf 1925227) (lf 1925227)) (lf 3162451)) (node (node (lf 12550643867) (lf 138550948364346) (lf 12550643867) (lf 12550643867)) (node (lf 57729259970569) (lf 860288695038050342) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905641320629) (lf 1098976173398392882) (lf 136905641320629) (lf 136905641320629)) (lf 107212048072720)) (node (node (lf 30239724199943) (lf 900814490990870572) (lf 30239724199943) (lf 30239724199943)) (node (lf 103367511432038939215151174) (lf 134153237332036) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8255135803) (lf 1044943972181000260) (lf 8255135803) (lf 8255135803)) (lf 1135014320561684532)) (node (node (lf 1482805) (lf 9298276005921082507318) (lf 1482805) (lf 1482805)) (node (lf 12987084341976450695256) (lf 828737102790721544) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3318163) (lf 117657408552976))))))
set_option maxRecDepth 524288 in
private def p20165 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xae418c431d85720c721a8c2bb06a1100e1f5840287ff0fac1ff440187d61002734c1571cd1394e1518e529c7b05b471e4e1b87ee386a719c2a31c65390e15f8e429ceb05547064df38bd237ca035c48900d537ae0b88dea9bdf0a746f741d5854e0752196c3f9065906ae0b781aa835f05bc0d741ad82de06b21e5c3f50795144e0b88512846f0a9411b423b854a08ea11ec2a504790d5615f835484d70a8c135426585460992131c2a304c5064e0b68192831f05b40c7419582da06520d8c16f036107d60b881f483f305c40fc4357857e0d5a0c6c16d03190ba615e82e887270fdc1c9439187ee0e421c7c3f7071d08d6152823484730a9411c41fd82e207f20fbc17103ed07ee0b881fa836705bc0d942e7857a0b9a171c2bd05c50b9615e82e486b70afc1ad438b87ee0e2a1c6c3f7071910361f9840c879f0fd41e743cd87ea0f321e8c3f507a10bae15e82ea9cd7093c7354e498766392271dc2bf1c7537a61fb8de899e705c46794df7854a37da739c0411bf9064623181908d171a94345464b8d9e192a362c4fb059219b43624e718082023c6fe4e6f88c211642b542eb8092118c175408f811e022c01042c9856a0b22736c429003237f2735c2a50a46035411c4e6987d617a42014e6784e23982732c5850b510d6615f83589cc70a14730c3e11c8d392606b8e489cbf053c1388e5d81ea046a042c109010a052a72dc5e107de39541a286910d261b9c36e869b0d0e396c70a461981ea0fbc72a83450d221a4c37386dd0c321a1c08d8e5b824a0e0272cc44508f1395e0a886a70236187e332861e9c8f055c7234e5581f215fc1a283c69ca7161c132440787d6101a728c3a5073624e2727c2a501aa08d2366c6cf0d9939361f5815107c2100a725c45908e90d6627183589c930fdc29482db07210d6605e83589c8f0fac2f484031bea0aba722c3f3076e05842f6840c84cf0a8c1334e4381660d6a720ce4106c60d746544e4199720da46534e3f820e09a271ec03d032538ee1fa83f706a938e6230845d0ba538de0d082649c6b0afc05983589c67161c1334e31857e0d62302c6990c0938be0af80f09c5b035411d4e2b82da11640c74e2982b63892134c2a304d1389e151858704d1389607f81209c4710ec2364e21897212d421a42c5856a0b126d0c31506520baa6c8cda11b220be46bd4da185fe0bcc6d04e1f85fe10ec1644e1d8b8216dc2b84e1b81ae0e3a70cc2a309aa1364132406b82d201ac0cf466d8d3219b270bc133027a03c2618cc31187a0d9c6114593884a109c2c9497388c625ca70ac3a50805384e2f28e11895a0a8635086bd0d76130a0e3c4ad054201ec0e34e0f8bba0ab2706c3eb0bca101231ec5830bd6174a2b2c2bd07f20fdc17545558aaa15942e9429f8daa18f2116c29f0459382e0298e098bfe19a26f9c29b1be5381e01382c6832305b402481cf0321381636e861a9c07035c0784dff8bca0fac2558327098a37766ee86748b07160c2c084349bfb05b40c8497382da25ca6fcc3eb02ae37cc2028df58cc21a8e35286a29be7055c1584def8afe03e412c4cf389c602f40fc4ccb89a610d428f850e8daf10f40bc467180aa180e31585ff8dae180a21bc4371be917d66498df91a9515ce01a8056886f17d46038c9302ca17fc2248d4b086e19c42fa8c071a5a0bfc2ff8d3d057210dc6fe456f8ae616e42b745ff804a324a2facc5d086e17d46968df319e619b42ff86311926332c0bb81bd1a4133ce15a8def058d17d6696802f192600b40b285f50892352c21b8423084200846ff866d0bfe18c40bc820b19e538060b28213036e05ea679c0b119e537fe15a82cb06ce02cc69f45f58bea332e649802d1a5917d62fa8c93007a332c0b384491a9610dc338cdf902f117d600a8031007e34d469686310bfe19b431485f50ce2113415b84491a9610dc210841f05e20b5c164837506ce0d6469f4dfd8c6217fc33682c69be70bb46f94dfb8cda17fc31881769bf3084c6904df78a5a038411c4df39be637d62228d489be7004c00682ff180e37c605080629bdf00ac62e46738ce61b543334ded802600340314deb89c216440fd4de98a5a03841c7462182a204c420186210dce1a6a6f3c54d0aae174a6f2c5530ac6174a057c435097a13542e940ad815e02b40a54de387f212ec1964dd382e208646e94de1865e20e26efc5b5098a1b946eec6e70d6d1abe36a86728d0317d433846378daa18da320c0d7029517ee2fd86808bf317e4357463f8bf6190231ac6d50c6918e631f86c90c71184e35086bd0c25376e06d80df0041376606e80d90041375e06980d1004128162c28101079d25ce024819292d7193c37386d8855f0a6c1574513842e02c40fc450d8a26107c28648ed92d6091c12088ec92d7243412188e084eb09d413f826d12d625b41e9896884eb375c502827512e60f4c4ba4a05940e0f4c5024dd792e2375613a8a029ba702c426c81f89ba304d409e81209b9f056406a80f09b9b04dc09f81209b93353c1098c9498cb0dbc1b18d4498530bc417f82fb185105de0b2817698a731fc6e68dc89887314c621820b18c937366e68ca3040633fa63fcc7f041e08041068c8a9b9b08141088c809b9331fc6e44dcb8162008421881fa98ff372c104821318fd372e64c820719ed37266468ceb0416349a6e3c1570559) (ReplayFast.packedGroup 6 0x94a112cadd08862c12111c22301d6089458782a504462b74795852f1e4e0a8c1538a99004a3ba457e8e0f162e157c58d8441099a3cc427d86c70c6605ec799c1b503b13cc61b68b049c1f2b740128225161e3c9c1538301080a1a16318860500b202540ee422581de088e5828f2715fe3cac2df85cd0d0a15b446883b9076a0e5458d82a3054a0d9c1b78ee915fa088c11288cb11a6383c46b4f2d95320a9c05081dc8d0b2bfc15282a31dd22bf411282231e4e3cac0a385bf02721734342857101e23cb420688d69e5f135c7214f2d961e3c9c0a385cd11a20e8c1cb88cd11a60c2c1c846859e4e232c79583950aba03b41da83b907762c5c54c88d311ae23340ab85e905f21a141c14e0f9c1e39a2795cf27054a236c1298aff1e5309144654f258b7e1734792856a9e473c8c57e82a50406082c57f8b1b04a61584075855f161e2a641808b169e4f3c8c57e8add040e2c02792c0ef0ad13c8e15182a51dd13c8615282a7007a063278fc2830d49280614e85790d51268e50089ad04e6268a500c2790506280278ec5e71cf3054c73c4f1b86a60e4a26ec4e109b916862bc85a09e33058406b840d0b720e4278bc5170742150a78ac60302f13c4e019802700ae3c4670482c49d2b042c74a4ee38bb63b8a787c5ef0ad93c362f78f089e1703d42bc82589e1305742064f0782aa101a329c64b0ca53c161f189349e0712ac26144bf8b6212fa780c46912893bfe07083928177145c2a240b7817602dc0a54efd854603fc0a54edf819e3b7a77dc1ff1dd2314a328c6510cb53be624881ae9cef055c73b4ef781fe38ca77ac4d90a1d3aee0ae8e2488fb1aa475d447b88f6106c23e4ef3834209a2679ccf3020a07d2778c4490a153bae019818499e733cc77581f69d6305447584eef8aee1682776c5c10a4e14b471a83ce9dd713841e746798cf21a826f7c1e31bdd3ba605881f49dcf03841c84ee581ae0e42771c4031bf2167a700c5db1c013b8615f83cc9dbf146c1164ea582120f4233bcea50ced3b76311867c8c370f8c30d4edb81ee0f1a76cc60f0cdd00ee017803b00413b5e6fc84029dab117c1744ed382020482768c41d085a143a767c4470a1d3b3635d84c09d9705640904ec98d261a72763c61d0cc1026e03e809a9d8b3a7c16446858d0a1a6c2034ec381ae0e4a760c1a11c4d096e07a825a9d7f03ec07e802084b709f412d4ebd89ae38d275dc6b709853ae607f8e269d6f14942e944dd89ba174a75ac5f90c551a8e33086a3080d3a061448e809d67061c11d85c903a93ac61f185db05ad3a5e1448e9684b715e412d4eaf892206b2320c3f70c813ab62ee8eab855e1684754c6b50cb53a9e06180bf00413a9634483829d470ebc7014ea182ae372a71bce3709853a2e2f38e8a9d3f18cc33746138c26101a74ec16108193a6e6ec823a9d33020c1934e97829e0f8c6e54e958b220f3a749c51b019e0e0a748c0d504713a3e03e832705f2131273cc2af1cf2026a746c4ad1d1739f4744ce5509853a1e30f86e29d0b00f46fe4e019c020b5a741c4591bf93a062ee82ae9cff04041e845ad88c60ba2263c10b0b220f42260c4c70b5a130273ec14f1cf7179c1574e798c2a198273bc5e9055d372e2f48dca9ce31aec2624e5b89560b3c1934e558cc61b0271bce15080d38b607b8577068a0f1a70fc2d71c2b1a8c35f4617813a185c26245fb8bf619aa707c69f0d120e02703c14501e138062d08df98d6a1a726e5c2af0cc21a8c16b46258cda189201dc0390076052a6e3c44508e91bb609886aa8c2f185c36046eb888a392a16cc2d907211ba605e84e303f51b9e0058015019118661ed86188c430fac31046e58a2e396a36ec2a51c591b6e0b68e708daf178470a46d5853637e2367c1711b9502161fa80848d930fb472a46c3804e387a35ec2a71c6d1a9614d8e0e8d330ad4703469588823802202c1650dad07960b581e482e705940b942b185360ac20cfc169033d06760b4819c85af0fac20242b7856e0b5a0c2c1670309060e0b3818286370ae418d417982ca05e20bac16502e9066e0b4819a82f705940bd41e982d607a20f3c16b03cd199614d8dc6855b0a6c15642ab85360aaa163c2b5058d0b0e15a82c285970ad4165434f85760d3a16ac2b705a90d3615d834c878b0fb41e2432587e20c92311c6650c45198e33286628c77199431d46178cca185a098c6a502611876352861c8cf71a9433d46578d4a1a5230ac6a50c29002632b80088c67195c319460f8cae183a303c6570c0d190e32b86428bfb1a642fe460d8d32183235dc6bd0d7519e635e86788d071b3c34146478d9e191a344c6cf0d111ad636e86da8d271b7434946518dba1942354c6e70d511a4637386908d0b1b9c34246758dce19d2327c6e70c9d192637386488d671ad436146978d6a1a5a346c6b50d19195635a86548c9b1ad4326460b8d92182a20cc6d5083117ce36a85f28cff1b5433f45b58dda16d2356c6e90b691aae37585b48d531b942da448b8d66122a20cc6a90831189e35684188c4b1aac20c41318c4a04c2311c6270261180631181308013180400445fd8bfa00222fbc5f7001117ce2f980088c3705441f584050d3a1b7430d8e5c84b30a7412c425b853a096a1e3c3ed078d0dfe1f7837e87030fbc1c0438387de0e0a191c3f106450c9e1f883268633)) (q (ReplayFast.packedGroup 6 0xb5a592c5e70956054c58fcac305612c6e2f28e7515b738542624ad18bce0aaa561ce710cbd2afe0ab85e90aee0f541418f1f15773aa42cf4a958c060162362c3f307ee1b144a8c3a107520e9c53046c5975a2abc17f8b768d632b5c21d8b1b152a2b443628adb0d6214bc58f82c90cde18cc55d817912a22afc1038ac292a3112456046b1952a2b4456d8ad7163610ec4a886b10cda2c7c1644adb86be2c8c56646c5952a2b4456b8b1b087616f42e58adb0ad20db429c8b2503fe2c9c58f86c4964f0fdc1fa84c909960d545664b2591b62b0c1098aba952b2b5c58f8b23159a2c6c21d8a950c0e19bc164836315a52c8e1fb83f515792c7e0168aba9593135c71d4abd81660d5a54ac3f707f203b454a857300ae2b2401982eb15792c6e1fb83f905da0bfc1788a95159200fc172495188760fdc1fc895115920bac55e844f08da0bb417f82e5007e2a5258bc5ed1e11018603081de96272244587c3d511112c2e2c8810b04d12c1e2ee85771d5516b602485ac952701a45494afb88ae0b9a15bc34f000a0ada57cc213037a05ea57ac58507952bbe0e48ef895bf01a403b4065857602a403285f295b304041e742d5889a0be401a82d495ab113417c846c9597035c1c64ab98a5a3bfa54dc02d02f518fe014802517891046055820703d22a6c0bd4001800210440ba86290c6e0a7c55c400183ce000431f862f02e52b0610c8ef49573079c0f28415000e067a559c02d08860b2a54ec5e3055a190c2a24a9b853e18a254cc0ab09a20d4254bc4490a211b4e221802d152d06b60d6817a8c87198c369462783d2190c31349ab8bc61514363c6d30cc60ac227dc42d0a11101613e8a02832f2ae40f08405088611040cb89aa88f3109c20f8478880b101427d8ac48c0b09cc27c44fb854a0a8c77481ff005a13ec363863302f113ee01682a505463ba40ff862b083e13242138dd31c1e2b545658ad906ce13ec0bc852f0c6219b430282c8952f06b40bc460585da11e2202ce0f05460a94562802d1ba618ac77484c903fe085c202862f0d662b2c56c8ac106ce14ec27d41ad8c6219b416541ab83fe3ba20cbc21916fd06560d681ab004a0134559843d15f6065c58381950c0a1012549c3bf063906ae0cb81ab15322d140cb41ab832e2a7454b8a93032e06d40d581ad03722a6a54bc1ad153a065c0da81ab15be2acc21e8aef152d2b7e56281b916412a7656f81ad156610f40cb8b07153a01340bb86058c6218143368a9716ce2bd42b94a9d95be06b4559843d032e2a7456f81ad156610f40cb8b070c6219b457c8b1b032d2a760bd820715392be658982c695df19bc319819715be06b4559843d15f606542024adf832e3c840d68025005a2a92549cf2115252ace0cb8f2115be2bec56a8ab3035a2bec0cb81b5037206ac5914adf95f62b7a559cafb035a2acc012817715f618c43368b7b152f06b40128aef058d06b60cb8f21035a2a5c0118ab8835b06b45734af5954a0be45b341ad95f62be41538197054a0634018843b160e3c840d682c716162a5a577cafb032e2c1c17f82f317152bae26b8e3095c705e474f82c695c315740784add80d22da2554c0271c160b220d6c2f105fe2aa20d5c2a3054a0a9c0d68add03552b7e56f843d08762b9a56fcb7b08862be2550c21d0c570a8c1528201816207f20edc42d0a1506560ff819503b62b9c5878b2a83b707fc0ca81db15be08045708b1703b607fc0ca8adf04022b845838aeb1e422a5c01a802715f20bc422681470b9a03bc1c88af315ea0da416486670d020adc1bb8ebd15dd08061008ae283b707fc592862b040e080c0168b0716ca2d5459f8b6105e203bc5ae83690592076c54ecf21154118ae0ca8b07167a2cb43158b3895333c8454e462b953200b43158176953306d454c8b1f036e2c9a315c2f1089218c4315866d0bf20b244a8852f0a1e135c598836316692c960ff819509ce082c1088b25162f0a9458b4b499d8a05e25a2c2a3054a0a9c0c6801503fa109c0c7419585460a9415381f703ea109c00a819493570a8c1528b7f13562caa596c2a3054a2cb44d58b8e96270bc417f8b1296373c845524b139e422aa254dcf2115352c3e1038b5083b7009417c8035054e19bc303863300aa05dc04a81b503b52c2e337860700ad2bee57d81968c07180c0bb4b07854a0a9c582c46300920652580cb01160a2ebc29d8baa960b150429e8bb896032d145a4853916992bee15282a71c552b7621280130329065e5828add005a110c589819703fe3abc1b4836306de2c3c5858b1b09ae2c043428afb160e05ec318866d058e0bcc7964eaf95ba00b4221819703fe0b2c33786331d5d3b1e763811a9e5701a4793c6310c1a01e2792cec502f53c8e138828914293abe0bd8afb1601388e26b85089c1f0a8c1528aff817a138c0fe4afd82e6182c03b40018002000c0cf863903d12bee56e81b5036e2bec54cc2a3054e3aba4d5c4d903ed266613889aa8c5b019c03c460b8c1618b24cac85b10b209cc432495185e211347114685870a38d2112c4d101560d3a0cbc2a3054a065c7748afc844705ec27d86b30c5d065e56e8225054e065c1018f2315fe03ac54c802504463ccc0bb4223854e1a120cbce0f054a0a9c1118995054626644a881971d5e2bea707c22316020a94151899904ae06fc57d4b179e4a) (q (ReplayFast.packedGroup 6 0xb2c33586b3082a0f5427b85310a6e1aa4355869b061e049c203432381da060a187c67b06490ade20a8413056d0b4e1a482d30be5015e09d803703060614015808108760d8c16586670cfe10541df8351000a0c3c02b80ed156d015e33786070056015a187c415006e04ec0c1818506c600ac040843b0596199c33f83bf06a2001433485f90cd61acc20980ed061e13dc2cc8aa308760bfc236430f88760b2c33786070a7603bc54f805785fe015a0e3c07d02aa184c04e418581022dac5c081850a7603bc5a1418597022c8c5b78365077e16f42e58185038d060e09d8037010216f42e5856903060c3c5b54317884e0b8a187cb8116ee14e41b581c7077e2c8c5b741c787ea29a20c1c5cb006e16f42b4813b01020fcc1fc843b00560d1c165866f0c0e060c187853b0a722d1c0e380eb155e00cc18b86c506450c5e557802b05da015a0e3c08107ee0fe458882eb038e0c5c0758aaf006a0bc421d83f307f20c8e1a0809515510c5e1fb83f916220bac5c341838102060c227844d0645060e0408bb105f600ac21d83470596199c3578b9b062e19a42fc866f0c0e0ad42e585bd0ad20c3c29f85330a822d3c1a58e3b084e060c0758573156d071e075831483072a4431a808107ee0fa41fc83231722059c20c8489090212142da863b05c615941838031156e11ac02a81c703050d2e5d883f307ee0fd45d283bf14ca0e7c52f434786de0da45d8432387ee0fe458e82eb17210c3e1878b9b17620da459183f5174a0efc534431787ee0fd420a84c915260d545d2430f8b8a16f41f983f506de29a453783d50b5229da15cc0b103f504ee01b813a843f02841a0413b827600a457b413b976e04ec040418581de15aa09dcb7907862c8c5d084cb027610e45cb806905720fd41b382cb0cce19bc30786330832061457b821f068e261a10fc3f5036a128403c881f14d60a3c5b1418596462e8415c83f707f211fc18b8a5282770fdc1fc844f089a2c541758b88806f0204564818517422de421d802b006e0d7c5d480ed15620bfc163866f0c662bdc1a38176806f0204191818516f200ac21d8ac9174201a409d814307ea0b2c333867f006e2a6459b821913aa2bdc0908b63043e0a2c444403787861124040843b15922e8415c83f707f211fc3de8a530f760c5c01b80ab06962cdc20c84d90432112c2888495086900de33f8ac9174202042de83f70b9617cc1a783e709a22e2459b82f1006a00dc6e98ac1147a2ac458a830f045e15c223fc3490be60f9c5c48377006a2ea40768ab087cf00c41fb83f905d60b9458a830700662ac21e1c16515ed0d1e0de8b62830b0c8c034818507ce0d1c1b1835d16ee0f0c0768893154e008c1b183c300d211fc03c43c387862ba223fc3630c12183435786311526103c5748177078706f45a9434795922dbc1a3843b00560da444983c287cf01a456483bf07b62dbc1a3843b00560da41e1c079173e183c33782c705fe0f060768aac830b0c8c0348ac9030a0efc5b7843b00560b2c337860f068e01e41bcc11516b50d1e57881bd16b50c7624884a2830b1124191806915920d1c5b7843b00560b2c333866f0cd61abc3078697063a11fc0c2807907ce06d42ca84a2868f04ec0a183f5068e04845a9811511110d1e1fa83230276050c21d802b0596199c3578a93030a04844444185864612041f983f514ca2b2408a8113131a2b9453381850bca0e5471b432395922e4c5cb8b6b087600ac1b182cb0cce19fc224832315322cbc26c82190a22214408a8b5886472e5c5648b9306c600ac21d82cb0cce0aec1f983f707f20f0c1e089f714c2295c3e08347069201fc1918b9506f22e0c22682d3083217cc245c4af00ce0c9433d848a86f30fcc1fb83f906060b94520803f05fe2aaa191c3f307f2295c1fb8a61151a0fa417d837906ee29045c1832306760c1c33e88211556026431149f7972e04ec0a183d507ae2144090889090a304ec0a184a102422d6457681bd10a126361f983f5112629944c383e3094229aa449c3f307ea0f841f2898d094229fa40fc43d005205ea1a6c4d9016208640fd421f805210f46fd4185805210f41fb83f9037a2d4c5b18b5f16b62d641df82cb0cce18d4357867f15262a64209841516520d441a68dd3000a0ddc10f8b5705d60614581460188862a6a0a4c6890c01020656b8b9902920fdc2e583f507f202042248bb316fa00ac5648ba3077e0d8c40f80ef01da2d2c55a889305e62e341758b190476374c4fb82211675224e5648ba307ea0b1451f8667077619fc5608a991675207e1fc83f514aa0fcc53288930b7a172c5d6839f073a29a451f8571067608fc533881f164a288a040c08117650c661cf8a68810302040158b7c81032cc45dd8b7d06de10fc16586670cfe1abc5cc806909960efc549831906a212140548b99077e2eec5be836f11262a3c2de83f307ee172c1fa8a65010228fc1ce8bad01de15ac1de408187e60fd453283e90676299c40f85e502aa01f40408dfe967f0fcc1fa889114d60f5c538437d89b207ea040c37d06f60c8418f86ec80ff01fc04085f296733aa42ce4b35805a37ec1654a7989b21442449c3f307ee0fd459c8bb311262cd453c489387ee2ecc1e983f507c2224c59ec13b0286048259cc3f507ee297c5d98b3597320efc598cb2317452cb60a88b2795b6) (ReplayFast.packedGroup 6 0x179c1584b77888606125b4c5e709852d964508e1509811a8e3518df296c30bcc6364b5f8bca38da5acc21b0b5125b60ab85e9080e37d473b486d92da21b4137885496af16ec2e48b558a0a15aa5a7ce551cf525b6142827112d92d3615e83149437286c139828910d9286e50c8271113d21be50d8273051221ba50dc8a304e2286a5a5c13d028a01bc6eb448b891609660948258969313ac1d283df1dc52d1e3748ab8968b09dc13c887c8c8713b42eb8153048e3c7c05dc643017527ce4dc824313e52d0e0ab8406893b127421a4b3b8d6a166a59bc0bd06b52cc660682f31a652cbe1798da2965334d46a482f11a5916861f185a0963b14040f6821c9633178c1564b1590f2281c13e8a328ccb1b343324a318bc2178c5184087810e012a589cb1305f60c046074b139ab60bf460c4b119ae2355c17f8c14961b0f5c1f08a3e9613116c171416382c61032438c26d05020a0c4384b039b42116c18a44b7888a12da4cdc51713352bc66cb8dc505e2369a576c46918760e0e6d282f31b2904b628b82cf025a0e0a249c493035d2b964a3839d12792b5e0608020956f07ac719813d04712ad617f8bc8955f14042724aad8a0216a233cc2cf0cf2101a555c45308ed19e633c8e989553005c1734a578496295a334c2470cd12a9e0a782890d4a190c54a4953884e10b425e484b90962124138895290970a04136884a81bb08e411b80dd1bf9046e1f2811a954712342514a9f82da05c411b4a9b8db2167a356c6930d592a662298474896f114c2394351896e0d4254ac5d709d61512548c28f10992a3e2348664951b0e3c1c580df05cd2a0615f82bd07151d8e0b882bf09c610d23b0c7610ec610d2535c1ed04711996122866494d303541278e2e94af07b474845ab99660bcc656454b88d222da2a3c54b0b56151a52ac2730af2294e275859e949313c427689348bff0e442ff838a864f294452384f1138d020e04180cf064d29062bb80f70237167c743811a947713d446d45a19dae1682193c2cf0a360c9a502c0e1047927de06783808cef395c16b43278cee0c9a2ffc0db06b517de0f58e3280ab01542ff85f6931b0f441e581051c61261e2f28406914317941ff412d825a0c9a362cd910d89224e17f82f91949014678a8050911309740a54851804a2a52334c2810cd12086085810306b51f06070823a8f770eb42b84185805a0612091c67b064d047e3058176823b0474091811e8c37176c30d46e59216091447546d7808a064a36ac0491bf9016670480588d8b30dc6148c208d8730bc61f82f1184d0e1e023838705d119f6647867d17a119fe33f86c317aa0bbc5eb46c385ee0bf465246b1875e0b8a34bc3af1dc91a065ef82f3196919fe5ec8ca905e632c233ec2f3192119ce05881f88cd339a46fa85308ccb14642a4430b861600fc57d43e7804a0f9a208c4d108210b7629282dc86470f4c19140a980ce02a231fc5e71d1918ee1cf86e48c3709e430d443386da10ca1e1c0b907850f060a883c0835b110c0d6461380560b2a303c1551b95180e1ed8e2c8bf30fac36b413b888604ea2f9c2851cf9015e01280568b3300b431f457d8a4a3c6a2b9c3af1e31159613e8f0a8a7f053c740453782ba3b4a299c1611d4514c62f486648a170fd4502407f887601fa219c43f05fa0b2216ec4330862376c01082dd072113de05680c8896700b40bc44af8a5a3b9a245c519045912060d08b0a88ff0b5c33c832688db36b46df83bf1b6911ae214842108e5113e02382e48897116c17344178086052a209cd81041634021f4c8d7119a0e8c46843e78c0601421e1c143028213740fd43c187ae100a187c39f061d0de60f1821486ab12ac03e86610cbe185433d86bb1d1e02721a8c4b308690d3e2f486d4869701f425583268693136428441ad805a06b21a3c5eb0ad10c962c381eb04ce04f411a4323872e1b247648400861f178405d42d592560e7c49742d389b2142a15bcb13111508be1178252830b37ec1634183805a2d22089c005022504ee01682c68133026445041138d622b1a054c1bb00f3045403c40a787ba0f8c532409995020f5c5424097853e079a03fc2ff0d3101d6064810f00f1015e21e8176806f12440d8400982ae17a41588df51cd1001609d80370102060c5918185056a10ec015800500122e4c5cd836309960b2c333805708320594576405787ee0fe4227844d16120bac5c140098056020421d82b516460fdc1fc8057174a00241b782ff0d8619bc3038573170a0bac7898b0c80af00ac1b18a930ce60b2a004cb230781001609d8037030606140408b23000a2e4c5d28069078200ac21d836f059619bc3038b2307e60fe417f8009012a0d041818573170900261b7802b08760b2c337860f06f201d2002c415027600dc0c181850056020421d83e906c60b2c333866f0d0219fc3078057151a2e6c1918aab05fe00241a88007000a029c054807f095e026408980971551044e76e8324813300ac089809900e901fe1fa83f905aa0b4c51d400985fe00ac21d83630596199c34083f707f2002416a8b8305d63c4c58440098afa0bfc546802b08760d8c16586670cfe1a043378417056a0e541f4830f056e0d24004807f09150ade1f983f7056e2924169c303170500261fb83f906920b4c0048b8300660bac584430f895e15f4015843b06c6)))) (q (q (ReplayFast.packedGroup 6 0x822c6c5eb04a215b22c4c5890b1a10d26dec53d0445364600a8e3099cb0d8c0d6405b80b638ba596c4ab07c22cb204bc3b5145d00061108173000218a420a809699c30a9429185d297cf01246de489399c2339417c8be68b57364444985aa9b7b118c1734d9197ba2f541788bd697eb14a41c84a3b89ba07da193c327147626f42768a4484471104111477f97ea2fcc1778bf08eef1ddc3e487e709e21dfa3bbca3b0f8e13b43bb4a3b89d628ea6a5c4df09b6174a653c365194d34ee1b38cba92d711640c9425b8bae15e412d896b0b3d347e26a84d30ba502ee0a985e301760ac25d1c57707b2166a351c5e902ae1a8a598c51f0a3a10d224ec49709392cbe69f8d4b06ce34b230bc15300fa179c25586169503094423d45ff849e1b722c0c46f15010d1e2c285810b820ec41a385030bfe0b6c2c146c78bca3c1a187c5e1048e1b1c1874a8188e2160a183c3071b5929ee2ef8f070d3e1a8436686bb0a8629262d984c4945f14841c84a119b22244a501c2e31612277622f85d289eb292427a49d1934627724e0cd93165e30e23bacb311a751c9e1d08dd48d9f17bc1dc840c8d2f0d8c1b78dbc8c87030c05f82a7011e052c07e8ea689eb236c49984f5129d14de23488d882bb0cf40ae431782da07520aec15d03bd07460a98c3282bb0c5c2048331076e0ebc1dc89ed02ba0fcc25080e703a113966df891c83a30e5407780ed017e031471282a70a1a07442e48537039a052c08083c306ae314c28688db13a2190c6df41d1818a143406180bf1c4a0a9c34b81cf03a22c2411d814b009607d407e849f1df61c9c39484e48d2f031428680bf1c4a0a9c29b81cd029604041e1835704723bec46d89d10c86268c58889bf122627041a28d1e8a6f048409f8a02862f27b4153815d07e610342dc85bb06620ce405f80c3062e2a0406b86971c362aa404786411dfa040407e8e431d4e10b402481d5037e06c218bc9ed06620ce450880c502ba10342f785b9162e389429b81211ba237343ba80fd1c2e094c06180c5062e05b40c38ea6862f08f436782b9062e012a508c15d13da10342dd8339018637340ef8063007a280e0df81d48087010c172482984f20a0c50147758a1a0af45408ba30f5a268c3ba87a510521e824f6c33d03b927960a982ae93a327444e389e11baa27b24eeca1f04da28424e5c1530bce0d54157482989ea20a2321ce0b1c12190c1ec8dbb1aee0d144d382731365190e32189cb1baa2772414c3d91aed190e5178a7b1052190c4f24e0b89d613b4704c9d9139237544e94db19b6237141df8dbc9707177c5c14dff87b20d146dd4dd58956177c23484c50d721afc344867b025913ee22484fb094525c6213847292d325c46ea895b04da25a26eac27f04de26924b8c9711baa26c2554c42b15512e8e2358ba30d89376e1cc87c69b5312ac619475b895636a23acc7590eb600826e5c41b084a128a6dfc8cd122a246c3fc8643120136b601f80629b2324cc234893084b336440d8422d8cba1964325864f04b208b24c3c5df130d36a62f38e89055536864ec89b110262c944e44d9180da0482596c5e51659337e1398832962b20d4487827d11e1286e50d8b14946f17942ed8a3690ef0f841e98876928325044a483dd10812eee1f08bba8c770f4c31d41a7834e38fa518c5df146129ae2938a6a992312c474c4433804e10ca52bc52714ad2d362c28e7e8f8314b43e046d588c61b522bec0db0af9189e0b5862696072d34581495192a22e4a636c32908952e463e787d7068a1f125c7cca118c606e466f4b87807a2eaa00bc0a1002d2b8e221802d15c52da60168f2496b3091447242a18bca0a844504b5788ba063a261c5e51c3e130a588c901123609144714851887a2142572cb6916f92ab60f58e52802f128400b43e787ce242a280c901069e245a0bcc43d05f200d40bc40a3915622e412288a6802f0cf45728b590b920cec2298501171e005c36280a31c06254200bc48d0b8616ec15e845b0652112c00b849b155a10d2572c33d16b2172419d84530a022e3c572815f1c062e4a572c5c90676114c2808b8f094a2e42436c86d170d2abe5898b108a030cf4062833b08a62d645ab8395091a170c2dd85c903b2072c25c84bb093616a428082191ca62abc5728b99057e388261bc901115a0a1441b4c3396d239ea614c90911d209144a34c2182ae054441a4b598b8616ec5ac4aaf857a112c1718017070a2abc21a4bc7978e0bc45e54bcd85fe0bcc6d44b699caa2da2593c5e5164d2efe0db8bbe97930dbc1b18c3297770f4c41f4bb983762f325d9c601088600b476245d1887e33222e7c6011d3e04ea272c5d10b86173c2e4802109ca38825d6c2450e652eae22e8dfc97472e8c3e383990fa12e8e1d083a70f79114e2298b9b888a11da1f3c8fd04e2210a019c03307cd2e6676183bc972f24045cac913122e20dc73388f28dcb1b944a54ae58e7a1d2439887091cce1cb24a8c95115c92e4e48d8e5112252e4648d89011232245c2f181571c6d2e3e2828346971b244c48b83e1106d19c648d8913074a245a0bcc0250ce205e25c5cdd701e1016634c802700b12cde2718b3695fb019c0dc8afc970f2e1c43c4ac38bce2b0c73e4b87940e09ec4ba4b85816e0d5a4c3c98708d22b6a5c1c4690989139605b84e4955f170c2e48aae96fb) (q (ReplayFast.packedGroup 6 0x32fa190cca90056311a04ec321188e0c8465b809d0056133c162866f0c1e32fc03c8c9c899f0c8415f837b9c8232fa190c09d03fe173a04ec721013a32a20bac31108ed02766c18af90e66059415f8d87057a35ec5b88b7503fe2b4c02682b30e6e2bdc43381d70e761d3c379831f0642179c46f81530c2e02743a1844d087a18441bd81750d5218a4267841895f312240df8ce295ef077457ac0a115a72b4c2108429057a2bd423b86c495eb2b4c39b4af38bde3a72573c7a315620d143d04add888605da56ac5c10b6e15b2569c3390e9e1d2c2f28ad316861cca569c5e5057a0c5423386a10d761314255832f0e751e363c68ab90fa525062558940958b035c562460387c605442ed83970c063b242014acf857a0afc1f583ef07e21ed43d883af15952b1615e82bf075e0e32558c2bf0f1e3a543d24aa58f122ae43e646f78dee2ae43804a9b8bc20ffc1d4839f0df6237c3804a8b857a0afc6d28d7f06c6367a3f1ca8b0fbe17943f14a8b8bbe17843ee4a4997862efc5de45d18af21742505c4ab16bd281650283e507c61f0a502c71307be1c624ccc1eb043926566b68d7506c6356a4c3c01f002203224a0c3a9130d237e15e82bf01ae0ecc1c6488982c21b3a438c2bf15e9219e25d82bd01260cb23facdb31b1e0d9c6e046ed82023b8236bc2f91af91ace15e8d591ac20bcc60b4695857a1294255832d0f5d193615e807b00fa1932338c0931bc5194e3c38ab90f7919363d78de30ed119161098c868c8715dc30185d709d61a4454d463782b23bf231ac289032d18ae0cb88711331186e338861b128e0e9c497461b87520e8c499460584e62d222ffcbbb128117461f181511c01172e45f8c91120516fe246848f0ba513e622184f88b2f112426b85108b1b08441068d728ae3127c24c8434846308c444445498bd615c20edc41d03b511f623e8caa8a0717242dd857089fb13f4281843489f300b46fd82c889eb330429d8cc28997056432144c9851e282a243c3a5072e24f2241cd2b06c234ca23ec47d197e02cc720447d86be0da40598cba86a7148c11e42db8a420e3a06dc2bd05b6036c1a94451887e10ec6a84353871e0d4c21a4415992e14e464c43f98fee09143fa41838886060a1fbc0d70a420ed41c743798342075218bc0d50dad0c4e2968a04861709e40f18def0ca63b7a032c06505d50aee6a5835a8553116423b429f83fe13d214cc5230bfd0a5e1cd854885270f841a7425983d639aa124cb471bed088e20e842d0a21065e4ca8871168a219a03cc06900f100060008b5d159e2e9c57981971666081c11185c7028206f46728b9d07a23cba111caf3175e2b3c5ae8443005a0854318866d174e06ae1b78612832f0a8c15281ab05460a947748e0f173a09245d784cb06ce065c01684430b7e17343158217084e15b45ae81bd16d2088c1768e5916010926151834c8457078c675422987ee3ada113c61b11b508860e68dfc842b110457c41e586c607920f3cdd11b9a056477e825883cb110c30941c58bbe197432f86cd0d7629242a441c380fa3c720cfcdcb1b8d067620d84270a21066e13c83788333148c2b84181895a179456d86c682ff179470886c681bb109421681fb01b9059e59b8ab8826310ec2e841118c8a35ea039c16f062d01966f48972800f12bc36a87c08007091c14184ed042900065a884cd0b1a0a8c00082571656000c1a68b7e8007133400082571656065c5738029054a0a8c57f8b6d09f207fc0da819508821a5426586290c5e18d4359864d042e18ac0588b41084e0fe45b98003000e14bc29d8b7b1cb20c4c1848aa516ce114477540078c0a0922001c4cd036a2b9c00082571656065c15282a315fe2db4014869509f207fc10b8b41032a18bc35986290c6e132c22082bb15ba059c2648003083206040ce4003854e066445f400189f200045958217054a0a8c0008b2b15fe2db415d8ae7032e00a456e84f903fe13340da819502ce2a2c14c8b4102e618a4318862f0c6e183432a819b033e07140e18487000605fc11482270bfa019405281fd09b22dfc003811102621aac15485970529001e14b80730526165c0a986ec80070a8c15288de80030004573800300522b12001c4f903fe13340da817315cd000627c81ff099a06d457381950c520a7c000800716810006110800100060792003c62903ce0a7c31b84f903fe13340da819f000e086c18581e883cf18a414f84f903fe065420a8483090e079c11582a311e22a2c14c88fd0bce11f227ccae7054613e42e58b51040e23222e5c4f9099a2d4412b858d837e2c8227cc2a3054a3ba459544cd854e0762264c273048a13e21fcc2a3054a2bfc0fa82190c562db45bf84c906c236f2185c4cd16fd020e2588082859714142c641859db20b12040caf716f202045588ad300522b5422181770c6219b416583f30b960fe40c28bb715922e841af800517520c2c189855d173106161b38b6281032de456a8443030a0bb41fb83f905fe0bcc040810917112d8e5918ba095ab2d8c0de8ad28c93111425146459b460d9c6cd448b887a015c75a8ad486f3090c0f1857909da122c322837889171924327848a9beb1b1c6fa8b7c9c130f64364469387b63b6a343c6930d0d36fe15384b90ba5042622b82e2820b04240824b198b3e3aa458c42d98a420ec416c4105820a) (ReplayFast.packedGroup 6 0xaf415f8ab9015601542bc875300f609e40628778815701543a9863b015609e4062877a815715e403dcb4902ae1cca02ac0cb006a1c7407a80cb006a1c7403d87530e561f2414e83eb0bc203e43ed83d301561a6c354811b0f72219c02a411b89561f9207cc0cb006a1bb438e40f582ba1f8202ac0550ee102ae2f0878c80f70afc2ba857f15b21f6a01ac0cb006a1d5a02ac4ad0fc900d6087829d0ea60af415f85790bae00d450283dd07ca0cf43df817f0dfe1f1477083cb066204f409f85c10f5e193434a839307e21aac3de83390cf6396c3d04035806a053c399403580aa2b3c01a87af02fe1d4c03d84ab006a1f1203dc5d70af20a740554055806a05fc3a985d70af203d414e886706661da437f87c5029a01ec2568055025e02ae2da861f0ec901561bb862106621f0a01ac4310842032c28480f50af21d4c2eb827d09d6096c2cf86d90c9e1594370861d0dbe1a0c1bb810f003e0044064811b06e60dc408e81ff029a02ac1bb803501da01d40dc8cc2806b00ac033816905660af457e8bdf196a0bcc01a8054819721c414e8753019603e41f6857f08da0ce431c817f0f4218a43e24639819603e423687530c720ce42f683db158a194c0b086510819194e2bf83ed053a1ea43d185df0956145c35686c88ca303e431c83db0e6609c407686b28c7311b40658753067211ac31c815d0e261c6c387871508d20b3c5454639958a032a314c5df095611a46ef446d819611b4198853582ba1c42236c0f901961d4c1bb82bd057e14d43d783db06721edc235879f08d22bb4076846c8a6b0cc40654323868a1ec20bfc753057a0afc29a40f98ea61f5c3df80cb06720cc423587a50f6611a454582cf158a1f2a065c74f06ee032c3ea80f90f66219c199876d02fe1c0a07cc4ab0e660ddc0ab8b5e81971f8c14e875306ee0af415f83ed0afe032c3bb87c30f6a1aa435586590d6e1a2c32b832301f21e2455c87cd068a1a4c1c08719024a1ccc5be82470de503e61f687e30f6a1d4c3bb86ab0d161aa435b87c306ee188c3e687b50c520cec07c462991be0d02311c34513ed0c8e3da832f01f32e0c3d340cb8fc61d4c1bb80cb01f20ccc19184ab0f5e18ec1e987330ebe0914004432386461cfa29ac5170a32194a191c7e30afe0fb414e875306ee18ec1e983ff0d361aa428c862881f315fc1f6829d0ea61bfc31d83d30dee146407c86a90d362a6a07cc4ab095a1bf443386f4819703e42bf83ed053a1d4c1bb81550d8e1a6c0658517064614d2065c3770d8e1a6c1f68753057a0afc06587bd15721e1c28c85358d5212ac25686390f5d032e1bb86c70d360fb41e980cb0a6a146435484ab095a1ec4433876a8a6b0ddc363869b02aa1f1c3548b1b0a6a37d439940cb86ee1b1c353869b02aa0af415f87ab0f8e1aa428a83930196188c03d807d0ca11f1e25584ad0ca31d7c43386508f570ddc0aa8733048a37d23c6c37707fd1e162ed82871cd237e47774547984630ac1788c3a8a8b0ddc2a285470a321e0a1e0c5e1078104662f083c10d3a38140a883d701ee0462395c2bd057e145c39545318506091c29847838f0611a43c54679857e1aa4500857715ed12c625886788eef0af415f85170a322a921f7c3ef07da1f2a3b7c07d00f61dba3b2c27d1cb91d7e15e82bf0f0a2ae43d846f7857a0afc37b472b8a321e32328c2bd057e1d9455c876a8c530af415f874315721caa2eacb3b0d390dde1ca8629072a1944579875f0baa0ddc3f045d58ebe0e543288af30f861ddc38c85d5003e004415f88710faa0d141ed8d8906da03242828dba86ef0e543288af30ebe1f0c3bb87190baa0afc5028af906ee0d7c6b546518baa1eac19c875f0ca217523afc5d5072e1cfa2eac7bd0eee1c541ca82bf0ebe1f340b0840d0e661b3c2ea85b70bda053c3e883cb0fa61f2c14483e509d629023afc7770e2a007c00882bf16020f8406487c71b120db46dd82190ebe35aa3e3c0110eee007c38a83e101922c041af83611b2e08643af8d588eef1ddc3a183951e1a1cfc1cb874a8eef2c843e387ab0dda10c421082bf018a143c39f839b0fbe1f6472287e70eee37fa590cb0102ba1f323d5cb210f560e6c3d04b218742376a268c2891d41120e241836d06be3512035c4d100d51f1e1cb839f0f8d2c063de83a50fa1194632887de95f30a24399429b85361cca57bc7d51d2a1e62565c5e709891ed625584ad0edf1ed4433876e952705442558b268ebf1ccc14482810fa61de4282825104391bce062877c8ca30e6c3e1463990ce1da21bbc2bd057e35541bb8d528c6b3b1c4f2462b8f2a3a543e54629857a0afc56546118ca21592304c1430ba512ce22184b283d3148c11b406b8156095c0f4863900d5180607f826282230af415f811105e236d41b38dc2899f018c569440f88862cd2190c6090d5e2a4a03ac07505da2b4c0508ad300320044031409d8c6a18aa03ac075057e35a46ab8d6f06c61cfa03ac075013a261a163cad3057e0c8203ac07515a6103c1638d83027619bc3198601041a03ac69e440f95a60afc6c3813b0cde18cc300820d064303ac69f42c780ea1bb416383bf0ebe1e9419c84a10faa1f6c1ef873e858f2b4c6c7813b0cde18cc300820d01d6351a03ac09d06420afc65c8cb71952007c0088c4700d201d4304860f0d5e19bc163840f1526))) (q (ReplayFast.packedGroup 6 0xf4c0aa85f90d3e033427880c50ee50076008873f003203d43a983770e660074382801f018a1df4055c4f1048e02ea00ec0cb0022128400e8081085e032c0f38eb8803b032c008873302ae1cfc4388019006a1d4c1e988df018a06043bd84f1061d0046065887101ea004400e87bf0e260f5c3e1401d803a0f4c1f08716803b1c641ed87d48023032c438801901ea1d4c1bb8011003a02ac14d87770e0a1c643ea876f003e03dc0a683ed02321e2431180cf0291046607a87050ea60ddc3998119047e092c3be84f1017504664c380cb006a03d43cc8325155a072473640ab86ee17842fc8e4d02aa1bc200ec0f50ea60ddc3df871307821f0a008c73f015600441a2801c815702ac00c4111819621c400c80350f261e5c1a288df0f29004601a80110e5d0336341837706e1004600c80110157237c3a1401f91be1f32008c69f0d061a2407a875306ee145c1c080cf00221f0c3c4837101ea1f0c3a984e709e21df412589988023004400ec0cb10e21d1a008c7530bc20ddc34f86890a2e0e04094869b0d22006415f83c5078e12142bd801d0156004429d801f061a36e200fc377057e2b4c1888db480231d4c27784f106ee1a7c34485170702033c066812506fe1a9c33186cd006a0acc14b844d0c4e0b1c00f8011057e03240778cf10e6607ac5be878a81571a6c34883770d3e1a243a98517070204a41e3857b078a12141bf801905da0afc3898d890dde1d4c1bb82b3087e0b0c33386af08320b4418d80690231007634d869106ee1a7c34487530a2e0e0409483c70af60f1424285e106fe1b3400c82ed0566150c226801d0dde02ac21d8625058502ae15f8d88803b0ddc34f868306e1006639b8019003a03d405587190ea610c4210842f08521f8c3ee87b508d204443b084c50d82198c2f98732822303d43da875306ee0af415f81b500ea1ccc1de8acb15721ae43328788815703e407a82bd057e2e6405582bd057e03d41de8ab90b72145406587530bc2161c1bb873316861a7c3668111023b139c2d4411186ee15142a182450f0503e61bb8af481570ccc065887101ea00d43a983770f321c343cb878f0f220f0434f869b0d121b3433a87330f3600d407a87990ea617841bb84ab151e04b4055401d803203d406580350ea60ddc5a683331c521e4c3cc87970f1e1e6c3c887e307a6228423484ab15b5006607a83770032004400e83bd099d007615e82bf01ae0e4c2e480f50682219c196813f003a03d401a875306ee1e643c7879b0df205fc3b3401d81ea0d0443380cb003a10bc71384a1035d03d656280f501f2032c4388753057e0cc408e83390f5e14d43d987b708d60f6c2348db881f303d4065887106621ebc19187b281eb032c438875306ee03d419e8339172211ac07c815d022237543de41118ea611a401a82bd15160b3c0c087010e2a1ccc1ed8617009a2bb207cc03515cd03d607a80cb006a007c00c801d00220afc19e83390f422ac437d815d09421c3c3ac83db00e231ba07ac0cb006a1d4c17680f5059e1ef40c0879509420cf43ae87011d7611ac3e7871508d20f6c0388c7481eb0afc15e8d9d05da032c438875302ba11ac6cf84690f8a1f5c1ed871a819700d43a982bd057e1cfc08880cb01ea1e743f08e950fb603e43e9834506721f9423587ad08d20b3c6cf40f981ea032c56287e081eb1cfc01a816907ca0a7407c80f502d21cfc1f2815d0e2d05a607c80f50e7e1d4c2758431084214240b48ac5033503e63a9811107e2175c2bb837708621084284873f09d603d41ec8bb517461b640b48daf063e1aa428c8dc101f20ce412d40f58e7e1d4c27585d7019604441f884310842142401a82bd057e1e6414d87771d2a1f541ec8ba31b4e1b6433c831f01e90a7615f8e950dda1c3212dc753057e11ac3c18db08337044401a8181059e0ce45584181857e18aa0b4c2bd1b4d03e639f875309d60af415f8ab902d20edc39f84310842142401a82bd057e36ec2358af101f105a615e82bf15721cfc3a984eb019610c42108509006a1e643e68e951bfe1f52065c1810e660ddc3a9873f0eae0f7c065869d0d6a05a42f0819b0b62168c14482a1018a1c6a0cdc75306ee1d5c39f83df019617840b485d483031ca41bb87530e7e1d5c1ef80cb0d4e198c298873282d31d4c39f84eb0ead04be2558b8282231cfc3a9812f022213ac3dc81810fc1044609780350ea60afc39d81110f320a6c3bb87e1065e3a542eb87dd0f4e1f543da846907da15dc6ef41118e7604bc39f84310842142401a875306ee17840c083df01961a7c34e86cd0d6a2e8c197816908d62ac40888d928303219c3a983770ee20ccc19787070fca1eb40bfc469030105a63a98377057a0afc5cc83bd0a2a2ae42a18a95175a1e0a097c11d05da1cfc21884210a1200d43a982bf06621edc23587b90f2211a42758e951b621eca08ec33906621e7a08dc3671b3903e63d18345156103d615f8d851b560d9c6d740cb8bc20ffa055c2bd057e1e5455c878080f735641b38d6a80ab17042d44035806a057402a8035806a1c2a02ac0550dda02ac3e187d507b201ea055c73f0ea60154399857902ae181203dc0550ea601ec3c4819b0de501ee02a837700f61f0c39982731c8d01ee15e82bf15720fbc3a980550bae15e414e807b0f9a1ddc3ea8e090cae1aac3da87dc80f7) (q (ReplayFast.packedGroup 6 0x146f24531800a36fa28dc0051709143e0028d1e8a1700145014507800a338227bc00509ed137600284dc816f001405b403b800a00ea27ec0050aa9102e002840a89f300146f340af800a02ba056c005015913be00285d2829700140a54081810224ca276c1011d95133e2eb8a528913109c20f8476890f270c1cf89be88e3107c23a43f5861a11ea1f9c4270a1d0f5e17e84f8859300ac16443bf888e3b3c21384748103121c4a34005800a0202133c02f0191050e1ea883e814f11a44224005800a2cf41f983f5107624bc1eb892c800b11c456483bf16de029c2388ac9077e2d6c2508449167a17140a18369173e12241338ac1000a2b32244c3f307ea21b41e983e110ee214c137886a877f0d8c05384a1167a0fd45a98b6b077e2ba456381bd022a214a053cb3d0912029c59f448987e60fd40bf848907a60f6444f448987ea0fcc0bf889907be2252238c471099e2c8c24444cf86ca0d8c5c04489974a0dbc5b74471967a17142de80a70b522cfa053cb3d07e60fd40538b0f1115029e1f983f5014d00162ae800488330a7453b4417874a3932201c51b13ed0f0e28384ff078d0c86244832100f10d3622385108353011c20b415788e211bc1e341138bb213b4123859d1d522b4207fc10b0b223a541ac826681eb01c473c401f87c20f7c41e893f01fe24ac08985eb01ea24e400f83d31cca24da00fc907022603d449c81570bd217ac06288d3017e030c0ac80ff010206a420186a70cc637cc11f824111ce0a9406a82991cd639bc20c814b1dfa007c1e141a9920e03d449c81570bd217ac1ca82d70d4e198c6f9823f048215b429188e682270314469892b127a13c405f80c302b203fc3a0811304a603bc07282a5162e24e414e8dc117620f4c49b81010a1616147768ea502960d6401080410479044e06288d3120e091c49584f101fe353c089850b126e0f4c2674113818a234c4838247125613c407f8e3506b2136c77b8e9119ee23e40f188e681ff133c277850511a617ac483874102b2030c05f84fd047e090447382a501aa0a64735834d0b0e3ae407f8515095a10640d4814b1d0a2b8408945159c72116408944fd9d7a142c49b892b07a60d3c48344ef920e0fec75e850b126e24f4062892b053a234c1e98247001102460488020899f057449c426b850a3a820e9c26b0296074c73944cb8856116422b804b004113161248be70f8112d62e485bb0ad505d622c81748963116c4ee42c3858603da008c011099512b600884fc893b00442b8448580221272236c0110b110416008810488d7004475f444d802216021a3c011068d10fe0088b30886b004474d443180222e2a217c011169510a60088ad686a300441a8442380223a9a210c0111c4100ee008803a8833004436d440b802218f21f8c01119950fbe0088582815f004405743ed802237621f5c0111bad00860088020878f004421a43c5861211da1e0c423085611da162c02b05890e060a0860886a705c40b68352868b05441a242cf8bba0b3a0cdc36b03350dfe1ce8082842b00b456e41ab80520852098c43f0355034e221813080b7034c02d4377837e2bba1b9c5e9146d023e00881c100e6023a1b8c1510ced0d162ed85a0864b00a457e431f873a12c2163c5dd14a908ae1368b44825b08ac250812c845701cc0e081d882b709b4120822a825b04b4039831f0e621d5439682c70af21d3431f87550e620cf43a4815b02ae3ab218fc07303820772163c75504e61cb20adc07303821c243a482c702b60772096c75502e205bc13180ff025a1cc41448708825b05c40b7826301fe09942ba812d0e621d14384814f07ba3ab2163c3d51da61d12039c31f0e921c8c163873100e61cb413782730e3e12843aa42c7858e1cc204bc0d7012d0b1e3a68e770cbe1aec2f48723058e3c0c39c432382ae130a07cc1530bce03e218fc723058e0ce41918af3155215cc18f873d0e6a0e643a04323858e2aa41ca840b0d9e15cc18fc74d0e721cd43a88dd50e810c6e0a98b7c861f3b34368407382e205bc1318265027e170c039430b87b61b2216ac14503a90b460a98da8859f09cc4f242c7812612ec03942c38d0e1b2215fcd77193e082c67e412d821604b215ec17102de394a159c4b503a904962558124839307240ec42ab8a9e15642e9429d9ca20b5214dca4f11020f7452542978b9216ec2b4425b8a3e11920f3ca3f141a291c51e830b13e906be2ee8abb0555066e1b683611b1106061b5836906ba36320bfc3db07ca0f8453f416984fa26e20a4c151029e053440c412d82e205bc2c8826a825304a41418281112104a64ed828910bd04962f38b1e82332f8466882f3199d04460888c0f05f2356a088c2f305e2306207cc35516f903d61dc8b16819f0be469440cb98020bc4605407585e60bfc69c40118022077419980f50023032c1768377019e06d403a80110772219c0eb834081ef146c31140f58e66004407a85e902ae0afc1fb80cb06ee1c943a184b10e7503d61bb80cf036a01d400883b90e95033e39080f503be1ccc3a580cf050a09bc3858e290e5d03d60ef8011077203e2067c73306ee25b2066c32d0681032e39b837700220eec03a81b500c22b4a01ac5eb16a9007e2e185a8803b0bfc67340198a4608ea008c0190676032c43880f5006a1d4c008873f003a1e643cb86f90222) (ReplayFast.packedGroup 6 0x27c0ea434b9bba0d2a3a5c2b918a5155e2c58a968927072c249434d8aae15341a6474985fa0bbc600434d8816143c1a6458d88ae11da0fdc58d193a083c66140b5816a07ea158cb7d056228c454146b382fe0f7c3594747935209cc4f5472d8e5a282413e8a388e1304a438489b08e831d0450f828f10e51d161418a708b1710b42c547399b2a06b466246679e02251a202c7390cce10145144743923a240413988f28e830a0c14088848e7f247414488368e7b281c13c8a328e77268c4e889c68e733c8c33347378942077a398c73119551cd64f78a2d14560b0c50347319b2e082c68342138e62084c399c2071a151cc6657820919050d861b683611aa91cbe6828d871b0601ac671472d90de21ea395c5bb03a91bf653183d514bd18fe48286a3125d02d605a86fc8c4f18fc31341998bde066238ec71d1651128e22485550b4a128a394c18904b51c1e46586a311ad1ae64e186a313590e063838ab885770e0415d40b9817202d435c81f68a6f236c29b88cc8e4b062424e45118a22254c28747238e1e2ae2294c5070a511c8641788cf11b22a4c46b471f85220a144dc471d8e3a34c41778d388e3b0bd417d8d28889b1134485471b8bd616a2329c2a50ca51c6620a8bb31a6214e4699441d884a107423b45698b8216dc2b44471884e11c238bc3631b6d1c5647b890504e624d2389c905126a0a2441d47119aae173c64e465f8bd6197a333c869112209cc43a458b883e128a053c0a710850c5e421894d128a0c5c47e444d88d224321a2ca6b093902661fd809881eb0a1407a40ab873602aa190c1bb064109be137884a851b0a341a2426f84fe09ba1a3c44d068d07c62c581f08bc3177c33344178bc2105a0fec4e103f906560be81948c8711842774635829a18d2191c4ab06450f6e1ed864284630a94118470f9bee06243b1470d84260824644467b8cf605b411a470b82521c26514828f10e91c1e27188210dd11c162eb8b18886b2a7c21a470385ee34a2380cd2f1a6e0bcc60446ff92662d6448246fd8172052a0f8c1f104c90dfe495891f11ca0dfc46046a5906e247414489008bbb177458a828904e223fa2eec84719be20d2264c5dd16721a920b4c169134108ae11584c8844f29444418227141d06ce03681b28df720f4144893e8df3241c48188e106fe22fa37bc85d135a0a244e341e783ce26f215dc0b7057517562ed85d505ad1bc64c0896f048a2592114c22909dd14564b186f112a90d1628a8a9112ed0c5e13e834481130c5c0af8045011237f237ac97d0d4625ba32fc43f0cbe169427746f3808a37f2378c28910911456141828110ad06560ca85148ddf247448b83e3106d1bb60dc8be48dc331240dd8c7a8dbf06f40db8c4e8db73c1441d46d99a42324c0de8c5c87db04f403783ec850f0a3442d828710c909ee13d885a83fb097c05c81fc84df09bc14288588d9f316464681b919b11b3666e8c610372327a364ce9311dd19460f586508d8f0f841ef88468d83143c28446b98546052a028c02500a11ade27589048b3f2114418824510690a6e14d859f161a2212359c3d311311abe20d84270a11060e1b6821103051ab605680208d5724044b689168d53240435189168d2b2334480824111c51a4e46988c7117a235c1bf88ce8d2324544898397122d1a2e477890f048a253a343c04b08d50a3613f828b051a21f2341c4e10439104e17e82f7082519ee31582388afb18ac74842dd80da06c206dc2dd01b615f22c7c58f0b16055a33cc445053919de47d85791291199e2f085d7150910a60638428813302641f183d5112d19962e485bb0ad9197e21f8568853b155425141db8892076c25141a983520ba2040c29d0101194e31584ee800b07ac002448f891e2f1c17f8b60849b148c12680348ca3092c74845298a2a064a247cc6718d60be45e243c7891e162c1e34229845214a41e3464d87aa1e12320c42d036118fe31f8ca505ea32b231fc2fb05de32ca2fdc3d9145908962fd82248c7b02dc718463b94de29dc1f1888e8c73228c1ef889c8c6f12c4173462b8a56149c1e346298aa2156c2774627998232a41788cb087132f6466082ff1951011e02383888c1318243138d790a7a35c2313c53b0a8235ca311c53b1ab900764498623003a2fa2311c2f105e62faa310c43f0ad5174e07380e90295044608885d31aa5187e6398ab518d118266938d250a723482302c36f1af108ce0be819509ba08cc2aa83c68bf317042db856a8ba7358c17f8c108b8b056432045bf99420bfc5e945bd88d6052a2dac0b100410c7e45f8903063e241a06cc37d03ee036400c45a3939a21844f485a189562b0a236c24511b5115623683ca82e73c9c0b94019803208ec22a8472823f00a408f802915bd121e24388da879313740fc438187920e021e8c46d07a1121e24383a90742277a2cfc3e307aa21fa081c1070206008228ec56d0a3a07e21c4c3891da9167660a82f31abd164615280d5029516265858b368b070304063808e8113057c044814a8b0317b420644cf87ca133a2bfc4210af7023c0ea4045808a01040a545778f820d622bac521076a15b22b8c9710a11074e47688c71e52236a002c00503a506a600281a88963001425842ab800a0aaa2b2c0051475155600285be8577001415d4545800a18da008c005002108c600282308a6b))))) (q (q (q (ReplayFast.packedGroup 6 0x78c25384110aca1514774824f08e2020414f41e39bd62b62001c1e1047e289453689d714e20fa4568865d0c8e192c0018a6f05b6298476f865482d7082426d80b301de03ac09681bf036a08fc116810f1b9a18040ac80bf0186048408084a1030a129c322856d07fa310c15f824f03c60f54533816b14450afe12982bf08321bf41ea8318894f276c1ea89d4830b08fc5128a6d13ae0a545388a1314ca2b442bc86590b86193c5378def0ca905ae6f98e5515ca13042d884a70952119c2648b1309e613a40c28bd31936320434c82b502d618922b6c829145209b450a422d841215b20f1ca2914ea28544fd8df315ca078c2d985b10459195612789f88c5f275c42f83e30942276a104c4db016603bc0df82090f1e0f4e0c083d306de1e1a1e9c1810e2e364a104c255037e08243cd860102b2048408084a1052a0dae1e983df13cd0826104836906d61ccc6574295852a15fe39e828304da286226dc4db018a15b605984a107ad136e06280b301de06fc12a84a10afe1acc58585dc87af1b6c49742bf895e0c4c024802108d601ba12ac25506d20dac6ae42559ae60dbc6ab40b381de03ac0df81b5047e02cc12a8357057e136c6b78c17193e0f5c6ac44db8e1637446e685450e290afe11f8357057e1e3c20884db01021d722b2c1590f21136e12785eb0aca1c6a208c3f71bd2094a12ac21704a90e7e06b838f06bf16e43ca4255836a03ac07780b303fe036c0628251037e08fc250840504ae09541af82650b82386c208834f144e0e7c5104411986a31c46c78cbf1b663454011844308210fa63a28a2486af26c41a789d684af2894445828914e1036e6b78c17193e356417e8bb2816703bc09681bf047e066c12b80b302b2031406181210f1e03f408082bf1c860d5c216841f09b6036c1f48706852b1d1c4da4257837e03bc0cd835f0f3a06d425082570f1e065c04e82bf02d1095e1af8a1b047e07fc12582510b12197c2b68dc109d631c46748cbf1b82002468a81ab04ae18bc32a829486bf2c2c59b879883371fd40cd8d9706be36ea3cecd6f1aee0db46ac479b8f360f841ef84a110c91e6e43083e5094227aa3ccc26504c6137c410479787b21e5c4138a5d05a229f23cbc27307b2285a2fdc5fb146515fe50d8b0b02fe227c1ec889483df07c40f7857e8b8728940898a708acb170c2e385870ac91e562e085c904511e4e09080fd08451e3e3c78b368f23389415c429f853e30e46618d931b860bfc5bb478f96161ba2386c4dd09390afe38682be8f1b2c2c679462d86de0d8c65e42c3906220f441f82c3106504a64d8885f13b627540a78129160d01ae65c8c79196e01ac64342c981a60b22190c20718aa33546878d151a2200a419041858052082c6698cf9030a18b2386c70d198e081c68c46458f1a08263c782090c891e3e68b820719851e366b98cfb041632722e6c5c10b92173411440b9817207e23c5c63b144e29bc539832314b11e263a989730ce11e1e1b28d868b13162457f4011830e00423c2c1eb0ca21704132401181aa00423c1c41b084a109c15c857c84e32324417827111951e0613788cb051620d2361c6c3179a360417c8d988efb27cc51c477b87ca21023a0c53f12051a1e343812087d70fac02546dd8c561b7230fc58303a9033e29087ba8197187c0658bcb05f62f12065c2fd060231aa03ac0cf00ea032a343cdcd0d0d17de2fb8c070e8234b2341c68304011d061798d348def1d0437b47798fee1fa41448806819f34c40678bfe87db05141f6475d920a00244974279919623c413c890e8eab34bc5718c9482870f8c0a14749991a2b8c68e472d834e09940f78269004204f409f804a8e07031435246d990723244416448389062cba34ecc83040a32ba348c691042208145e7469197f6080c5ef439987321a42334cced191e082c699465f880a286c1d2856c8403080410e45f78e921c0c5ff459d8b3a355a21ac049086917d648088cd048e246a2e2cd2d16ee324a2b6c86f0e59105e3fc890112220b4448c4089811204e619e81de81572f9c3aa408983be016c2b680ab0ade112470e8503027204b4044865f0bd612443ae408983be15b4055856f0892140c09c8e171b960c74044874c815715b42fa88b5115622e405580951c5e22dc06a80d7114e22cc122839f180e35242348851192502ae2fa87f1082e17d445c88ab02721dac70b85c5018a22cc45880ab1149105e2fa88b9115622d470b882b11620e941f084170cd21a7435388a51c0a198c72f88a91be614fc12288bb0bee229a2fac1df1c5e035c040856d067638bc06b80d50db20ccc588844f0d89007e1cb87ff120e007c30341fb83f617d23bbc8e5120a09044684773860230723b7c07d01e91d9e61b86aa8adb1dbc09c84450ada077c534805b12d60cec3b3456d82de124418e81d9087e17ac0e5856d094613ba1ccc77312720e644974773873a0e8c49541398272051c0784771830e07623b7c1df067611ea3b6c8b9114e090c452476b826e381a1fcc3f910091da61d1839d13091d9e3b0874c8353115c0d4476592fe213c4be897b165a25e23b0c665088e2aaa3afc8b50d4622aa3aec5290e991d6664985cf1a591d5e315823a8eab1f04171844f08be08ea3a9c4bb012607523a8c189046508de315823680a7009c029474f837631da3a6c1df03b2) (ReplayFast.packedGroup 6 0x6fc0ee82a7093e12640968339052a1b9c045878f01620e7c064802f0ed60c54581832f00ca0752045cc530afa236c11181d3049500ee09683bb037e128424f81dd02520a542cb8889054e06d41768a97033a1b9c26a84d91c3239ac04e81930ea600ec1a684a5011604dc096845502fe02ba09bcc9f19fa080c691408b88ce088c390403b813a2224153812d0a0607540b1826d027e04dc045876b079e00ec1d5847d0466080c67e4129825a0eec0df84a111122b5414a812903f6314c107878f016203240178e1703020f3c384832f015d04a609683bb0942127c4448295044604b41dd856f060a0c4404b8e17031a0f340cd8128852b05640618dd108d60174078420f878e0fa4107820d198d095e1f6836b13d60f644f14233992a2ddc697411b845a02cc104848b1afa046c6d341ef89721ca2048c3fb0121033e2f780ce82e305c42da4005854a001206cc4d901b106560b8823281330af4242407b8e1e1f02037c4c70d060f2a035c3b3076e04b439b81df03ba17c40da8499093e06fc00082a700de02640ff821d018e160c2e9835909520f4c0fe819503de17741db839505da0cbc1e583ab00f601aa0cac2a7039e0654386409983be00041db87370be207740df849f09321cdc1db839505da04b412b80990dba074c383878d07560f1a04cc2a7039e137404c425798a615f411181d30ea90266096849d0312074c264870680df0edc1ca8159018a389406180bf1b9a04b403781d31df61c1a035c06b07a20a5412b82b702a202641f18a0b14b50fb625389d68317127c24c81ed03160fb2254c4a905a9136e26385851d4a00da264c67318a50fb61f6875685ab07b4315823b08420b52220c3e31311062e0c5849c87a31d242208ae307a10a563aa82950e710ff61fe86e10d990a5629d82951b2d05e60bc8c1680d729bc4118a7300d62962261cbb917a505ce014817288d711ac090428b92c621241f1895e84ff09fc145828112e909fe42a827f10f112a60e7875088ef319469944658d9e06f43a744418c46356a1e8c3d1194510e64ad895512be0a4c424427b84de268413d8954883317b473243fd8dbe1b32037c3ed00de3acc01043eb99322ddc69943e9993e08446bb43dd80be017401043d58b7217321e9ce4b1532187a1e8c53b19410f1e6e48d2284d30f1c13440b3816630c2125cd4f1a8e14e46a6423d811e0772037c0fd00dd08be39a8a24815f092c057822e830b25cc3388184809707446e6804a81a708f40698caf087232b2151c2a303e90eae2ff83d686f70cdc358435d8a32266a178c2f117e50cfe6ae8d6505e6306a190c33105c90c66613820b17e10a565bb8cc684f30fac010426d905e235c46e85d1119109962d884c284571b1c1eb42238f3618ba103c63b0c720f841f28a8683a304b43c941b3830e094a0d7c1211c4a06ca0cbc5ad1bd22c120c8c26d1065063671a8abd084e0f420bfc17f0d6617ec3f781d11135058e49a892f120a3a5c41d409d82c6065c04e822a830b1b540c68b5700820cb20b4c73b1c4a1bda0b1c09d02d2065a057c3e307ba29f45168a5d05a2209a048c5e10bb61794544408d811a0242035c155141501562dd8464803f16e402a40038e2201ac2e7872e8003000c22481bf067e0c6400f84a10b2e2a5c0ce82230ac215442ad80011112088c2ad812d068202bc3a981dc815f13540c8867103b9000609681d702c60ccc0578a8d0732000200fc31900060cfc2b085510892139c0df81b5094206742cb8a9706760ce41978e1909b204b422a82ed047e386c1328295003e15b40c2822f120a2afc496401f840e007c48489490cee1e5c0d742078afe081c1a78278840f0da41ae8e41040e340a14ac63f06f60c845bb8d5684cb1c1c14a826513ad0a5614a801f11ad0a5614a83971366269c13989e086af07743c48340867f000c18c83358942143218cc21b00050bae0ca84848593182c0bd42bf888a16320c8c9730322194a132c4a706ad098e64d8cf90416357212fc14b04be02d2125c88d10ea1fb41688886847b034c220843d1b3108be5148a7514b60b44412411399462ddc6ae400380060574089422d845a18b415f416b8a16164c1714113800606fc0778113088a04cc2f7840d02c604dc0ee8339155611dc22c81d482670ce423d4113800603bc0b580eb037e06d411f824b02c2222420682530b6e16ec2f68113045e04cc134813f03aa07743898aaf04c504ce0b0840d0bda101455783391225044e06a8161081a17b42dc88890266101411e8aaf04ca26f45238a451486287450685790225099655783fb066a0c54175837504ca191462183ab0d1e1a34319866b0592303c6ad8057193509964d889d90eb62722125c217000603bc0b580eb037e04cc0b0824b018e030420685bb0bda1014557826303ba15ec4b983151225098e19f89128267099413185b70266103216dc57b03b90a7e48f89cb0ff9095634b829e82d706fc0b580ef042e1e3c0cdc3d3033505ae0b58003037e0584077840d0b6e099416d85dd04a90b6e2ee879c857f329c657429f9b160d946cc424f8c0a356a116ccc71a7632aa104cdc51b2a0d9c6dc407b80f635da0f1cc9f0b9e35620b5c0030bda0584077840c81672f2460f8365184d000e07581bf036a03bc05984db041205ac3c7822d1ba2373405884a10006)) (q (ReplayFast.packedGroup 6 0x20e19e833b0105016619e809f0676000411f801702be03940a5805904a21b9c0418aaf0196086404285eb019228bc1fb852118da0aea064c0c90f0206f42c3862709620ba2064c4390ed209fa02cc001067608fc00b805901962abc30d8084810f0bf417d8bdc810b0e240de875e810708fc02ccb8d0a0100d65c986a880670e64104401f8c8a19fc20980c8802f0cec01980350532016404f803501420ccc019801703ae27b40af80ef0156005c0da8395012a007c735808303d609342ee811081070a6473580d506a60a943738bab1bfa109c3c1825f04620aac03b403581ce00cc1da801703ae27b40508333013e03bc01a8489078204242ae8e2b010e020c21482011542041c2e94083872a19cc037c20903f61a543bb8c7f00de020a01ac033076a005c0eb89ed01420ccc1ca80b9076a005c0eb80ef072a021400f81d703fe0254041806f006a16ac2478325037e007201ac2cd05c6117c01a86c706e60ffc34f869b0d4e1a2433a86630b961b6437d853f0d9102e637382e5041207ec34a8777010616ac106806e810b0b0c4894033802e075c4f68333013e03bc0af812d077a035c01982a51bee02ac0868591054602140638171037e062a019c01700662c442cf839503ae27b461481510dfe0f8420086a70cc60ccc37280b90a7e128434540b9889a0a32019c47b002e075c4f680a1066603bc0da8395012a02e4354807502c6092c6988ccd1816325c160803280df3084037896d0bca0c7a0b1c1e30899029e0538836802f028400b410d82ce37da05cc92f1226247c499883b126205444a040b381720f841ef885680a302cc028822c804305b402480208173264c1f28854814735846ba8179193d01be4a2890b1cc2210a036c12d04d1007e41b8919122201bc48b4017867a005c0b7809f01de133424880e70ba601b4249837703620984085825d046a13341ca833b003e112404e84fb077a169c114401f98a6087400f871b0516235446b88dd0c9a232a00fc21d18a6007a00bc33d002e028c056c30d0aba11ea051c017099a027c077809d03b213ec0af833b025a16942d38449072a0ef407380ad0ba62b047298df70ece028c1de8973070a04343a982b302c5027622484cd0ab2153c251829d0aaa04b404e81d8802f0cec00b401f83a61c1a00bc017003e016622282a8803f005c266809f0ba603cc0778095003e162c1258059076a17e44c6818d00ee02e20c6c26305360ff202cc01704960ccc077809500b206343b2807781a6123c00e82550b56019c2cc82c900ed016600b801f0496133404f85d301e6098c05c401f81de01642f5801f0ad5016600b80ef06660162051c07504c6028a02cc3bd02da0e545f3849b092a0f545cc81d90e461d9c2c4821d04d9005e07782e1002e016420e864880b30e541998059115e22d441588b700df05445054059899a027c2e980f301de0b8400b80590172162c131868507fa01bc1d540b9915a247448b88370dde176c148837080b30ccc170815f012a1b9c0698dcb0b160b9c05c82d50dde0162170c7c105320ef216ac26304aa229200bc0170dce03bc1ca81d90e9a1d4c22582d508a612d216ac47b04da1d9a00bc0170e990b0e1bf892e857b106c1f942b78b0a2632086c01305c204341f783ca85470e046fb42a18de21bd214ac98f08d22642145c15712be0a2c7238954851b2cb448140b580da097432080b482c70ef431b83d50725014e14a81630542014c1058c1a82af0a340ab42a182c6014c5f742959936014c5e9405980b22332143c241048e27f2109c46d1339014e0138f1100a503263bf867f0632084c10582ef1381016606480590e61060623d81d30301055e0ab851484db01d43b682638b5600740dc848e84ab01d42d582110d85092e024846306760ccc173423392ce09dc426422f97aa0c046564219851a055c10c422b8b5a07543a98b088413082435442238b8216dc251421384262f5a10cc23f0516257c1a7895484272fcc1058c2e841f168c4da41c588d20712104c0830d461be2041c8c3127223a4041892283f71a4c46641e38d46199a0c6c8b90a9622b20c0c537090e35220bfc8cb1d42235a0b1c21304c5055e38f8286826f0a8c1e441298006077a06dcd33041633b2064cbdb187a082c5fb40af84561dec4a4409d895a10fc298408b8b4e169424b84490afa1b7426c82ea80ab16e402a4081831e2d5c2c9864280cb06542be40038002000a01dc2550411000e19c80650116127c250803b03fe06fc0da82ed013a1424711834909a6386c0408002813b022c24c812d007601941e1846f1c3a39240ee84ff094207fc176832f018a263410c81b50d7a027420280af03c502762ee85ff03c5019604e803b01160bb419c832f018a087424f84a103fe06fc0da812d03ba01942c4819b0dfe1d643c583d30e31027601d80c1018e031410e808b093e126425081ff037e06d409688890ade199456a81dd08de055c197857b00ca1d8c0f88e3d1c2e0f3c0cd8405015e036a045c03b093e12841dd806b018a142452b81bf1c321abc71183b707660e54096845503ba17c415386c1094a058c2ee831707560b0c74582a1045d019624f849905aa07b4392403b80760cd401d806b037e077424f8499025a01942338dc70dd611c472487530dba38d426481d309063682032c03b00d6) (q (ReplayFast.packedGroup 6 0x241414f891282d3272c467408382d2020a065c169019503760b480dc813f05a404f40a382d2028a0ddc1690de505060b48140835305a40d441b982d2088a0d9c1690d5906c60b485d2808b05a402241af82d20aaa0d3c1690a69067e0b4850e816f05a405b419d82d2102a0c7c16909f106360b484ee829705a40a5418b839e2e1a0c0c8db12ae25844ac872712b905e6226890082b305a40ac85bc82ef05a42884173837e0c720b8c59d02e20bdc1778c0e82e3354c17e8c1082df073c741405b80b613d4649416b887a06e40184169854e02720b3c4d70d0904261c2810882c70e14575406f812601ba09dc5c702750106020822082bf04b439641479be60ac20a0c4470699036622380d88277138412f412188561e0a042c085121e237414088468237312c63e81bb171d043624684bc816720ac05984411315041e407807110b9032e065819e820b04540b94101876a16b207ec0a1000501fe101807e81f737dc0ca87c0808716b43a98043045503c607884771a9d03c60788d4106ce34ba078cc6506ca34aa041c5b90b82172404140e591b6267c12289b881bb11146e580cb08e503466e9851c8197158c2a98678819300441a040b9981a082c5f640b5820a0d6a057c30f0a85028e70e85030a51027e1af838a812b0af4173407f98ae342c03f8cd7012a18c467f8c8b005a18340548d1880ff0254318866d0146346c04f8cf701d601fc5fd409f837e322c11f809f19fe08740de88a4814712440df8c8b0c922acc09d8d1909b60d8c1768d131c86137c38d8478813f08fc629409598ae025464582151a15027600881dc812b322c0de8cfe8117022c61f8c2705f630e2045c08b05fa0bfc6e1408b9b320c046c94085810a0a3c14488ca810b20bc1418834810713bc1558ed107e10206008800280ef086c1df406f845619c2031c0291e5600c202dc4150a8214f466440598ea60d02029c01103bd01460e2831a8097198c1674047929223ec420803b8c2214fa01bc4470ae100d60da8088806702bc1eb4031805205da00ac5770b11003e007801500c5008617e82ef1859007e52484c3037a1bb2004c90b0012251200bc26f0f0208cc13d401182be00440a08121002d0046050801702be00840088dd101e10046008833b02be027c00b80e5029603f407d80c3003d008604f80110676005c06180bf01ce174c07e801f89962e6a008c0a1002e031419d815f003e004404f80210062016c0788e0305d2011c02c82bc8063005c062815f01ca052c0808f2f002e15140af814b000203f419d81d9082200dc11540218676005c06180bf0022027c00f80c501de039c2e9854501fa04041be80211e5e08d4019809d006100ce00b80bf0186004419d809f0ba603f401080ef003e039c062854506fa08d40808f2f00620ed42ac8333094205aa018c395057a074c1bd863f006634c46a683631a85004600f8017018a0cec0af80110062373c70180351e1a0e6436286950d5100d66e7850d03a62c5c03a80348063005c062815f01ca074402580010062156c2a881d9039e128c314403183660762008c01f002e030c062833b02be03bc073809f0ba615140968687006202740968101072a07640e4801104da074c01d83af05421ae41fe82750d9d00ee0ae83bc8063005c05f80c501ce15141be85d3020203bc0eb80311cd615642508080806304b428682bd0116063a00fc017018a0cec0af803b00a2007c6e7805b01e2380c2b782e9089e109c19b84c90301007e028809f0076000419d8017018a030c05f80e502be052c07e810103a200c40108545012a0764029801f06261ba4208401f8a3608ac05a801e80a7057c00b81d10062040406280951dd2094c14b874d05ba007c2168e4280a300ec00b80c50676057c04f80511b9e380c2b781d300ea244c24184ed1579014600b815f01ca074402580010ee20cec00b80c501ca057c0a581010002151411f82530ad2025c38d851b033625a408881e6803f066c4b48aaf003e26f201dc017018a0cec1ca80ef01ce0ccc0ae805106ea0ed404f8545098a3ba4029838503a600cc6988c5f19ea350c01d8451044a184a029c017018a0cec0778333013e01440738545098a0ed40ae839503a601d401989131a6235441b78d4c80a3005c073815d066603bc1ca80c50676057c04a83bd013e174c2a280fd020204b4211851b0062014c055805080a717e438d8017025a14bc0ae80c3018a057c04a868700a607640e480111df6095c05183fd023625a2029c5f90e36005c0ae8333017e03140af8095036a075c029852301ba06bc03b81690d55014e77d81fa80a3034c77d805111a100ce0b186a8803f066c4b48052802f005c266801e802f02840af801f028e005c00080f0803f028400f80170112007c19d803300de005c063815f01e20f040df842e80df0cf400b801f02be075c07880d1067600cc24480d503f2380c19984a1152e0e640374033867a007c00b815f01e203540eb8083018e0cec70183990666113c019812d0d8a2c442188b971c3a069a041c33b003e005c0af80f101aa380c0eb8333067a0e6405c40598a92067200fc0a1067a005c000833b00b2020c04f847b14d22a040af84890a26157c23386e709ee00341998afb012e18f400f8085043209ec7298587092613f2042c33f0b3a083c1b0839d13a5) (ReplayFast.packedGroup 6 0x3fe008844715320b6a07bc3bf018701dc040814a80ef157c03b4079815a00d45ff8bc1005603dc0da8c0906d202040618c03058a19bc5fe860f00f103de0568088818708642fb40b58b1e387204dc3850479005e00b85a880e301c404d4017802e161c0ab4097845e1d4a03ec13b0a0d01ee36a89730b5a01ec6f4404b86a20332004c00905e22fe2004c2f305fe3432003c311004d00160028003108500164988007127601f40a7839b000a23f400480971289002600288fd000e24ec03e814f0a2e24c41cd810f07ce002430c8942801301f40a7890b000a23f40088803126200244a683e5058e012c3714009921601f40a78009048e23643728a57000e0ada004c07d029e242c2f1810f000a0f9c47e80071276145c498839b0022200c0a682ad154e2a74330894d09ce195c20c830b12850016003893b00fa053c28b893107360044401814d000a2364278890b0502091c54e4005800e24ec4988009129a00144a2860301fe250a002c009129a001c49d807d029e145c498839b02c2242c5538289047e1b941ed80d50ca208d44a185c108c2042c00240098022077c00489450bda242c2c38007127601f40a7851712620e6c0088803029a0764372811d135500264858931000e24ec03e814f07360fec1f08e63116e07643728008812f399c485407d9262001c49d8889128a0e5c485823900fa23640088803029a24c4003893b111225141cb83e108021a7c344825911d603dc201894306863a5203ec931000e24ec4448945072e025a003c07d111201f448583af02c2035c096814f018608fc12386e511b2045c52b852d000e37a411580c70b0602d2061c0111006053403e890b0186253449883e509d60a2438285af153a0e9c19c89188187087c03ec01110060534498894507c206844a6807d01862364498809787c2242c1408e4680fb251406b89310022200c09683a3074a24640a782d9068e17ac2908097124a242c0c682cd00fa17a4252847e818706844a689451262051c1d2814f04a2030a0a3c1a1129a242c498894507c20044401814d1cd21a9c33182010186092c3728146849706844a68945121624c473188b703b208e673388fc8403242c4a2893107c239a435386630022200c0a6823f04a2051a0d0c94512620f84268890a825706843c24117875e12ba07ac5e702a601c42f9828501ea1984095861d022d011e723804682970eec0308088816f000c0088238816b052c05b80b483ef08040fb424183fe1d2a11ec2e305ca109c6c8423b88ae3962114c56f11b5087e1d781610b01030e2f585050ae902fe70b876b04510166494874110710126345883105122382001c0530022000c05f80c3002208f404e80590092057400881cf01990006000805280b304a4116815d002201640ee4027804e11ea094c0110251083610f823a82b304442d5820d00e90396072877d0482091c4ff40498b5a035c05f80c3025a01245f3808d02b1081e20f820683b3076432840278622009a07dc42b01f5088e22d82228457002c11540a181420c1a06dc07f01b5090e0968428810f021c1c4423583d608d2103c42d09b215f20a7c243128e0ce44868243128e0574422814f1296179c1258243128e081c0ae8845121a0a1412642078486251c0ae820684970abc48d890d1296179c1218947067a0cc44028355124d090e12582070486093625088b88487092c422824304960934422405d80ba385a0ecc52b03b10936135890c8497014c250894f121a031446d82831d420f7c499424387c224ca103c94f108a081c121891b0022252c4868289100a272c198892684870ce4103c845121a253c4a3820709a108c6188808881332c7455b852b0131087e72785270571084e10989f1136e090c51a4213850e084a0cfc3e50c6905b60cf8a9681f7106c2128189046d02ae05585ad05be03ea01cc88902d9009e44480eb005e37c4076821f0ec200e2011c0270b322f540118c44801f02840074109861204220dbc22d08ca313462081b718b1046e5c7811b036e06f462841758a06096a01cc03f0071056e46681039202238c0ad88f280bf1694118405d80ba017c081406b802201aa031cc21029221e201ac035180e02840ef81bf006a301c21b80a1025a018c6a4831102ea107436e847b11120d5a031c467036a317469e8d491a5a10ec6a38c9300c604546904239801e099a01ac035009a08e42e24035809a00d211cc2ed180e34b421b82f305fe34d42c68d4882db19c41a040b981722f420a0c45902da05041df42338122101a03fc21100fd08c62d3818c805b115c1e240278056009c0168bbc845f06840ef422d837e014a115c0130869021e043822e807300e4196422982c21642112c0110fe506461388191106a09dc478419185020642111c32905c50706250805280e70704039842082b3030c0ac4045808a064a110c73b0c021bda10dc15d0dcd025604a88890a1902564448e45012906be55181af09f50866223858c842b0844369420f814236b209dc5c1027608e2104c681195d070e19381c283f715b44d889a504e6276a0e1c1c31479008636281fb05f600820fdc1fb05ee0bd461241fb8ee635fa0f3c2cb03c7147c5cd41d994ae02620ebc4ab1d15070e50e881b01762912083c107101e26b44e281c31375074640789bb135a2c944e241c99262)))) (q (q (ReplayFast.packedGroup 6 0x40ce80f10356042407687010eea0dbc06040238002314c00c80ad00421024094800101da086c04a8159038211242ab8a9702ee135435e873b0305008609480c8803300840408019000208c2010c02100320afc04e80570191008600c803700020ce401081e31e1d00860998019813a00dc00c800118a604a446680010042008c38e802f0141008e01b80010ade04a40108015003205f40e9816101f6393c020803d005e05c2010c001011204a401b80d3000215bc00c81b5037e008c629813b11b614dc02d817b0c6219b401084a1044100862b7808b0042010c6fb81d3006a34c42198c0a806f014c250850d004e0274032844902e601140298081006d019600085030bde05b2022c019000237dc2248045010212640cf867b0b5a04d40a2850d0102000403280270a060332032c5ef0819011600c800103b6162c02a81e8803301b40328019016207e4213800102c20112036c129003202c400081f9002a07d470b8093083e109c0b9806c8127128402c4065803202c40fc84e103ea0194094841f084e000400a80891c2e06fc036406582c2014c04e81bf1de604fc395840c808b38f470b8044803304a400c8001016e02fa02ac0530122058a00cc0550002016424f8065055200643e0813d026a05140d4847b0cca0332032c4a1093e126402a8015000215bc03285f1012206540b18763039e07cc0cb802100061cec30480c280cb000424f84990319015600a80010892009c26c806502e60b4c70e85030a0e03640b180910f820154021809c8123062404e40658002128404440598002022400ac053013a00540df80378f12032200ac037002a009c24f849901da000414c81af013a01ec0f78162806f0004250849f093217c401b818d0316019404e403781da000400184a1037e013401b8035013a30a40c7878902aa024411981c700b21a9a01bc95101da128400a849f01ae00da01fc17502c9005624f8499037e03b4000809d02fa02dc121821d0b06038c01e803f002a07540c6838d0336199437f8118803b007403440678002126424f816303da05aa02bc4bb0126019a025c15300ad0046008804a806304b401841b3825a0f72033c01100cd029600880a480cb04b4032400d8022003202ec12d00b9025e0088096816b04b405a41af825a081a031c01100c5033600880cc835700440e841a380220722083c011020d068600881c2810704b4041409f825a027a0cfc12d046d06760088da0833304b41ea418f80220fe20c6c12d0db9061e00887788307004420b417d802237b20b8c12d036505ae096857c82cf04b43104165825a0f0a0a4c0110291058e096849c82b70044272414b825a10c20a3c01110250506008881682630044406411f80221fa208ec0110fed046e008880882170044405410580221fea067c011103903160088810817b004440a409980222002046c0110fd5017e008880680af00443f7404780661774023404b825a02f4271808d009500c62248ef106a2017a00fcc0f17a600c4116801e8063015c01280310c6219b45bb8111155e305c5e1813103ca306c0b38c1280af0004062830d060a2f4c5fe805701310316607847b17a6009c60d8bc3018a159c5fe8211096618c43368131182d03160138c1b17a630541b68001042a2ff202bcc0f182a05c40c14031887a015c0188bc28133009c60d4073848e053a004c0091a12340417c8bf0803b00440ee8011037e07340e7808101320204000812d093e126400e806708c625cc03d83870689019e19880cc803b02045f3801d0222105a00ec4a1010206d40ff8703003a123c2d5811d00ce0412034c001002200140298081037e127c25081dd0ea60d0403480c5019e17740f880730c3d033e012811101fe033c02140a58e260722034c901082e1d0c75d873e809f054c0854025828e32846ad8443056a3064012816518c6046c01886310cda05040a581111ace01a408f8613009e17f40528d75132a058c127414b96ee356a0a3c0ed028335c46ad8d7506d2046c2078ca0827708743048228823708b408d4121922e240437786a51d410166331805881e715e426740999bda00f4121403b8022077c588803b0b0608fc04c80bf036203cc0018011029e1fe448089130bc6128441b89010d4a067c48e409980222c4411f800303be245c48088371d2e247404c8120807700445888ded0076061c12141218c362e5201dc0110076077c1a080d5837e1d4a01dc15d162208fc72781e101aa08d40e0883711e6247401d8900823b151c1c182ff0dad036600080888037000406c400d803600342bd81a303bd01960c48064823325441de8034822f09942ea410b969e130207fc469029d03de0cc8523004e3c3a06cc0810111030e1138a4c8183316c64781bf19b6347406186310c1a0302061c1ab02d634cc0138d30818300a40548d2e811f06e422481ae80733af41ac821c806f388c28484d3071d009e223808f0b1a00e401b80270006023c0968077015a111c555847b03ce15340c7819d0282161c09080d902b6064408c4027811e009a01bc08f006d00e604780c1006f00dc00881dd002200e2060c0ad00ee023c01380031c2e05f406082990a0a374c719815b032205c2060c47b011f030c008812d088e03dc06080c7021603fc23a81df03ba115c07e808f034609e2085c4471c95) (q (ReplayFast.packedGroup 6 0x322014c0ed01de000c41b8017072a0054140896d122e01141dc853302b5006e1068ee880130024013801b00aa0bcc014807f0085002600480748053082433e82051909009601885ab010e0bb4001800503820ee41da80c90b5a088c19580570bb900160a780290022057400a8025000a012408f861700b901260088025000a00a402c80150512011402f8617066224a2012c005002a00a40088025047e012402583a705ee0cc4067812f0956049435f81270245012e0ae823f002a01140e2818715a1012600a82ed00a20e9c198815d008a0292012c04d002a00a4008853300b60094592805107420cc449040258022027402982ed08f6016c03080150bc600a40ae8045048a00942ee89e51396196c35a83310095009600a8073002e04ac0248024809723d4494804b03450186299815d107a1c9c02ec3311071016e00a802902ba01140c3811f0b420cc4082405980520bb423d802480af014c1bc809c802b014c04080150382243a00ac0051202015c297817900b20054483815d106a24142ef84eb07ca3c5c36586d10d6a1aec25f859a802b001402c811d1202015c1988903002a15ca02cc909000a015c297817912020ea408e86b714f5015e02b83fb0021015e0a78889121100a6297802880ab19a406d869c809f08746298016807b01141dc850c806b00f401781b31be1005e4658035002e05744668005044a013c0b48017008a0212027c331002d00d619c8016803338740138ad4802f234400b8003105d005e46b83e1002e235c0a880051c26383200bc8d702a200141f08e0d0d4e198c01a81c11196013c46588d707c2043c30380170322120400c404f8a7e050201ac1c1132e235c0878034808b128409c4009801216aa021c775041633ba01cc1a5056500ce0e08003067200cc01c890f0006211c19c8043000a017c07a88bb0bca011416b8ea10bba384c02e80b51de62312021c1c1129100e60018339008a010c420883500720014255859518660c8c2ee84c70285010e00280431d2e013c1978902809f3ac435086bb0bb23c0a021c0030672001404c890905120b4401ccde11d2e0cbc491403591963a5c417402b921224e405d8098805303fc002401f84a215ba00cc3ab010a05fa00bc1c102ad004e00b80070025005e00981b7191e34c41168cdb002e03b4016401798b6207c318860d005234bc0548d1c80272ffc0098c0d18120dbc01b81ff17a206dc0d640138032302400b8013089200441b48363006a301401c83ad1c4500665e08bd100220574604801f022a06f4250882a802f004c22480190106013c604801706c6135c6024013981208b40218c0b08762f04309866f0c1e00ac00f80a917c5002610180088017002c00981610295013e4448010806316fc64d40178062005a025c27d01e5010e03b8078805b07fc00c40218162034200dc6910171005609782cd0695004600d8011088a00b400d804b076a012c00884450382006c00a80dd0932066400082a90f8205cc013804317310056008801b03820082008c011036a014a008c01b0382012c00880810762023c0354011802a00dc02780690192012c24c849f033200dc000818500ce03846fb84630726031c008404f8036012c1da80031056013c0a8814d0215013e0e08003016622dc027897b12fa26044c184eb022d013e00d81c1011e000c0598395009e262414a8991132613ac6e2404f916e03fc5b2401b8096006c0708129009e06fc24c849f00aa009c02182bf013d015609480150096006c07080df028a00dc034819308c61174066404f8252016200dc04f00360204030401b8036013e025804f17ea0e44292816300b1013e00a8001009e02240008499093e01ea027c04f047600540348036809f000402782bf0add010e0e085890085013e00a8037004e13fc0348be700aa061201bc1c1006d012e04e81290095007600e805280970324116806e808b0524610804b00c5010e000821d006f008c19780168047005c0298037066200042f881bf013a008c24f84bb00ae02ac3c4403780a6005c011809d00ae040400c402381aa0272010c0810195005e0298017003202c4040839500020324204849f0942126453c821b01da08b43c783b9075e0b940108137096e074c078807503410086000818d012206540e7810c802f008c0948001006e005c0db8957116e046c4ac80f912a9005e0108017066a0ee400c4037803200841dc80170892000419a81db092a011200bc019004210240008037002e127c24c8167008601160b581d2808700dc0008129002e127c00c8021081212640b384a1036a008c0218045013603c40028147139203e44d840458252005c0da84a10002008400c8409006e127c24c8167008603b403a404380020c9c1f54017806e04a400c80210046005c6e5815d02ae03b410d82e707720ebc08881070301005e00c8021081204a40008495093605740b3801711b601140218469020e255a022c8b710c626dc05e89cf0bc61dba01bc01900421024094802308ce00dc06e815d002e0014021c043011a04c40eb80c48087130435f8615009e216c4d78955029a01c201bc0210046128401b8005028e27244d882d10e123aec0fd40378252008c010803709321284222846700320e5400082a9033e0ee41d788db01ca084c27585d706ba02ba01bc4670032) (ReplayFast.packedGroup 4 0x7c00d80a714220a2448e80450526245a00bc1ff016d003e00780168027004c01240298052005a006c00d013900860ff8020805b07fc2fa402b9de60272011c6bd0139007e0098c96803b031c00b401b80263232004c1ff0011004e0008013003e006c00e401f802201140ff802d076e008a00ec01d002d006e013804e802700dc10b802f013a004c00f801b0112385c015812908f500ae01380330032122477981f6803700bc00180c7013a004c2c181e1036207f41fa83950382006c1dc83b5034e014c01581cf039612ec584815e803f00bc00981eb003e000c0f0839507ea0704444802a805f007401b402b808e005200fc0bf0021007600e8013825202dc02980fd000e03ac0ff804d0026003e075800f0139004e002802915c6004a007c00f02fa00bc0768583006a083c00f8039007d00a604e80050075006e18680328013004400483030012086c1d78320801300241dd83b3076e005c1ca814f002a01cc351863f09e200aa004c00907720042004c05301de03a400480030dce006c01e850d057a0ef40c982a304923b040dd401b8036000c02981b50022011419386f70225006e00b80ef01da00240ac80e901ce03bc0018459000a01042b186e712d605bc03e400981da03bc00b8029001200a407780e70036001404e83b9012e))) (q (ReplayFast.packedGroup 2 0x16002808108f6001c0008003005a005400f801b0502029a003c081004a002c003800e801700040058013000200a4005c01d004a00440138161077203dc0a58665001625ac0064029804a070400e8003000200a40408120805305841dc85ef0296140c00580a30019009600180010102001423d80150052) (q (ReplayFast.packedGroup 1 0x17bc1dc80f700320084011810280070024040800303820482004c0070012001400580070002020400c8e170056004c24480270481002e0038081002d) (ReplayFast.packedGroup 0 0x2980010102001c00280090006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20165 : (runProg 6 (evenMask 217) (s20165,get4 s20165 0) p20165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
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
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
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
  intro h20 h74 h76 h82 h84 h88 h94 h96 h102 h104 h106 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u118 (R u104 (R u102 Z1953 102) 104) 118)
  have u98 := (R u118 (R u104 (R u102 Z1962 102) 104) 118)
  have u110 := (R u118 (R u104 (R u102 Z1964 102) 104) 118)
  have u70 := (R u118 (R u104 (R u102 Z1966 102) 104) 118)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u104 (R u88 Z2901 88) 104) 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s20165 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4780 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1289,(R Z5653 u96 96),Z1289,Z1289⟩,⟨(R Z2476 u40 40),Z6820,(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3327⟩,⟨⟨(R u15 Z318 15),Z5153,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1512,(R Z5867 u120 120),Z1512,Z1512⟩,⟨(R u49 Z2712 49),(R (R Z7216 u82 82) u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3703⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5258 u20 20) u84 84) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1838,(R Z6250 u94 94),Z1838,Z1838⟩,⟨Z2998,(R Z7588 u98 98),Z2998,Z2998⟩,Z4028⟩,⟨⟨Z935,Z5380,Z935,Z935⟩,⟨Z2212,(R Z6568 u98 98),Z2212,Z2212⟩,⟨(R u127 Z3151 127),(R Z7740 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4424⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4885 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1343,(R (R Z5732 u96 96) u106 106),Z1343,Z1343⟩,⟨(R u113 Z2528 113),(R Z6843 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3460⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z5191 u120 120),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5986 u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u118 (R u102 Z2799 102) 118),(R (R Z7245 u82 82) u94 94),(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩,Z3761⟩,⟨⟨(R (R (R Z721 u70 70) u94 94) u110 110),(R (R Z5286 u20 20) u84 84),(R (R (R Z721 u70 70) u94 94) u110 110),(R (R (R Z721 u70 70) u94 94) u110 110)⟩,⟨Z1990,(R Z6310 u98 98),Z1990,Z1990⟩,⟨(R u127 Z3050 127),(R Z7638 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4192 u20 20) u84 84)⟩,⟨⟨Z1051,(R Z5521 u96 96),Z1051,Z1051⟩,⟨Z2250,(R Z6660 u110 110),Z2250,Z2250⟩,⟨(R Z3201 u54 54),Z7788,(R Z3201 u54 54),(R Z3201 u54 54)⟩,(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5069 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1395,(R Z5770 u106 106),Z1395,Z1395⟩,⟨(R u49 Z2550 49),(R (R Z6905 u70 70) u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3559⟩,⟨⟨(R u76 (R u74 Z488 74) 76),(R (R (R Z5215 u20 20) u84 84) u106 106),(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,⟨Z1726,(R Z6054 u70 70),Z1726,Z1726⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),(R Z7284 u82 82),(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩,Z3832⟩,⟨⟨(R u79 Z749 79),(R (R Z5303 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u104 Z2081 104) u120 120),(R Z6454 u98 98),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨Z3091,(R Z7674 u110 110),Z3091,Z3091⟩,(R (R Z4230 u20 20) u84 84)⟩,⟨⟨Z1129,Z5546,Z1129,Z1129⟩,⟨Z2301,(R Z6719 u70 70),Z2301,Z2301⟩,⟨(R u127 Z3253 127),(R Z7845 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4657 u106 106)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z5111,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1493,(R Z5839 u106 106),Z1493,Z1493⟩,⟨(R u113 Z2635 113),(R (R (R Z6988 u70 70) u94 94) u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3618⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5236 u20 20) u84 84) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1811,(R Z6186 u82 82),Z1811,Z1811⟩,⟨(R u113 Z2956 113),(R Z7444 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3878⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5337 u120 120),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2139,(R (R Z6518 u94 94) u110 110),Z2139,Z2139⟩,⟨Z3113,(R (R Z7701 u94 94) u110 110),Z3113,Z3113⟩,Z4298⟩,⟨⟨Z1235,Z5576,Z1235,Z1235⟩,⟨Z2361,(R Z6768 u94 94),Z2361,Z2361⟩,(R u63 Z3270 63),Z4720⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4785,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1295,(R Z5661 u96 96),Z1295,Z1295⟩,⟨(R u104 Z2497 104),(R Z6825 u110 110),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3372⟩,⟨⟨(R u79 Z334 79),(R Z5173 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1516,(R Z5872 u120 120),Z1516,Z1516⟩,⟨(R u49 Z2719 49),(R (R Z7223 u82 82) u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3719⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5264 u20 20) u84 84) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1852,(R Z6264 u101 101),Z1852,Z1852⟩,⟨(R Z3012 u106 106),(R Z7594 u98 98),(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R (R Z4122 u20 20) u84 84)⟩,⟨⟨Z961,(R Z5399 u106 106),Z961,Z961⟩,⟨Z2235,(R Z6588 u110 110),Z2235,Z2235⟩,⟨(R u127 Z3162 127),(R (R Z7755 u98 98) u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4456⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4895 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1350,(R (R Z5737 u96 96) u106 106),Z1350,Z1350⟩,⟨(R u113 Z2532 113),Z6851,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3488⟩,⟨⟨(R u1 Z424 1),(R (R Z5196 u20 20) u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1619,Z5994,Z1619,Z1619⟩,⟨(R u63 Z2811 63),(R (R Z7252 u82 82) u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3765⟩,⟨⟨(R u15 Z731 15),(R (R Z5291 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z2009 104),(R Z6408 u94 94),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3061 127),(R Z7643 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4200 u20 20) u84 84)⟩,⟨⟨Z1064,Z5528,Z1064,Z1064⟩,⟨Z2259,(R Z6676 u110 110),Z2259,Z2259⟩,⟨(R (R Z3226 u94 94) u110 110),Z7795,(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩,(R Z4580 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5074,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1416 u20 20),Z5775,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R (R (R Z6913 u70 70) u82 82) u110 110),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3572⟩,⟨⟨(R (R u74 Z510 74) u106 106),(R (R Z5223 u20 20) u84 84),(R (R u74 Z510 74) u106 106),(R (R u74 Z510 74) u106 106)⟩,⟨Z1736,(R Z6068 u70 70),Z1736,Z1736⟩,⟨Z2912,(R Z7291 u82 82),Z2912,Z2912⟩,Z3854⟩,⟨⟨(R u79 Z753 79),(R (R Z5309 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2096,Z6482,Z2096,Z2096⟩,⟨Z3096,Z7679,Z3096,Z3096⟩,(R (R Z4238 u20 20) u84 84)⟩,⟨⟨(R u88 Z1156 88),(R Z5559 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2340,(R Z6726 u70 70),Z2340,Z2340⟩,(R u127 Z3257 127),(R Z4672 u106 106)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5131 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1497 u94 94),(R Z5845 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2664,(R (R Z6996 u70 70) u98 98),Z2664,Z2664⟩,Z3633⟩,⟨⟨(R u76 (R u74 Z604 74) 76),(R (R Z5243 u20 20) u84 84),(R u76 (R u74 Z604 74) 76),(R u76 (R u74 Z604 74) 76)⟩,⟨Z1815,(R (R Z6196 u82 82) u98 98),Z1815,Z1815⟩,⟨Z2972,(R Z7479 u110 110),Z2972,Z2972⟩,Z3882⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5356 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2147,(R (R Z6538 u98 98) u101 101),Z2147,Z2147⟩,⟨Z3118,(R Z7718 u94 94),Z3118,Z3118⟩,(R Z4344 u106 106)⟩,⟨⟨Z1260,(R Z5581 u120 120),Z1260,Z1260⟩,⟨Z2401,Z6784,Z2401,Z2401⟩,(R u63 Z3274 63),(R (R Z4751 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4818,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1303,Z5671,Z1303,Z1303⟩,⟨(R u49 Z2511 49),(R Z6830 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3392⟩,⟨⟨(R u79 Z344 79),(R Z5177 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1520,Z5950,Z1520,Z1520⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z7229 u82 82),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3733⟩,⟨⟨Z685,(R (R Z5269 u20 20) u84 84),Z685,Z685⟩,⟨(R u104 Z1863 104),Z6276,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z3016 u106 106),Z7618,(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z4160⟩,⟨⟨(R Z966 u84 84),Z5413,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2240,Z6600,Z2240,Z2240⟩,⟨(R u127 Z3166 127),(R Z7760 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4484⟩⟩,⟨⟨⟨Z88,(R (R Z5060 u20 20) u84 84),Z88,Z88⟩,⟨Z1381,(R (R Z5747 u96 96) u120 120),Z1381,Z1381⟩,⟨(R u113 Z2537 113),(R Z6870 u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3495⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R (R Z5201 u20 20) u84 84) u106 106),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R Z1631 u24 24),(R Z6016 u110 110),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 Z2826 63),(R Z7260 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3799⟩,⟨⟨(R u15 Z741 15),(R (R (R (R Z5295 u20 20) u84 84) u106 106) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6426,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z3073,(R Z7649 u98 98),Z3073,Z3073⟩,(R (R (R Z4210 u20 20) u84 84) u96 96)⟩,⟨⟨Z1074,(R (R Z5535 u96 96) u106 106),Z1074,Z1074⟩,⟨Z2276,Z6688,Z2276,Z2276⟩,⟨(R u63 Z3238 63),(R Z7816 u101 101),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4628⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5081 u106 106),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u76 Z1436 76),Z5788,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u49 Z2610 49),(R Z6943 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3591⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z5228 u20 20) u84 84) u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1782,(R Z6084 u70 70),Z1782,Z1782⟩,⟨(R u49 Z2932 49),(R Z7344 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3862⟩,⟨⟨(R u15 Z762 15),Z5327,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2108,(R (R Z6494 u94 94) u98 98),Z2108,Z2108⟩,⟨Z3101,Z7686,Z3101,Z3101⟩,(R (R Z4246 u20 20) u84 84)⟩,⟨⟨(R u88 Z1165 88),Z5565,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z2345 u101 101) u110 110),(R Z6752 u82 82),(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,(R u127 Z3261 127),Z4688⟩⟩,⟨⟨⟨Z261,Z5137,Z261,Z261⟩,⟨Z1503,(R Z5849 u106 106),Z1503,Z1503⟩,⟨Z2687,(R (R Z7027 u70 70) u110 110),Z2687,Z2687⟩,Z3642⟩,⟨⟨(R u76 Z616 76),(R (R (R Z5247 u20 20) u84 84) u96 96),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1821,(R Z6212 u82 82),Z1821,Z1821⟩,⟨Z2981,Z7572,Z2981,Z2981⟩,Z3980⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5366 u96 96) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2159 u10 10),(R Z6549 u98 98),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3122,(R Z7724 u94 94),Z3122,Z3122⟩,Z4368⟩,⟨⟨Z1268,(R (R Z5605 u96 96) u120 120),Z1268,Z1268⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6808 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R (R Z3316 u96 96) u120 120),(R (R Z4768 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4855 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u74 Z1324 74),Z5704,(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨(R u49 Z2524 49),(R Z6836 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3451⟩,⟨⟨Z364,Z5186,Z364,Z364⟩,⟨Z1553,Z5966,Z1553,Z1553⟩,⟨(R u118 (R u102 Z2789 102) 118),(R Z7237 u82 82),(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩,Z3756⟩,⟨⟨(R Z693 u10 10),(R (R (R Z5274 u20 20) u84 84) u120 120),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R Z1893 u38 38),Z6284,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z3025 63),(R Z7629 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4176⟩,⟨⟨Z1038,Z5509,Z1038,Z1038⟩,⟨Z2244,(R Z6620 u101 101),Z2244,Z2244⟩,⟨Z3196,(R Z7767 u98 98),Z3196,Z3196⟩,Z4500⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5065 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1390,(R Z5752 u96 96),Z1390,Z1390⟩,⟨(R u49 Z2543 49),Z6877,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3521⟩,⟨⟨(R u65 Z449 65),(R (R Z5206 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6034 u70 70) u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2850 127),(R Z7278 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3828⟩,⟨⟨(R u79 Z745 79),(R (R Z5299 u20 20) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6438,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨Z3085,Z7657,Z3085,Z3085⟩,(R (R Z4222 u20 20) u84 84)⟩,⟨⟨Z1082,(R Z5541 u96 96),Z1082,Z1082⟩,⟨(R u76 Z2287 76),Z6706,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3249 127),(R Z7837 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4648⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z5103,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1470,(R Z5821 u106 106),Z1470,Z1470⟩,⟨(R u113 Z2624 113),(R (R Z6971 u70 70) u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3614⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5232 u20 20) u84 84) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1796,(R Z6098 u70 70),Z1796,Z1796⟩,⟨(R u113 Z2947 113),(R Z7423 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3873⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5332,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z2133 u106 106),(R (R Z6504 u94 94) u101 101),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3109,(R (R (R Z7693 u94 94) u98 98) u110 110),Z3109,Z3109⟩,Z4274⟩,⟨⟨(R (R (R u88 (R Z1230 u84 84) 88) u96 96) u120 120),(R (R Z5569 u106 106) u120 120),(R (R (R u88 (R Z1230 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1230 u84 84) 88) u96 96) u120 120)⟩,⟨Z2354,(R Z6759 u82 82),Z2354,Z2354⟩,(R u63 Z3266 63),Z4704⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z5144 u96 96),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1507,Z5853,Z1507,Z1507⟩,⟨(R Z2697 u84 84),(R Z7197 u82 82),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3684⟩,⟨⟨(R u15 Z634 15),(R (R Z5252 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1828,(R Z6222 u82 82),Z1828,Z1828⟩,⟨Z2987,(R (R Z7578 u94 94) u98 98),Z2987,Z2987⟩,Z4004⟩,⟨⟨(R Z888 u20 20),Z5374,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2193,(R (R Z6556 u98 98) u110 110),Z2193,Z2193⟩,⟨(R u63 Z3128 63),(R Z7731 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4400⟩,⟨⟨Z1285,(R Z5634 u106 106),Z1285,Z1285⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6815,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3320,(R (R Z4774 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4781 u20 20) u84 84) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1290,(R (R Z5656 u96 96) u106 106),Z1290,Z1290⟩,⟨Z2477,(R Z6821 u101 101),Z2477,Z2477⟩,Z3352⟩,⟨⟨(R u15 Z320 15),Z5155,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1513,(R Z5869 u120 120),Z1513,Z1513⟩,⟨(R u49 Z2713 49),(R (R Z7217 u82 82) u98 98),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3710⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5260 u20 20) u84 84) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 Z1849 104),(R Z6252 u94 94),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z3002,(R Z7591 u98 98),Z3002,Z3002⟩,Z4032⟩,⟨⟨(R Z940 u20 20),Z5381,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2214,(R Z6572 u101 101),Z2214,Z2214⟩,⟨(R u127 Z3152 127),(R (R Z7743 u98 98) u101 101),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4432⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4887 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1344,(R (R Z5733 u96 96) u106 106),Z1344,Z1344⟩,⟨(R u113 Z2529 113),(R (R Z6844 u98 98) u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3463⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z5192,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5988 u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R u118 Z2801 118) u120 120),(R (R Z7247 u82 82) u94 94),(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩,Z3762⟩,⟨⟨(R u15 Z726 15),(R (R Z5288 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1999 u40 40),Z6338,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z3051 127),(R (R Z7639 u94 94) u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4194 u20 20) u84 84)⟩,⟨⟨Z1052,Z5522,Z1052,Z1052⟩,⟨Z2253,Z6664,Z2253,Z2253⟩,⟨(R Z3203 u54 54),Z7790,(R Z3203 u54 54),(R Z3203 u54 54)⟩,Z4568⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1398,(R (R Z5771 u106 106) u120 120),Z1398,Z1398⟩,⟨(R u49 Z2551 49),(R (R (R Z6906 u70 70) u82 82) u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3561⟩,⟨⟨(R u76 (R u74 Z496 74) 76),(R (R Z5218 u20 20) u84 84),(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,⟨(R Z1733 u38 38),(R (R Z6060 u70 70) u94 94),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),(R Z7286 u82 82),(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩,Z3847⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5304 u20 20) u84 84) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2083,(R Z6456 u98 98),Z2083,Z2083⟩,⟨Z3092,Z7675,Z3092,Z3092⟩,(R (R Z4232 u20 20) u84 84)⟩,⟨⟨Z1141,Z5547,Z1141,Z1141⟩,⟨Z2302,(R (R Z6720 u70 70) u94 94),Z2302,Z2302⟩,⟨(R u127 Z3254 127),Z7847,(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4660 u106 106)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5112 u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1494 u94 94),(R Z5842 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2636 113),(R (R Z6989 u70 70) u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3619⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R (R Z5237 u20 20) u84 84),(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨Z1812,(R (R Z6190 u82 82) u94 94),Z1812,Z1812⟩,⟨(R u113 Z2958 113),(R Z7448 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3879⟩,⟨⟨(R u79 Z793 79),Z5339,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2141,(R (R Z6520 u94 94) u110 110),Z2141,Z2141⟩,⟨Z3114,(R Z7702 u94 94),Z3114,Z3114⟩,Z4300⟩,⟨⟨Z1236,Z5577,Z1236,Z1236⟩,⟨Z2364,Z6781,Z2364,Z2364⟩,(R u63 Z3271 63),(R Z4724 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4795,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1297,(R Z5662 u96 96),Z1297,Z1297⟩,⟨(R u104 Z2498 104),Z6826,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3375⟩,⟨⟨(R u79 Z340 79),(R Z5174 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1517,(R Z5915 u98 98),Z1517,Z1517⟩,⟨(R Z2724 u54 54),(R Z7226 u82 82),(R Z2724 u54 54),(R Z2724 u54 54)⟩,Z3722⟩,⟨⟨(R u79 Z660 79),(R (R (R (R Z5265 u20 20) u84 84) u96 96) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1854,Z6270,Z1854,Z1854⟩,⟨Z3013,(R Z7596 u98 98),Z3013,Z3013⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z963,(R Z5402 u106 106),Z963,Z963⟩,⟨Z2236,Z6590,Z2236,Z2236⟩,⟨(R u127 Z3163 127),(R Z7756 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4460 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5057 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1356,(R Z5739 u96 96),Z1356,Z1356⟩,⟨(R u113 Z2533 113),(R Z6852 u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3489⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5197 u20 20) u84 84) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1628 u24 24),(R Z6000 u101 101),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 Z2814 63),(R (R (R Z7253 u82 82) u98 98) u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3773⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5292 u20 20) u84 84) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z2010 104),(R Z6410 u98 98),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3062 127),(R Z7646 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4204 u20 20) u84 84)⟩,⟨⟨Z1070,Z5531,Z1070,Z1070⟩,⟨(R Z2264 u12 12),Z6678,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u63 Z3233 63),(R (R Z7804 u101 101) u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4584⟩⟩,⟨⟨⟨Z139,Z5076,Z139,Z139⟩,⟨(R u76 Z1423 76),Z5779,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2594,(R (R Z6914 u70 70) u82 82),Z2594,Z2594⟩,Z3575⟩,⟨⟨Z512,(R (R (R Z5224 u20 20) u84 84) u96 96),Z512,Z512⟩,⟨(R Z1737 u38 38),(R Z6078 u70 70),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2920 49),Z7338,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3859⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5310 u20 20) u84 84) u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2102,Z6484,Z2102,Z2102⟩,⟨Z3097,Z7681,Z3097,Z3097⟩,(R (R Z4240 u20 20) u84 84)⟩,⟨⟨(R u88 Z1159 88),Z5561,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2342 u101 101) u110 110),(R Z6728 u70 70),(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,(R u127 Z3258 127),Z4676⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5133,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1499,(R Z5846 u106 106),Z1499,Z1499⟩,⟨(R Z2670 u20 20),(R (R Z6998 u70 70) u98 98),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3637⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R (R (R Z5244 u20 20) u84 84) u120 120),(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨Z1817,(R Z6198 u82 82),Z1817,Z1817⟩,⟨Z2977,(R Z7567 u94 94),Z2977,Z2977⟩,Z3885⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5358,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2148,(R (R Z6540 u98 98) u101 101),Z2148,Z2148⟩,⟨Z3119,(R (R Z7719 u94 94) u110 110),Z3119,Z3119⟩,Z4348⟩,⟨⟨Z1262,Z5583,Z1262,Z1262⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6790,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3291 127),Z4754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4819 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1306,(R Z5689 u106 106),Z1306,Z1306⟩,⟨(R u49 Z2514 49),(R Z6833 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3395⟩,⟨⟨(R u79 Z346 79),Z5178,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1521,(R Z5954 u70 70),Z1521,Z1521⟩,⟨(R u113 Z2739 113),(R Z7233 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3735⟩,⟨⟨Z686,(R (R (R Z5270 u20 20) u84 84) u106 106),Z686,Z686⟩,⟨Z1864,(R Z6278 u110 110),Z1864,Z1864⟩,⟨(R Z3017 u106 106),Z7622,(R Z3017 u106 106),(R Z3017 u106 106)⟩,(R Z4164 u106 106)⟩,⟨⟨(R Z967 u84 84),Z5414,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2241,(R Z6608 u101 101),Z2241,Z2241⟩,⟨Z3175,(R Z7762 u98 98),Z3175,Z3175⟩,(R Z4488 u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5061 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1382,(R Z5749 u96 96),Z1382,Z1382⟩,⟨(R u113 Z2538 113),Z6873,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3496⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z5202 u20 20) u84 84),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1659,Z6018,Z1659,Z1659⟩,⟨(R u127 Z2846 127),(R Z7262 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3808⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5296 u20 20) u84 84) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6430,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z3079,(R Z7651 u98 98),Z3079,Z3079⟩,(R (R (R Z4212 u20 20) u84 84) u96 96)⟩,⟨⟨Z1075,(R Z5536 u96 96),Z1075,Z1075⟩,⟨(R u76 Z2277 76),(R Z6692 u110 110),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 Z3241 63),(R Z7833 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4632⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5083,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5817 u106 106),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2621 113),(R (R Z6960 u70 70) u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3593⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5229 u20 20) u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1783,(R (R Z6088 u70 70) u110 110),Z1783,Z1783⟩,⟨(R u113 Z2940 113),(R Z7412 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3864⟩,⟨⟨(R u15 Z766 15),Z5328,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2125,(R (R Z6496 u94 94) u98 98),Z2125,Z2125⟩,⟨Z3105,(R (R Z7688 u94 94) u98 98),Z3105,Z3105⟩,(R (R Z4248 u20 20) u84 84)⟩,⟨⟨Z1167,(R Z5566 u106 106),Z1167,Z1167⟩,⟨Z2349,(R (R Z6753 u82 82) u94 94),Z2349,Z2349⟩,(R u127 Z3263 127),Z4692⟩⟩,⟨⟨⟨Z268,(R Z5138 u96 96),Z268,Z268⟩,⟨Z1504,(R (R Z5850 u106 106) u120 120),Z1504,Z1504⟩,⟨(R Z2694 u120 120),(R Z7028 u70 70),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3661⟩,⟨⟨Z618,(R (R Z5248 u20 20) u84 84),Z618,Z618⟩,⟨Z1822,(R Z6214 u82 82),Z1822,Z1822⟩,⟨Z2983,Z7573,Z2983,Z2983⟩,(R (R Z3984 u20 20) u84 84)⟩,⟨⟨(R Z885 u20 20),(R Z5368 u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z2162 u10 10),(R Z6550 u98 98),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3123,(R Z7726 u94 94),Z3123,Z3123⟩,Z4376⟩,⟨⟨Z1274,(R Z5607 u96 96),Z1274,Z1274⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6809,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3317,(R (R Z4770 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4861 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u74 Z1330 74),Z5707,(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨(R u113 Z2525 113),(R Z6838 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3452⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5187 u120 120),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5970,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u118 (R u102 Z2796 102) 118),(R (R (R Z7238 u82 82) u94 94) u98 98),(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,Z3758⟩,⟨⟨(R Z694 u10 10),(R (R Z5275 u20 20) u84 84),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1894 u38 38),Z6290,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3037 63),Z7631,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4180 u120 120)⟩,⟨⟨Z1044,Z5515,Z1044,Z1044⟩,⟨Z2245,(R Z6628 u101 101),Z2245,Z2245⟩,⟨(R Z3198 u54 54),Z7782,(R Z3198 u54 54),(R Z3198 u54 54)⟩,(R Z4504 u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1392,Z5763,Z1392,Z1392⟩,⟨(R u49 Z2544 49),(R Z6878 u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3543⟩,⟨⟨(R u65 Z450 65),(R (R Z5207 u20 20) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6036 u70 70) u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2852 127),(R (R Z7279 u82 82) u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3829⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5300 u20 20) u84 84) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6440,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z3086,Z7659,Z3086,Z3086⟩,(R (R Z4224 u20 20) u84 84)⟩,⟨⟨Z1084,Z5543,Z1084,Z1084⟩,⟨(R u76 Z2288 76),Z6708,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 Z3250 127),(R Z7839 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4650 u106 106)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z5104 u96 96),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1471,(R Z5822 u106 106),Z1471,Z1471⟩,⟨(R u113 Z2632 113),(R (R Z6972 u70 70) u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3615⟩,⟨⟨(R u79 Z551 79),(R (R Z5233 u20 20) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1799,(R Z6100 u70 70),Z1799,Z1799⟩,⟨(R u113 Z2952 113),(R Z7424 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3874⟩,⟨⟨(R u79 Z786 79),(R Z5333 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2134 u106 106),(R Z6512 u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3110,(R (R Z7694 u94 94) u98 98),Z3110,Z3110⟩,Z4276⟩,⟨⟨(R (R (R u88 Z1232 88) u96 96) u120 120),(R Z5571 u106 106),(R (R (R u88 Z1232 88) u96 96) u120 120),(R (R (R u88 Z1232 88) u96 96) u120 120)⟩,⟨Z2355,(R (R Z6760 u82 82) u110 110),Z2355,Z2355⟩,(R u63 Z3267 63),Z4708⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z5146 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1508,(R Z5854 u120 120),Z1508,Z1508⟩,⟨(R (R Z2698 u84 84) u120 120),(R (R Z7198 u82 82) u110 110),(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩,Z3686⟩,⟨⟨(R u79 Z645 79),(R (R Z5254 u20 20) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1832,Z6234,Z1832,Z1832⟩,⟨Z2989,(R Z7583 u94 94),Z2989,Z2989⟩,Z4012⟩,⟨⟨Z889,(R Z5375 u106 106),Z889,Z889⟩,⟨Z2203,(R Z6558 u98 98),Z2203,Z2203⟩,⟨(R u63 Z3136 63),(R Z7736 u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩,Z4404⟩,⟨⟨Z1286,(R Z5637 u106 106),Z1286,Z1286⟩,⟨Z2454,Z6817,Z2454,Z2454⟩,Z3324,(R (R Z4776 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4782 u20 20) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1292,(R Z5658 u96 96),Z1292,Z1292⟩,⟨(R Z2478 u40 40),Z6823,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3357⟩,⟨⟨(R u79 Z328 79),Z5156,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1514,(R Z5870 u120 120),Z1514,Z1514⟩,⟨(R u49 Z2717 49),(R Z7218 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3716⟩,⟨⟨(R u79 Z657 79),(R (R (R (R Z5261 u20 20) u84 84) u96 96) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 Z1850 104),(R Z6254 u98 98),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z3004,(R Z7592 u98 98),Z3004,Z3004⟩,Z4036⟩,⟨⟨(R Z941 u20 20),(R Z5397 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2217,Z6580,Z2217,Z2217⟩,⟨(R u127 Z3153 127),(R (R (R Z7744 u98 98) u101 101) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4440⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4888 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1345,(R (R Z5734 u96 96) u106 106),Z1345,Z1345⟩,⟨(R u113 Z2530 113),(R Z6845 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3465⟩,⟨⟨Z406,(R (R Z5194 u20 20) u84 84),Z406,Z406⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5990 u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2806,(R (R Z7248 u82 82) u98 98),Z2806,Z2806⟩,Z3763⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5289 u20 20) u84 84) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2001 u40 40),Z6402,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3056 127),(R Z7640 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4196 u20 20) u84 84)⟩,⟨⟨Z1053,(R Z5525 u106 106),Z1053,Z1053⟩,⟨Z2254,Z6672,Z2254,Z2254⟩,⟨(R u118 Z3208 118),(R Z7791 u110 110),(R u118 Z3208 118),(R u118 Z3208 118)⟩,Z4572⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5071 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1401,(R Z5772 u106 106),Z1401,Z1401⟩,⟨(R u118 (R u113 Z2568 113) 118),(R (R (R Z6907 u70 70) u82 82) u98 98),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3563⟩,⟨⟨(R u76 (R u74 Z497 74) 76),(R (R Z5221 u20 20) u84 84),(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,⟨(R Z1734 u38 38),(R (R Z6062 u70 70) u98 98),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7287 u82 82) u110 110),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3848⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5307 u20 20) u84 84) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2084,Z6474,Z2084,Z2084⟩,⟨Z3094,Z7677,Z3094,Z3094⟩,(R (R Z4234 u20 20) u84 84)⟩,⟨⟨Z1142,(R Z5548 u120 120),Z1142,Z1142⟩,⟨Z2317,(R (R Z6721 u70 70) u98 98),Z2317,Z2317⟩,⟨(R u127 Z3255 127),(R Z7850 u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R (R Z4664 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5114,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1495 u94 94),(R Z5843 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2645,(R (R Z6991 u70 70) u94 94),Z2645,Z2645⟩,Z3620⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R (R (R Z5240 u20 20) u84 84) u106 106),(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1813,(R (R Z6192 u82 82) u94 94),Z1813,Z1813⟩,⟨Z2961,(R Z7450 u98 98),Z2961,Z2961⟩,Z3880⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5342,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2142,(R Z6522 u94 94),Z2142,Z2142⟩,⟨Z3115,(R Z7704 u94 94),Z3115,Z3115⟩,Z4320⟩,⟨⟨Z1256,(R Z5578 u120 120),Z1256,Z1256⟩,⟨Z2367,(R Z6782 u94 94),Z2367,Z2367⟩,(R u63 Z3272 63),(R Z4728 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4815 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1299,(R Z5665 u106 106),Z1299,Z1299⟩,⟨(R Z2503 u110 110),Z6828,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3378⟩,⟨⟨(R u79 Z341 79),(R (R Z5175 u106 106) u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1518,(R Z5922 u101 101),Z1518,Z1518⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z7227 u82 82) u94 94),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3729⟩,⟨⟨Z669,(R (R (R Z5266 u20 20) u84 84) u96 96),Z669,Z669⟩,⟨(R u104 Z1861 104),Z6272,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z3014 u106 106),Z7602,(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z4144⟩,⟨⟨(R Z964 u84 84),Z5408,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2237,Z6592,Z2237,Z2237⟩,⟨(R u127 Z3164 127),(R Z7758 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4468⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5058 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1364,(R Z5743 u96 96),Z1364,Z1364⟩,⟨(R u113 Z2534 113),Z6853,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3491⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z5198 u20 20) u84 84),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1629,Z6008,Z1629,Z1629⟩,⟨(R u63 Z2815 63),(R (R Z7254 u82 82) u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3774⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5293 u20 20) u84 84) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2029 u101 101),Z6414,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R u127 Z3063 127),(R Z7647 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4206 u20 20) u84 84)⟩,⟨⟨Z1071,(R Z5532 u96 96),Z1071,Z1071⟩,⟨Z2274,Z6680,Z2274,Z2274⟩,⟨(R u63 Z3234 63),(R Z7809 u101 101),(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4588⟩⟩,⟨⟨⟨Z141,(R Z5077 u96 96),Z141,Z141⟩,⟨Z1424,Z5784,Z1424,Z1424⟩,⟨(R u49 Z2597 49),(R Z6934 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3585⟩,⟨⟨(R u15 Z525 15),(R (R Z5225 u20 20) u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1765,(R Z6080 u70 70),Z1765,Z1765⟩,⟨(R u49 Z2921 49),Z7340,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3860⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5311 u20 20) u84 84) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2104,Z6490,Z2104,Z2104⟩,⟨Z3099,(R Z7682 u110 110),Z3099,Z3099⟩,(R (R (R Z4242 u20 20) u84 84) u120 120)⟩,⟨⟨(R u88 Z1161 88),Z5562,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2343 u101 101) u110 110),(R Z6749 u82 82),(R (R Z2343 u101 101) u110 110),(R (R Z2343 u101 101) u110 110)⟩,(R u127 Z3259 127),Z4680⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5134,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1501,(R (R Z5847 u106 106) u120 120),Z1501,Z1501⟩,⟨(R Z2671 u20 20),(R Z7006 u70 70),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3639⟩,⟨⟨(R u76 (R u74 Z606 74) 76),(R (R Z5245 u20 20) u84 84),(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,⟨Z1818,(R (R Z6204 u82 82) u101 101),Z1818,Z1818⟩,⟨Z2978,(R Z7568 u98 98),Z2978,Z2978⟩,Z3886⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5359,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2150,(R Z6546 u98 98),Z2150,Z2150⟩,⟨Z3120,(R Z7720 u94 94),Z3120,Z3120⟩,Z4352⟩,⟨⟨Z1265,(R Z5585 u120 120),Z1265,Z1265⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6806,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3293 127),(R Z4761 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4823 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1311 u10 10),(R Z5692 u106 106),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u49 Z2518 49),(R Z6834 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3397⟩,⟨⟨Z353,Z5183,Z353,Z353⟩,⟨Z1522,(R Z5956 u70 70),Z1522,Z1522⟩,⟨(R u118 (R u102 Z2787 102) 118),(R (R Z7234 u82 82) u110 110),(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,Z3739⟩,⟨⟨Z691,(R (R Z5271 u20 20) u84 84),Z691,Z691⟩,⟨(R Z1868 u98 98),(R Z6280 u110 110),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z3018,(R Z7623 u110 110),Z3018,Z3018⟩,Z4168⟩,⟨⟨Z969,Z5418,Z969,Z969⟩,⟨Z2242,(R Z6612 u101 101),Z2242,Z2242⟩,⟨Z3177,(R (R Z7763 u98 98) u110 110),Z3177,Z3177⟩,Z4492⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5062 u20 20) u84 84) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1388,(R (R Z5750 u96 96) u120 120),Z1388,Z1388⟩,⟨(R u113 Z2540 113),(R Z6874 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3498⟩,⟨⟨(R u65 Z446 65),(R (R Z5204 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6020,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2847 127),(R Z7264 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3823⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5297 u20 20) u84 84) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2061 104),(R Z6434 u110 110),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3080,Z7655,Z3080,Z3080⟩,(R (R Z4214 u20 20) u84 84)⟩,⟨⟨Z1076,(R Z5538 u96 96),Z1076,Z1076⟩,⟨(R u76 Z2278 76),(R Z6697 u110 110),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3247 63),Z7834,(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4636⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5084,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1447,(R Z5818 u106 106),Z1447,Z1447⟩,⟨(R u113 Z2622 113),(R Z6966 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3602⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5230 u20 20) u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1788,(R Z6090 u70 70),Z1788,Z1788⟩,⟨(R u113 Z2943 113),Z7418,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3866⟩,⟨⟨(R u15 Z767 15),(R Z5329 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2130 u106 106),(R Z6498 u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3106,(R (R Z7691 u94 94) u98 98),Z3106,Z3106⟩,(R (R Z4250 u20 20) u84 84)⟩,⟨⟨Z1181,(R Z5567 u106 106),Z1181,Z1181⟩,⟨Z2351,(R (R Z6754 u82 82) u98 98),Z2351,Z2351⟩,Z3264,Z4696⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z5141 u96 96) u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1505,(R (R Z5851 u106 106) u120 120),Z1505,Z1505⟩,⟨(R (R Z2695 u84 84) u120 120),(R (R Z7031 u70 70) u110 110),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,Z3680⟩,⟨⟨(R u15 Z621 15),(R (R Z5250 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1826,(R (R Z6218 u82 82) u110 110),Z1826,Z1826⟩,⟨Z2984,Z7575,Z2984,Z2984⟩,Z3992⟩,⟨⟨(R Z886 u20 20),(R Z5369 u96 96),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z2189,(R Z6551 u98 98),Z2189,Z2189⟩,⟨Z3124,(R (R Z7727 u94 94) u110 110),Z3124,Z3124⟩,Z4384⟩,⟨⟨Z1282,(R Z5610 u106 106),Z1282,Z1282⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6813,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3318,(R (R Z4771 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4876 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5710 u96 96) u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u113 Z2526 113),(R Z6839 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3456⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5188,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5978,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u118 Z2797 118),(R (R Z7243 u82 82) u94 94),(R u118 Z2797 118),(R u118 Z2797 118)⟩,Z3759⟩,⟨⟨(R Z696 u10 10),(R (R Z5276 u20 20) u84 84),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R Z1896 u38 38),Z6292,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3045 127),(R (R Z7633 u94 94) u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4188⟩,⟨⟨Z1046,(R Z5518 u120 120),Z1046,Z1046⟩,⟨Z2247,Z6654,Z2247,Z2247⟩,⟨(R Z3199 u54 54),(R Z7783 u110 110),(R Z3199 u54 54),(R Z3199 u54 54)⟩,Z4512⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5067 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1393,(R Z5768 u106 106),Z1393,Z1393⟩,⟨(R u49 Z2545 49),(R Z6880 u110 110),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3553⟩,⟨⟨(R u65 Z452 65),(R (R Z5208 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6040 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2855 u120 120),(R Z7282 u82 82),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3830⟩,⟨⟨(R u79 Z747 79),(R (R Z5301 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6446,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z3087,(R Z7662 u101 101),Z3087,Z3087⟩,(R (R (R Z4226 u20 20) u84 84) u106 106)⟩,⟨⟨Z1093,(R Z5544 u106 106),Z1093,Z1093⟩,⟨(R Z2289 u106 106),(R (R Z6714 u70 70) u82 82),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3251 127),Z7841,(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R Z4652 u106 106)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5105,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1490,Z5828,Z1490,Z1490⟩,⟨(R u113 Z2633 113),(R Z6977 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3616⟩,⟨⟨(R u79 Z555 79),(R (R Z5234 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1800,(R Z6170 u82 82),Z1800,Z1800⟩,⟨(R u113 Z2953 113),(R (R Z7440 u94 94) u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3875⟩,⟨⟨(R u79 Z788 79),Z5334,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2137,(R Z6514 u94 94),Z2137,Z2137⟩,⟨Z3111,(R (R Z7696 u94 94) u98 98),Z3111,Z3111⟩,Z4292⟩,⟨⟨(R (R (R u88 (R Z1233 u84 84) 88) u96 96) u120 120),Z5572,(R (R (R u88 (R Z1233 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1233 u84 84) 88) u96 96) u120 120)⟩,⟨Z2358,(R Z6761 u82 82),Z2358,Z2358⟩,(R u63 Z3268 63),(R Z4712 u120 120)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z5147 u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1510,(R Z5863 u120 120),Z1510,Z1510⟩,⟨(R (R Z2699 u84 84) u120 120),(R Z7199 u82 82),(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩,Z3688⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5255 u20 20) u84 84) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1833,Z6242,Z1833,Z1833⟩,⟨Z2992,(R (R Z7584 u94 94) u110 110),Z2992,Z2992⟩,Z4020⟩,⟨⟨Z917,Z5378,Z917,Z917⟩,⟨Z2204,(R Z6560 u98 98),Z2204,Z2204⟩,⟨(R u63 Z3138 63),(R (R Z7737 u98 98) u110 110),(R u63 Z3138 63),(R u63 Z3138 63)⟩,Z4408⟩,⟨⟨Z1287,(R Z5650 u120 120),Z1287,Z1287⟩,⟨Z2467,(R Z6818 u94 94),Z2467,Z2467⟩,Z3325,(R (R (R Z4777 u20 20) u84 84) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4783 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1293,(R Z5659 u96 96),Z1293,Z1293⟩,⟨(R Z2479 u40 40),Z6824,(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3359⟩,⟨⟨(R u79 Z331 79),(R Z5165 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1515,Z5871,Z1515,Z1515⟩,⟨(R u49 Z2718 49),(R Z7222 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3718⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5262 u20 20) u84 84) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 Z1851 104),Z6258,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z3006,(R (R Z7593 u98 98) u110 110),Z3006,Z3006⟩,Z4048⟩,⟨⟨Z960,(R Z5398 u106 106),Z960,Z960⟩,⟨Z2224,Z6584,Z2224,Z2224⟩,⟨(R u127 Z3154 127),(R Z7754 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4444 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4894,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1349,(R (R Z5736 u96 96) u106 106),Z1349,Z1349⟩,⟨(R u113 Z2531 113),(R Z6847 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3467⟩,⟨⟨(R u1 Z421 1),(R (R Z5195 u20 20) u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5992 u98 98),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2808 63),(R (R Z7251 u82 82) u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3764⟩,⟨⟨(R u15 Z728 15),(R (R Z5290 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2002 u40 40),(R Z6406 u94 94),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3057 127),(R Z7642 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4198 u20 20) u84 84)⟩,⟨⟨Z1057,Z5526,Z1057,Z1057⟩,⟨Z2256,(R Z6674 u110 110),Z2256,Z2256⟩,⟨(R u118 Z3214 118),(R Z7793 u110 110),(R u118 Z3214 118),(R u118 Z3214 118)⟩,Z4576⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5072 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1407,(R Z5773 u106 106),Z1407,Z1407⟩,⟨(R u113 Z2569 113),(R (R Z6912 u70 70) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3566⟩,⟨⟨(R u76 (R u74 Z499 74) 76),(R (R Z5222 u20 20) u84 84),(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,⟨(R Z1735 u38 38),(R (R Z6064 u70 70) u98 98),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R Z7289 u82 82) u110 110),(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩,Z3849⟩,⟨⟨(R u79 Z752 79),(R (R Z5308 u20 20) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2095,Z6476,Z2095,Z2095⟩,⟨Z3095,(R Z7678 u110 110),Z3095,Z3095⟩,(R (R Z4236 u20 20) u84 84)⟩,⟨⟨(R Z1153 u24 24),Z5550,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2318,(R Z6722 u70 70),Z2318,Z2318⟩,(R u127 Z3256 127),(R Z4668 u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5127 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1496 u94 94),(R (R Z5844 u106 106) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2647,(R (R Z6992 u70 70) u98 98),Z2647,Z2647⟩,Z3632⟩,⟨⟨(R u76 (R u74 Z595 74) 76),(R (R Z5241 u20 20) u84 84),(R u76 (R u74 Z595 74) 76),(R u76 (R u74 Z595 74) 76)⟩,⟨Z1814,(R (R Z6194 u82 82) u98 98),Z1814,Z1814⟩,⟨Z2965,Z7458,Z2965,Z2965⟩,Z3881⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5352 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2144,(R Z6534 u98 98),Z2144,Z2144⟩,⟨Z3117,(R (R Z7709 u94 94) u101 101),Z3117,Z3117⟩,Z4324⟩,⟨⟨Z1257,Z5580,Z1257,Z1257⟩,⟨(R Z2373 u38 38),(R Z6783 u98 98),(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u63 Z3273 63),Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4816,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1301,Z5670,Z1301,Z1301⟩,⟨(R u49 Z2510 49),(R (R Z6829 u94 94) u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3380⟩,⟨⟨(R u79 Z343 79),(R Z5176 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1519,Z5942,Z1519,Z1519⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z7228 u82 82) u98 98),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3732⟩,⟨⟨Z671,(R (R (R Z5267 u20 20) u84 84) u96 96),Z671,Z671⟩,⟨(R u104 Z1862 104),Z6274,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z3015 u106 106),(R Z7607 u101 101),(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z4152⟩,⟨⟨(R Z965 u84 84),(R Z5412 u120 120),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2238,Z6598,Z2238,Z2238⟩,⟨(R u127 Z3165 127),(R (R Z7759 u98 98) u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4476⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z5059 u20 20) u84 84),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1369,(R (R Z5744 u96 96) u120 120),Z1369,Z1369⟩,⟨(R u113 Z2535 113),Z6855,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3493⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z5200 u20 20) u84 84),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1630 u24 24),Z6012,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 Z2820 63),(R (R Z7256 u82 82) u98 98),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3794⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5294 u20 20) u84 84) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z6420 u101 101),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z3071,(R (R Z7648 u98 98) u110 110),Z3071,Z3071⟩,(R (R Z4208 u20 20) u84 84)⟩,⟨⟨Z1072,(R Z5534 u96 96),Z1072,Z1072⟩,⟨(R u76 Z2275 76),Z6686,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3237 63),(R (R Z7814 u101 101) u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4624 u106 106)⟩⟩,⟨⟨⟨Z148,Z5078,Z148,Z148⟩,⟨(R u76 Z1430 76),Z5785,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2598 49),(R (R Z6942 u70 70) u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3589⟩,⟨⟨(R u15 Z531 15),(R (R Z5227 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1770,(R Z6082 u70 70),Z1770,Z1770⟩,⟨(R u49 Z2929 49),(R (R Z7343 u94 94) u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3861⟩,⟨⟨(R u15 Z761 15),(R (R Z5312 u20 20) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2107,Z6492,Z2107,Z2107⟩,⟨Z3100,(R Z7684 u110 110),Z3100,Z3100⟩,(R (R (R Z4244 u20 20) u84 84) u120 120)⟩,⟨⟨(R u88 Z1162 88),(R Z5563 u120 120),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2344 u110 110),(R Z6751 u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u127 Z3260 127),(R Z4684 u120 120)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u101 101),Z5136,(R (R Z244 u70 70) u101 101),(R (R Z244 u70 70) u101 101)⟩,⟨Z1502,(R Z5848 u106 106),Z1502,Z1502⟩,⟨Z2681,(R (R Z7023 u70 70) u110 110),Z2681,Z2681⟩,Z3641⟩,⟨⟨(R u76 (R u74 Z607 74) 76),(R (R Z5246 u20 20) u84 84),(R u76 (R u74 Z607 74) 76),(R u76 (R u74 Z607 74) 76)⟩,⟨Z1820,(R Z6210 u82 82),Z1820,Z1820⟩,⟨Z2979,Z7569,Z2979,Z2979⟩,(R Z3946 u106 106)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5363 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2153,(R Z6548 u98 98),Z2153,Z2153⟩,⟨Z3121,(R (R Z7723 u94 94) u110 110),Z3121,Z3121⟩,Z4356⟩,⟨⟨Z1267,(R Z5604 u96 96),Z1267,Z1267⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6807 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3296 127),Z4764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4825,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u74 Z1317 74),Z5698,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u49 Z2520 49),(R (R Z6835 u94 94) u110 110),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3399⟩,⟨⟨Z354,(R Z5184 u120 120),Z354,Z354⟩,⟨Z1525,(R Z5962 u82 82),Z1525,Z1525⟩,⟨(R u118 Z2788 118),(R Z7235 u82 82),(R u118 Z2788 118),(R u118 Z2788 118)⟩,Z3746⟩,⟨⟨(R Z692 u10 10),(R (R Z5273 u20 20) u84 84),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1885,Z6282,Z1885,Z1885⟩,⟨(R u63 Z3024 63),Z7626,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4172⟩,⟨⟨Z1025,Z5430,Z1025,Z1025⟩,⟨Z2243,(R (R Z6616 u101 101) u110 110),Z2243,Z2243⟩,⟨Z3190,(R (R Z7765 u98 98) u110 110),Z3190,Z3190⟩,Z4496⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5063 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1389,(R (R Z5751 u96 96) u120 120),Z1389,Z1389⟩,⟨Z2541,Z6875,Z2541,Z2541⟩,Z3517⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5205 u20 20) u84 84) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6028,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2849 127),(R (R Z7267 u82 82) u101 101),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3826⟩,⟨⟨(R u79 Z744 79),(R (R Z5298 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2065 104),(R Z6436 u110 110),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z3082,(R Z7656 u110 110),Z3082,Z3082⟩,(R (R Z4216 u20 20) u84 84)⟩,⟨⟨Z1081,(R (R Z5539 u96 96) u120 120),Z1081,Z1081⟩,⟨(R u76 Z2286 76),(R Z6700 u110 110),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u127 Z3248 127),Z7836,(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4640 u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5087,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1452,(R Z5819 u106 106),Z1452,Z1452⟩,⟨(R u113 Z2623 113),(R Z6970 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3613⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5231 u20 20) u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1789,(R Z6092 u70 70),Z1789,Z1789⟩,⟨(R u113 Z2946 113),Z7422,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3868⟩,⟨⟨(R u15 Z768 15),Z5330,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2131 u106 106),(R Z6500 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3108,(R (R Z7692 u94 94) u98 98),Z3108,Z3108⟩,(R (R Z4252 u20 20) u84 84)⟩,⟨⟨(R u88 Z1211 88),(R Z5568 u106 106),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2352,(R Z6755 u82 82),Z2352,Z2352⟩,(R u63 Z3265 63),(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5143 u96 96),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1506,(R Z5852 u106 106),Z1506,Z1506⟩,⟨(R (R Z2696 u84 84) u120 120),(R Z7190 u82 82),(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩,Z3683⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5251 u20 20) u84 84) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1827,(R (R Z6220 u82 82) u110 110),Z1827,Z1827⟩,⟨Z2986,Z7577,Z2986,Z2986⟩,Z4000⟩,⟨⟨(R Z887 u20 20),(R Z5372 u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2191,(R Z6552 u98 98),Z2191,Z2191⟩,⟨(R u63 Z3127 63),(R (R Z7729 u94 94) u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4396 u106 106)⟩,⟨⟨Z1283,(R Z5633 u106 106),Z1283,Z1283⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6814 u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3319,(R (R (R Z4773 u20 20) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4884 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1341,(R Z5716 u96 96),Z1341,Z1341⟩,⟨(R u113 Z2527 113),(R Z6842 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3458⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z5189,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5984,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u118 (R u102 Z2798 102) 118),(R (R (R Z7244 u82 82) u94 94) u110 110),(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩,Z3760⟩,⟨⟨(R Z697 u10 10),(R (R (R Z5285 u20 20) u84 84) u106 106),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1989,Z6298,Z1989,Z1989⟩,⟨(R u127 Z3049 127),(R Z7637 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4190 u20 20) u84 84)⟩,⟨⟨Z1048,Z5520,Z1048,Z1048⟩,⟨Z2248,Z6656,Z2248,Z2248⟩,⟨Z3200,Z7784,Z3200,Z3200⟩,Z4560⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5068 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1394,(R Z5769 u106 106),Z1394,Z1394⟩,⟨(R u49 Z2549 49),Z6882,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3557⟩,⟨⟨(R u76 (R u74 Z486 74) 76),(R (R (R Z5211 u20 20) u84 84) u96 96),(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6052 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2880 u40 40) u54 54),(R (R Z7283 u82 82) u110 110),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,Z3831⟩,⟨⟨(R u79 Z748 79),(R (R Z5302 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2074 104),(R Z6450 u94 94),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3088,Z7673,Z3088,Z3088⟩,(R (R (R Z4228 u20 20) u84 84) u106 106)⟩,⟨⟨(R u118 (R u88 Z1106 88) 118),Z5545,(R u118 (R u88 Z1106 88) 118),(R u118 (R u88 Z1106 88) 118)⟩,⟨Z2300,(R Z6716 u70 70),Z2300,Z2300⟩,⟨(R u127 Z3252 127),(R Z7843 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5108 u106 106),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1492,(R Z5838 u106 106),Z1492,Z1492⟩,⟨(R u113 Z2634 113),(R Z6979 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3617⟩,⟨⟨(R u79 Z556 79),(R (R Z5235 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1808,(R Z6182 u82 82),Z1808,Z1808⟩,⟨(R u113 Z2955 113),(R Z7441 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3876⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5336,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2138,(R Z6516 u94 94),Z2138,Z2138⟩,⟨Z3112,(R Z7700 u94 94),Z3112,Z3112⟩,Z4296⟩,⟨⟨(R (R (R u88 (R Z1234 u84 84) 88) u96 96) u120 120),Z5573,(R (R (R u88 (R Z1234 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1234 u84 84) 88) u96 96) u120 120)⟩,⟨Z2360,(R Z6763 u82 82),Z2360,Z2360⟩,(R u63 Z3269 63),Z4716⟩⟩,⟨⟨⟨(R u15 Z315 15),Z5152,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1511,Z5865,Z1511,Z1511⟩,⟨Z2700,(R Z7215 u82 82),Z2700,Z2700⟩,Z3697⟩,⟨⟨(R u79 Z647 79),(R (R Z5257 u20 20) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1834,Z6246,Z1834,Z1834⟩,⟨Z2995,(R Z7587 u94 94),Z2995,Z2995⟩,(R Z4024 u106 106)⟩,⟨⟨Z934,(R Z5379 u120 120),Z934,Z934⟩,⟨Z2210,(R Z6566 u98 98),Z2210,Z2210⟩,⟨(R u63 Z3140 63),(R Z7738 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4420⟩,⟨⟨Z1288,Z5652,Z1288,Z1288⟩,⟨(R Z2475 u40 40),(R Z6819 u98 98),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3326,(R (R Z4778 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20165 ok20165)
