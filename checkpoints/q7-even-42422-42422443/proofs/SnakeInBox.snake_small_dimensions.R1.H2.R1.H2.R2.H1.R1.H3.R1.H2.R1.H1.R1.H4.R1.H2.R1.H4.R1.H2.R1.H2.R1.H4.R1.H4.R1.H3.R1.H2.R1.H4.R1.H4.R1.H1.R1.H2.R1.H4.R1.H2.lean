import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s32052 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506547) (lf 7674728331454972461094) (lf 90117)) (node (lf 10805813401) (lf 136353133035536) (lf 10805813401) (lf 10805813401)) (node (lf 8781650092016033906830) (lf 981902374027870294) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781943) (lf 114355585384528) (lf 16577781943) (lf 16577781943))) (node (node (lf 1006739467) (lf 107212584779800) (lf 846777891189915704) (lf 1006739467)) (node (lf 1089973376418857106) (lf 981896879154085912) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 67626206978123) (lf 945832893937762316) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153060609606975676) (lf 7305676339897124077576) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1946361877) (lf 100066497790006) (lf 8707800059272789360708) (lf 1946361877)) (node (lf 103916399648939) (lf 9298167905236374257692) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047258181) (lf 1098983323579875366) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 8559955859918876213260) (lf 3522833) (lf 3522833))) (node (node (lf 12550627467) (lf 1117015863829921888) (lf 12550627467) (lf 12550627467)) (node (lf 1035945575395639430) (lf 1008918479200059450) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484331) (lf 1004410481660166204) (lf 16980484331) (lf 16980484331)) (node (lf 3162439) (lf 9002812830075578630164) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 3359103) (lf 8560136020396645777450) (lf 1335435)) (node (lf 127005875298439) (lf 1135026961187029008) (lf 127005875298439) (lf 127005875298439)) (node (lf 14027440332) (lf 127558314950719) (lf 14027440332) (lf 14027440332)) (node (lf 16712130745) (lf 1062972121699680338) (lf 16712130745) (lf 16712130745))) (node (node (lf 9887580933094851559428) (lf 1134996726496591896) (lf 9002920936257845018680) (lf 9887580933094851559428)) (node (lf 499733) (lf 981868289167409176) (lf 499733) (lf 499733)) (node (lf 1567305453124927516) (lf 1004400583371014164) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2105583) (lf 828737104401334280) (lf 2105583) (lf 2105583))) (node (node (lf 3691175955) (lf 1116999922454822970) (lf 8707908146763358076998) (lf 3691175955)) (node (lf 4362575901) (lf 119852807749678) (lf 4362575901) (lf 4362575901)) (node (lf 7047274567) (lf 1062942977796333610) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 8560136003903971360780) (lf 3473695) (lf 3473695))) (node (node (lf 86322065875085) (lf 927825091356721168) (lf 86322065875085) (lf 86322065875085)) (node (lf 50033081278475) (lf 113257214492736) (lf 50033081278475) (lf 50033081278475)) (node (lf 70926084186217) (lf 936856481008582724) (lf 70926084186217) (lf 70926084186217)) (node (lf 3440975) (lf 846758099980615700) (lf 3440975) (lf 3440975)))) (node (node (node (lf 9463472261) (lf 89620398407696) (lf 7305739413381651562546) (lf 9463472261)) (node (lf 1342130966965346314) (lf 819738698689396760) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1728709) (lf 1004410478170505224) (lf 1728709) (lf 1728709)) (node (lf 16980599027) (lf 1099005860212703327) (lf 16980599027) (lf 16980599027))) (node (node (lf 3154255887) (lf 89620667564060) (lf 8560172059089269456956) (lf 3154255887)) (node (lf 135802102669479) (lf 7896026204447548293148) (lf 135802102669479) (lf 135802102669479)) (node (lf 12987084341976450695248) (lf 936830092729516052) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658067553) (lf 882780299929878536) (lf 8658067553) (lf 8658067553))) (node (node (lf 10330320810210796666888) (lf 136352529055808) (lf 1099005860212703324) (lf 10330320810210796666888)) (node (lf 11806208975238779568160) (lf 1135026961187029038) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7584161895) (lf 97862910967858) (lf 7584161895) (lf 7584161895)) (node (lf 3244331) (lf 9002956940865608237068) (lf 3244331) (lf 3244331))) (node (node (lf 778273) (lf 1116978477548142608) (lf 778273) (lf 778273)) (node (lf 114912724082885) (lf 981897982155374670) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577880275) (lf 909835982755938374) (lf 16577880275) (lf 16577880275)) (node (lf 3244381) (lf 7748542319452104507412) (lf 3244381) (lf 3244381)))) (node (node (node (lf 13355835527) (lf 119857706909712) (lf 8560172053591711318066) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 9150404799263056248856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430036119) (lf 1098953083654496264) (lf 14430036119) (lf 14430036119)) (node (lf 68727329235005) (lf 6567707497755597504520) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3422724115) (lf 123156241842222) (lf 1062952873400959036) (lf 3422724115)) (node (lf 8120639513) (lf 981896879422521372) (lf 8120639513) (lf 8120639513)) (node (lf 1990885) (lf 860285396503117862) (lf 1990885) (lf 1990885)) (node (lf 3260675) (lf 8560235080896750436360) (lf 3260675) (lf 3260675))) (node (node (lf 12416458905) (lf 1008923977362178134) (lf 12416458905) (lf 12416458905)) (node (lf 15369609413) (lf 963882482657837110) (lf 15369609413) (lf 15369609413)) (node (lf 15906726091) (lf 909828286174543928) (lf 15906726091) (lf 15906726091)) (node (lf 3506491) (lf 7305676346494193844244) (lf 3506491) (lf 3506491))) (node (node (lf 1237135) (lf 102258876825616) (lf 1237135) (lf 1237135)) (node (lf 44535523139655) (lf 136353133035632) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980582645) (lf 1098987168514957382) (lf 16980582645) (lf 16980582645)) (node (lf 3309923) (lf 9003056024455457079316) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 155659) (lf 3252619) (lf 9002947947960004640806) (lf 155659)) (node (lf 1368227) (lf 1008919572671741968) (lf 1368227) (lf 1368227)) (node (lf 5436465169) (lf 9150593984532266614870) (lf 5436465169) (lf 5436465169)) (node (lf 66528440393785) (lf 1044957723055947856) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5033517067) (lf 927831143637172248) (lf 7305793459875714990136) (lf 5033517067)) (node (lf 7852204083) (lf 1135019266484961304) (lf 7852204083) (lf 7852204083)) (node (lf 138003407855819) (lf 1044940126306500620) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056891) (lf 6789203534629336137736) (lf 1056891) (lf 1056891))) (node (node (lf 10268876947) (lf 1135007172595253302) (lf 1062957271447470148) (lf 10268876947)) (node (lf 7010609527555859234970) (lf 100059853537326) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 893029) (lf 1004403883382341674) (lf 893029) (lf 893029)) (node (lf 3293461) (lf 6789203536828359393292) (lf 3293461) (lf 3293461))) (node (node (lf 1286173) (lf 136350381572208) (lf 1286173) (lf 1286173)) (node (lf 4765294601) (lf 9298167921729048674362) (lf 4765294601) (lf 4765294601)) (node (lf 16980484301) (lf 1004417078730031164) (lf 16980484301) (lf 16980484301)) (node (lf 3293511) (lf 7453313349478921994260) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7158066364012550996100) (lf 3473791) (lf 7674728333653995716650) (lf 7158066364012550996100)) (node (lf 1908903) (lf 136347495825424) (lf 1908903) (lf 1908903)) (node (lf 1728595) (lf 1004384089891045384) (lf 1728595) (lf 1728595)) (node (lf 16712114361) (lf 127556167467100) (lf 16712114361) (lf 16712114361))) (node (node (lf 1206980094371930116) (lf 819744752848519196) (lf 8560235107285029503032) (lf 1206980094371930116)) (node (lf 11363716799950966112276) (lf 9298167903037351002136) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1567320846489067548) (lf 846758100181942292) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 2056431) (lf 7231970428395444469768) (lf 2056431) (lf 2056431))) (node (node (lf 10268893331) (lf 13691805760) (lf 1098989367538188362) (lf 10268893331)) (node (lf 11658900736126696767516) (lf 138546787123246) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16040927463) (lf 1099000916034355242) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 882782498953134092) (lf 3195173) (lf 3195173))) (node (node (lf 103914654638229) (lf 83570400100368) (lf 103914654638229) (lf 103914654638229)) (node (lf 12175328519691862294538) (lf 117655261069376) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13577380161132323242064) (lf 1004418178778546244) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3293521) (lf 7305793440084505690132) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13221601413) (lf 107212852920336) (lf 8707691962986127622194) (lf 13221601413)) (node (lf 1400973) (lf 927825091356901400) (lf 1400973) (lf 1400973)) (node (lf 14161584277) (lf 936853734980976648) (lf 14161584277) (lf 14161584277)) (node (lf 16846315739) (lf 5460866824533992112136) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301985295) (lf 1135014318951071772) (lf 8560181066288524214332) (lf 5301985295)) (node (lf 9076653869361651925142) (lf 8264979100320919928860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17248821457) (lf 1004418175557320724) (lf 17248821457) (lf 17248821457)) (node (lf 8658034753) (lf 7453376393276635529224) (lf 8658034753) (lf 8658034753))) (node (node (lf 10330428900450345582600) (lf 117661435977814) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11806492703664705568800) (lf 136347495825454) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712016103) (lf 1098976173398417458) (lf 16712016103) (lf 16712016103)) (node (lf 3408175) (lf 9003056020057410568204) (lf 3408175) (lf 3408175))) (node (node (lf 188431) (lf 13690585104) (lf 188431) (lf 188431)) (node (lf 112713566560397) (lf 981902380201885782) (lf 112713566560397) (lf 112713566560397)) (node (lf 16309182643) (lf 945864786217418822) (lf 16309182643) (lf 16309182643)) (node (lf 3318163) (lf 9002920916466635718676) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 10939662352) (lf 8560181060790966075442) (lf 1122313)) (node (lf 7717969971) (lf 837753101091291160) (lf 7717969971) (lf 7717969971)) (node (lf 1761433) (lf 1004384090159480844) (lf 1761433) (lf 1761433)) (node (lf 114852675792889672658288700) (lf 7305577260705321746440) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5570453523) (lf 136350381572142) (lf 9003074060844199149628) (lf 5570453523)) (node (lf 136901614297241) (lf 1135019266753396764) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990887) (lf 882796792805621798) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 8707908112678497615880) (lf 3326211) (lf 3326211))) (node (node (lf 1946378259) (lf 1117010368419266646) (lf 1946378259) (lf 1946378259)) (node (lf 1630279) (lf 8265069186607118663734) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 945857083193573432) (lf 16846250155) (lf 16846250155)) (node (lf 3375425) (lf 8560054943508725055508) (lf 3375425) (lf 3375425))) (node (node (lf 8191210140627507527822) (lf 113254932676624) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405666967755) (lf 8265105228598277226574) (lf 131405666967755) (lf 131405666967755)) (node (lf 2023543) (lf 1004418179181199434) (lf 2023543) (lf 2023543)) (node (lf 3244397) (lf 9002776811174164250662) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 9002812842170206535722) (lf 1204357)) (node (lf 1368103) (lf 981902372551442448) (lf 1368103) (lf 1368103)) (node (lf 7584096337) (lf 9298167939321234718810) (lf 7584096337) (lf 7584096337)) (node (lf 113643749955258445950943288) (lf 1098992666073096272) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13624254603) (lf 981874339165716504) (lf 882806688208945208) (lf 13624254603)) (node (lf 958515) (lf 9150512885654113337368) (lf 958515) (lf 958515)) (node (lf 1126021967331868826) (lf 1098983321835044876) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1007735) (lf 801715506637062152) (lf 1007735) (lf 1007735))) (node (node (lf 10268876933) (lf 112162669617210) (lf 9003074065242245660740) (lf 10268876933)) (node (lf 9224227823600260169882) (lf 102258876825646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906709733) (lf 1004411579963850794) (lf 15906709733) (lf 15906709733)) (node (lf 3424537) (lf 6936804511016068513804) (lf 3424537) (lf 3424537))) (node (node (lf 51129237020685) (lf 1135043456478969976) (lf 51129237020685) (lf 51129237020685)) (node (lf 7047094341) (lf 113263388508224) (lf 7047094341) (lf 7047094341)) (node (lf 7584211047) (lf 1062952873400983612) (lf 7584211047) (lf 7584211047)) (node (lf 3490121) (lf 8560117993903508357140) (lf 3490121) (lf 3490121)))) (node (node (node (lf 73733) (lf 89620667195420) (lf 9002893906963499352106) (lf 73733)) (node (lf 1515657) (lf 702645109048705048) (lf 1515657) (lf 1515657)) (node (lf 12470512451469747699730) (lf 860285394489851912) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9445854497302812360888) (lf 129757338239068) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537246853) (lf 107212853215260) (lf 8707908139066776682552) (lf 10537246853)) (node (lf 30239992635415) (lf 927827290380156956) (lf 30239992635415) (lf 30239992635415)) (node (lf 778327) (lf 1004410478975811604) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 7748479262460251439112) (lf 2023647) (lf 2023647))) (node (node (lf 14429642899) (lf 117660831105088) (lf 1062963868517236816) (lf 14429642899)) (node (lf 16980091037) (lf 138552156323886) (lf 16980091037) (lf 16980091037)) (node (lf 16040911047) (lf 882810542271004722) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 891789698207891468) (lf 3326245) (lf 3326245))) (node (node (lf 720662262378037388) (lf 837755296490422288) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 113813212455051) (lf 1117012562409111616) (lf 113813212455051) (lf 113813212455051)) (node (lf 7852679251) (lf 1044942872669577284) (lf 7852679251) (lf 7852679251)) (node (lf 3277139) (lf 8560172037099036901396) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2617319431) (lf 102259078152208) (lf 7674692309255023198258) (lf 2617319431)) (node (lf 15906201741) (lf 1116976278525034520) (lf 15906201741) (lf 15906201741)) (node (lf 2007189) (lf 74773166784520) (lf 2007189) (lf 2007189)) (node (lf 16846119099) (lf 7305541231908302716936) (lf 16846119099) (lf 16846119099))) (node (node (lf 44531361898509) (lf 10939269166) (lf 9002920938456868274236) (lf 44531361898509)) (node (lf 4362543159) (lf 112160655540252) (lf 4362543159) (lf 4362543159)) (node (lf 843877) (lf 1044916484390510612) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 8560181037701221892104) (lf 17249050873) (lf 17249050873))) (node (node (lf 10268893321) (lf 136353133387896) (lf 10268893321) (lf 10268893321)) (node (lf 614467) (lf 918836590779252790) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 846777891391242296) (lf 7449976939) (lf 7449976939)) (node (lf 3359031) (lf 7231871355800711905300) (lf 3359031) (lf 3359031))) (node (node (lf 1319063) (lf 7516569616) (lf 1319063) (lf 1319063)) (node (lf 130306155323533) (lf 1135024767532761174) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389599349) (lf 108858027245638) (lf 8389599349) (lf 8389599349)) (node (lf 3473761) (lf 8707800032884510294036) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1140924421) (lf 138549404860432) (lf 9002956961756329164850) (lf 1140924421)) (node (lf 32439284424723) (lf 927825091357048856) (lf 32439284424723) (lf 32439284424723)) (node (lf 2040033) (lf 1004403881369075724) (lf 2040033) (lf 2040033)) (node (lf 139105067245757) (lf 8559955857719852957704) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14161191059) (lf 837769597188259894) (lf 8560181070686570725444) (lf 14161191059)) (node (lf 33539064487979) (lf 8043744272225569259548) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925315) (lf 936839988334166054) (lf 1925315) (lf 1925315)) (node (lf 3178765) (lf 6567707499954620760076) (lf 3178765) (lf 3178765))) (node (node (lf 3959644171) (lf 1008926176385433690) (lf 3959644171) (lf 3959644171)) (node (lf 98531217821735768159698950) (lf 1008906379606097974) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930667) (lf 1044957721445335096) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506497) (lf 6936777493816350752788) (lf 3506497) (lf 3506497))) (node (node (lf 4362346525) (lf 7516717072) (lf 4362346525) (lf 4362346525)) (node (lf 131405666967695) (lf 9150566958536455831630) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986896951) (lf 1044957722653294666) (lf 7986896951) (lf 7986896951)) (node (lf 3285391) (lf 6936804525309719674918) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 7231970447087142141994) (lf 1204359)) (node (lf 1324114368627269638) (lf 1135024762163740688) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12396716473473078771728) (lf 1135030259722092640) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 13872528070710125199416) (lf 1044950575089516626) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 13624369291) (lf 89620399128600) (lf 7674737348549831868472) (lf 13624369291)) (node (lf 7852236857) (lf 963853890657894424) (lf 7852236857) (lf 7852236857)) (node (lf 53332555816989) (lf 747678908379611156) (lf 53332555816989) (lf 53332555816989)) (node (lf 909407) (lf 7231952413996934955016) (lf 909407) (lf 909407))) (node (node (lf 1677910035) (lf 1008908582051905594) (lf 9002947965552190685254) (lf 1677910035)) (node (lf 68723839311931) (lf 1135009369000722478) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906676933) (lf 93464864456746) (lf 15906676933) (lf 15906676933)) (node (lf 3522845) (lf 8560117989505461846028) (lf 3522845) (lf 3522845))) (node (node (lf 85837127537679366701088780) (lf 819738698689216528) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1477237857751449668) (lf 13691125824) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 16040943823) (lf 891820484734795844) (lf 16040943823) (lf 16040943823)) (node (lf 3260747) (lf 7305757411287486660628) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630618117) (lf 13691543619) (lf 9002947950159027896362) (lf 4630618117)) (node (lf 1400875) (lf 8264843990133075312664) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 860290892048072712) (lf 14430134419) (lf 14430134419)) (node (lf 8389615675) (lf 1062977068226936936) (lf 8389615675) (lf 8389615675))) (node (node (lf 918820095354028164) (lf 963877533110681628) (lf 7453367414664683094076) (lf 918820095354028164)) (node (lf 93696104730989123407855638) (lf 85769423536156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827031) (lf 909832138022010900) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 9002857859474782650376) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 7896026202252887867526) (lf 123158389325888) (lf 9003074071839315427408) (lf 7896026202252887867526)) (node (lf 516151) (lf 117655261069358) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 909832140035276850) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 9002920912068589207564) (lf 3309863) (lf 3309863))) (node (node (lf 846764701413179532) (lf 963856087935844368) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8043708269824413548682) (lf 1135030259721961536) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 111830139851395719213236274) (lf 1062972120760156228) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3473751) (lf 7748524305053594992660) (lf 3473751) (lf 3473751)))) (node (node (node (lf 9597689991) (lf 13691805712) (lf 9002857882564526833714) (lf 9597689991)) (node (lf 129754989936780) (lf 7600878297068635340824) (lf 129754989936780) (lf 129754989936780)) (node (lf 65426781003799) (lf 1044957718224109576) (lf 65426781003799) (lf 65426781003799)) (node (lf 70926889558109) (lf 8707493781512778776584) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10035389081661512728588) (lf 113260637044782) (lf 9002947960054632546364) (lf 10035389081661512728588)) (node (lf 66524816023607) (lf 1116978477548437532) (lf 66524816023607) (lf 66524816023607)) (node (lf 942187) (lf 1062972117538930708) (lf 942187) (lf 942187)) (node (lf 3162371) (lf 9002920909869565952008) (lf 3162371) (lf 3162371))) (node (node (lf 10805780629) (lf 113260637323342) (lf 10805780629) (lf 10805780629)) (node (lf 1663171) (lf 963870381587300406) (lf 1663171) (lf 1663171)) (node (lf 8255266859) (lf 1004410481391730744) (lf 8255266859) (lf 8255266859)) (node (lf 3359035) (lf 6567806583544469602324) (lf 3359035) (lf 3359035))) (node (node (lf 1269911) (lf 927841584031383568) (lf 1269911) (lf 1269911)) (node (lf 1062963875027697804) (lf 1135026966556016730) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139104933028083) (lf 1044957722384859206) (lf 139104933028083) (lf 139104933028083)) (node (lf 3162467) (lf 9002956945263654748180) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10268778631) (lf 819744752580083736) (lf 7231970454783723536440) (lf 10268778631)) (node (lf 133602945163411) (lf 83570400428056) (lf 133602945163411) (lf 133602945163411)) (node (lf 136354475983000) (lf 1004410478438940684) (lf 136354475983000) (lf 136354475983000)) (node (lf 141304224653501) (lf 9002758780282980319240) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14161240211) (lf 963870386754863158) (lf 8560199085085080240196) (lf 14161240211)) (node (lf 94902964506261946789871642) (lf 981870488190664732) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8929278100447367282850) (lf 122606687322150) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 7453151215494289850380) (lf 3375377) (lf 3375377))) (node (node (lf 12550643867) (lf 1117012567442522202) (lf 12550643867) (lf 12550643867)) (node (lf 127008023044231) (lf 1008908577555349562) (lf 127008023044231) (lf 127008023044231)) (node (lf 1639371844329750628) (lf 1098979471933562936) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3227973) (lf 7674647256766074994708) (lf 3227973) (lf 3227973))) (node (node (lf 6509830169) (lf 117661435084816) (lf 6509830169) (lf 6509830169)) (node (lf 8781650092566125297862) (lf 9298167932724164952142) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130743) (lf 1098989367538212938) (lf 16712130743) (lf 16712130743)) (node (lf 3482023) (lf 7674692302657953431590) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155653) (lf 3277173) (lf 8707745999584586399782) (lf 155653)) (node (lf 15100813469) (lf 138552156323856) (lf 15100813469) (lf 15100813469)) (node (lf 1712209) (lf 9150566962934502342742) (lf 1712209) (lf 1712209)) (node (lf 16577650871) (lf 122609505894480) (lf 16577650871) (lf 16577650871))) (node (node (lf 2885787659) (lf 112161126023192) (lf 8560136028093227171896) (lf 2885787659)) (node (lf 8929061901273685835922) (lf 1008918476918358040) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398212635) (lf 1004418175020449804) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606910140) (lf 7674611221371986198536) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1677893637) (lf 107214598438966) (lf 9002947964452679057476) (lf 1677893637)) (node (lf 103916399648923) (lf 1116978477548830748) (lf 103916399648923) (lf 103916399648923)) (node (lf 860261) (lf 1098969576328912934) (lf 860261) (lf 860261)) (node (lf 3178773) (lf 8707529812508821061644) (lf 3178773) (lf 3178773))) (node (node (lf 14698111115) (lf 1117015865977405536) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489704943750) (lf 112162669199418) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726093) (lf 891817742196850748) (lf 15906726093) (lf 15906726093)) (node (lf 3211591) (lf 6936804515414115024916) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597579) (lf 3383707) (lf 8707709972986590625834) (lf 1597579)) (node (lf 1035927981061849222) (lf 123152819290128) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 123159329751244) (lf 630578720997998600) (lf 123159329751244) (lf 123159329751244)) (node (lf 141303956283625) (lf 1098993770618060882) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1206973497100812292) (lf 1134990677303123992) (lf 8560226100085774745656) (lf 1206973497100812292)) (node (lf 958525) (lf 9298140881439586730008) (lf 958525) (lf 958525)) (node (lf 12839492374438441861148) (lf 860288693830090772) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105567) (lf 8560117987306438590472) (lf 2105567) (lf 2105567))) (node (node (lf 3691175943) (lf 1135009371618508858) (lf 9003056051943247773766) (lf 3691175943)) (node (lf 8389140541) (lf 123151745286190) (lf 8389140541) (lf 8389140541)) (node (lf 7047274535) (lf 1062972119015325738) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 9002857861673805905932) (lf 3490079) (lf 3490079))) (node (node (lf 103914386186389) (lf 963853888912556048) (lf 103914386186389) (lf 103914386186389)) (node (lf 12175328519692063694914) (lf 1117005965339246656) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129722695761) (lf 1004417079266902084) (lf 62129722695761) (lf 62129722695761)) (node (lf 3457359) (lf 8560136008302017871892) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10000343173) (lf 83567380201488) (lf 7674674294856513683506) (lf 10000343173)) (node (lf 12550758539) (lf 837753097467314200) (lf 12550758539) (lf 12550758539)) (node (lf 2007251) (lf 891817738707189768) (lf 2007251) (lf 2007251)) (node (lf 16980599019) (lf 1099005867393450088) (lf 16980599019) (lf 16980599019))) (node (node (lf 5301739535) (lf 1116982328255512604) (lf 8707746011679214305340) (lf 5301739535)) (node (lf 135801968418983) (lf 9150404801462079504412) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450695200) (lf 1004417076045676564) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067521) (lf 8560172030501967134728) (lf 8658067521) (lf 8658067521))) (node (node (lf 10330428900450345598996) (lf 138549404860480) (lf 1099008059235991644) (lf 10330428900450345598996)) (node (lf 11806492703664705601592) (lf 123152819290158) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7584161893) (lf 122607492628530) (lf 7584161893) (lf 7584161893)) (node (lf 3309867) (lf 1044912086343974924) (lf 3309867) (lf 3309867))) (node (node (lf 221207) (lf 1134992876326060048) (lf 221207) (lf 221207)) (node (lf 130306155323595) (lf 1008919579919646798) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577880243) (lf 1004413780866187334) (lf 16577880243) (lf 16577880243)) (node (lf 3277149) (lf 909808494763917332) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13355901063) (lf 119859854393360) (lf 8707746006181656166450) (lf 13355901063)) (node (lf 1466419) (lf 837753097870065688) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1099000913752653832) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68726792364093) (lf 6789068426640514777096) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5570207763) (lf 123151745310766) (lf 1098981670956793916) (lf 5570207763)) (node (lf 66524816023577) (lf 1008918477186793500) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876163) (lf 1004400584578973734) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 1044909887320719368) (lf 3285391) (lf 3285391))) (node (node (lf 12416393353) (lf 117658683834454) (lf 12416393353) (lf 12416393353)) (node (lf 13758931077) (lf 1008918478931623990) (lf 13758931077) (lf 13758931077)) (node (lf 16040943819) (lf 1004413779926663224) (lf 16040943819) (lf 16040943819)) (node (lf 3522875) (lf 7453250299084138692628) (lf 3522875) (lf 3522875))) (node (node (lf 1564823) (lf 963872580610506768) (lf 1564823) (lf 1564823)) (node (lf 100949364644900102929465358) (lf 138552156323952) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712114405) (lf 1099000917913403462) (lf 16712114405) (lf 16712114405)) (node (lf 3342691) (lf 9003074038853966594068) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 9518817189505810874372) (lf 3375481) (lf 9003074048749571244070) (lf 9518817189505810874372)) (node (lf 1400995) (lf 113257214492688) (lf 1400995) (lf 1400995)) (node (lf 62128917192783) (lf 1117010363386036310) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926621122617) (lf 1062963868517261392) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 9597722763) (lf 927848735823216664) (lf 7453367412465659838520) (lf 9597722763)) (node (lf 499763) (lf 7896134288639582126104) (lf 499763) (lf 499763)) (node (lf 138003407790235) (lf 1044912086343999500) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056887) (lf 6936777487219280986120) (lf 1056887) (lf 1056887))) (node (node (lf 10537312403) (lf 1135014320695902262) (lf 1098986069003305028) (lf 10537312403)) (node (lf 9224227824150620029098) (lf 1008906378532012078) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852564549) (lf 882810541734133802) (lf 7852564549) (lf 7852564549)) (node (lf 3326229) (lf 6936777489418304241676) (lf 3326229) (lf 3326229))) (node (node (lf 33537051025421) (lf 136352529055856) (lf 33537051025421) (lf 33537051025421)) (node (lf 7047094343) (lf 1116994970223247418) (lf 7047094343) (lf 7047094343)) (node (lf 1135037413930598604) (lf 103360469106748) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3342663) (lf 7674674278363839266836) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 3506559) (lf 882798991627550762) (lf 1089541)) (node (lf 12416508041) (lf 138546787516432) (lf 12416508041) (lf 12416508041)) (node (lf 50033618214931) (lf 747672311309844488) (lf 50033618214931) (lf 50033618214931)) (node (lf 17249018089) (lf 127550328922204) (lf 17249018089) (lf 17249018089))) (node (node (lf 10537246859) (lf 878301993364799516) (lf 9002956965054864048184) (lf 10537246859)) (node (lf 1499191) (lf 1116976278525575192) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 1004406080929234964) (lf 1826911) (lf 1826911)) (node (lf 2056415) (lf 7305757404690416893960) (lf 2056415) (lf 2056415))) (node (node (lf 10268893319) (lf 113260637044800) (lf 9003056054142271029322) (lf 10268893319)) (node (lf 12685107357) (lf 119860458373166) (lf 12685107357) (lf 12685107357)) (node (lf 16577798375) (lf 860288695843356722) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 8560172032700990390284) (lf 3227941) (lf 3227941))) (node (node (lf 103914654638221) (lf 1116976278524854288) (lf 103914654638221) (lf 103914654638221)) (node (lf 99740291233317385788735498) (lf 1117010363385823296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577380161132323209296) (lf 107758515617860) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3162451) (lf 7674728321559367811092) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13221666949) (lf 10939121680) (lf 9002839868166017318962) (lf 13221666949)) (node (lf 1941675) (lf 981868287690653720) (lf 1941675) (lf 1941675)) (node (lf 16443400341) (lf 1004417075240370184) (lf 16443400341) (lf 16443400341)) (node (lf 16846315707) (lf 6789032397843495747592) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892706443) (lf 100066497314862) (lf 9002902924058358759484) (lf 13892706443)) (node (lf 9076653869361651826838) (lf 837755300114546716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101206689) (lf 105013293318164) (lf 15101206689) (lf 15101206689)) (node (lf 8657969249) (lf 7674737322161552801800) (lf 8657969249) (lf 8657969249))) (node (node (lf 84122774184073) (lf 119860458971226) (lf 84122774184073) (lf 84122774184073)) (node (lf 1597507) (lf 138546787516462) (lf 1597507) (lf 1597507)) (node (lf 16712016101) (lf 1098983324385181746) (lf 16712016101) (lf 16712016101)) (node (lf 3457327) (lf 9003074034455920082956) (lf 3457327) (lf 3457327))) (node (node (lf 778263) (lf 117653515911184) (lf 778263) (lf 778263)) (node (lf 130305886871693) (lf 1008923977966157910) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007157) (lf 945864779774967878) (lf 2007157) (lf 2007157)) (node (lf 3375457) (lf 7748569341049868779540) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13745036271623) (lf 13087146000) (lf 9002902918560800620594) (lf 13745036271623)) (node (lf 3959840787) (lf 9150422813661565763608) (lf 3959840787) (lf 3959840787)) (node (lf 16711950551) (lf 1004393985764278284) (lf 16711950551) (lf 16711950551)) (node (lf 114852675792889672121417788) (lf 7453151213295266594824) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10134659219) (lf 136347495456814) (lf 7453376426261984362564) (lf 10134659219)) (node (lf 16711622809) (lf 8043708243428550230044) (lf 16711622809) (lf 16711622809)) (node (lf 1892547) (lf 1004410480183771174) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 9003056017858387312648) (lf 3350935) (lf 3350935))) (node (node (lf 3959660571) (lf 1135024764781297750) (lf 3959660571) (lf 3959660571)) (node (lf 5839118407) (lf 9150512902146787754038) (lf 5839118407) (lf 5839118407)) (node (lf 15772246187) (lf 1004418177973239864) (lf 15772246187) (lf 15772246187)) (node (lf 3408193) (lf 8707628896098669903892) (lf 3408193) (lf 3408193))) (node (node (lf 1318945) (lf 117653516058640) (lf 1318945) (lf 1318945)) (node (lf 114912858300559) (lf 963883577471844430) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121147479) (lf 111057050501194) (lf 8121147479) (lf 8121147479)) (node (lf 3260781) (lf 6789203551122010554406) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 6936804527508742930474) (lf 1335429)) (node (lf 30239724199943) (lf 1008923970718318608) (lf 30239724199943) (lf 30239724199943)) (node (lf 6510223377) (lf 1135026961187209306) (lf 6510223377) (lf 6510223377)) (node (lf 13872528070710259515448) (lf 1099000918584492112) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 11476787339) (lf 981891931351760920) (lf 8560172056890246201400) (lf 11476787339)) (node (lf 7852154901) (lf 9298086838244058185752) (lf 7852154901) (lf 7852154901)) (node (lf 1126021967331803290) (lf 1098955282677751820) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1007727) (lf 8560090965708674318344) (lf 1007727) (lf 1007727))) (node (node (lf 10537312389) (lf 927843788759089210) (lf 8560199086184591867974) (lf 10537312389)) (node (lf 1548349) (lf 1008908577555300398) (lf 1548349) (lf 1548349)) (node (lf 16443580645) (lf 936842187357421610) (lf 16443580645) (lf 16443580645)) (node (lf 3490073) (lf 7231952416195958210572) (lf 3490073) (lf 3490073))) (node (node (lf 51131384569877) (lf 1135043458626453624) (lf 51131384569877) (lf 51131384569877)) (node (lf 5436383241) (lf 117661435084864) (lf 5436383241) (lf 5436383241)) (node (lf 7584211023) (lf 1098981670956818492) (lf 7584211023) (lf 7584211023)) (node (lf 3162443) (lf 8707691946493453205524) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630585349) (lf 10939293742) (lf 8560181056392919564330) (lf 4630585349)) (node (lf 1908921) (lf 918820096091324440) (lf 1908921) (lf 1908921)) (node (lf 12470512453668770955282) (lf 1004400582565707784) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2056315) (lf 134153237332060) (lf 2056315) (lf 2056315))) (node (node (lf 112710479093893) (lf 112161126055964) (lf 9003056044246666379320) (lf 112710479093893)) (node (lf 65424633258023) (lf 963856087935991836) (lf 65424633258023) (lf 65424633258023)) (node (lf 778319) (lf 891817739512496148) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 846751502910849032) (lf 2023615) (lf 2023615))) (node (node (lf 12282159239) (lf 119857706909760) (lf 1098992666073071696) (lf 12282159239)) (node (lf 138551150198940) (lf 1008919572671741998) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040911015) (lf 882803389875388466) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 8560181039900245147660) (lf 3162407) (lf 3162407))) (node (node (lf 846764701413228692) (lf 85766202163216) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 129207314784459) (lf 1135026961187029056) (lf 129207314784459) (lf 129207314784459)) (node (lf 7852679219) (lf 1044957722250641476) (lf 7852679219) (lf 7852679219)) (node (lf 3342675) (lf 8707745989688981749780) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4764803079) (lf 10939269136) (lf 846774592655032370) (lf 4764803079)) (node (lf 1548429) (lf 1134990677302951960) (lf 1548429) (lf 1548429)) (node (lf 16443285653) (lf 122604674056200) (lf 16443285653) (lf 16443285653)) (node (lf 9298289549712696230074) (lf 7674476113383164837896) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 44531361882121) (lf 4496818222) (lf 936852082760745020) (lf 44531361882121)) (node (lf 3825655833) (lf 981870486714056732) (lf 3825655833) (lf 3825655833)) (node (lf 876645) (lf 1044957719029415956) (lf 876645) (lf 876645)) (node (lf 17249050849) (lf 8707754990291166740488) (lf 17249050849) (lf 17249050849))) (node (node (lf 12416393367) (lf 136353133650040) (lf 12416393367) (lf 12416393367)) (node (lf 680003) (lf 7896044233139708969014) (lf 680003) (lf 680003)) (node (lf 8255283307) (lf 1004406083345154104) (lf 8255283307) (lf 8255283307)) (node (lf 3424567) (lf 7674593213570546450452) (lf 3424567) (lf 3424567))) (node (node (lf 1319055) (lf 136347495284752) (lf 1319055) (lf 1319055)) (node (lf 130305886822541) (lf 1008926176989413466) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121131109) (lf 122608834805830) (lf 8121131109) (lf 8121131109)) (node (lf 3490145) (lf 9002947938064399990804) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1677795333) (lf 878287699444989976) (lf 1098976173398655026) (lf 1677795333)) (node (lf 63225878470707) (lf 963853888912883736) (lf 63225878470707) (lf 63225878470707)) (node (lf 1843353) (lf 846753702135431180) (lf 1843353) (lf 1843353)) (node (lf 139105067180221) (lf 8707529810309797806088) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12013723795) (lf 100066497396790) (lf 8707755023276515573828) (lf 12013723795)) (node (lf 32439015923739) (lf 8265105201110486532124) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925283) (lf 1004417077253636134) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 6789068428839538032652) (lf 3244301) (lf 3244301))) (node (node (lf 6107389979) (lf 119857707090010) (lf 6107389979) (lf 6107389979)) (node (lf 127008023109831) (lf 9150593966940080570422) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930661) (lf 1062950674377728056) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522881) (lf 7231925398996240449556) (lf 3522881) (lf 3522881))) (node (node (lf 6509830173) (lf 136347495432208) (lf 6509830173) (lf 6509830173)) (node (lf 131405532717255) (lf 9298140911126400680014) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986667575) (lf 1062960569982378058) (lf 7986667575) (lf 7986667575)) (node (lf 3375473) (lf 7231952430489609371686) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 7453331375972059414570) (lf 1335431)) (node (lf 1324114369164140550) (lf 1008926169741606928) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 123709085573325) (lf 9298276029010826690656) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905775554793) (lf 1044950569250971730) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13624500363) (lf 107212585173016) (lf 8560181064089500958776) (lf 13624500363)) (node (lf 466965) (lf 9150548914451132366872) (lf 466965) (lf 466965)) (node (lf 68725718605853) (lf 1004393986301149204) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 7305739390291907379208) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1677910023) (lf 1008913531397734458) (lf 8560235114981610897478) (lf 1677910023)) (node (lf 4094124061) (lf 13690732590) (lf 4094124061) (lf 4094124061)) (node (lf 16443547845) (lf 122606955757610) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 9002839847275296391180) (lf 3359007) (lf 3359007))) (node (node (lf 85837127663781805736280084) (lf 837753097467133968) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1477224662940811272) (lf 136353133035584) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16040911055) (lf 1004411581708681284) (lf 16040911055) (lf 16040911055)) (node (lf 3293515) (lf 7453331363877431509012) (lf 3293515) (lf 3293515)))) (node (node (node (lf 172037) (lf 119857706909763) (lf 9003056036550084984874) (lf 172037)) (node (lf 32438747488267) (lf 702645112269930520) (lf 32438747488267) (lf 32438747488267)) (node (lf 16309248211) (lf 1004406080123928584) (lf 16309248211) (lf 16309248211)) (node (lf 8255332411) (lf 1062977062656868447) (lf 8255332411) (lf 8255332411))) (node (node (lf 1171471) (lf 981874339434151964) (lf 7674728343549600366652) (lf 1171471)) (node (lf 101717107957927) (lf 1116978477548290076) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827023) (lf 909808494965243924) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 7305793433487435923464) (lf 2105473) (lf 2105473))) (node (node (lf 1253401) (lf 10939662400) (lf 1098993765584699474) (lf 1253401)) (node (lf 516143) (lf 1135024762163740718) (lf 516143) (lf 516143)) (node (lf 9076870068535266164902) (lf 936853737799548978) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326247) (lf 936825694481678348) (lf 3326247) (lf 3326247))) (node (node (lf 270363) (lf 981870486713761808) (lf 270363) (lf 270363)) (node (lf 8634004080183119200394) (lf 136347495825472) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577896691) (lf 1098986074036666436) (lf 16577896691) (lf 16577896691)) (node (lf 3359067) (lf 8560181044298291658772) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10134560903) (lf 113260637044752) (lf 7305793456577180106802) (lf 10134560903)) (node (lf 25841409253391) (lf 7896026202248525037592) (lf 25841409253391) (lf 25841409253391)) (node (lf 12618104422856248573974) (lf 1062924286098661384) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926889492573) (lf 9002641686692668473352) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10035389081661512728584) (lf 117658683621422) (lf 8560235109484052758588) (lf 10035389081661512728584)) (node (lf 66524279136281) (lf 1134992876326354972) (lf 66524279136281) (lf 66524279136281)) (node (lf 13060808272824844976194) (lf 1098983322371915796) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3187075) (lf 8560226073697495678984) (lf 3187075) (lf 3187075))) (node (node (lf 10268876937) (lf 981902377450422358) (lf 10268876937) (lf 10268876937)) (node (lf 1728707) (lf 1008906378532094006) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 891817741928415288) (lf 7181262891) (lf 7181262891)) (node (lf 3391803) (lf 6789167512429386874900) (lf 3391803) (lf 3391803))) (node (node (lf 1269903) (lf 1008906378532012048) (lf 1269903) (lf 1269903)) (node (lf 1062962225558880396) (lf 123158993436768) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16712114419) (lf 1062958370959122502) (lf 16712114419) (lf 16712114419)) (node (lf 3195235) (lf 1062930883168403476) (lf 3195235) (lf 3195235)))) (node (node (node (lf 10268778629) (lf 878301993096364056) (lf 7305757431078695960632) (lf 10268778629)) (node (lf 837769598262853778) (lf 1116976278525181976) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794139) (lf 891817738975625228) (lf 1794139) (lf 1794139)) (node (lf 139104664527037) (lf 6789167505832317108232) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14161436819) (lf 981884785264377910) (lf 9002920942854914785348) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 9150566931048665137180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 1044926379995160614) (lf 1876069) (lf 1876069)) (node (lf 3440913) (lf 7674512144379207122956) (lf 3440913) (lf 3440913))) (node (node (lf 14698127515) (lf 1135026963804553306) (lf 14698127515) (lf 14698127515)) (node (lf 1035945575865442498) (lf 102262098100282) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1639378441600868458) (lf 1099000916973879352) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3260741) (lf 801722103706828820) (lf 3260741) (lf 3260741))) (node (node (lf 4362346513) (lf 119860458373136) (lf 4362346513) (lf 4362346513)) (node (lf 8191291231262545068174) (lf 1117005965339525198) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880279) (lf 1099000918181838922) (lf 16577880279) (lf 16577880279)) (node (lf 3506545) (lf 8707709970787567370278) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 90119) (lf 3309941) (lf 9002893904764476096550) (lf 90119)) (node (lf 15100813465) (lf 963883575726948368) (lf 15100813465) (lf 15100813465)) (node (lf 6510223439) (lf 9298140915524447191126) (lf 6510223439) (lf 6510223439)) (node (lf 9150697582724241866934) (lf 1044949475577888848) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5033271307) (lf 112160387129368) (lf 8707709980683172020280) (lf 5033271307)) (node (lf 466995) (lf 112160387498008) (lf 466995) (lf 466995)) (node (lf 104576584825608357357961242) (lf 76972190040076) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1139548161054703804) (lf 8560054936911655288840) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10182728842672787832836) (lf 1116992774085738550) (lf 9002956971651933814852) (lf 10182728842672787832836)) (node (lf 138001394393267) (lf 1134992876326748188) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852630117) (lf 1099000915765919782) (lf 7852630117) (lf 7852630117)) (node (lf 3227925) (lf 9002677717688710758412) (lf 3227925) (lf 3227925))) (node (node (lf 14698373275) (lf 1135030262339436640) (lf 14698373275) (lf 14698373275)) (node (lf 5436399685) (lf 1117004870257147962) (lf 5436399685) (lf 5436399685)) (node (lf 16980484325) (lf 909830485197799484) (lf 16980484325) (lf 16980484325)) (node (lf 3227975) (lf 7231952420594004721684) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335443) (lf 3408255) (lf 9002857878166480322602) (lf 1335443)) (node (lf 1515687) (lf 1117015860944044048) (lf 1515687) (lf 1515687)) (node (lf 15034097870) (lf 860268901815189512) (lf 15034097870) (lf 15034097870)) (node (lf 17249018101) (lf 1098993765584724050) (lf 17249018101) (lf 17249018101))) (node (node (lf 1206980094371930122) (lf 1135014318682636312) (lf 8707800052675719594040) (lf 1206980094371930122)) (node (lf 7852236821) (lf 1008889886931681304) (lf 7852236821) (lf 7852236821)) (node (lf 12839492374438441861148) (lf 828743701672427540) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105535) (lf 8707691939896383438856) (lf 2105535) (lf 2105535))) (node (node (lf 5838659591) (lf 13691543616) (lf 9002947967751213940810) (lf 5838659591)) (node (lf 68723839311901) (lf 7516717102) (lf 68723839311901) (lf 68723839311901)) (node (lf 7986798631) (lf 1098983323848310826) (lf 7986798631) (lf 7986798631)) (node (lf 3522847) (lf 7305793435686459179020) (lf 3522847) (lf 3522847))) (node (node (lf 103914386186381) (lf 981868287690473488) (lf 103914386186381) (lf 103914386186381)) (node (lf 12175256455500754599946) (lf 1135020364117164096) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13577380161132323242088) (lf 945863686705791044) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490127) (lf 8707709960891962720276) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13221568645) (lf 107212584452112) (lf 828760194145517618) (lf 13221568645)) (node (lf 1053944578863022218) (lf 83567179055128) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1728661) (lf 1004411577682149384) (lf 1728661) (lf 1728661)) (node (lf 16980599003) (lf 1099008064269221996) (lf 16980599003) (lf 16980599003))) (node (node (lf 3154239499) (lf 1116999920441557020) (lf 9002893916859104002108) (lf 3154239499)) (node (lf 7010591510958326464662) (lf 837755296893321244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106390194929471084095471648) (lf 945860935041040404) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034801) (lf 8707745983091911983112) (lf 8658034801) (lf 8658034801))) (node (node (lf 10330428896601853558792) (lf 138551552344128) (lf 9003074085033454960744) (lf 10330428896601853558792)) (node (lf 96718788228421268288241696) (lf 1117015860944044078) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121098345) (lf 1044940128856637490) (lf 8121098345) (lf 8121098345)) (node (lf 3326251) (lf 1098955282677727244) (lf 3326251) (lf 3326251))) (node (node (lf 221199) (lf 102258474074128) (lf 221199) (lf 221199)) (node (lf 114912724082829) (lf 113263388786766) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846315731) (lf 936857580520210502) (lf 16846315731) (lf 16846315731)) (node (lf 3293533) (lf 8560199058696801173524) (lf 3293533) (lf 3293533)))) (node (node (node (lf 13356032135) (lf 123156241842192) (lf 9002893911361545863218) (lf 13356032135)) (node (lf 3959873587) (lf 918836588765986840) (lf 3959873587) (lf 3959873587)) (node (lf 1843415) (lf 860268902083624972) (lf 1843415) (lf 1843415)) (node (lf 114852675792889672658419804) (lf 6936642379230459625480) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5570224147) (lf 123158389325870) (lf 8707908141265799938108) (lf 5570224147)) (node (lf 12416639129) (lf 112160655933468) (lf 12416639129) (lf 12416639129)) (node (lf 1876131) (lf 860288695038050342) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 1062924286098636808) (lf 3293443) (lf 3293443))) (node (node (lf 6789122479188201341064) (lf 117660831318102) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15369543813) (lf 1135019268498227254) (lf 15369543813) (lf 15369543813)) (node (lf 16040943787) (lf 936849883938816056) (lf 16040943787) (lf 16040943787)) (node (lf 3277117) (lf 7674611227969055965204) (lf 3277117) (lf 3277117))) (node (node (lf 1826967) (lf 1008908577555300368) (lf 1826967) (lf 1826967)) (node (lf 100949364644900102929432590) (lf 1135043459230433400) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980549861) (lf 1004417079669555274) (lf 16980549861) (lf 16980549861)) (node (lf 3211625) (lf 6936741474914936373286) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 6789203553321033809962) (lf 1106053)) (node (lf 1466531) (lf 1117005965339246608) (lf 1466531) (lf 1466531)) (node (lf 53331750412305) (lf 1008926170815397978) (lf 53331750412305) (lf 53331750412305)) (node (lf 66528306077753) (lf 1062972121565462608) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10403029131) (lf 963859940656201752) (lf 7674728341350577111096) (lf 10403029131)) (node (lf 7852236851) (lf 8265069170114444247064) (lf 7852236851) (lf 7852236851)) (node (lf 1126021967331868874) (lf 1044957718492545036) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1056879) (lf 7231925392399170682888) (lf 1056879) (lf 1056879))) (node (node (lf 86321931657349) (lf 102265520652346) (lf 8707908145663846449220) (lf 86321931657349)) (node (lf 9224227824150620029082) (lf 100063074762798) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 958565) (lf 882798991828877354) (lf 958565) (lf 958565)) (node (lf 3375385) (lf 7453286323483111211020) (lf 3375385) (lf 3375385))) (node (node (lf 51129237069837) (lf 138549404860528) (lf 51129237069837) (lf 51129237069837)) (node (lf 5436399625) (lf 1135009369001164858) (lf 5436399625) (lf 5436399625)) (node (lf 1957999) (lf 1044940129527726140) (lf 1957999) (lf 1957999)) (node (lf 3375433) (lf 7748461254658811691028) (lf 3375433) (lf 3375433)))) (node (node (node (lf 872488965) (lf 3539327) (lf 8560172049193664806954) (lf 872488965)) (node (lf 15637880999) (lf 1135043453861691408) (lf 15637880999) (lf 15637880999)) (node (lf 12470512453668972421186) (lf 1004393985495842824) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 17249018041) (lf 127558314950748) (lf 17249018041) (lf 17249018041))) (node (node (lf 112710479093899) (lf 837759151358033948) (lf 1062950674377703480) (lf 112710479093899)) (node (lf 31339772796967) (lf 85766202310684) (lf 31339772796967) (lf 31339772796967)) (node (lf 794719) (lf 882810540257738772) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 7453331357280361742344) (lf 2056383) (lf 2056383))) (node (node (lf 12282175639) (lf 113262784528448) (lf 9003074068540780544074) (lf 12282175639)) (node (lf 16980091067) (lf 123158993305646) (lf 16980091067) (lf 16980091067)) (node (lf 15638257863) (lf 1004403883919212594) (lf 15638257863) (lf 15638257863)) (node (lf 3260709) (lf 8707745985290935238668) (lf 3260709) (lf 3260709))) (node (node (lf 103914386137229) (lf 1134990677302771728) (lf 103914386137229) (lf 103914386137229)) (node (lf 120410416455883) (lf 1008926169741606976) (lf 120410416455883) (lf 120410416455883)) (node (lf 13577380161132188991568) (lf 122608700588100) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3195219) (lf 7748515297854340235284) (lf 3195219) (lf 3195219)))) (node (node (node (lf 882786900221427845) (lf 100066497314832) (lf 7231970451485188653106) (lf 882786900221427845)) (node (lf 12684976269) (lf 1008889885857529880) (lf 12684976269) (lf 12684976269)) (node (lf 2007237) (lf 945830694914506760) (lf 2007237) (lf 2007237)) (node (lf 16846250203) (lf 6936606350433440595976) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892706439) (lf 107214597963822) (lf 909830484996472892) (lf 13892706439)) (node (lf 9076653868811560468630) (lf 9150422815860589019164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821409) (lf 81370236551188) (lf 17248821409) (lf 17248821409)) (node (lf 8657969217) (lf 7748524298456525225992) (lf 8657969217) (lf 8657969217))) (node (node (lf 101715094462613) (lf 123158993854560) (lf 101715094462613) (lf 101715094462613)) (node (lf 565315) (lf 1135043453861691438) (lf 565315) (lf 565315)) (node (lf 136355080093924) (lf 1098976173398679602) (lf 136355080093924) (lf 136355080093924)) (node (lf 3506479) (lf 6789149498030877360148) (lf 3506479) (lf 3506479))) (node (node (lf 86441664369572614215221262) (lf 119852807602192) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 130306155323589) (lf 117661435297878) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121131123) (lf 1004418178912763974) (lf 8121131123) (lf 8121131123)) (node (lf 3408225) (lf 936830092528189460) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1677795335) (lf 136350381572112) (lf 9002920932959310135346) (lf 1677795335)) (node (lf 7718002739) (lf 9297996766251510611992) (lf 7718002739) (lf 7718002739)) (node (lf 15101255833) (lf 765688908842614796) (lf 15101255833) (lf 15101255833)) (node (lf 114852675792886373586534460) (lf 7674512142180183867400) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10403094675) (lf 136352529055790) (lf 7674737355146901635140) (lf 10403094675)) (node (lf 136351858475160) (lf 927827292662120476) (lf 136351858475160) (lf 136351858475160)) (node (lf 1892515) (lf 1004411579695415334) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 9003074032256896827400) (lf 3211529) (lf 3211529))) (node (node (lf 6107144219) (lf 1135024766928781398) (lf 6107144219) (lf 6107144219)) (node (lf 47834057990151) (lf 8265105215404137693238) (lf 47834057990151) (lf 47834057990151)) (node (lf 9224444023324234301610) (lf 1044940129259290680) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440961) (lf 9002776801278559600660) (lf 3440961) (lf 3440961))) (node (node (lf 2214830105) (lf 119852807749648) (lf 2214830105) (lf 2214830105)) (node (lf 131405666967751) (lf 9150548944137946316878) (lf 131405666967751) (lf 131405666967751)) (node (lf 8121147447) (lf 122609103241290) (lf 8121147447) (lf 8121147447)) (node (lf 3309933) (lf 6936777503711955402790) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 7231952432688632627242) (lf 1597573)) (node (lf 56628540203047) (lf 117655261069328) (lf 56628540203047) (lf 56628540203047)) (node (lf 7583965201) (lf 9298276025712291807322) (lf 7583965201) (lf 7583965201)) (node (lf 13872496543863466164280) (lf 115455097012306) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 13624270987) (lf 1008895936929988632) (lf 8707746009480191049784) (lf 13624270987)) (node (lf 499769) (lf 8043744270026546003992) (lf 499769) (lf 499769)) (node (lf 9224371956382669815962) (lf 1099000914021089292) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 9002812823478508863496) (lf 974959) (lf 974959))) (node (node (lf 702645114753925252) (lf 963872585778118714) (lf 8560226107782356140102) (lf 702645114753925252)) (node (lf 4362575931) (lf 102262098051118) (lf 4362575931) (lf 4362575931)) (node (lf 15638241477) (lf 1004417077522071594) (lf 15638241477) (lf 15638241477)) (node (lf 3391773) (lf 7305739392490930634764) (lf 3391773) (lf 3391773))) (node (node (lf 51131384569869) (lf 702645106632753168) (lf 51131384569869) (lf 51131384569869)) (node (lf 7046995977) (lf 119860458373184) (lf 7046995977) (lf 7046995977)) (node (lf 7584210991) (lf 1099000917242314812) (lf 7584210991) (lf 7584210991)) (node (lf 3195211) (lf 9002839851673342902292) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409392645) (lf 100066497421366) (lf 9002920928561263624234) (lf 1409392645)) (node (lf 1908873) (lf 7600761203478323494936) (lf 1908873) (lf 1908873)) (node (lf 102158438020456222074355730) (lf 828737104602660872) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389615731) (lf 134148203995228) (lf 8389615731) (lf 8389615731))) (node (node (lf 13758472325) (lf 112160655564828) (lf 9003074058645175894072) (lf 13758472325)) (node (lf 65424633159703) (lf 981870486713909276) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843423) (lf 891794096455729172) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 8560136001704948105224) (lf 1958111) (lf 1958111))) (node (node (lf 14429642887) (lf 119859854393408) (lf 8707908152260916215888) (lf 14429642887)) (node (lf 532543) (lf 1117005965339246638) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 1004410480989077554) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 8707754992490189996044) (lf 3211559) (lf 3211559))) (node (node (lf 846764701413228684) (lf 112160655245328) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 120410282221707) (lf 123152819290176) (lf 120410282221707) (lf 120410282221707)) (node (lf 7986896947) (lf 1062957277017636932) (lf 7986896947) (lf 7986896947)) (node (lf 3359063) (lf 9002893894868871446548) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2617434119) (lf 13086752784) (lf 8560136024794692288562) (lf 2617434119)) (node (lf 1941693) (lf 819738699360550936) (lf 1941693) (lf 1941693)) (node (lf 134154513055892) (lf 1044940126038065160) (lf 134154513055892) (lf 134154513055892)) (node (lf 2072701) (lf 630578720796672008) (lf 2072701) (lf 2072701))) (node (node (lf 44532435656717) (lf 13086752814) (lf 8560226102284798001212) (lf 44532435656717)) (node (lf 8120639543) (lf 1008892084880932892) (lf 8120639543) (lf 8120639543)) (node (lf 942181) (lf 1062954525352886292) (lf 942181) (lf 942181)) (node (lf 17249018081) (lf 9002902895471056437256) (lf 17249018081) (lf 17249018081))) (node (node (lf 88520954912905) (lf 138552156643452) (lf 88520954912905) (lf 88520954912905)) (node (lf 1614019) (lf 112162400370742) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 882810542673657912) (lf 7315742795) (lf 7315742795)) (node (lf 3506487) (lf 8707610881700160389140) (lf 3506487) (lf 3506487))) (node (node (lf 1564833) (lf 138546786975760) (lf 1564833) (lf 1564833)) (node (lf 1062963875027697860) (lf 119860458553434) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8389566565) (lf 1044943978019749958) (lf 8389566565) (lf 8389566565)) (node (lf 3514795) (lf 945837291782946836) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1677860873) (lf 89620398587928) (lf 9003056040948131495986) (lf 1677860873)) (node (lf 102816619585683) (lf 981868287690801176) (lf 102816619585683) (lf 102816619585683)) (node (lf 2039961) (lf 882810539720867852) (lf 2039961) (lf 2039961)) (node (lf 141304224719085) (lf 9002677715489687502856) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14161207443) (lf 107214598045750) (lf 9002902928456405270596) (lf 14161207443)) (node (lf 67623924949035) (lf 963856089681149980) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990851) (lf 945847187588923430) (lf 1990851) (lf 1990851)) (node (lf 3293453) (lf 6936642381429482881036) (lf 3293453) (lf 3293453))) (node (node (lf 10537361555) (lf 119859854573658) (lf 10537361555) (lf 10537361555)) (node (lf 118211393151111) (lf 1116992771199991862) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314408036) (lf 1062972119954849848) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3547567) (lf 7305712375291212873748) (lf 3547567) (lf 3547567))) (node (node (lf 2214797329) (lf 138546787123216) (lf 2214797329) (lf 2214797329)) (node (lf 113813078204559) (lf 1008919573745631310) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130803) (lf 1062972121162809418) (lf 16712130803) (lf 16712130803)) (node (lf 3441009) (lf 9002839861568947552294) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 7674692304856976687146) (lf 1597575)) (node (lf 12282290311) (lf 119854284357648) (lf 12282290311) (lf 12282290311)) (node (lf 123159329751244) (lf 1135043453861691504) (lf 123159329751244) (lf 123159329751244)) (node (lf 16712130805) (lf 1044957723190165586) (lf 16712130805) (lf 16712130805))) (node (node (lf 7453250302387237781643) (lf 1116982327987077144) (lf 8707755016679445807160) (lf 7453250302387237781643)) (node (lf 958521) (lf 9298122867041077215256) (lf 958521) (lf 958521)) (node (lf 68725987057693) (lf 1004396185324437524) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105595) (lf 7453313342881852227592) (lf 2105595) (lf 2105595))) (node (node (lf 3691192343) (lf 102265521045562) (lf 1044943972181180486) (lf 3691192343)) (node (lf 8389107771) (lf 113254932676654) (lf 8389107771) (lf 8389107771)) (node (lf 1099008067021611204) (lf 1044940128319766570) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3408159) (lf 7231970430594467725324) (lf 3408159) (lf 3408159))) (node (node (lf 85837127663781805736280076) (lf 83567178874896) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1477237857751449608) (lf 138552156323904) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 131407344877774) (lf 909834883244310596) (lf 131407344877774) (lf 131407344877774)) (node (lf 3342667) (lf 7674692292762348781588) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630683653) (lf 10939662403) (lf 6936804531906789441586) (lf 4630683653)) (node (lf 58827831894059) (lf 9150287705672744402968) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698569875) (lf 882810539452432392) (lf 14698569875) (lf 14698569875)) (node (lf 8255266875) (lf 1062977070374420584) (lf 8255266875) (lf 8255266875))) (node (node (lf 1140973579) (lf 1008895937198424092) (lf 7748515319844572790844) (lf 1140973579)) (node (lf 101717107957911) (lf 1134992876326207516) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843297) (lf 1004413777510744084) (lf 1843297) (lf 1843297)) (node (lf 8658067577) (lf 7453367386077380771848) (lf 8658067577) (lf 8658067577))) (node (node (lf 31337759285257) (lf 13087146048) (lf 9003074072938827055186) (lf 31337759285257)) (node (lf 1564859) (lf 1008926169741606958) (lf 1564859) (lf 1564859)) (node (lf 1908841) (lf 936846585403932722) (lf 1908841) (lf 1908841)) (node (lf 3162411) (lf 8560226075896518934540) (lf 3162411) (lf 3162411))) (node (node (lf 270359) (lf 1008892084880637968) (lf 270359) (lf 270359)) (node (lf 8634058123378647646346) (lf 138546787516480) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846332147) (lf 1098986069003329604) (lf 16846332147) (lf 16846332147)) (node (lf 3490139) (lf 9002902902068126203924) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11208302727) (lf 117658683621392) (lf 7674728338052042227762) (lf 11208302727)) (node (lf 61026049810471) (lf 8264961083723387158552) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430134471) (lf 1062972116733624328) (lf 14430134471) (lf 14430134471)) (node (lf 68727329366109) (lf 6124985639985762959368) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10035389081661512712200) (lf 117660831105070) (lf 9002956967253887303740) (lf 10035389081661512712200)) (node (lf 4362543129) (lf 927853683893977116) (lf 4362543129) (lf 4362543129)) (node (lf 1892581) (lf 1098959680724262932) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 8707800026287440527368) (lf 3219847) (lf 3219847))) (node (node (lf 12416393365) (lf 981902379597906006) (lf 12416393365) (lf 12416393365)) (node (lf 1613893) (lf 100063074844726) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 891813887665029176) (lf 16040960235) (lf 16040960235)) (node (lf 3440955) (lf 6936741465019331723284) (lf 3440955) (lf 3440955))) (node (node (lf 1564827) (lf 100063074762768) (lf 1564827) (lf 1564827)) (node (lf 1062963875027648652) (lf 1117015866581385312) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16980549875) (lf 1062972120894373958) (lf 16980549875) (lf 16980549875)) (node (lf 3228003) (lf 1098959680724238356) (lf 3228003) (lf 3228003)))) (node (node (node (lf 83572078723204) (lf 878304192119652376) (lf 7674692312553558081592) (lf 83572078723204)) (node (lf 1089973376620322978) (lf 1134990677303099416) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398278219) (lf 1004411577950584844) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606975724) (lf 6936741458422261956616) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 7748434236364146507923) (lf 1008906383028650038) (lf 936856480807256132) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 1008892085954936860) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315726437) (lf 1062940778773078054) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 7748299120674179547148) (lf 3457297) (lf 3457297))) (node (node (lf 12550627475) (lf 123156241973344) (lf 12550627475) (lf 12550627475)) (node (lf 963883583311200390) (lf 1116994970222854202) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1639378441399517284) (lf 882810542942093372) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3293509) (lf 8560090972305744085012) (lf 3293509) (lf 3293509))) (node (node (lf 6509830161) (lf 123158993305616) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092566125297806) (lf 1135020364117442638) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880247) (lf 945870277333106768) (lf 16577880247) (lf 16577880247)) (node (lf 3539313) (lf 9002857875967457067046) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 155655) (lf 3342709) (lf 9002902911963730853926) (lf 155655)) (node (lf 123156108116120) (lf 981897974504865808) (lf 123156108116120) (lf 123156108116120)) (node (lf 7583965263) (lf 1008923971792142422) (lf 7583965263) (lf 7583965263)) (node (lf 2039929) (lf 1044949469739343952) (lf 2039929) (lf 2039929))) (node (node (lf 2885902347) (lf 112163273506840) (lf 9002857885863061717048) (lf 2885902347)) (node (lf 3825623061) (lf 1117004867975446552) (lf 3825623061) (lf 3825623061)) (node (lf 104576584825608357357895706) (lf 122604942491660) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609204256956) (lf 9002776794681489833992) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 86321931657363) (lf 1116999922186387510) (lf 1044942872669552708) (lf 86321931657363)) (node (lf 138001260109979) (lf 9298275991627431346204) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315693637) (lf 860285396771553322) (lf 7315693637) (lf 7315693637)) (node (lf 3277077) (lf 9002758782482003574796) (lf 3277077) (lf 3277077))) (node (node (lf 8043618171440365453450) (lf 1135030264486920288) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7047012421) (lf 1135019268766662714) (lf 7047012421) (lf 7047012421)) (node (lf 15906676941) (lf 936852082962071612) (lf 15906676941) (lf 15906676941)) (node (lf 3260743) (lf 7305739396888977145876) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597587) (lf 3441023) (lf 7305793452179133595690) (lf 1597587)) (node (lf 1368201) (lf 1135030259721961488) (lf 1368201) (lf 1368201)) (node (lf 15034097868) (lf 666607518017028104) (lf 15034097868) (lf 15034097868)) (node (lf 16712114409) (lf 1099000918718709842) (lf 16712114409) (lf 16712114409))) (node (node (lf 1206980094170578948) (lf 89620667023388) (lf 9002947957855609290808) (lf 1206980094170578948)) (node (lf 958485) (lf 9150593950447406153752) (lf 958485) (lf 958485)) (node (lf 1567320846287716380) (lf 1004403881905946644) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2056439) (lf 9002839845076273135624) (lf 2056439) (lf 2056439))) (node (node (lf 5838921751) (lf 13690757184) (lf 9002956974950468698186) (lf 5838921751)) (node (lf 8389107741) (lf 136347495432238) (lf 8389107741) (lf 8389107741)) (node (lf 6912794663) (lf 1098971775352168490) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 7674728317161321299980) (lf 3178789) (lf 3178789))) (node (node (lf 88521223348365) (lf 1008889885857349648) (lf 88521223348365) (lf 88521223348365)) (node (lf 12175328513094792527882) (lf 981902372551442496) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13577312605488510992464) (lf 945863680263340100) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3539279) (lf 9002857866071852417044) (lf 3539279) (lf 3539279)))) (node (node (node (lf 10000375941) (lf 89620666875920) (lf 8560118010396182773810) (lf 10000375941)) (node (lf 1548459) (lf 112160386957336) (lf 1548459) (lf 1548459)) (node (lf 16443400389) (lf 1004413776705437704) (lf 16443400389) (lf 16443400389)) (node (lf 16980598971) (lf 1099008059235991647) (lf 16980598971) (lf 16980598971))) (node (node (lf 3154239495) (lf 1134996726765027356) (lf 7674737350748855124028) (lf 3154239495)) (node (lf 9076653869361651925158) (lf 918836589034422300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450596896) (lf 945837291984273428) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658034785) (lf 9002893888271801679880) (lf 8658034785) (lf 8658034785))) (node (node (lf 10330428900450345598984) (lf 117661435715670) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11806492703664705601568) (lf 1135030259721961518) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196226605860044900) (lf 1044957721042681906) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359023) (lf 8707908114877520871436) (lf 3359023) (lf 3359023))) (node (node (lf 778267) (lf 4295344144) (lf 778267) (lf 778267)) (node (lf 130305886871749) (lf 1135020369486250062) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846315699) (lf 1004417079401119814) (lf 16846315699) (lf 16846315699)) (node (lf 3342685) (lf 8707773011286746021908) (lf 3342685) (lf 3342685)))) (node (node (node (lf 7305658333200028598407) (lf 123158389325840) (lf 891810588928819250) (lf 7305658333200028598407)) (node (lf 3691405331) (lf 8264979098121896673304) (lf 3691405331) (lf 3691405331)) (node (lf 2040023) (lf 666609717040283660) (lf 2040023) (lf 2040023)) (node (lf 114852675792889672658419772) (lf 7231790284410349322248) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5570256915) (lf 10939662382) (lf 9003056046445689634876) (lf 5570256915)) (node (lf 16711622839) (lf 1117004868243882012) (lf 16711622839) (lf 16711622839)) (node (lf 1925351) (lf 1004403883113906214) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 1098953083654471688) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 1117010366271782998) (lf 1269787) (lf 1269787)) (node (lf 1026932878448541828) (lf 8043708257722201391158) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16846250187) (lf 1004417078461595704) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 765693306687799316) (lf 3350935) (lf 3350935))) (node (node (lf 1564815) (lf 13690732560) (lf 1564815) (lf 1564815)) (node (lf 114912858300615) (lf 8043744299713359953998) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135043461982863588) (lf 945866978798223434) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3178861) (lf 7231889380094826070054) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 6936777505910978658346) (lf 1138821)) (node (lf 19596607492) (lf 1135020364117164048) (lf 19596607492) (lf 19596607492)) (node (lf 62127843434513) (lf 9150593986731289870426) (lf 62127843434513) (lf 62127843434513)) (node (lf 13872528070710259515496) (lf 1098992671106433104) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 11476770955) (lf 963877532842246168) (lf 7748515317645549535288) (lf 11476770955)) (node (lf 417813) (lf 927825093638864920) (lf 417813) (lf 417813)) (node (lf 999919527894007962) (lf 1062926485121916940) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1056863) (lf 7305712368694143107080) (lf 1056863) (lf 1056863))) (node (node (lf 10537345173) (lf 107214866481210) (lf 9003056050843736145988) (lf 10537345173)) (node (lf 9224227824150619963546) (lf 1116992771199516718) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 827461) (lf 1004410480452206634) (lf 827461) (lf 827461)) (node (lf 3408153) (lf 9002812825677532119052) (lf 3408153) (lf 3408153))) (node (node (lf 33537050976269) (lf 138551552344176) (lf 33537050976269) (lf 33537050976269)) (node (lf 7047012361) (lf 9298276008120105762874) (lf 7047012361) (lf 7047012361)) (node (lf 7584211051) (lf 1044957721713770556) (lf 7584211051) (lf 7584211051)) (node (lf 3424585) (lf 828743701471100948) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1409359877) (lf 10939293712) (lf 8707746001783609655338) (lf 1409359877)) (node (lf 15637733513) (lf 702645107840745496) (lf 15637733513) (lf 15637733513)) (node (lf 12470404365078690807826) (lf 1004396184519131144) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712016057) (lf 129749620613212) (lf 16712016057) (lf 16712016057))) (node (node (lf 13758472331) (lf 89620667170844) (lf 1098979471933538360) (lf 13758472331)) (node (lf 31339772698647) (lf 112160655392796) (lf 31339772698647) (lf 31339772698647)) (node (lf 778331) (lf 882786897200971796) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 7674692286165279014920) (lf 2023663) (lf 2023663))) (node (node (lf 12282159251) (lf 117658683621440) (lf 9002956978249003581520) (lf 12282159251)) (node (lf 139100906021021) (lf 136353133035566) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638257831) (lf 846774592856358962) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 9002893890470824935436) (lf 3309861) (lf 3309861))) (node (node (lf 6936696433977169445004) (lf 85764994203664) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 129206509478091) (lf 119854284357696) (lf 129206509478091) (lf 129206509478091)) (node (lf 1990771) (lf 1044942878508122180) (lf 1990771) (lf 1990771)) (node (lf 3227987) (lf 882786896999645204) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1105927) (lf 102265520603152) (lf 7453331380370105925682) (lf 1105927)) (node (lf 15906349227) (lf 83570400280600) (lf 15906349227) (lf 15906349227)) (node (lf 1613973) (lf 1004418174752014344) (lf 1613973) (lf 1613973)) (node (lf 16846250171) (lf 7231754255613330292744) (lf 16846250171) (lf 16846250171))) (node (node (lf 113259295359110) (lf 102265520603182) (lf 8560199080687033729084) (lf 113259295359110)) (node (lf 1515577) (lf 9297996768450533867548) (lf 1515577) (lf 1515577)) (node (lf 1153045214564843680) (lf 122605479362580) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 8657838145) (lf 891787499184635912) (lf 8657838145) (lf 8657838145))) (node (node (lf 10268893333) (lf 13691543664) (lf 10268893333) (lf 10268893333)) (node (lf 581699) (lf 837769590544482358) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 1099000916571226162) (lf 1925227) (lf 1925227)) (node (lf 3424565) (lf 6936723450620822208532) (lf 3424565) (lf 3424565))) (node (node (lf 1319067) (lf 123151745138704) (lf 1319067) (lf 1319067)) (node (lf 114912724033677) (lf 1117010369023246422) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727597867109) (lf 108864469696582) (lf 68727597867109) (lf 68727597867109)) (node (lf 3440993) (lf 8560226080294565445652) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13745036271621) (lf 136352529055760) (lf 9002947954557074407474) (lf 13745036271621)) (node (lf 7717937171) (lf 112160387104792) (lf 7717937171) (lf 7717937171)) (node (lf 16711868569) (lf 828739303625916428) (lf 16711868569) (lf 16711868569)) (node (lf 139105067245805) (lf 666607517815701512) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12013707411) (lf 138549404860462) (lf 891820484533469252) (lf 12013707411)) (node (lf 1531963) (lf 9150512887853136592924) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 1004413778718703654) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 6124985642184786214924) (lf 3293449) (lf 3293449))) (node (node (lf 3959644179) (lf 1008926174237950042) (lf 3959644179) (lf 3959644179)) (node (lf 56630687883271) (lf 963870383332311094) (lf 56630687883271) (lf 56630687883271)) (node (lf 1941613) (lf 1044936275599810616) (lf 1941613) (lf 1941613)) (node (lf 3473729) (lf 6789203541226405904404) (lf 3473729) (lf 3473729))) (node (node (lf 2214830097) (lf 123151745286160) (lf 2214830097) (lf 2214830097)) (node (lf 114912858267791) (lf 8265123242996786741326) (lf 114912858267791) (lf 114912858267791)) (node (lf 7986896983) (lf 1044946177043005514) (lf 7986896983) (lf 7986896983)) (node (lf 3342701) (lf 9002812839971183280166) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 9002839863767970807850) (lf 1138823)) (node (lf 1324087980348203014) (lf 1117010363385823248) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 62128917192721) (lf 1117015860944175200) (lf 62128917192721) (lf 62128917192721)) (node (lf 13872528070710259417144) (lf 122609640112210) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 11476885643) (lf 1008913529116033048) (lf 9002893914660080746552) (lf 11476885643)) (node (lf 4094107669) (lf 8265105198911463276568) (lf 4094107669) (lf 4094107669)) (node (lf 68725987057755) (lf 860278798225293332) (lf 68725987057755) (lf 68725987057755)) (node (lf 974943) (lf 6936804508817045258248) (lf 974943) (lf 974943))) (node (node (lf 1237015) (lf 981886984287633466) (lf 8707800060372300988486) (lf 1237015)) (node (lf 35738222026781) (lf 1116994970222805038) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443613413) (lf 1004418177033715754) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 828739303424589836) (lf 3490077) (lf 3490077))) (node (node (lf 85835946946058649289785356) (lf 83565970915344) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 7047094281) (lf 123158993305664) (lf 7047094281) (lf 7047094281)) (node (lf 7449731119) (lf 891820491177246788) (lf 7449731119) (lf 7449731119)) (node (lf 3244363) (lf 7231970434992514236436) (lf 3244363) (lf 3244363)))) (node (node (node (lf 106501) (lf 10939293760) (lf 8560226092389193351210) (lf 106501)) (node (lf 127555698213000) (lf 8043483061248158040088) (lf 127555698213000) (lf 127555698213000)) (node (lf 14698602707) (lf 1004403881100640264) (lf 14698602707) (lf 14698602707)) (node (lf 8389615707) (lf 134155384815708) (lf 8389615707) (lf 8389615707))) (node (node (lf 13758603405) (lf 927831143905607708) (lf 7305793462074738245692) (lf 13758603405)) (node (lf 93696104730989123407855654) (lf 1008892084880785436) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827035) (lf 1004411578487455764) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 8707709954294892953608) (lf 1958079) (lf 1958079))) (node (node (lf 14429905047) (lf 123156241842240) (lf 9003056057440805912656) (lf 14429905047)) (node (lf 516155) (lf 1135020364117164078) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 891817741525762098) (lf 16577781927) (lf 16577781927)) (node (lf 3227943) (lf 9002902897670079692812) (lf 3227943) (lf 3227943))) (node (node (lf 846763051944411276) (lf 927827290380009488) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8634058124478226456770) (lf 1117015860944044096) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7718199347) (lf 1062957271447494724) (lf 7718199347) (lf 7718199347)) (node (lf 3424599) (lf 7674737328758622568468) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4765048839) (lf 13691543568) (lf 8707709977384637136946) (lf 4765048839)) (node (lf 1941645) (lf 918834389742698520) (lf 1941645) (lf 1941645)) (node (lf 1761367) (lf 1044909887320743944) (lf 1761367) (lf 1761367)) (node (lf 68727732019293) (lf 8559919828922833928200) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10035389073414974177288) (lf 13691543598) (lf 8707800054874742849596) (lf 10035389073414974177288)) (node (lf 35737953558553) (lf 85769423683612) (lf 35737953558553) (lf 35737953558553)) (node (lf 876647) (lf 1062930883168428052) (lf 876647) (lf 876647)) (node (lf 141304157634784) (lf 8560199052099731406856) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 101715631349909) (lf 1008919577168183374) (lf 101715631349909) (lf 101715631349909)) (node (lf 1630403) (lf 927841584031465526) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 882806688410271800) (lf 7315742763) (lf 7315742763)) (node (lf 3522871) (lf 9002758786880050085908) (lf 3522871) (lf 3522871))) (node (node (lf 1826977) (lf 100059853537296) (lf 1826977) (lf 1826977)) (node (lf 936861435992506508) (lf 1117012568046501978) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13724936103172250681444) (lf 1044943972181205062) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3539297) (lf 8707809040083765051412) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9739988966106397196292) (lf 107212584632344) (lf 9003074055346641010738) (lf 9739988966106397196292)) (node (lf 133603213631667) (lf 1008889885857677336) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711950489) (lf 882782499154460684) (lf 16711950489) (lf 16711950489)) (node (lf 141304224719037) (lf 6567788562548890320904) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12013756563) (lf 112162401181750) (lf 7674755369545411149892) (lf 12013756563)) (node (lf 67623924883483) (lf 9150548916650155622428) (lf 67623924883483) (lf 67623924883483)) (node (lf 1990819) (lf 1004418176765280294) (lf 1990819) (lf 1990819)) (node (lf 3326221) (lf 7231790286609372577804) (lf 3326221) (lf 3326221))) (node (node (lf 10537361547) (lf 1117012565295038554) (lf 10537361547) (lf 10537361547)) (node (lf 127007486173319) (lf 112162668806202) (lf 127007486173319) (lf 127007486173319)) (node (lf 13429788193594314408036) (lf 1098983324787834936) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178821) (lf 7453286327881157722132) (lf 3178821) (lf 3178821))) (node (node (lf 4362346521) (lf 113263388508176) (lf 4362346521) (lf 4362346521)) (node (lf 131405532684431) (lf 9150593980134220103758) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712130791) (lf 1098989372571549770) (lf 16712130791) (lf 16712130791)) (node (lf 3457393) (lf 7231970444888118886438) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 846770194608521258) (lf 1204363)) (node (lf 15503646887) (lf 1117012562409111568) (lf 15503646887) (lf 15503646887)) (node (lf 123159329751244) (lf 107764958093380) (lf 123159329751244) (lf 123159329751244)) (node (lf 16712130793) (lf 1062964968028889170) (lf 16712130793) (lf 16712130793))) (node (node (lf 1155085) (lf 1116999920173121560) (lf 9002902921859335503928) (lf 1155085)) (node (lf 7852204053) (lf 8265123213309972791320) (lf 7852204053) (lf 7852204053)) (node (lf 1567320846489067610) (lf 860285395295158292) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2105591) (lf 7674674271766769500168) (lf 2105591) (lf 2105591))) (node (node (lf 5838675991) (lf 1116994973108994106) (lf 1098987168514932806) (lf 5838675991)) (node (lf 68723570860061) (lf 117653516058670) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892455) (lf 1044957720505810986) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 7674692288364302270476) (lf 3440927) (lf 3440927))) (node (node (lf 85837127663781805736230924) (lf 112160386777104) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663051) (lf 963883575726948416) (lf 1663051) (lf 1663051)) (node (lf 62129856946281) (lf 1004413780731969604) (lf 62129856946281) (lf 62129856946281)) (node (lf 3359055) (lf 7748479269057321205780) (lf 3359055) (lf 3359055)))) (node (node (node (lf 565253) (lf 136350381572163) (lf 7231952437086679138354) (lf 565253)) (node (lf 1342130966160039946) (lf 9297861658262689251352) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 8929206034056095482002) (lf 882780300131205128) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255135803) (lf 1099005865245966440) (lf 8255135803) (lf 8255135803))) (node (node (lf 1140973575) (lf 1008913529384468508) (lf 882808887232200764) (lf 1140973575)) (node (lf 135802102669491) (lf 819740898383806492) (lf 135802102669491) (lf 135802102669491)) (node (lf 70925010313297) (lf 936853735786283028) (lf 70925010313297) (lf 70925010313297)) (node (lf 8658067569) (lf 7674728314962298044424) (lf 8658067569) (lf 8658067569))) (node (node (lf 84626873552489231146975240) (lf 136350381572160) (lf 1062977062656868444) (lf 84626873552489231146975240)) (node (lf 1564855) (lf 1117012562409111598) (lf 1564855) (lf 1564855)) (node (lf 66528037642343) (lf 1004417078058942514) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195179) (lf 9002947933666353479692) (lf 3195179) (lf 3195179))) (node (node (lf 270351) (lf 85769423388688) (lf 270351) (lf 270351)) (node (lf 8634058124478159274122) (lf 1135043453861691456) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662515) (lf 1099000917779185732) (lf 16443662515) (lf 16443662515)) (node (lf 3178845) (lf 7674755343157132083220) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13355786375) (lf 117660831105040) (lf 882803389674061874) (lf 13355786375)) (node (lf 11142328850567594852366) (lf 819738702581776408) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16577650887) (lf 1098983321566609416) (lf 16577650887) (lf 16577650887)) (node (lf 68727329366077) (lf 6272559592575707807752) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1204243) (lf 119857706909742) (lf 1044938474623041596) (lf 1204243)) (node (lf 8120705081) (lf 963882480913006620) (lf 8120705081) (lf 8120705081)) (node (lf 1925349) (lf 1099000914557960212) (lf 1925349) (lf 1925349)) (node (lf 3227907) (lf 9002947931467330224136) (lf 3227907) (lf 3227907))) (node (node (lf 10805780617) (lf 1008923975214694486) (lf 10805780617) (lf 10805780617)) (node (lf 1459221259480481796) (lf 1116992771199598646) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846266603) (lf 1004411580903374904) (lf 16846266603) (lf 16846266603)) (node (lf 3473723) (lf 7231889370199221420052) (lf 3473723) (lf 3473723))) (node (node (lf 1826971) (lf 1116992771199516688) (lf 1826971) (lf 1826971)) (node (lf 1695823) (lf 1135030265090900064) (lf 1695823) (lf 1695823)) (node (lf 139104933028069) (lf 1098987173548294214) (lf 139104933028069) (lf 139104933028069)) (node (lf 3260771) (lf 8707908119275567382548) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1138699) (lf 89620398735384) (lf 7748479288848530505784) (lf 1138699)) (node (lf 1089971177395601554) (lf 963882480644571160) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398278171) (lf 909804096918732812) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445872513900345131196) (lf 7231889363602151653384) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1220629) (lf 1008913531129298998) (lf 8560226106682844512324) (lf 1220629)) (node (lf 94905178124557991190806554) (lf 9150593952646429409308) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7852597349) (lf 1062972118746890278) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 666609716838957068) (lf 3490065) (lf 3490065))) (node (node (lf 14698111123) (lf 123158389456992) (lf 14698111123) (lf 14698111123)) (node (lf 1035941177349128326) (lf 1135009369000771642) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1639378441600868452) (lf 882808887433527356) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3342661) (lf 8707664924895688933396) (lf 3342661) (lf 3342661))) (node (node (lf 6510092321) (lf 13691125776) (lf 6510092321) (lf 6510092321)) (node (lf 8781650092566125265038) (lf 8265123247394833252438) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577781975) (lf 1004418179583852624) (lf 16577781975) (lf 16577781975)) (node (lf 3424627) (lf 7453367402570055188518) (lf 3424627) (lf 3424627)))))))
set_option maxRecDepth 524288 in
private def p32052 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x73639181cc8e431c840e6471f8e4a073238dc71f03991ba638d81cc80171ba400546e58dca002a370c6e100151b7e36f800a8db31b64005471583e612b426287cd103a1c540b5819b103618e433487cb10461d6414982faa4770efc1de923987ce0f7217fc33705fd0be619b82f885f70cdc17d42fd866e0bf2242c4af0909116e258845a87cb12cc1f243a586a20e921d4c35107510e8e1a883a288670d4c21944c3895a130a260c4ad098148ae0ff922aa4470cf4911515f896e457a90ac20b2429482e19e920aa3df07f48f751bb8d9e46ea8fac55b23e947761ac91dca3c317248f051c186b247028ccc34d2331465e1069196a3730cdc8dc51c786b2471a8dbc355236d463e1aa918e880312ec200436786aa0d9a246c4b709190efe1ac83be87730d641dc43b786b20eda8b0c20d22c10fee25d83fa87f312ec1fc43ff89760ffa163c33f058d0b2e19f82ca859b0cfc1664311867a0c42185c33d06150c2619e830884470824111427b841a09ea13fc20d04fd10fe1ad843e87030d5c1c044638972118a162c33f05890b2619f82c885070834141427d841a09f2140c20d05010916105824486ff0d5c1bf437b86ae0dea1bec35706f90eee1ac83ba877b0d641de4495896e1252248c4b70921123e25b848e892712dc249515b86b2456a267c4b5099d0e0e1ab8382a45b0ba491641b9841a06e28d1c33f234545be024916ea46f144c2f35235828648ce3e78711901e1c4238ec71d039948c627485e68ea7203c3a9522f82f206ba1c1c0650a720e0a916c33f0bf204b4164522b895a1b3c261522983e20c5c913c16b033548960f987d703361c663ba8718a42f07fc90b52238c8e0c2a263c4ad098d488619f812d0589487e3e7880d901e203290ed21d243e064c0ca8e48a43f39bc0c78e54a43b399472681911d65486e34f86a70cf948660bb80ab035d485e25686cf098646f41a3521586b215ac27c430d867a0c32909c1cf03b20592908c5570106136c11f87e30e8b1d9c3a2520f83ae07940b24537a41a08040ec81b28a6714dc29986b8a41b08040b2520b8c8e0c325c2cb9b15ce0c5c5c252098aae2062377c7c90ddd460e2d58747a3061d1a375c0c104c116d629285b50566136c10d86eb0fc50c3e19e830ea40f0cf4323830ea40b05e40da52038d7a174433451ffa3fe48060418240a3ff45fc37851fd97aa2f8c24b8bdaa3f71afc334517986a2156c8bc91f4a3f300e41af51f7867a16f42df830aa3eb0224120435f8a0e0d7a36dc5070aae0d3404180390db51df63e4877c8e131f2438447418efe1c2e3b3870a8ca7139c27486528e6f144429791ca8dfb105c0fe86cb095a165419d80c105de1f2c3e888230ff21c6c3a388210dfa1fdc8f9826101b2036c2d485ab0472148c0288083005a155c27e82410e861d043e488090dca1f7439b800b09b6086c09085f1039a1a6c0b38633061d47ce2ca833b0182097a8f8c6c3068947be25686cb082e13128f6c083235947ae8bf8726a3d30d5c25d84b90705479e044823ea3cb14342849110a3c713e42ec858aa3c303ec21f42b986720ae28ddc3352375477e014916704f20b228eec0910771476e20b840b13ed47663b491d790461d1a8eac4ad098a06648e9c7cd23a3207438a51cf8b5647368c1879ea397190c32084f8a393158c2ce51c781220eea8e2c6450d05470e2ca85aaa38302441de51bf86621a128dec7710fa71f543e951bb83fe0d228dcc63f02e60bea8dbc04b06cd46ae2f086808373172407d827e836f06dc0e781b89033136c8d5857c8ddb206437651b5808202e28d9c20f0af646c63f4872aa35f1ed4411870ca35b00b406980a2a3571f9c40b87d8a35315542bc51a7869a0d7a8d2c5570af11fa640487e88dcf1df4373873d8e5e083a36dc2410e7a1b6c3bb835ea347180c09b82c88f271e4c40b8776a3430f7c210519f8f26205c393519d8072143c107519b82aa052c0f451998a1600f41af51978b8e1944140519583e60734261871b10461f2a383c7f10e0d464e05391918f26205c378461b8c36188c35c518f80920d9a8c6c1910151462e08f85eb2313051c30b91878e261f54409515f8c8a12422bfc61f0c561ae22bdc57f09a615ea343c5550af903ae07680eb03d11a16342869d0d0d1cee106915e87fb12ec1fe46eb8dd61cea3c4c7c90f1145c68b8873ca30b1a6c2d588212307208c3f95181902e1e4a3c0c6db0f0145fe40b873ca2f719742be47e58cc615f23d8c55722f51b8e37187b08dbb1b743f2516f8a2a45ba3c1c6dd0f0545f63cb88090f5d45ee3f3857ca2f30e9c8bbc79b0e8545d62be91738f2645c640b87e68e6b206439a516f86aa0f3c1b3479b8dce1e6a39fc73510321cfa399c8170e6545b63e8916b8ff21bf28b4c131026a00a28b3c133025e00a28b2c12b025200a28b1c0c101b50d1e19a8346a2c303bc13f4b5fa2c22d7c17082d514a92d7e8b08b5f05a629ea8b0c2df05a20b74530515f81de16fc13f515d83a207640da515b82ee05ec1de515989fe18342eb515783a6076c0da5155854642ba8a9c20909d209dc111514fa2a2454c8a7514ba2960a541429050a2a70a741429058a2a30a548a8514fa29e4546151828b2095453e81e8291210d453616e82df113d452e821828b20f94526018803b006e39228a3c1ff0689) (ReplayFast.packedGroup 6 0x20063a9875c8eb71d6c40047258e621c92336d1e70cd94d8624b8bd6a6bf197486f4aed88221014576535d8822304a930c1f302da126493084c2a6b7437c79081911f454d6609b8462947f125c51f40f98bd6184a07ac0f901ea07a29abc6c7256707e4959535583ee0c8c36182dd06894d4e19e817903d14d460bc830ea69f4d3c204841517f54d3e514840714194d360bd83b309254b9e03a92e6816702cc98e8028a69705dc937c0cb24dd4c36093930ca693153411b5347a62e453a9a2c75b0ed54b8619792e0a4cb07fc932534382f2482a3a4c2d113bd0bfe8f9874905fd4d061019204a67f07ec8f986cd23ae1da41a4533d818607bc20692c7267745b406c4755824e17cc0e6875505714ce6084811100514cde3718432a5cb4b9406c533583fa4aac06d533383de040403a92e3029146ae256811f2356131a993d32702fe09ea998c5170bcd4cbe028821aa65b01d40a3532783724c9c13e532b80a24632994c10103da066a993c5c709214c96353919705914c8e021807ca6431e8c3e8531f816e0cac902531d82ea042c0d8531b84ca46e298cc26505f51d5e0938756a62f03bc13d5315a3ce19a23abc4b1066e17cc13282b90eae2082989c0c301822cd2988c43f08a94a263609288a28f0d6c1ac848e82530764095812924e202cc8a3530f8392036a986c5f305714bf620992fca6170ed40c18492a613006408a52b9875a4c123d0d2b90f414c1e09385f322f14c1634e86a109264c0e0ed83fc8e931d6c3a4471b8e221c6a38ac49d0e294c0619b87590dd20bec08b826305910f8e1f283e30a424b341d452ff848201443728742a5fb0b4c95a52fb8086465401452f98e224bde3b68348a4eb191493a52f582f606d2979c6d3099d4bc63db87cea5df1c5c3b852ed81860362243c809090d4bae3699284a57b05ac95e52e982ea05dc01452bd863e4af2973c11d028d4b968b58720a39b47341f152e38df6036a970c179240d4b7e0ba810b03654b76263923302914b6e11c8258a5b31a7c3538682a5af1bdc3f752d5848a0962969c5fb0d714b462cb83e28b87170c35c52cf8b2e097a966c79b0e454b2e02f807ca50f0c9494352c981820362963c49d258b1b0426252c38c8e4b063698682a5430c9495052bf8d520c3a95ec63905f94aee401876a821b04340838028a5731edc22d52b780ea036a92ec1ff24b9493692685a8a56b07f403a92b3898e48cc0a340b38166044c0d8466b8d9619ac8f752b18ee21f4c263528f8d9a4a3a957c64524fd4ab60ed915e8df71c4437d52aba2da131a954d1d70df14a9e0f08164a54b459c16552a381920f92950c1f1093a4a7224ac65109294a7e1b585f3024e116a94ec41724b94a6e09682c8a4b3164c92c529981860f941c785aaa52f03049495295808e02e2949c34724ce0362948c595251f49ac946d24f0b511c768e8871c8e331c6440f528b825a0b2a944c66b09894a1e3618346a50b080c267470f8e1e0502941c17b09254a061d6927f886e123293ec59307c549ee29c8380a4f305b424d92778c6e121a93ac3ad092549ce8d8857ca4c707cc93152718402043c0d8526f87620272936c7fb0b551a361d685ad830a194424945a78b5a1a342d3526b83e249a63668346a4cf1bfc3b852658d9e0d1a931d1ef24c3474c0ce525f8fa61d3292ec6cf068e496e8de84c4a4b3030c1f1525784aa094c1ee5255a2d6036a929c7f70b5549462c9836b07c9493e3b987fc8e1f4744387524da492131a389c7130ee10e761b5839ca4971314924c7d30ff5491e8b180daa48b1e7c37c524388ca0e02920c59704c148fe06d91630b5548f6371877aa3e30024053466b8cd6479e40187cca3c747bc8efd16d01b547563a28724a3571ba43e5519580b2016c0f4518d8dca1c8a8bcc1cd0ffd458e38087fca28f02b4014482d8186036a415c11f103920a63b187d6904f03ec2e482808dfb0cf437e4825867e477a411c51723c520762569194903707cc8ea4817806a4632407c50522f5202604491788dd70cec375473784121cda3fcc33523e10d7e1a6835e8fab156c8f347c98da246aa1a4c3350691097e19d825e87570d441d547bd83f6458a262c4ad0989098619d8260874f0d441d342b786720ada3bac335228d0d1619a834486870cd41a14341866a0d02218c35308610dc61a78370885b0d4c216443586a610d2217c353085d121e257848687c712cc1f1471f8eea1c7a3b9c7750ee51d8e3ba87628eaf1dd43ab47018eea1c020e6c7d503991c5e3ea87168f4b1f543d247918faa1ef237fc7d50dfd1d9e3ea87908e271f54389400b8ece002a398c7670e611bde3b386f68dcb1f2437247c58f921f123d4c7c90f511bd63e486f48fef1fe43fb47a38ff21e8a3a5c7f90e9516e640785b88e9f203c3a747b7901e1eda3c7c80f0f1d200e40e881a8eb720743ad47e190461f82374c8230dd11eee41187ba8f6b208c3da479f90461e7a3acc8230eb11d4641187508fe31fc440147c38fe21f0a3b2c7f10ec91f0640487c08f2f20243cb46f390121bca3ecc8170fb11b6640b86d88f57205c3d5469b90521a6a410c82d0d352006412869a8fff20ac34d47e3904e1a6a3f0c8210d3516e63ff85b88fbf20042dc44db8fbe136a3eec7dd09b51f6e3ed84da8fb31f6426d47258fc6136a391c7e109b5)) (q (ReplayFast.packedGroup 6 0x14342a686070bae37244035411870239a2a07c6450919503612a8eb8a817140c10754098ac20eeaa03c56b0779501606980a8a34346849fd5403810a028aa00c16102a607a29ffc5a30af14ff632e849ea7f702141d353f985020bbc1808ce51cbd0e9e2aa83a6a7ef148c99753f5851e0a8474a8eb905020bbc1808e8723d7155c10791eb24014fce3019358a7e3137c26e83e706fe4fbe00b83baa2eb02142aa9175074d4d061979340a7db00dc0188e4ea7d7143c6ea53e9a47a469a9f3c50f007e083a9f2c7350e514f8e364834527c34f6c30953df81d216dc21953dd80fe09129edc77310294f663f887eaa7af1b2430988150ee60d229eac6c906914f263998218995b098c656850f0a1a4f229e9c4e909c215329dac04127694f06288854ca7730cf419f931694830b641718a409c33004400c807c9bdf004400f80b8995b32b46eac03f1b5f4e541074cad84c60cf419f931727920a9c6564d9787964ee261ec7e9187934e62ab880e9a57021423e83a89a0f06446804c9fa36215e264bc579188737243f74c3d8752029c24d868683c7325c1128c9703c6113c64f41e3992e30f49e081e3192e4ef46cb4c3d83c6325c9de8e1883c7325c1138d39192e078c6838c431a5638e41e98c3c9a5734e462a8dd51a5636ba6eacd3927a2341c6218c97277a375462a803103c60f3c1e48e051bde0f849ea8d1d01124f4c1d353d58492341a9e9cdc90f39310e69c81e3188614241e98e389a0f34e462a8d071c724f5469c8d071c72078c64b93d3049634742ad8def078e30f29eacd39192e4ef46ea81e318860f341c68e04a7a734e46838e3919123154018820f1a72325c9de8dd503c61c9c8c08d2b1b5e0f341e38e051bde0f848c1c085074d341e69c8c8918aa00c428493d11a0e37bc04291830e4e1cbc39591810dea1fa41d480a70afa126c71451838a1200c41074d079a724f44644850918aa00c46838d1d041e020c393872f0e5645fc37a87e9047e028c8d685790afa165435f91830dd54f462ab85551a3a341c6f753cf814e4b5c34353c780ba360a6cbc38f1b2d4f0e3a186f51a0134ae69c8c97277a0e549e34c9fa79e327c651828f1a55327e14d8c9e9b770bc468541e3992e08a40f14da58c4e153264fc285279e327a621c5030a1e36ba0f1c1e31886325a3dcc4e70b151e8e3d187b89b07010c6aac15b00f935168c381428e8f4e243a386ea9a6f13bc2f34c3da77a0cf49e78d371b2e34c49e8834f05160a3c1428dbb1afa32b46aa867b04560ccc61e844b035a093c01880531b4a31d49e18d0a9a6f4f4c69b828b04aa4ef46c683871b0534de9e793bd1a6e0e1c6a253d3a79e0a4414e82251a554f461488d30a79f0cf419f827d04f613a400c8222a7930cf419f8dbb272234c269bc33d067e34dc9c88dde9c330e1c1ca8e189887310c6d7822718aa4ef49e3c3891ba9373e04180a29887373c62193c1844e30f2621d3bd044e0e1c6214e19844e310a6e7d3bd071e0e546cb4dc98e62083a683c33d186315ac04d824483c7325c9de81e309f6145428d8519067e1374111805d067a137c00b84e100320a0c6188dc91a0e34dc1488dde9b9338fc1488d449a0f0cf41228dc91a4a0a446834dc98a420d3c0188dc91a96391422085571c46083c2db87249b930a4422782a7193d30c662f8291186135b62ab87d89a7308a464b4c7b801a0d9a0f1c1e3236e0d9c022844d184a0a9c62f4b618ab60e9a0f3c4e70775078e0f18c97277a0cf435b81e7067e46dc8c78367001a003c00884412782088c27384e90a5e0ef414184011a722d840ea81dd0362373c6e48c7b1ab711f45704b6186d60e3c5e08e1908fa38a20f1cc97277a07540ee81e3236e463c9e0846908e606c45e48bcb04522b7c63d8499278d078e64b93bd03c60cfc359844108c62e4c5b08a7f05ae08a41128d5a98f731ec9e48cb29ab735b41c78d5aa79b12cc06481cca797266416c899c8ddb1bb4394820ea79306446e753c7871e38a29e2c50d1c7d4f0e04180e92786083a69cccb9051e34e29e1c6e50e5d4f0635681dd277f110424853bd867e4eee29c806504454ee62b091c0a76f14548db53b580fa4ece00b80b8a7631c9c397872b23021bd43f483a70146103c2bc53af810a1cbc37a80a6a75b11749d5c05f07014ea6044855b07514e9e04280a6a74b2c2416d8a4481f703ec2e48282a74715842c553a1808a0d9a9cfc515231d15de3f48576a73b3384051539b87a60d9a9cccbbb05b62d729c8c5bf04f9340604180a699cb155c9004ce18de61caa64bd39119c20a3c64b828519ca0a44680833f02ba4e5e31482eca72b1cbc3be91a6a72714b41c05391867a0cfc13e93170b7e325c1538d00a71f029c32a938d83120cca9c5d16d26c54e262ca85a8a70f0c8c3fc5385866e18e43f053838632049c2f9826505a20ae43fc87510ed14e06366929383f64a4a9bfd37f08261014502537f942610245f445c38b8e170a9becf8b054e429a9bdc51b231d4de62f5860ea6ef165420a85aaa5a303249685315892e18dc36081f3258e0c9c98a5375830a194424852dd83f201d420992dca6e708149795267a4ce0d229b8c16b26df18e417d536d865a481a9b5c6d30b120cb434153698c020b329b3c6c1092e13129b2c6cf26c54bb60fe840d25d94d8e0fe8413098d) (ReplayFast.packedGroup 6 0x11f40719336a6ff110470e844d1c861b6c6f8836d0aaa15bc35586a3096a12dc716867d08fa34ac32e88a3182232345ec8405079e3822451c55508fa0e8a381c4b9097639ba1b6c36d114632321b6d43906da110c70e436d889a114471686db1be211f41b6809f03be49c46d98039010a0d449bf84b9096e12ec669819101c62bac082870306d61b646ec804f06f950e67219439054e334aa1cce4306da0a740ae8d708e0b079425c86b109760e0c1bd82cb09d209fa36dc6db1c3a1c142228cd2a83312e425b84bb07720edc00f84ef087d1c1625c84b706b21b6c70e91e1051e351a36dd4351a3e12dc25d86db191a365c8ee80911c7a0f241df85571b66137c27785070e0a334c01e91a70ef21fa414d82a71ae215f472186290caa179a382c4bb096e1b6c64691dd078a0f246d98e0906da056c1c98c588db750d4a0c809f04b20db43828cd3021e50d436d8d1ea86b12dc25d9429813615ac1df46db8e0a334ca0c8e3d0db6113c6d946db86a6155c28491f90db61de417787e90afa195419954278b7e0a02382c7051c7a506693d83c3078e3824576cdb3070a50bc6ec4705806a038c07f842b0e8236cc22681050e0a1f04721856f013e1aac35181d703be12ec71681b10cfa19742548ae907822bb47044741806a038c1a9874123f110ae0c88e2c86db10ac228836c885750a421584b51c5a12dc54487ed03ae077c05b81b0885738b425a84b728521fb40eb81df286a10ac12981b0885710ac71684b5096e50a43f6943528721b0ca13836d0626172c16780ff035a3234a0c84970eea1db422584530e9e38746d982a927be141c01c93e8a83338b4a1a84b5096e50a43f681ad191a10aca1c836d0312509c16784bb151a114c6d985070072469c3bf86f701525064552442b885650d2a1cc4b5096e29dc24b8a74a86b38b425a84b728521fb40eb81df1b1e06d433188a384ae38f21b6ce2d1c8650e41b6865d0857095471e436da86a334c71684b5096e50a43f69439035a3234721818926fe12ec55188a31526042c14880371a8e50cc70e842b08fa37c4a1d828109d213bc1df807f002e026c8f48d1f1bb234041b69412a87738b4a1484b5096e1fb419594399c5a50a472184b5096e1fb40eb81df1b1e06d433080b7151150de25a84b92863181c23c5429a852334ca189435854e390aa19c4b9096e4fe2a18c5e1285550be25c84b709760dec1be84e7002e0efaa15c4b9096a11e2a14d429285638b435586a3096a12dca17867d0b1228cc5418499150150be33d84531c7a36cca16c5091ba950ae1989429a8521aac35184510d0150a635586a30d06363c71681d703be334c0d981930b1228caa13d4271c860a746b847ed8fda50a454f849d154550a624c849b1551509e6b8829b284b11446695423896a12ec21152cf81924b3aa10c4b9096e2f2424b8bd0a6ff12d425d937f084a3822a0fc1f3249213123a0c74102094dfe25a84bb09724dfaa0ec40d098d506e1988682a8331b342c981fb081e505e9298348a82b1b2c20b91ef249349242d554138de61b7a3adc63f0eb64c6aa08c6cd0685494e929876ea81b07fc3678637092e0c8c9c392bba57619a29fcc35b23c131f663e838318d549ee25b84bb1cf315841db4e6f80be0df2735c5eb023e1b2417183490eda1c443db880d028e116c1c78616947f19440c2830e946f019493d4807a43e184a3f6ca37147e28e21b7c2e505950d963f682a7001e012c022836f06ca1fb428685b106c600ac10787270f5610cc23d83bd1cd611f473743658fda14340158e87001e012c022836f01c603a473080070fda0d8c008917f0e6646043d582a3053a39947318e791ce64fe42748365077a39ac2aa941086cb16c41b28045009600ac008800d085211ec2168457070239a473793750cba09ec40382ab057639c472e8521043539e6071804b008a1fb415182551cc90dbe3f68045009600ac2a78e7906de038c735940d0e4e4604a08cd2b1cdd5036286820e86df1fb473c85b1008a012c015800d281a39ac28680851d0e139c2a783530f561f6436c843108ae0dbca08540d854e1fb273cc0110056012c0228e7923430a441538e609cf313bc14082ef0ad61584153850d1ce647ac72f47ed808a00ac73c8eed0a121fb4743c727041d1fb6022804b1cea038c73c8eed05423ae48d08ed906c60044007917f0f560a3c74a8e87077a11ec21985af0fd93a1e277856b05023a1c1778ce49cf301148d08ed9009639d407183630022003c2b083bd08f639e48bf87ab08664f7c26c85af1d2a0a8475c824f1d0e480417782809cf30d8c007804523423b642b083bd08f6012c73a80e306ca00ac00883530e4e0a3c150829b1d2a3ae4753824f2816083c7438eeb09a6135404184330f661d1400592011cf20bbc13d82e70a994ec626c8432a34301140258e7523423bb4150940ca34301141b1802b0a124d5c3938dc92302468476f53578a12083a73cc52f0a5a39e402b8ed48e7b1bd439e4dc9810a15549d847ed85020bbc18087ec902f14b41bf47ed99ca3a1a25fc5b101c6064440787e70fda1fac3d587090f8a1fc42188105023e14142d880e30322197440781050952175c25f829f26ad12fe32e81910a0a16c407187e70fda1fac3d587090dea1f143f88431020a205c25485d7053e035425f918a900f))) (q (q (ReplayFast.packedGroup 6 0xf345e4836b1781140625c84bb06f60df426e851f001a0d9c66983cd0aaa3362084ccc3071632dc38183971851001e2278c3d0dce01b42228109069a140401c80070cb237a46fd85b1234e1ddc3ec84b90976148c2908cef0706370a32cc06d0a021e4c1ca86588f2700e46958793234d19660368445189e1c0c1c38dcc800f11140038de90aaa156c710824b1a2d001e61e86e7021201b40038659072a311a32cc6e7000e30f4084806d0e060e1c6e14007987a1b9c084803900da14048d387770f561ccc26c84d7013e1a8c25a84b903ae077c358855b08fa1d14219800701be19646948d4f072a318c021815b08f218c411581151a0a06d410d8301055609ea32cc4d90dce30f4084803900da14048d387770f5611f421980df230202141d2855b0aaa1dec3e187f10efe1bdc32c8be70bae19841ca8c3b185e093c62e4be78c1a50dc0ae8395186d196604284b5097201a4021815b2862175c32c811503120284250840d01864cd2084c06d096a12e46cf8dbf0212181c3068be71ab1334e1a892cd1a552fc625c84bb0a461484382cceb0706366a084cdbf088a36a423e806d010a1a8c35881090c621c146cd838f188208ac675805717e234d401b80e897e3010c0ae809f03ae077c0778115036a0cac173827a8e0b05742228da9010a027c25c81d703be12ec1bd837d09d20034027801900be310401680e91a6a0a0408a832b036903a61a8874501d21b82084c4b5097212dc25d8bf1180611e41b5810902ba366c6ac8705051234d2646c483090245e262cc4b9097634141c18de2987b01b42278dad013e12d425d8c3d084a0f5a61ec4b509760e4420f8e0297cf057423c4aed99f20e0c6e946e7813e01b40eb81df08a2333c65e81b1010a1b9c66c8aed088e32c42808039234e1dfc37b80a7032a09546554aed999e027c0eb81df0362145c25b8cc908fa2bb465085bf04aa32ac0ca8ae10b120a542f38629194d2bb63a287af0f2e34ac2ad8c9d0516093c655474588fa4f7a373c08500da13f42aa86e71992111c6588039234e1ddc3bf877923021bdc61e46e78aaa01b4695879d23021d143f386e7193a13f43438663048e32aa373c06d09fa339434382ef0caa198c1998caa897f16fc215c0ef05010db60ca80a681cf140c373406d80da509421584bf1b66143c1b68c8d0072469c1b68be71c5a334c25f8db3191a00e43bf86f715da029c68f808501cd2f9e228806c88570db42158c8c95db0db464684bf1b6600e4683436d897e36cc036836d027612d425c84b70976110c2288e1d1c5a334c23c86291ae204f462c8d4700be2bb46ec847d070a37c45f38e089a8f01b42288cd306da12d425c813b08f218a46b8813d18b22d9e020807c95db01b42288cd306da12d425c813b08f218a46b8813d18b22bb40f286b1096e12ec02f805d1bb20b2c1b582d316cd308625b84bb17cf0f148ee4aed896e12ec5f38df123ba0f145768e089823183c40687e295db12fc5764be7897e36cc036845119a638b42218e1d01c612d425c84b7097611f42178bff17ce2f24a1d8e3d07a2101470444bf889a01b2073d4351be101b672186ab0d4612d425b80e71b6601b471684411c3a2bac70484bf07920f4c6f88e3d0cfa11f432e8af1a6ba304225fcaeb1c1212dc25d91dd1be211f425f4aeb879e508a25fc4b709762f0425a840517a501b60738db31c8601b43818dd9191a12e40eb81df096e12ec220844f1c5a387466981b1032212fc6f8847d15d60dac57844bf889e334c2208e1d1c5a01a425b84bb097e26de1db84df27410f8625b84bb07c211f457544bf806a50d41e38d1f1c7a155c25f406d81ce36cc0368df118b238b464684b503ae077c25d844f19a606c40c88c211c12034c4db84051379308625c84bb07822b7456f942f06d63762036cc8d18b200b40738db31c860db41a880851c5a11042278e1d19a616c423e80e3086601b4370c6e30dc1039e01f80e68fcb487c30b40e781ce181c1b6813b28551b6e25c847881cf390c36d85b101ce142c8d3877b0fe21dfc37b85d71c5a12dc25d847d093619746f88e3d24f60f2c2b083bf191a01fc05346db9c8612e425b86da81cf390c25c84b701ce1b6e70e835b23c2351c222829319a5039e716836d1c86142c8d3877b0b621ddc3d5842d0866038c66980e701be002408f87c30efe1bdc09d8c2109561b6c0348043053a04540a281890e1a129c25086590cc207e49598d8f0dd206b464680d101411b6e62c850b234e1ddc3d585b10866038c06f836d085a047c3bd87c3053a1b6c32c8cd306da04ec25c84bb0fca12840c48389022a3764006837c8fcb07e40a187110f9e0e4c26346db8fe2142c09d84b5097250c42eb436d8db637c41b68555266e36cc71694391c3a11f4a1d87e51c8616c4219800900060ea4a1ec79306bd50ee2aa87af0dc61e5c3bd83a900020d7a3f2d43b19a64cdc6d98e2d2872387436d8df108fa0db42838555007e0d7c3bb877923021eac3f483a927be02246a38d1f0b7e03bc14083010fca363aa1dd3371b6638b4a1c8e1d0db637c423e836d0aaa00f4071835f0eee1dfc8c0870b1a560ea40828c8d0112064c68f824d1b1d50e625c84b706b647846a38445051e334a9bfc05f23d1464e8c983a8a66f113472184411c3a16c436d8df1089e4dfc7168cd30f32) (ReplayFast.packedGroup 6 0x17c1bf51ab82ea03f2376c0310dd9345620a8d148eab12c43aa4df583f246aa412c4f51049371e0fd8df49b87371c6e152f581060db2625c50518954b9e0169404a59b13f49ff47478b2a1d1a964c1f525cd04a60e88128a5231b34948529783f64a5a95ac41325691c5618e87149d7714a475d4db99b8e36e26d9c0f71b65223e0f9888e99e707f467952c7806e083a959c039234d4a7619d93cca53307ec9645251880e4942943c1fd253938260998e089b1f180c6c7436f825a0dba93dc03f27d9498618f9370a3f3191c9b551e983e24a1a8f0c20325e947760f992c6a3670d348fc47758d9e1dd267bc41b19ed4456294852b0d7143c628a93a0a1db17b415c4edb898a4c841f24ed1886e2fbe0bd8490940f281c209840917dd281e50d8405140d3b2e27584e30a992fd6031837c944707640e881b09417282c5118409082a2fd2511ca0b1412101c5114ec38ac60efa75dc55d0a2213e2505c413082210145054e438a620dfa71ec06103d138b671689fd08122f0a716c413080a27da70ece1d082610444ff4e1d93fa10545ed4e09843a0b2a6fac34123b21baa6f8cdf11bea371c1c78dc29beb37c46dc8ebf07163b0a6f8cdf51b8e37c46e14df59b723aea6f8cdc7072e43b26e1cdc321fd371e1c98dc69bd337a414782a720dd37a67e982911ef137766ee8291051e3ef26eecf75054e41aa6eccdd920ea0a9c7be4dd985220a3c7f04dc7872a0e2488a4dc3872e0e348784db99b723b6c1c38eca9b730e441c28ed08ddb1bb403b4db383be07746d4c5c30501367e0fb81429b1f110c9ac488f8932130a446c88d111e13e26b8c1f103f607dc4ca4d6d8f821eba68ac59301861dc43b786ff0f4a1fdc94c80da9a0b3f34153913299ff166427c4cf7875a4ae4249c4cf039e074c24986a907f933ce0608417267647ba677c0c3081e164c1f24ced8d421aa433e4ceb8b265052673c1f30335338e36380f899a7125c54447898b7e179a128c53d1a5209442268789053608946ac4251870e094263ec7b5101531ae3ec854f1b1d316636392608f1314f43c4865904a2113c62c478984a21e2462cc38719d530b623e93b11a551e263c48cf717e211346828cf909fe16c46168aeb18d6508c1e083cd19de33fc2aa8cd2985b09441c58cf28f1312e425b835b23c2338c22182931a091c163c4872e84a314f4673865904a211146b842518a7a339c0038c7d19da30b4018850317e20d4c3828c590b6235b468a854f1b1e09446e14d6d99ce14f40038c7d097212ec1c182570e0a31642d883530a7a339c0038c7d19da30b4018850317e233fc68a854f0aaa363c677470599ce14f432c8d6d08a61c126b6cced072a30b2382c4b909761c12673cced185a0a9c14d8c5919ce08941ca844d19d53446018940a99db1c0c6b642518ab6155468882511bb92fc629e851f0a4614845f88c2d26fe33b432c8d9f19ce0a742288c589b3f4dfc6cf4ced8a4614845f88c2d19da0a6c1158ce697e336a41ca8bf09b5314f46d185210a460a9c2268c589b47113c32c4d9f845633b26b8c4b9097633dc1c18dcc9adb089c6764c2d897212ec62283831859339e25c84bb1abe0e0c6734c7d897212ec63e4d2988a21962610c2bb04f91b9e28c8049273519660038c690cb2095c66c465980da001c6348659197a30846a38cc3072232c232ccd6d19be34a46b8806d0a0619640038c6906a21f743f486e719622bac6678cc30cba168c2ba4d6d9ada01b26c7c4b7097602441df4d718aaa155c65e9435193935b6373844d1961351e25b84bb07924772694c4b9096e16c42d98cc927f23282691c4fd1ad9347e16e8d178286341e3898344993737d423e8e209827304c5824c4b8cba175a003c00700da312c64d8d0719b1343e00f81149a0f50bc6ee8387089e36e264dcc9b000e01b46838d0f19920d4c32c85570a06347c3ec8d170b6e328268fc0370a063a1a68bcd1719860d4c32c85570a0612dc25d917f0fb233942d782ef0502007c1dc83c10dce32c268bc557188700dc2818c429a1f341c64d8557000e00dc036850328321b9c65883c11886330a373c6e7070e32da683cc9b1a1e508c6834d158e4a502a683c06d0aae140c5f3872b0fd230a49ff8d071b45343e6258c9b096a12ec2128557006e01b4281809f07ba341c621cc4327fd304e60984991831341e01b85031c06310c69c84531c25326e003943518963274a1a806d006e140c25b84bb193650641dc83b71a2e005c2a784e706a647a4688852117ce1c9c39787d90efa16c48d38d2908a6343a64dd435006e348c0368d1b1936140c68383c11a2a168c8d984b5096e126c24e8c0c9a0f00dc2818d0f272a2f9a64dc0370a0612dc25d8be70e5e1cac37a87e9014e01fc1df854f286a12d425d93ff084a3452625c00724f60f0c0368c29096e001c25d8561077e01fc93d83c7006e01b42818dad0e7a00dc053819504aa360261ec0ef022930ee2918051043130a61ca83870722371c3818c4a97cf00dca0546e7897212ec1ca837d00be30a2084c27f0556086a003c6e7000e333c65e810919be2f9c214845497cf12e425b8cc906b647843c9c2911941196625c84bb0a46148464d8383196d042666f810900d91406573849917b9042627f84b9096e12ec2208cc908fa16c40848501196e1484669855519b2)) (q (ReplayFast.packedGroup 6 0x43041c990d494b30b6452c5525811203a28e4c3f32391548e01d8e66aa431b2c924551f973210445cb52538d9a494c9354b5785b62d5aa3cd47908f15476a3d839107164222a7cc6c929f20d22a8dd4630a8a4922a8cc5450b5552760ff81f71129241ea4e8906aa2f05b424c8ce6a9a71b341a4549da9a60b8ca4e42b78bda0adaa8ac6cd0b514ac695891ba9e670e247995513872640b2a88c6cb2499543e0ff950d8d9e131c8de92648b4b1b342d2550ba49e49a2a84cac3261a2bda95ec5450b492e3e21c84789053477441492bc920f241c44f4acd971e0c641928acc971f2c1c18b8b8eaa0f145c3c453e1a7c2525aa82c3312389201e3638806a43f1b1c90f8ce2aa0743b4a80c1c305f553fe0bd9270a9fb0c745bb54fb8ba253e49aa51e7a3ce480aa7cd3db0c2953de9ed9424a9eb0c9c4fa54f380ae086aa77c07502890e7603a84150a8a17ac08f839c93c353bc4d9831f13c12b6e18d831d15b526c61908315136153c6191831d16f95176364945ca9df0c6419289b0a9db174435e81fb05be4e1ca75d3db01f153a61508fd2a9cf07dc0f689b295a7125c56954e596520c7458854e39f060a3c81e54e183fe131aa6fc58509f1537636385eb0151536e7538389212d5366a6c89f305c22672a6cc2dd05be26aaa54c29d220644641c48edea8930b4458747498e9251244f9474985be1d22a2bd4a908c54f2e02b945693bf277c9e582e305b6275a4efc9f313560b5c4ef54058d925012a6bc3230642270aa6ac6c90d8a27c29f6c1ed02024fb29d9c00d2765534ea4e82d910f5517635e8bb8a6af00dc9ab490792820b5c483542f870e3e1235ac6b70d6a1abc16681e9285e1adc35a80f328b9506e35486a128355346121809ca99f0bf417c86910512183aa66c26516c5532e24c8b94a9930a2c83754c7a0a20a4486c54b58b7e09fa5bdd4b516f60c6c56b54c58d8e1b245da4bb189322ec2a61c2911efd51b652f82d914f14e66a369398a8731b24a1c4b6f8bd617b45b7548f8962523aa60c53106f552fe00d8017001a08748b38066a97b2ef456b831f16f52ece56d8499176520967048824a29b45344a082e111012b3e18a832106462b3a68bc11f1a2d52ee08a8454a9731444a4254b783e20c84a4b92ef032d52d61908315159552ce1908323157952c619083231609529635b86a90d6a1a84a5254af8a8a3b8c883d11d0712441aa56c08d011607a2a55c0f7060609eaa54c06106fd529e132930ca94b14cc111543f84160834499943f1219528e08b82cc903b12640b6881ca9434d7430a549f8bd6047c6a2cd450c2d527644082db11e9526e9ed8774a6b314c49ac549980360dfaa4bc1f106420d12a0ec1fd2839525627484ef0b39524e2f3914ea9230b8c9aa85d127c151fe35e947ea91f17ac9c2547f83e651fa21dc43b075a1232a3ac10128e952360238114a917082410682c6a8ff0c9c24e85d128fe130aa42c5290a9933fe2cd8cfea46748cc0a04137826e52149f9548985ba345aa43c43b17dd345e0fb8d16a90b172416651138a8a029268bc1010642345a345c3cf0839029616c80a48c33102406187a08c2b186434586149d933b24889839521d5520e0f989b2a90317b405282650152202c0de875121d951fe3e787cd101a200c3098691240551f606487a1824e1e8238cc63702da19a438c819a9e7b20344018f3ca6ff0b8c9bf4f3d8ba23cf23d0c36b0be61e82a3bd47708f151ee8519099070e4232a3cc44108c551de21b93f2a827504c05354759a8a184a3adc4af0eb5067e080819ea8e7007c00c80cea06f40dc1ca9028a8e304dc166419f864e067a336c6c70ba219b26eecdd91bba0e3c8d0466d893a4774193866c8eb70ce43ad5225a44a131279ec6670d22184a729ce531e7a0e54793546f80be0fea3d0c7a107c951b617182d716e946be8d78146a8d7047ca33546983b20b3292dc6cf24b61dd2a33c36b28cb17ac22d54638d96131aa30c4052799517e01f91a68e371c6c0a14d0783ee04041908d070289517607b81e8a8b7198c32f90aea8b310dc23c54578a4e0dc28c3c147230e184aa2ac13705954f269e487268ecf1d9c3fd51179dba44d41c79116a8a73ba48868389224115de2bb872aa8a3423474f83892131513e07b942e8e7b00dc39e8dce800300dc39e80009cef0a3c73b51a1a34239d41478e9482930524738519fa33e0ea2a26c03b041d05261478e92828b05240de8144833f12748ee91d3033d1c563608714a89718c423c544985aa275aa23ca7905c22eeaa22c04500f9510e02d8462a8831b1c054543f830a0c42a1cc1f7068a50de9ed8616900f174440384c6a8633b5477583871d8d11860318461070150be1818280a85707e4a1552fd823a4bf2a15c5ed023a1b1c26387cf0e221d4c40690ed02860a4c30954258d7a174430954238bda04748bc54198d8e50560fc84c68e7f18dc3f042198e7e08629acc3ed00ca0dfa3c6c00f26b10e761b5839d08b61ed43c6537f83ee4dfaa02c1ff015148d691a84c6a7ff0dac22d53ed8286070c0cb53cd83fe4dfa9d8c0eb02294e6e1c7839521e54e5691591bd0ee94dfe36792b10ee91f96238842481eb03d421f40a98fca131a052c5ed0c2d0006054800101494dc607186d8a6d7017c40b521fa43e131a9aec80d0fe94d6600b807ca66f) (ReplayFast.packedGroup 6 0x308e1c8838b01da0e5c1b28d99187e33748cd805f054e355465744fb853a08c46ab436586ce463c9d08c2306ca571a076ccdd01da14649fe84fb0a2a110470d8c1f1c5545ce2aa95a522e615d2ad1d5a52b4610d227dc397071613ec26e95b32b86571cad795c58882372aad7d3ab0882320401b95b12b5e5712ae3c4411899571622e8e14ab670e5c1c595c3088213746268dcb00be56cc9d555c3983e0a9c2278cccab83012405c53fd889e4ff2adfcd6d0882387aadec2a31afd56de2ab9272ab6b09546bf55af8f8610d2076c0ed19b945f625984af22f956761248d20a7fb0a9c66b40ed89f6137425784b101da4ff41c98391070a315c6eb805f2756117470d85b1085a1b8c3bd959d02b6058c668829f1add567603e802b234d4ff607684dd1b620e2c1cb8d99187e017c9d5846900fa466e02191989bb70104ace4d6d8b6212bc258842c81db376c0768d99071a08d461f4c1f895e12c42d884351ada10b221ac4af095a4ff2076cddb2332376cad78da709f603b461f80311d0e16c425784b12b6d03b62d885111b6e307c27284e3095e12ac258936b00be010cadc8c772b6a00a406f80ed086a1ebc3cb95a51b3a0fd48cd55b580be4dac60f84ab019656d2addc091005156e62d884af09624d5c39395b78f5610b2ad7cddb2b5d56d6046919ba3362d9aad7c44523330a9c6574ddb87260e146ed84af095a56bc01f923d189a111461391990ef61f0c9fe8c50a47b12bc258923cab5f12bc25895af007e56d46e5923d8b6248f41af55b5854e111465a55afab5e00fc26e93ab08ba017c1af877f0e6256cc9ab8c80ab670104234807cab5f13ec25784b10b6210b4371877b28bd376e28884fb09ba12bc2588ddb18b64eac01f845d1c3e16c48d3923da47a10b2ad2c4b3095e15541d1559984a6364a8bec08507493376acc8cdd22fa36f401e839307220e146308e411bc214b49d5845d1c4a569c371877b0a1e469a8bed59919ba56946308397071a39046f085150a5a45f400683810a2a56b6233854ca2fb12bc256917d088256b464955a5ab32337402295af192645f426e84fb0a2a39041c5803b1bc24eac22e8e252b4e1b8cad8517dab4a391c25984af06ce0f242208df91c4a15541d1917d2b4d56c6396820eab5f566466e84af095a1104ad6ce351c4a0644ad395ab9ada1282ad4c1910941569e25784b101c610baad2c4b3095e12b428c86e706ce324c1e38e351bf2064404284a1074a568e8c087beab43095c649559b81e200a2accd5992b42566c63055a18722567e11a8e40ab3b024405c559b872656662278dbcab2f45fc043824102de1b62acac519079a0d9aac9c555075156463938d10a5e31cc4688445ba8c64bc422d558f8d961312aa2c0c92a89496e0ff925a8bbf17642ef8cfeab1b0cfc2fc86b8831707c42ca86cd01824ddc20a87fb24a61bfc0e6818b2531501e04d9406ab130194ac4558b854e0a447b9502da04e40b41c78e7eab1314e41bf45c58b8609f22e0c5c50b821ae2ac3c5bd0b761ae2a75c1fb0d9253ac1a4443b8c9210eaac2ca190632278a920c0c92481560e1929516ab031b3c0ff83490eda2034aabc5eb2aad4ac636681ff08224ac22fac5f70bea13e28b1c4150d9a1ef48b19376aaff0d240e4876d0e224cb2abed2f90285537e2c094de8b53164c20785a8a4cf07ec933523f83f6030c3668593081e48faa01c5eb0c2d0ba6174928aa323500c8c893faa4cf499c06d5465823e5192996c1f526591c4e38994d2aaf71b2cab955798da219f2abbc6c5082e55cc3e787d1101a1fdc30795758d2a16aaab9c1fd082e131aab8c2e3237555be1688756aadb15841df54c186f65304ab5c5350d7155a688a854ca9b7536c84f554d844a5532ab3c1fb1cad52862a294a12a3155962ca9518aac707ec1a34ce1a6ae338468055618a8a1654aaa93789a2b07ec3668d15068d54663629518aa8b165c968954504c1557e93380d8aabb04b40b250dba17a436c1ca8eb0aa7f54fc7e7555b846a08cc0b25349841213b42729348aab314b42a655578a8a185aa4cc4ed293155569ae85aa8c33164c30c5553870201841fe5437a86e0d22aa8c3312a9f162434255018eda1da43a987592a020ae2a8dc6c50822546aaa6c22702c9552e11282ccaa931b24aa3c1ff256155163d2874caa870944036528d8d9a4a341a1541f8d96507aaa0c519079a162aa9fcfab070e3eda582c319160954f636586c11779539e56a8bb909362eb260ccc0d1832126c57e547ba8f65474849838521355176363945ca98b07d4a7354878d8a531209bc603026d4a8e2cb92a2a8ab1924a43534d8c0651529a1c64d26990cbe1979342a7eb00dc9fa4c8d895e3232a21c05f28855486a9094629c870fb4721523388c611e25ebc1f9246514062808bd68a5314a42ce553b870a0e448645539828e54de3898340aa6b1f043bc45a58b4a534a5b6c11d023e2db2925c6cb249616a2a97d52f29a5493e29883ed0b39169692785a49caf54bc9344e519ca20e1c72b5533872a0e248914e6b83ee39aaa98c46706f554be927951496c302245b0552d8a064512a95c5030a12143c886552980a21bb2a89d08d1d3e0e5485150379f620e4c7384e83a06e39fc74283911d0540de81b83972a25549ea938eb51d520e447575527aa4e0e5c1ca90baaa4f)))) (q (q (q (ReplayFast.packedGroup 6 0x1b9402b8bc92a852eb66438aed806e143c6d746f3990e1bcc71b850d15da37b45f48bad1b592fa625b84bb17d20edc1dc84df001e0d9a5f4d4351a360f0439e80d31c052bb63798e370a1a321c0428037096a12ec107872f0dea2fa2379caed0de52fae1e38e7895db12e425d805100a62bb2379cc8717d637b4a1a8d1b01062eb46d684471c2e0d4c3794beb990e0d440428bad1b5a1bce3798afd173d1bce01b84b509761b7c3798be98146034c2128e02979308bc67c4bad897212ec1ca838900da2a546e94ba78976380c6148385072601b46e9936b18a52e7e2298cce95fb038c0708d432866385a54fc6c305be1fe43b68f3d0ed51a3e2d8843289a714649d144d18792570210cc68f09a6134410c823e8d1f083c324872709ae45fc11f4649a792083a2f1c2d504ca17b431c85e3101650922f1c7510eb2540a27fd57b237a534a1d9c17b040606ca0e0c5e30bb613e2076c649076603b42e58697096607040e5868f09621194239844d08e22fb45cf8a8b05c6461c0348bf909fe2a56296837a940b060c5024a13808256ea324ca130c9212c425684b307662fa407685cb0d2e07040e5868f2b122a542348467151a2fdcaac84ff00d2461c16782db269a2da254ac44d01d9284e25683b3096612c45f48469095a0ecc25984b117d203b42e586970382072c3478a8d14262fdc2268d8f17f22fac5b44a13895a0ecc25984b108ce2fa2508c437091d1936ad38da68c9303b4289851b09ba0ecc509933709fd169620a8a2689f72bf420a89bc876716941d98403257203b41d9862509f6169434e86970382072c34784b1095a2f2c2e584691da2192227dc5a519ee0ecc36a84b108ca13ec5e785451799169632685a5142211942398c6c942312b4257864d0b4a12c45ff8469153e0b8c5d645a58b4a193425784ad152a2eb45088c0c952b193454a88110fee169434c84af0d1e12b495e8c0c952b03b42e586970d1e184a2d2c64d0d3212bc0e084b108ca2e9c6008a110a8a1692508c0ed0b961a5c0e0868f0b46301a326c3b30c9a12bc25884ad17fe1b54601464d88ca0ecc07684af095a1894607464995c62a0c5ee82e128e9124e24983fe876712b41d98a110c910ece3268403152a10dc1d94a9594220eb470e464d9422193250bc5170b15193625784ad09622ffc32684af095a12c45ff80ed0806110c1d94a1188ca100c267820501da172c34b84af0382072c34784b1142e28445d38a9508e201d45e48c02942f100c2678205039e03b42e586970382072c34784b119ee285c5c98a7f00ea11c45e78bc985c6461a50bc0ed0b961a5c0e081cb0d1e12c44f589a308e2110c50b915f26ea0b8cac28bc898db12bc2588ba705c62a52611c1850ca20c325fcc393071a366227fcbf909fe36c2603c34927b618425fcc39118d92fae16d91869793461c1cb94389427375c1c8838b1b3128160bf80288c9b0eb45e54495896212bc5e4449383c2118a1d9c48d091e1aa4981424f830a1252076c24f01da12cc25884ad092619341d98be9255e2fe21d9c3b308d2119c20180ed049e1934a2c8a0507fa076c2474a058c9a093ca2c80ed0d521232326c24f22e5124e127849322e519262578c7e8927093c1d98cdd096612b424984670ba22fda249c40301da0ecc24983fd07f2076c22e848e892703b41d986a924fd0ece25884ad049e284c20a8c06849f11c4232915901da100c12793050925093e232824f096612c45f68b9f08e62a2c1718c2300ea28121b2c6490c9a13e2076cbeb08ca2fac1d980ed095a322c1b284691506351603a89fc99172fac1d984ad049e322c234846708aa2a0c5ee80ff05c23512645c4ad076612bc5e9843717d712b42588beb07662f2a5f5c24f076613ee34b81c10d1e12c45c9847108e62f3c71d8a7e87670ecc9d683ad096212cc502841517d50ece23283b3275a0eb425984ad08ce2fda1d9d3ad049e0ecc715824f086e322c70d43b381da0d649d683b3095a12cc1d6846512ae13ec3038cdd0ba22fe421b915f03b2556423153ada2b211948b94d458d2e07040e5868f1a8938ee17194369baf375c1c28db09917093c66e8c1f1ada38ec37183c707961dec6d88c8b2313142c9595173895e12b463f5159895e12c460084b1095e10545084dd18e624d5a640d4850a9a14b41ff4c7f981a105450d4c238d2e07040e5868f231117ee35783f308c513fe1c98c5689f714ac2fd84f8849f308c1278cdd09f61104ae18e1489f70e5c66e84ff049e168c32e8c1f09f610d43e187c50fd620142ba84d922b2571c022805f00fa11040b18d68984713ec66e824f0722168c27f84b11b56307c32e8da722e611746ce8397187e308c5e644fb99ba093c1c8838b1b32374460f95c4849f0e4466e824f09f631b61cb8c3e9847017c25784b1095a11749d68e6f09d20eb45ff843f08e6004403e424f984656741e983c719ba12bc256844f0882093c3d78d6d190238546f38cc722fa06443cc87c30941093e25784ad0f2e1f04ad48c8518fe319c250919b032631b41278c72ab531f043cb84af095a45f46f595a91975567666e84af095a56746478e2f089e110466b8e1f032256ac6b6559d99ba56743cc86e32b7d567661183c91be6466cace55b38c8a56be3698680a7fb0a8c6c2519b896612bc044855b07553556021805f1aa9) (ReplayFast.packedGroup 6 0x6f2487d34524c123d60ef86b88e8b00fc28793e90e8923562fc82c687571ccc38f417982f20c22005c00b0f3a0eaa458c01d002a01f2440c4710bcd21568cb848c905700c42848c96903b165447647bba9c206f238fc52729e51a6e48593f312d9121624e8497290106f60de869b1272121449e801d06aa0d5c239847116ce250476594ae837b06f44a2869b1272503c49a848511aa24f42ca885501820cec00e835908e211cc23289411d9622045b3893128e21b142a2807503ea047c6468ed68d3706f44a2940f126a121404f893d11aa2154013801d004600546798499191602dc4584485aab206f44a28589125111660fe80d8837b1a6c2428459127206f4458849728711a6e22c893910aa105c49e44c5813e0362242c4850ade116449c86c111aa556404f84c510a91216242893c898b0304261c1fd26761312242c459127206f445893c3126a125c46a859510aa07f420b924a88b306f445888d506aa0d6422c892908e6451c440893d0d7e12142b780b707ae100c42a93890ff61bfc95b4485837a22c449480b72ab11166239888103ea21520dec1bd03de21520dec8d5067611644a094710d7a1eec4948485098624e434d8821037a05ac38f469b895e12cc49a8cf7125906f62618939103a07b444081bd08da24c20dec81d037a1a6c22c89410d7a121446a833b0f7651c41ad8359121e093c49a84af0fc61edca33481d8f760d6c1ac890f049e24d40b6845912821af4a3888d5067612142578821098624e438fd1470e3e2074498811f08e6220240ec35706b64fcc23688f5023a220234dc35b06b2243c1278935093605b43dd845912821af4a3888d50676121425787ff0f2249dc34d874b127a215440491f28f770d641ad8639286d130e242845912821af4a3888d506760d641ad84ad03e6127426187cb0fa61ffc9c29436890b55b446a4459a28e11c449c86c1093a20ac49a863702da119c49881f3095a235419d84c3103a1f2c3dd848508b21f84ab6c5951279451e46a80c110a920ae233893108e224e424e86c111aa0cec1ab835906b6093c487848d228e05ac35481db080224b4064847510562202aacc35506b20f6c4944e179c2e380a38ec11d06721c7499455039126093c43e54d186ae0d6c08e811f297b23fc9f98960a90321249e18862a8fb51f44c186cb131551f636286c712fd22e636280f8915722ac9f988b8a81f0d641ad940ea8eb164ca88547186ae0d6c2f685eb11ea4fcc4985439a78624d2770c47d1dc150de4878637049e24d2a04c1d903a206ca9f8c0ff2af94f2605b83daa78705ec8a350ef871e43ba954d2ed25524b3a9d6d34523714c16a13882701ee457a981c16b03e61b1c44787cf0f961f34406875923a246e40cd8287052603e297cc20126a54b4e853829521b14af67d282a721d14ae61f39408a55f104c944c2df279948be195922ea4ff0604a6851f583e612649124e2b893a07cc9444b8d878238aa2aec55d0abe1ae2582c5870b0613e2565d4bd160a2b2c1928b8c960b0c5c5824d3789be34da52fca5f05a647d2924c4170e2929f653e831d14c547d61688a7896ff0c9c5bf4a5f94be0b745ae5177835a52323eacb6122ee1f528d7c11f235e51928c3c0c324a245ce990957aa2e307cc24c84c4a2b3180ca385059a786339266ec54519b93cf618e8265263620049864e3b8a7208948d182229c6f02541f583b89c6311eca034e2ba7e20f9c1b3800d001e079c1bf4e1785220a8c1538f709c07380c14782a120b1380e7d3828b1f010ba62fc82e89bdb0c5c9354dd78afa45c48fa419d82d60c7c0ce4dd38afa36ee6e887ee958b2b3c56d8ac486db02141b64db58a22162a6d6d5b7041d35f6132903c9a8712e49694d3189c2162a0bfc17f087a123a68dd3991555342e28792b281bb010cacd40d781ae06fc06e4cf98d8a1db43b7880d0fee55d430b4cdd8d961044a4046658672047438f45cf8b9e15cc33245e3863a178a667c17b238a32b612b81b4993f1654365957b082e4922645c929124a00a2443c887110600a2643c2df05ba2a1a63fc14518eb07dc97c4c6d8ac20ef25aaca6f05a62d52629d0c121760e2c85b47a1880e164c3d04c298a92152c27c4c0784160962601c3d72ada0f72600d58b20ca0a3c7da4bff8a1e140c8494bf989e613942c54bed89ba0e025f5c4e709be15325e4c5f905912eb65e48bad051635f25d6cbad048e094c12a8d0b18ea36d45f4cce522fe1c9c9ab4bad97920cf45d68c75051635f412382551a1636d428493570e5e1cac37a87e917d20ccc32a89b697d3091c6858037031234025d6c24904a62eb25e4ccad1a612eb66dd8d7c974f142464f9356973f07dc0fd89a695d7165ca3e49b78aae15f2379c0830db11a2e34586f31c051a2e5cf806d0d16374c381839718a51bce4db8dad15d61bca345cb9f00da1bcc4db8dad096a12ec1c5868b1c052e7e37989b71b5a12d425d916f1416380a57ec4b909762a524dbc4b5097610945d346f38de6314c25b84bb175a36b457e8ded136e321c5d68dad15fa37b45cf8e3126ae1cac3f494351a36155c28486f318a60f042bc8e030b4608d40364b9f896e12ec5f54afd975a36b457e850d089a38da57ecc87010a1bcc6298bad1b5a00dc1078b9f15fa0a9c71b4b9f889e333a57ec72f0e06374c1a78b9f15fa)) (q (ReplayFast.packedGroup 6 0x109444584e30e9a1fec92085ab042214f411b434b80460f7c23881bd125221140fd889b10ee165420186cd06960d541ab8359112e5434a708c9f2a220c4c3e885430dfa45ac43e87bd25320c641ca838f22ea43aa271c0c3004611ac49484f509c613c427587a524a211dc446485f8802109242cc47500451036061840d23be5072424d18116c12076354868090370e5481947bb88e2008a3bac5f905951d462f682d90c251c3612493508a831a9c34042db83ee534a054c6af08c5009e7608ecf070e3b8a011c1bd004602a44c1886f11da009cabd898a804f008c43780a91306009c16d831306961bf44c540a98152009c16d802323f2254a013c023004e227c43781f511da262c9348415090b01d43b886ff0f790b6e0118315124106660809516804f06f4011886f015211cc4c1893d0d9e53843e887f722d607fc23489690caa262c765881d230e54542d589750a86036c06c917500d20e3c764402385b611a40cc8027004615040de839d85be552216dcecb05b600741aa801506ae01f46f842db837a100c1ab835b05b64fcc0cc8027120e0d5c1ad93f30d8e0d54a7087cf101a0e742e5845501fe121443d9113113512160ff835706b64fcc3639235022e047423188ab0bd250121cec6130c2a17b4455432f83f248d216dc19908f10a962059474833313c4275802308e6138c27a8465111a25942a288b1015211cc2328ecb281e0d6442f895d00ea3b5a013c02301522584234889706ae0d6c9f988ff05b60474a07897110ce07d4013870d2591009e4339277095e25143a886e9004e43b40b98263065e246a011c02308e606644bf947d10ce151447293770fea2034a1b955683330664209841110d5066636380a9281e0d541ac839d10c612142c483db013e02dc42481f302da126462c881b03320a9490f448590b20e761ce802308e60d541ab8ecb084e37c40b1943728f50e76054858903fa1b1c9b187d70ee650dc363921f0b961a14189834503790a3618d84992605009e45f894510ce05b493b86e8804702a41468485073a225c8a680230eea009c0de47759136105c422402783fe487c2e5955080470a34013801d00460054443469b88a206da1cec28d08ae02a4013801d004600541ce888689830cc412b81b6890b0a340138355002a0d6c08a887308aa172c242439da81e00741aa801506ae01f4765839d098237c2242c5eb0909130620d888a890b45340de86c927c10666363888f0f9a47440f9849902da316414b8198851b047c17085eb037a1b240fb828d25ee0b84388880d02860a94309428d83ee1b24170835506b60d1468f876d01fe2034770861281f31b14ab040a981f2264c05488a505c21a6c27a84e30bce0d541ad81bd0d9207dc9f88454849f3d641488f6c815303e44c981bd05be1b24234896d0bd60d541ab8473130e07fc12793cd29c2487c05483210f9e0a9414688c90ea64c34087890b05ca50bc7c3424f8822263a07cc8cd01f211a423984c1090a1dd449e824f12f2125c0de8323242d1dd623485eb0a821eec3eb8773037a0c8c16f87748a83104c42f4485919a03e423484730982150444988130fa61eec2098485245606f23ddc6c10f75150646680f908d211cc260893d11ba1f443fb916b126a1b04256834b10de25d40fe85411315093e1ac835b049e4f0c4908715118915068eb833b0b2a47cc9bb93890fc24e1406c8ce50aae150c2a0863523a924f6209886e91bb1b0446e4935919a03e4234847309821b043e5880b112623769b1886e9157151448144c18676260c4b08ecd0d7a12c449a84c11016224ea1b942489830d641ad87e1270a18dc49e40f9919a0cec27a84e309e213ac8a680f9113e4bbc35e94251016130444b8465111a12c48a387e1270a2522260d2ef284a204c3e9880b0d7a0cec1ab8359095a51fc43993c3112618dc24b87e1098216342cb8403192d03e60de924b229a13d427185e706464d543b6871101f2237446240f9a6aa1db440686c30ba203e4455524b89ea138c2f393e8929318dc92548cd919a23b246ed3c3268a25e44c184972729233646e88cd037922ae19186bd06aa0d5c1ac835b29224fa40fb85e911562a7c2b7845501fe347c08b846327922522466c6bd10ee52442f585ed119923762348473287223b40de85d10d7a0c8c46e88e5293603e2a1cc8ed286f0b7c0de53e9804e0d5400a835b031252ea9a2c35506b6115423280ff12d24cee08f8d9ea5df13d427184f109d60d5c1ad85eb0bda22349f9887aa23707f48ef4ee18b961152766c35706b617ac2f694bc92eb21bc06088ec873b0d541ab835b25de25741b5839d12ea3b8403a886b1d9a21ba770c35506ae0d6c44f889b1d9b1514a57847d223525d61ab835b1d9e11f4766439d90c625d4449839d12f1257627a84e309e20d54275835706b622344b4885f12ca257403a85451dc252ba977c4f509c613c427583591d920dac446896910be259403a85451dad3b261aa835706b23b2249ac93512fd49de06088e4a4970d641ad9502a44f0c7c91351478b2a226a34dc35706b6047c08e869a919b0d5c1ad88cd27e62372455c35706b617ac2f688aa992f0fe44454c8d8d86499a4a2c33b11c925061b592a2927b25c4127891a92731b342d549358b2a2392498c32526524bbc9aa492d8c6e1b0c334492985ba) (ReplayFast.packedGroup 6 0x76c423884f25f22102092c6c303360cec4268835120223e406081fb2ac616543b887690ed607348eb8803024a47cc37585b5103e219c47845b58eb2165431c82fb270a08f433385730b6906ee104820d114a2354464914f0b96232c19186c3118a006c010820b0376059c1a383090ed21dac40182b311e218e40b58667115215bc12c80b706950ace106820b0612453c361819b0676082416888a7207a3fc480994e304ba0acc22587e10c6618dc2488916919723140cd833b041a08241058943131a21c44b588a5018207ec25888d512120b4409394d30eda1dc43a981cd294e059c18489229193083446483231a5e0a146a848c9895a08344c282f9229d0ac60cd833b041a082410582d1207a3fc480982b104b60732462c467114922fe3b491d70ee20cec06081fb0dd621ae15a81cc903f2424435881f115121ae45488f110d6061447d48b1816e2492443c2fb110e0bf2455c19b041a08241058265201e3fb482a82fb1d1608f41098d110062565c39348a785a235f2452c4f7041a1394a494873841a0824439489f81da361a44dc4410919225ea4e893703f221fa449c47108e6264473588a0911f0834104820b06160c243539468911b15bc12c466b8336082c3358cf3111715bc04f8258910f08f42da488186720834104820b20a240747fc82f310fb0bd415882b322f121ee0fd802290eb214c4278317108d2166943925d0816216a425c49d24b920ce2c982cf0046534c2a2876d10da1edc173846b109a4a7c42e47438a8a494a2d4c1fb29a51566204841512b10be627b84e5110108fe18c95628433104caa44217a1c60a44829419b8432066c10b88a72aa2235a10bc217020221d423988e110f6234419088e71096105c9e6421791a20c840f888e70d9a21ec1a2876f0fee1da43ac876d0e9e066c3fc88cf02d619542d494b705f60aa417c86330d26156428680370106085c11f88e10e8645fc37a87e71b9e26dc20b95148ff30834105832d244516a613288cb041a08248ac88db11a20c840f888e70d9a21ec1a2876d0e22066c10c933b11ae21d42c4812d24360b3210bc21703360864369831184aa19f210bc2170337086447388d111de20cc45381f10ff21dc43b4876f0e2e1d643fb819b11be0614467833324c20c4442c85a911c10c4607f82930621066e46881f10ff21dac40187710e2e1db43a9887b064a08240b6849b0c6e21ac9018931033623a443a829305d211bc465930d11b516a6468832503e21b340b59229032e126c04f88d711be301c67b856f11b216a44254833906621ee468820905ba0b7c168887511d20ba4465483390661dc43e9876d101a23bc4688867119e239c366884b10f655cc470487b91a21b34106820908e223a42f188cb22b2555c46d483391de234443388cf06325044473421991ce0864419481f903e1dcc8f4483389ee13942f3883308e22382435c49b125920ce46888ef0646139427b85e70b96083410481ff1066229c43388cf0c721fe43b6876b0ea6200c8fd849711be235c05b886b119621ce17388d490d723440bd927110ea0b74a53846711b51fe64688323041a08243fc9355059e0b4443a92211195219e106820b065605e2419c8d111de4a84425421991ce21ac43988a70432238446884112512219a10cc8d10d9a11cc43a88d105ba341c03a884a842f21cc473884b114e235c468886b0d9a558c3b886ff0e2e08341059223119e05ac0f8865510661624603809f032e040443a887b2702035c05e80bf0062085c10c487b8806105c9b988e0842f00bc106820b017a02fc10b828f201d085e2ab82170fce21de28489b690e70cc446b886f8b1202dc6034217841a0824105917f0e661b6411f8fe5201e09c410b42198412082c7fd8219204521ae468820d04160c4c9118315119d219e2f088e890c708341488f6e862308347014185830a0c4242cc325093a07cc913958319ce233c46f816706211ed610181b087cb0dac3cf87b507ca1a549ff445d88ba28da422d40318fa5192328c091252917de2fb853a89e31b0c95d834286b70c8c57443599e3e434c0c88f9c86af07cc0f881ef13dd0c46106820b0ca20c421aac1f103de214a1a5c0250026322c4a3891112aa4e0c47b41bd9ae20d02011c6cd282d007600e8ea9071e430200ec389070e3ad200ac35b00460d5400a8415003a11dc422401d86b610442784015837a0d2c1ac8023003a005423a807c86ab06f41ab835b004611c41aa84f1882a219a1aac13b003a00541aa4357827606f41ad801d002a10441aac34b00fa0d621a5c34b00460d541ab80691be218bc2788389211906f60118471004606f423a889729a2100c1a5886724ee01d40fa92e3265906f6201885903791eee1c7908886b7218c1ad834b120621ac96487110f9e1eec4bf93650379218e0de8023113621ac23b897f082621621acc34b00460d541ab8df10c5e3a641ac8e9a90b30d2c27ac6cf2a8d13c61a5835506ae42241c9909886b721ac42c889b06ae0d6c9f98965023e06f41a587bb12fe1b3c95a44eb9d360e1c75144e387120e5484d4359870a3a7a1a5c02308ea007400a807d1252226c1a5853d108a10541ac434b86aa0d5c1a58df086b324a443b889b037a008c1aa8357108a458c1a58dc30c4e52a21a5c403037a24a444d86cd059e21dc42285950696))) (q (q (ReplayFast.packedGroup 6 0x66c932825d0ee224440e280c1018e031438b80e0855f083410581252446066c2ca891c82430834104812104ca3fb2156c5891249097693291d904c104860dd819b047608f417c863d095a049432a833b041a097412d82150bc60ad436792650ed20484156816b05ee162441887e120ae17c42848818824349943b8820d0336084c31e84ad024a0cec0e6811d02420abc81e86670b12095c7858233046200dc82a8e8b1a221c9c41c86d88ccf083482b85090416096404f86cf04623a2c376882b0c77105c94942b5841a066c10a863d095a082c09292230caa0cec41b88af04e2214c49d86cb082e2204492858904b2415c04f83c5079e142493192e501b2413c8268685103212640938121056a1bfca1d85cb0c7610bc3ef45e38336096c12e84ad06760bcc2f1887c8c7b07fc0f988ae8bc71b3c365893a85f30be40cd893710ca25f4060841527010be6092820b013e09642c4894c832f065c49b88bd129a0834104915912be12c40f8820b024a488c48c816b0336162443280c1038e1dc4ab183410d920b3c46a8980838f04940cd833b041a08240e68117038d065e106820b024a488c0cb816704e20ab42c48259013e49943b886ff05f222b4423817325da22ec93a88b685f3059c106820b024a488c0b5816d109e245c976927512250ab6106820b024a488c488816b116509c6486816b115d065e0cd82710182214c0cd82710182211c0cd81bb04e249943b8871704b6031406380c1037e03840cd80c110ad0386104820d1fda049432a820b0b1209647fd809f0aae14240cb882f0afa038401d87e90dbd09c609282710b1215bc49288b30336253c948841710ad09c643984ad041a08248ac812503360cec96c8685059a0b1c1b785cb022e0b3c44b86e90ed2202c932892f19c624fa0e3d2d9059906ee0e381bb126e22f40cd886512fa47cc8ec8dec8377071c0cd820b0376214c457893b018207bc36591f3082e1d348eb86ff0fe6036444593888377066c10581ff0376211c46080c10b2a47cc20b874d23ae1bfc3f980d9111654520ddc12503360834104820b062e05ac7f2900f24ca1da48eb875905fa1a4c31e863b04be030406380c5105e06ec8098857055a162442692d9058d071e106820b024a488c0cd88ad123224340f9884f018224742ca91f3082e1d3415987d30dfe49948f7819501b106ee105820d201e08247f282330462408473e85230a0600c439187db0dca1cd4138932e824b066c09282cf0376250c4c688710b2a1b340fd888e837704940dd81c703e207ec0fb88471082219c17282eb109e21342f1886c838f06ec3618125059e08341058349038e18cc34986370c720c2c48b891d109e0acc20784171222244c67b8918838f06ec3618125059e0d243b4823303360cec27b84e5038e0b9417583230bce0be445286990cce21b2452c19b0412082c2ca89890ba2409412e8ffc8d331da4361819b067619ac4c486678bda17446c987e085f31dac40187690d86066c34c8901120a165415985d10cce168c87341c783761b0c09282cf06921da40cd81c70d320be42ca82cf111f19ac1a442f985f2240234cc19b041a0824434884d0b2a4564447887310ba213ca47886c838f06ec3618125059e0d240e387710d322294420882f0ed21d643b88717037604941198231064622ac427818510ce218442388a789364ca2452c3490ed2066c19d88a5056603b445f87e0914b066c06083490ee20cec44c811d039a03b441ec07524cd1a660cd833b0d3216544348899018204740e641c78ed21d640dd8125046608c40cd820d0416059c18481c70b2a2474434883d06320be4455890085f30834104915910e6258ca768988838f083410581670612071c0e2876b10061da48eb81bb0d860494119823103360cec130825f0fc2149445282f90be617ac19188b105e63a2c99793e5114d22c64788873123d229e3618031041e0c8c28485d50ccd0be63b491d7038a066c12f820d0416059c184885d122a258c17c82b2914b1da4106820b02ce0c243ac820922b2229c417884f114a2132453c20d041245643b4820b02ce0c243ac866b1202247441e88a5863222aa335c41505650be618c82f31d16415406985a31e16095c82b42b38ede1fdc3b886ff0336082ca8a888b253106ee092819b041a082c429893b0b2a1afc0dd82b302ce0c24486816b02e622bc49988b104b247842b78937082e4932159c125037624ec35f819b0b2a214c06082b10676083410482b311e6456443982e5125e24fc43f84b10bd6047c8bc42b3824a06ec49d819b10a60304158823304620acc457832705f224340c28933095e126c38e866b103f21fc239893685f30ac441b819b067608342f18265115624fc697876105d6073408e887e85671afc15888370336083410588671162243412c831d04ca15bc4558e8b1e161d7c06987f7271106ee429835503ea22bc43f886705ca0bac48688f30bc624fa092c19b0676083410488c511960494429893b125e03042ca86bf229e229425888d511e617cc09381bb056245e40fe82f9126d0ac631986370c7250fa0ddc6bf03361654106820b02ce0c24486863902d61d5c45782d3116249c443f412591960c8c36188c5041a08248a788a50b96235446481bb024a0b4445383431aa61dc43b482b1056607c40fd81f703b2) (ReplayFast.packedGroup 6 0x26da490c19b0182165423985e110fe23b449f41bb820206ea48cc0c5062624340c287f91266250c0b686c11231246e0c287f912f5246698a82a723e9245606283132a1d20f619880c4890b12144be80c50626543c49d4485907a24ec239886903360314189889905ba12140de49138dfe01d43de483d818a0cc40cd8473113221a44c6893b01821b0c16e883c922301d48d0490b80c638f243dc2df10f5241e46c81b09207365c1de85670d0506be1009213035d23fe3eb87732ae123e6066802891eb105c0fe91e291e313b4297852d00ce00a2477c6af0d4218c2476c1f500ea491ca8c48e9866206da473c5312ad51b669ee86d891cb0b7ca7b9386802b005458248e1802a537a06ec01501b9237e00a8c28838300540e048dd802a284a1b2c01506c9236e00a8a0491b3005497445f5802a17d246bc0152549177e00a85de91a30054a5f48cf802a33fa466c0151d75043600a810c9197005499c40b3802a02ca094c0150251232600a92fa8e6f005439b4823802a208a462c015239522f600a9166917300548b248b7802a45a2014c015005113e600a84f8916715149bc48ad802a186c2b481c0915719742bd48a5818a1fe419888ac913734e49ec8c4a818f083410480c711e5225e8af8332911f226c1eb488b83ee54e2440c1dd11e921f60fd8348847f1b0c11f48758b2a24e2437c0651c75215e36295569073191433e44ff83fe13fa157c6c9055d0ab627b82ac90631b3ca70482583fe2e7a268c09109a1134e1e384d290171b3ca9e47df81da33023aac0ed1b411c6e0768e068e3303b470046ed81da33c236fc0ed1a791a660768d648cd703b4689466781da382a31ec0ed1bf918ee0768e108c2703b46e245e38a064fd2262c1f324490bd624d8718856714f4a8e42af85c6345a156c5fd1049096e3619490833f07b40cf419786721d52092c31515b5029636480a481c30b84a1540c5855a215c15680e1129e07ec1568197018a04940cd859524d20acc201841704b50ab6062886f0249096e975894c832f0314092825b25d6100c070820d0416488c0cd82ad109e24740fd8595032d0ab618a80e084b7038418a80e1041a082c09292230336213c48e891903f6165420b81978566534c16f82d111610386106893b09ca13b4070854d0c4e18bc8a740e190a6065c49b847301c1065e0fe819681c3066c42980c1041a082c0929223121a031419d820910fe07d40708237059e065c49b82030da64bac6678403126612bc0b9825b04ae06dc07f871b08ca047c497425b83360304092833b041a0824105825925b21a1404f862925ca528c176419783361654060820b082e55eca8887d10ade45ac262825881c3006c009807c818b031442380e1033623042ca88af03f60aba070c20d0416049491180c5115a0c5445740c581c2083410581252446213c43488531bda1da40cd86cd10ea16540cb816b105e031415682b504b63dc4118828529c50ad6012801308e60452156c10108e6210212dc75903360cec106820904163d746548f711e9e3e8c73282f50a06014444387e0832f0384062820d004a004c0cb8473108204540808f71050a08cca71419781c208341058125244621d2090c205099d03860cd812101c207bc0608125018a083410592230676082412d9159055a065c48e896302d612c42f186e90ed20ad22f1c20d041245644b1811f05f311cc44c4197841a066c0f780c1024a1b4c10592230676165436692690eda1da40cb880d23ae47cc37582f90dd2059c0b589170c8a457c221868085f3066c2ca820d04124564155820b024a488c19d8117058a0b3416785e90bf21f842f182f9123d178e10682f5046608c482a8e8b27ee4f9468842f9841a082c092922305f10ab6106820904b645640cd812101c207bc06081250416488c19d84af02da0ab42ca86cd24d21db43b88769101a073408b82c5059a0b3c2f485f90fc218fc48f82f9aaae2452156c19b0182083410482ad056b558c1a086c9059e23544c442ad841a08248ac8963095e066c19d8771039a045c08f82c505ca226212dc12101c2083410581252446096c15682b5123a24044c4863f0d920b642f6956304ca540215ac1ef03361654157c66b24d10ab612d812101c207bc06282ad24d2065c0cd81ef01c249a43b486cd0b2a049406286d306760abc4bb88fb0bda1f8431986830b12252a157c0e10336165409280c50da619140e386810ade4a3c20184cf039e110c8af42ad824a1b4c480898912e61b2416c85ed0c8a558c340876d0b962034309425b88e203120e3c6d32389065e0cd859501da0aca090c1ef0336030409280c50da60834105922304e224ec09082570d0a1a0c96c85cb0c66191449984af032e23cc0e385e1127d071e49984af0336165419d86c5284606ee239887e832f08341049159038e21cc163892f102624fc16788b88243049410582ad04b10386106820b024a488c18d83211219031607080c506420314106820b024a488c18a88ac81c322bc062820d04160494911831b1219031e910887e818b065c17c80c511e61b3c092819b0416240447b858904b2027c4268417252d031617c863d0376083410581252446048445682af121a083410581252446066c062825b123a1b3c106820b024a488c488858904b2027c31d884e818b083410581252446)) (q (ReplayFast.packedGroup 6 0x66c03980c104c20f7c062831306760834104915904a621cc1588989107e259c49f8595096207ec3669411267e371c3b687710ed208ec11e87110e9e10340e6816705e605ac0b782f711861f842f485250bde0dbc166889d03a206c407f82a9027e1434018932a881b0824106915910e6259c08b811f058a0b9444e42b185560314189819b10e622c44c4893f030a219c3fc9411267e25dc461899104df1dc424d816d0c6e1e442434269818e083410482cf04d22354910889d05ba24fa134c26905a60b74479426984d221fc168887884d3031c23a890505a224fa063c269059e0b7c16a82e1018d09a60398355018a1034118823304a60ac4279426780a200b4041855704de4fdc1338269231909be39c87350dca09bc3ed44f3818a0c4c106820909e624ec364956329d61db44b1880d22b21d4448044f38336165436285451e923bac30a80d32aa90be68ac846905d90ac620682330c0e01cc1aa820d0ba213cc6ec84f70a8a24ec23982b105f113de30380c5041a0824176915909ee0cc42a2893b1132258c15788c089ef17444a1896b131a5604449898489e70314189820d004a082400980ff02ba0454176833122b2250c4b5898d114207ec36684f1823e347a206c40d0ba617441aa825b018a083412a8253090b0a4482489251e1110361aa825b00e609841ef80c5041a08248258ff504aa094c85a8f1b0aae4d5c393872b22fe1ccc8c087e919ca4fec13290a10e3e427c1f390a701a64b3475382352165096e106820b201a0a4480b4073841a0824206807310da121442682c7244217a442082e104b613ca242c48510c221a4039886d0d8a066c2ca80c506260b542f6875b109e031418988670ff2214c42388710ba218dc24d84f0890b01cc436840d06aa08341048185109e121409d9221109a0b54132904b1fd6174c153952910c6056c7444485881a01cc4368185109e08341048841090a0b8442684f3058e17a412dc0c50662214c12d887080e71034439884d00e606144278475090b09941aa80c5041a210416984f320960954198904910e21974822407388ea21042068861090a21cc426882f06aa0314189801b002601f4433884f2636200408e82d303360834104820b04ca412c744900d1fd60ae4039823d042a143410785f10e491216206848508ea13ce4238355004a004c42081150202218c7ca448590e621341688852881b21a40628313059e214ca08876d0ee21da43a98717081a21b443982eb109a2104242884f030a1fe4195886110e2211c248c16d114d12163b68753294e119c42e440d90a61b34167819b0b2a1034172884d0bda1214234885c890b066c19d84b1294e1f8442781850ff2218431b8870881b181c42980c5041a082442082ed22b221742f582af04b624a442343fb816e49c21aac0c509ee13941fd85e706620d521d0c2d519b90d5627284f707f6179c1d0819b090a24fc49d8853115e165449083552a361032242c2f9033616540628313090a21b43a18846890b1b340cd8595018a0c4cab187710ede1bfc3fb87bd2a3201d444e950f08e6103217cc0c50626066c434898901824a2436482df24ce103403a82f889071514abb440d833621944c0897d126e15142ca887a87f717841fd8873074210342418869131a240436092fd08ea2262241c3a107f6103406283132a1e1b2c43988f310a64bf4240c47510fd1036432897d130a1afc49b819b0b2a030443988fd041207ec168802324ce14f40348075046e0bac44a43fb80360824009862908ee189c03e823687430e8423882b08743100c13080c509ee006c272802109e613b42f383a105630ac44be841310d10e8633892f308ca110c22681cf03a60e0424883fb24ae0ef2158c41508222192130c2b10ab20982158c86904c21054203885a84c30314189848510661ffc8b9950f090a0ac43ff892b106607f40cd859524b233bc3fd95110336030413088f5071e33aa130c19b074207f424c848109060984976916b0fa2518a130c35103fa066c06086cb095a165406283130676327ca31840d09fa1f2c016805323ae1d643f09059110e09821d0c3a103fa0304365859523e64aa43a691d70fa61bfc3f9917101b64e242d5802d09fa4f3a3fdc7ff090a0ac449592591066066c365859512261d343fd91f3271216ac27e87b08fff214c158887110b620cc0cd84850b2a0314189885924ca07fc72b87710ed21dbc3d291d70fee4b44967887509fa20f442384990f634ea48c087b0856320cc06283130562543c42942b1890a20cc0cd859503fa2224a88892b0336030441b849d11ea16548ee87cb23ae0984028875903fa1b2c3e98573095a0314189833b1db60d3c15887ff123205ac44348378336165406086cb12562454936819b018216540fe89150e9a09848f985710ae61b2c25689310f4e1c0406d80d900a220dc496493199de0e3c0fe86cb081924b63b080c50626066c19d802d20b2340431c86f10ffe565c44349158ae207f43e986ff0f4a4d9c06d80d9005a4964042919292271f4cabd4889922a20ce24280c5062620cc44489571a2a24da444c473033620cc06084850b2a222443f88ed08e224fa444c19b018a0c4c36695631a2a1dc448988889067121442d883310c924a619888709067214c00d801308e621040fb807d08e220cc9a449259b76) (q (ReplayFast.packedGroup 6 0x1aac0b986a30d06075c0ef8cac828705cc13484b503ae077c25b84bb039650840d980ff021e08540fc811f0426050c38887cf23fa476ca314213896e09a40e581d703be05cc0d9810f042a0b7411d417384d212dc25d831304260cc411d81ff0d9e05cc5e0823d068a1dc43e9941d13f508f61098331096e09a411d823d05ba09720b9c213066212d425b817323f9097623a821484b717cc16882652a020d120b9c21306560cc41348497170e05cc31f84bb178e12dc11d86cf284208f418985932ade2d9412d840b0b261b3c19a80c91bea097410a821105d1084e11e86ab0d460ad4109423d862609a425a84b7047a099c2808269032e12dc16f81bb279908f61898269096a12dc25d83310476508411e81ff0bd60b7c47293cd178e102c8fe42698d5612d40eb81df04d22e04137821306561c340da426f8d561a8c0ef832d26da092c3414269896a2cb425a89fd05de09bc25a84b717a612ec5e181e50d622f6c211840f1bfe11f46f29545076e0ee410884ef003e0a041348d3e84df12d45cb84b5286609c45c084b917960cd4137831505622f742f586c905721da41a142b9896a12dc5e9863f09762f0c25587e10b262f6a158d43304de12d41388b810d560ac45ef87c9096a50cc1388b8104de0ac45ef86ab0d460ad62f08310856312d425b8bd302e612ec5e184b917963cf45b1922d1506047c0fb93550ee24a7459642718d56077c186832d0656084a137c1e5096a1ac4167826f05922f745b182d708ea2a0a137c1e5096a1ac416782d905922d8a134c2cd2999099ea658ad084c3321c5cd82e114dd096e5988497165508f69b08be484772e5424b8b9c842b334c5404213896a12dc0e6c1cb17be2f4c24d8ae28397072c574849715c1072e24c849d17b1070e0e1879319bd070e153828f1a9d06ee2058ae509322f520cdc1931ab5065e25a84b709762f045e1849915b9061605b81b682cf0b84a7d41278d824ad2076c2a72985031e06580cd1195021e077917680e7105ca874071841a08241729220804b0e046f8402180e6008404388c103de08ec480807104d20d5413083df018a0c4c106893b04aa094c1a087710ed21e443ac802504b6031c13292612096143424240c7923a06143fc8973131a202493c4025841a0094009823105d6226408a8910810f08ec010890100e201cc062893b06560cc40fd891d131a4e0c233896280ab0a9c7b74021847601cc1aa819b018a083412a8253018e0bbc01086890d961b3435f893711e6250c132833104e222bc15a82ff03763dfc7788f810a0a2492010c0c7018a066c12a859500e208ec134807306aa0984012801b0042004c02a88f31916099417780c5010e0cc43688271115e20e40f789330c7e03b2043c265128618e43ab892f010e03b40b3817312660eb450840ed83360304062831306760bec3ae87610ebe1d8c3a9874b0dd603b40e58697057103b64358820810f07f40fa881e80ab031c17780c50336094c12a859500e208ec134807301820d541308313067607eca08933f1b8e1dc43b4876b0eb2200c07681270666021c41a89090c7223dc0e188fb095e05cc0e6938500aa221c2ea85b4810f031406382ef06aa01cc134823b00e2066c12a831328221da43ac80ed024e0ccc3b687530b2a371c99f81fb04a60984132821504264c6c0cb81c312f620ec31c82fb010e0bac448807308e24bf44b741c382f60eb4247844107b5065e177801b0042119c1a54127818a0c4c19886d111524c6c41c88ba81db09a4062831328221dbc3fb87690eb21dc40cd859500e6371c0fd82ef04aa08ec0608355067606240b583330da203b441a883911f612bc31f81cd0fc20154443854326ed03b60b580c50626099409382fa818f03140cd82550b2a01c413480c700e60d5418980ed065a229436888b1121a1b34a0881971072245a0cbc76903360cec257816d117e1f84093c6330cf903b60cd8071047609a403980c1018a0c4c19d80ed1286242449181fb2822219c48d8771118e12bc0b681cd023a049c450846f12d503b61348073018a1afc076890d066606240e140ed80e208ec134807304c20f7c0c28867032e03b411e893302da22ba11ec23d11764a84238896e847b1afc0b681c3882a066c99f85950182031418992972ace499c0169058832f0314189819b11e623ec454941104de4cfa076c19b10ce0614038826900e60304062831301da24cc45784af03de126c38e848081db066c2ca80c5062650440768697117d03b6062831328221db43a9819b0b2a371c10a87690ee24cfc35f80c1032e072c25780ed057222ec41d92972ace494c933857304cd065e0fd86bf03361654060833b039a1f8408e81270c6e256c237889080e308ec13480c700e60314189819b06762624482859500e2065c48f818512ee12bc49f87f90d9a50444c88769117e1cfa0cbc0710476031c482898904d201cc1308265033603040628313127e07eca0881970ed2259c3ac931b05f625dc319928112a101c60cd80c71312165411d8905107e09a403980c1018a0c4c0e1893f0d9a504499f8dc70eda1dbc10a87530fee08f448f826502d60ae42f8841526ee4a5cab392671a4601c4154c6f11a0108f60c2886712ee05b44614087810e070c0cd820d04ca05bc11e82b920963c242f8850d006e463211dc269018e) (ReplayFast.packedGroup 6 0x122c25dc567077d12e6331857a896f155c6eb44b5904e16b49fc41c38a0a15541a8847d0b621f7426d87970dc6070a255c1e50cfa0cf41994181876a123a0aac18102fa00a2086c04702960554174810d0172068410a4487882220c2242c41309e912060e992a6884723fca0c441d81961092206ceb901a64362205c43726e910161808826821b00841748047021a02e21f0c1e5000e390a1dcc50f28bd0eae9dd82e723450dbe45b811314450dae0ef88d90685001e003890a86ab001c473434d800e22b21a5c0070b890d0e00393b08623001c2ae430d800e15fa17fc00728010bde0038da885e7001cab442e9800e52b2164c0070b810ae60039586856b001ca6042b1800e5632149c00722290a2600385c284d3001c9a9425d800e232210ac0072329084e003853283d3001c30d40eb800e03aa0f2c0070d71077e00381e881eb001c2e080f483af001c0d093b0832f001c485837e8147002400180a2800f001c34541658b4646920a1c8490e4d04f60b691f4821316c46914087801a4c22036c99905a22672003c007027612d403681650db501b6036813d042901b608480871ab204f40368395186e0e1c0eb4087800e04ec09e81090d4612d425c86b10425001e043844d0212050c09e806d000e140c01d8daf1ab1001e0a181090d62079409e80872a860844165806d0a062fc432c800708a6112c39d8c711ab235ac696834d28be1d142db877718d6358a0a1c13d010e0a6c6944087832e0a6c0cb8143027a1964003829d052a0a146318c951a9e36540ad8086832f04f40a18109186e35ec0cb8c7103be196412e82911a5909760848d7b02b60a8c0438d5283bf042412e80ff03be1154a198d2c832f04f40368503021209746ac945f0efe1c2c0cb800684bb04f4084844f0cb209741538d7a84bb04f4227821585361962109c44d2895065e08484b9096e064401a810503be038c0cb8d2c83bf042414382931af5075e3818d5e828704f40a1865900da042422781d7072a35620ebc29d027a050c32c844f08a201b41ca8dbe82cb04f408486a30d621144318414381fe075c0f28069021205940a18109027a550c0ddc211046d050e09e81090d4612d425c86b1289504f609e8289056904f611a825d089e04240ef813d0426317209ec2b502120974226844f046a077c10a85b1037612d40a184b903ae07940b284790c0e0ac462588050dea09a409e8cbd286a351c1e08c9d18d247b46614269856a16c425a825d0972075c0f2844f021208d40b284790c0e311ca1a889b185d04f60848143027a358ca1a8d470782342463891ed1acd08566bd826919bd06ee0ef823504ba113c22681090376084c32e8d7b027a337a109ccd9027a35d20efc25d089a1a8c355867d056a075c0f2844f021208d40b28441028612d40ef84b709761fb40d883cf07920854109865d1936281c706421584ba050c0ef844f03ae12d40f28109046a059425b87ed03620f241e782b509762a4c5548aa3080a085215ac1d703ca09742278109046a0594220844d15fa1aac35184b9097637346648d6b189e04f415a82b90cfa2a4c1b58a9c857309742278441199204246b58235189e04f40eb81e502ca050c0ef83d3079a06c46418dff0322034c4ca42b584ba113c2208cc9021235ac11a8c4f027a113471381d703ca05940a184b503be12dc32a865d0fda38841e981b08563097422686a30d5615bc33e844f15fa042425c84b7097611f45f98c0506d6357c6f1829f196d0a2612e844f089a04241448ca7053a337a144c1df04ba113c0eb814307a606c41e683c7089a2bf41448191054e378c6fd83e11c250a261538c94842709740a183c9079e113425a84b70976384c1098dfa84e346043d58c2c84bb4fac12e84511b7e042414e8d5884bb042412e8455286609c46538cdf05123282138d433021209c46bd82931a5909c6a19829f050e353a134c13d18c5097612e8cb102120a6c6ac425d84d20972137d55b08f109a631385130212079425a84b90d62143ca2f87790fd209bc14d828f1a5a1e242df86550cf635d44db82691a1109be31385130212079425a84b90d62329c1428ca10f1216fc32a867b19b226dc64e8269860209f41658479045e483a12ec10904ba329c14a8caa84bb0a6c1508d5284a30eac393423d85a62d6a11dc043022906ee631865d18b904261128109046601b2084c1bb089a042210ac47d1bc9042611d81bb096a12e435884bb0c5211e40b1828f0212085462085bf071e366c1be801906de09fa084c50304a22fc425c84bb070e517c1ca8777188a30cc399837d0b7e013c00c8108847714f469481ba842b0a3c69a421388fa281a0e1d59300121a3a0ddc2330376084c07f81c3054e050c1e784b50976282c70941c388aa50cc0e1421380da140c0dd82130cb2094c6ea844f1b01084e32c844f054637546df41cb8e624f9a0ddc06d0a0606ec16781d703be072c64a8007032203fc0d884411c4e038c1508213042a08ec1188c62847701d40004215896a12ec51c8a3528c228c2109c0370276041438395b083970a9c6d141bb837636fc63c82a7000d06ee03685031ba9066e4e189bb092e26f20cbd3f91ad505ce0fb84f08287050c35581730d461a0c25b84bb1cf21a0413484b50396065c0dd8451088610746618d891bca066c6ff41cb8286)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22e403349778fc24a2a4bac1db11e125ce456841312c525c605880ab12df22e490647bb81de0bda162c303058913ae1bd837d09ce4fba271c7bb09c613aa4b6c07518fd213e8ae81b522ae213a3bfc35b0efd25ae00c80cf114925a603a81fd23be5052328c3c50ca1259ea2d90b50cc242b24b2c2a3212d258ea6b94f513651eee84987bb1d3125860f0886a92bf042c0d08007005125760f789a692b7126c60749599bde52324abc5dd0bca13e24aac0b10156229a4a9c2e90171254675382a71cc5253e14e82851d29253681f8291212d15fe284857f041d252eaa98a948aef15dc107491b959a246a4a3d589128d2526452827e927f24fc821434d84160d324a3d34d06f62fd429a82ca8ad31f8416345658aca15a40f44945854641f24a1d0b5054e0a447c99161209124fe14890a6927b126c50d493b8b2a544249cc8a505010fe646783f8926f2bfc4e08417160524d6a698349290e305a499d4fd173924c618a8323170d246e48d8b7d063e2efa497c28f2099093e127828f054e4042486d3751219246648c8380925b2de418e8bb8925741441478f9c92532e0c5cc831917c5249615194e892470c446da4921a2160a4482f491f857a0c0c0ef491d85460a2c832435b86b62e741938ad086b70c841ad491b959a2b6248cc65306a906ae33a866f100906960d581a503bd20863578820922f137491849158502525417b48a581e62292489cf91051e411a488c5ad104d219ea5a85bf01ef03dc079886704f924365f7833285eb531417a490b85ba54ba2b3d4950571158e2b1856692134efc1de490582020512480c71f223123fe69b8a1691df070447748fd870a3eea17ac10105e923ee4cf8a85082e2a0a3dcc4dd0f71079e1f381e7266d23de3688680900b0cfc40248f5a1a63cec0c78fcc81d3020c07448f38a060002473c8cf07fd239628c83c72741235e3f088a691ab13bc69848c991920a841458f7c919341541478fa2907b12f441e483582b620d20b2c4fd02c922ce20a95648eb752643ad48938d8a22ca0c1c5c7112506060c18180918f103c92c48c3804200a2109c2110425178e15385e2918312c4983400b86a2002a0c5c335031522fe0fb8d1e8b9f1b142e748bb85420a8c7ca45b38b664842457ca3f27f12126424937c915b22b419188ae91632c7ca6e8b26915f0c9c56a48ad96020c845dc481b90362ee2454c2c5059608343f048a7a916235a3b0c761210508f611e82dd05a2297221cc52b0a5a11e445b8463087223c2452c0f703bd228683c907d070a41ea44ec89d06420c6c5bc489d95aa0c545644125824a2dfa04bc097048917fe2ff81e4913707dc44cc323153d22563f982a10039224e182827c912311e422293f291130c1417b487f8d521a0a43cc38b1da9180e23c860328f1084e0f1821290e7288c089886a90e30d54404486d91b6123a435c1d9013a22f2434c33f117a00a40ef80f7059904e609c81de90cf0cf40ef48658bc255e2431d51310c60e5c1c9909290c73a641c88ea290c3445c4309121072e3b4a430c38b071a3ba242ec3d906cd216e1e4939e90b3430c75b839521c9214e1bd837d09ba31ea427c06711b118161558604909b29bc5cd94651725212614d829d1fa5211e3f0929a9083003c1a146178d8a185a41fc5130ce20bca41ecc13093a125c57c464f8c96193c46f48218d4e208241dd0951d4a0e2484e4837a0762d848954835810e360a419c6970f1920be24e8ad2904315b43f0481f85724cc209cc0170271206e2e88bb69013001c1c04807803e033a402c7e103c920064008e51072a3cca095c12b00cd20067928f2b071e393a11ec23d14ed17fe6a185ff09f117be2f78bb68fff17b416a88068ff7276c16c89ee83f307e44ce47f99fbe3ecc1ca8e728fe71fcc7d88e7107123eea3f9c7f3072a0e1c73447f39cce0e3c7d447e18c0217f427c47dd8bda296a3edc1a90429159e2b381e48f272f5ca0a4679980246841ca8dd88273007c09c46738ce619e40f247918c4218b40f246b18d621e4475583851d511e461c68393216d1b6e79086db1e391dfe74b9079071241ea3b1ce4b1e260e2478a426784ce2e5a16bcb0f05ae29423b0c39120f11d7e5d68c39072a36323aecc532a7643541c390c68eb722dc5fa4757a8a64e6c76283871da51d46816875110363a023a8c38707123a123a7cb8f24651d0e3a18eb50e9e3aba3a1c74321920e3486a47438e861d3e1c583971d551d368418e97072e41f23a5c5f50c611c1e0a7815903bd007600e8707216d1d0e1c790c68e7f08440f1828905860c4427c47358da219fa392c467146d1c760ed81d303651c36353869d0c611c2e09c81de8e0f43241ca8eaa8e07421c1538f828db70e5472646b98a320f349d044f389e64362358d0c71d5e0e2485d46ab879e463a351c2a71e451a5e0a8815f03bd088e10982228d1f23640ef468b81de00a232cc05928dd18fe28185091e8d170e8ff8dce825f509c13e812f0b85186e462867c8bdf0b545ad436586ca12322ead39928da346a2e2cba305ae2daa2e1c775059614ac2a645c18cc6198489c45b79b924d5a2dac44f08823e322bfd1b111551576284850d1fc5156626c854f086611ec1df4543a3021eacac98009085d14ce9ba8c308a4b11c450544f78aaa467a279c2a71f3913c6144827e89b7) (ReplayFast.packedGroup 6 0x3e5c15390c4925b1e3c1cd492b882220f248dc91b082a24a651d8af515ae39ac581491b937226cc4ca8e6b138123e619e827a91b711e420d8e6e915b4fac85d489d95460072435c3871d1d050e0a1839107263baa25ac45508ca12d2420cfab1f9e0e54736481f81a61cf240ec46526211ede0e984ce8ebf069c4af464ba2ae4574033461780c2033a2ddc193032a3bea241c66f0cea0bca1b5c97900510cbe49582a105163de2184c95b183506ae101931e82f3080c0da9205012d03d605580e9816200a2073c17901ea080c12b8255036a05dc0db915708e603148ae847105da0cfc089836b08a21114134824b0462039c11982cf044a234407485870b061f841668a93065e549a074d15722ba080c13491e10ade23546368993059a17a434f84cf080603a449481ab29e22f920d5c5450b4e4d7430b40e98db627ec57680e91d5105e607a847108e60bb4125823101ce08cc12a80c504ae08940bc85870b061f840d5812506120dce8fb9330861311cc2328aa3065e0f0c20d886b06120df2197d27b140e083c151872f0f6e1df41dc814283570cfc239846508e20314a93801d09920f0c20d924f10d60df440f830882f311c446a93310f7211cc23281ab024a2a8c51f817907024fe4184c08708a906ae19f9527003a1324265842108c20fbc0bc8307057e06aa0bec2bd057e0c1c44081de82f319e48ac8482823b11cc23882ec81d300b47fb9019209a42e485e805101d103d6118824b04aa095c07a8233023a549c741927b0c52281c107872f0dea1df41dc83730546050e7638397221d047607a82eb05ce08cc07382310496095412b82cf0806109c21283c307be050c3148467023a06e422a8a170b76458208ec11d01fe061422a8125147e0c2c184864b02fa10fa08ec989023a28fc0bc88ad12c61fb440592dc823b24b43af880b09ea0cbc96e811c8ebf29f418a832314d9050e36d862915da406485c927b140e050c1074125958a2b3c09245bb810e13a41c08aa286e7394c97a90fc81eb08cc2dd80f501ce08c412a824b0ade0dcc3af933123ee0bb44c08233059e549c4568963082607f444e475f84aa16ec119837305da260407a80e70462549c4568963082620721b9c5bb0b0e039c11282e506e61e248ac847886e7039c36b82e5044a0cfc15585bb01ea08c412a80c50496095c23c91591be23a0c93d8a07041e1c9c397873323021df48d3875f14160f7c1b98b61002a0a241f98fff1d7a4fdc87c475fa1fe40049fb8ebe8b7b1df468545bb81ce2354998823301ea210209bc479088a0dd423140f581ce1b5c21385830b0e0954062842501ea0bb43f08225046604dc2cd853b06e611e209bc0c5002a04dc23c4483810e0e0209bc33f22b204dc1f6828881eb109407386d7084e100c11882550496095c2b782cf1302120c11989170b3603d4456896303fa05742348161113a115419e8a3f159903d62cd80c5003a1d7c0a9815d08d205841bb83ef009a11540ef88db01e9120e12a84271302092c06282e501ce1b5c1188233002a23e42e585bd0b7647dc0d588ad16f6246c2418962835700743af81aa9303043c0c248f982ba263422a486b888a12d402689610599213ea2e86c10d963072065c0cb11f11f264278113036d06ae188924f03c9039e07384710b12109c12a80e70bc21f2432386411c3a06aa3ddcad106362dda073c23104aa031407387bb0cea21ac97981d50466263c6f8486b84aa03143dd867501ce162411882331be2263c5d68e1d1301213608788e88f77039c1258255044a213497984730da6150410b81cf03a2075490382ed059a209c3dd8454909b08cc0738589108308c412a8e1d2a4e207615187b7a26e440c1ca8ede835713cc215898a81cf16042c4858504aa031407385dd084e11cc17681ab119e10823a2c315158d085e350881c81cf1624118825504662b2426584c908ca1a0435486ad0c8e19142108acd08aa1eec564825704aa08c411984cb0992119434086a90d5a19142c4847308422b3422a82ed0c8e296c2a0824b0ade088407383eb108231b2073c42105da100c06282cf044a14ec166836907de21ac01582170f6e436c51a87450a1e039c8d347b796f62e142a28cf90b4e1fd43db884d0b5226c2566c44501ea0fbc44a4221818a06dc8ae915702264da4110836a95931624213489d96f6227427a95110b2a2c4418d8aac8a831a7c2a04aa9862a2e02470cb6f16ea17cc605421384262382551c2a313052a7e2ca928c9317262ca634a9d8d8a2112549c4c9249e36ca52dc0c50b0a23143404a35a09a0a448624a17a62e4584509c5c726a10c1e0ef8307127122f645e82cc9423063c7a14a078a1e1434281910e940b22dc0c3802908c601840ef4745a19e41543a290c093f73acc85f839521bd26ee8cb8bee925b24b419183151711047608e89d6933305ec247485f8786217a4c9c1b7240a10aa3a3c6cb0e8d085e4c48216932309f4a4a834a931f1774337835511c126360dc8e1693170a8ca64498985460a2c83949258d4e1abc35985fe81ef03dc13f44f3924a13ca4c3c10f2419261659382e1148925c618c950e835f043c4b881ae930750c4a9990f5071e443a4c0cc49072a38124bfc4510d0925f62ab8555203525ee01e80331cc9065e00381df032e032c01445ef8bde0b4416f8b7292f3)) (q (ReplayFast.packedGroup 6 0x36606c845912b9041e08391aa82eb17840ba81b388a223a20bac05d015602c4289854d066208d42ec8451281205d40d945d983a6080421c4113866203142c28581022619d433785d9278252e4179852b1102075465645d98bb2237a089c6110162044c4744611866201742c48e1d173e039c21389448aef1b24308417583b605d447842218a1215da02ec05d044223a22a0c9e716362e6c5cc88ed14dd088697585410042106c110805d09961b4c39b95050662506c05881b30d06240c0ed88d90c8610041bb89568e6f08848df454180ba4bac19881850841130646882ec860f19f460086430c82237a110c05d0981085ea03841b285106d6a9a91a680bb017412b833112fd0176198897f109a4bac19885890b02132c0da91570da6017411084510a82085c52d830700be2dfc2104307818a1f241bb8420844306d40bb8bb280bb044c2c492eb089e0cc426581b502ea05dc0ee915722ba4d0460280c50da62b1c5bb84512b5e017452d8641060e1cdc110801d16a22d542714b51862a2d4416884e2980b0cc422780e712fd3006386867c97e700dc9d792c697e3340496b89b697db164c2ca8b3482fb05f407b4b0583724dd4993410986a604224a0c41517b516a658285a8824f1b044a0812697bb1f440e492549283072499a48ed8182165447647a38f4625025edc1f500ea1b2417186f9aafe499a1f2c0c3105a0f9437c4bd98b2a470c06491cc8483155c1204bd784aa0f725e3c2dd1115243e48791e890eb542c43a4bada7d62eb25e1d3eb212121fe350887e961f4e4c587434b83ca0afc1a54bc180b2033a5dfc04b2b292ec64b08bb09773113c1ed4bb3818a23d2160c5952941088e0f282c104452ec641082cc8d471a8c77a4ba58d2a51025cfc51506cd2e56572841115c52e4e5f683668a6314c48e44b8f971e0e5c1c58ece971f44741c68ee290f32e3c1cb8878971f448c1c68eea917f3b7c89b838f22311d9e36688be87331514a8c87670731214e2328852970f2e1c1ed4b898a46086a5c3c839097619f2554c4f515512e162848dd28cff191c369867e97070d541c04b8189d2513c9b44b7f88022dae04c8b6b11011cd6323873496fb039c2c185892a812dee2a2861481db03b483b828f1fc52de628791e496ef0824032802896eb0eb41fe4b6f85de12fa5b5c48b07792d9606288c511ed2d8e4928462929322944a44b5b85a20b7c5ba4949929252542784b5789c60a744c14b2b88d239ba44bd375112d2c3e51b8236960f419c148911e960b151467c4a359dd60a9c738482597622b620fcc82503f125764128a3503ea27ba499c1ed12b924c64988932946b20940fc8a76923b27b44f7849713e920be4178bb28fbb17ac3ee48f9923a28d20fcc1fd03f1201e92086eb13ed13c647c84f0822b068c08a46b58502201c35a4b019ae228c252cca5914e12a4e77382911d2128665808976827342041459044812f455c5494093848a025c0498138925724ac50c4b018e7e211a4add053050a420248dc95b052a246a57ecae1159e453c19e828895f702544734af99f463d747328ef50a06207a576c0e715d311342d242138bba19bc33a821286e70dcc0924965852a2592566c7030856453a2e2cacd0b89075e0ee81d695c34d1c38148898d3a2222056c0ad2695213e25e884e95bb0f0c95c44db8132136a345c20d0d1510e62768438910f1a44443412f8b7e04ba439c1e110e52b6e2969530907f19dc41f473f841a1cfa0ebc1cf03ad096e18a825a91db105447649038122240a460c33911812226354888886130c2457f8b07092e2bea569c703187a453a567c70322c2453a566c2e316ad0b5e16b8b26959329f40ca81931de52b1e46c81b4958b003c6874a93952623d6089810b00510c26184849d093230521acc35911e929f67c1908103223c42536c0b5009906ee03481ba92370a748714703923622ec38149258d3e249251fc257089e23a2516c177036925164a2829d25a525164a292d2938707f4a41495ba2aa420248dc29b052a0a747d3488f9e623d0c1c78e548fc3087c16545a581ce09542d2888f0b4a095412b80e70a3246dc0db45a58b4a11c42d2847314fa08cc4ad858301ce0f341e385a50496095412b80210a3208c41b1846505da08943f08961059a246c4e184f292371624010812512c609dc13a89fb09e610542048a2d1235270e4e1891a945b0c845d049c3a43a0e5c9ad495b8b4a09540738519236e4e841b3800d04661194238847312b6162c3dc838105da270c201835b0e85270e279898914da385a4adc5a501ce14641b38011236e09543698681042e1ab432382f71c2d24deaa582ec9257270c4fa89ad055e28b2447c44f0309169612b85a504aa29f40db45a581ce28fc12a825714fa2b1470e83c70b12385c4b98aa3046208cc447892b0b4a2b1c2e8893708ea1fb427d921d093601d450d493792b624da563d0e7072e3ae22d2c92b0b4a304a447c88f02fe465a562c0e704aa28fc53e84f295473e8415390e2952705dc04e4a7d889e039a536c33f057e0c42206c40d1e4528fe1e68426940f39241538e5a93f7032c46783fc936337646f48397234116ee01d80371df50d662dd8358931f031c1ff46d58daa4a124c6cb2925a22e924c5c1a9034608524c4c4c90dad23f61c888fc92f30afc18281e492bf) (ReplayFast.packedGroup 6 0x233c3ce87990b5e1cc4371843300061574107441980fa08d41c68e7487773f4c03e82351cea14542a6852d071a3ef21d4c23300f9026e04d83a91fa611cc70e43a981a2026a122d1911fc5026e04d84271c3a3f4a105c5a50e05026e03e851506ce003411a8e7519b6026c7f1820b1f7a0e347e984c908e20bcc9e094850d4e1ee408986470ce61d147d3409b80fa14541b3800d01363ef4105c52d2485026e284807d0a2a0d9c008800f001a4e7c78282351cea336c1c68fd308ca132426584711fba0bcc2a68beb0a5e4d5c27b8f570e4e3f2439983bd09160eec38f83eb05561c2a03eccdb1fc214a473a80450a0601f478286e71fc6026c1e786ab0042109c21084df088211cc2658fdd1fb238643c68b67276a0854065805b034a09a48ad8fa7048a3f243318f6d01ab11f43d840d188e6109a04dc4411fa6026c7e480d11fba3f6423e85291cea01147f0838b1f7a017c06a848f10da12340ed94990d522dd206acfd31fc20e2c7de807d1e0a1b9c7f185a30a5239d402292cb143a11cc2098c0c81a301f478286e71fc6026c7e48fe10b4614a473a804500420e2c7de805f088221b47ee8fd908fa2f5204dcfe100fa3c142948e75008a0f2446c84e507163ef402f8b9311ba11a470c407d80fa3f8c7ee809b1f923f8428182551f4e06545f9407d80fa3f4c04d8fc9006e3f842818dc92815026e2948e7511ca3f8c7ee8fe100fa3f4c2d185291cea00dc022935707162e9c393872f0e563ef42ab85530aa21ccc3d586f50f521fa402f8f6d0af6082c04d865b0052037c26c84d708823f642ac843108660f7c22b849b092e11fc20c8a37014e034406a8f57000a230410d407d8a5239d47f08503008a1ae47f193570e4e1ccc8c083a916fe3f247de83c12742137426f84e108420fa42138cdb08ca11c42648473099601f411382151eae2dac302871e875314a473a86b91fc64d5c39391811fc2140c1d444f7810a4d5c27b855517e6126c5c245299fc215947f185291a221c9c8c08397071e3f4c7de9589171a092c1ef8fc916c23db22b2cfe109fa192478280691a221c9c8c083971fa62dfc2b246499fc219245a8c2530e05192611285288a8737443ce45299eae014429180310a062d44201940b0c921c9c3999181043614a45bb8f05072a3ed45c686e71f923f8c2208fdd1fb2228c23e8aeb0a852dde294803128161c9c8c08b510a062ddc7f18b7f072a3ed25bfcb8d1f920ea62aa808517e62e141d4849b1fb92dde018940b0e5e1bd45a883951f6a3f74aca800f0a320f3412a8fa706da3f249d18c6d2b66109a5a8c3971fa52b1e142810694b728044cf89e71cd627e251fd1411e9206447f0473f83b6074c0d84625a3461cfc9a643ab8a2e019429c838108be4ef41048625062213e42df83aa930b22dc5b1497f8d522fbc761483d907a306249ec49d127925de2278bac8443155c1104967a7a238e24b0c967210e420432e908492a7308c0db812491e313e4437c21f12ed120e28b84828acb39d4294c38f1f790d362b2834d07da14a20becea705223a220aac0c5114a0a040be8155257d05f6144817c905f00dc6e74821806e4e749ab47e3a84e1c0a3edc155240d1eee41794e689e31a7c15f84f08e8b1eec19087448e1b237c3864159813e4b6a0a7c159029e254a32bc96110420b2a2dec52d087b144c6d24107820e41bc2de9075087a0e5c74a443d8b7a41d4083906f07220e2c832906b008a4b2c0ad8163087a3e022f8c255229d16f611a8e95020e41bc2de839320c916f62278f81046610f614d904a820f10f4397877d020e0ee48324107820e41ac5c6906d087a1c9c3ed8f0f079e092480885b9a302045621083df16c1041e3ed8f0f22de41d4083838f1d29041e4378fef087a1c9c399871f069e1f6c787916f20ea148c1e785bd20ee142439587e9230235346a49073020e41b42aa868723521f6432b86bf0b3e17c43f184210b720f7c4514107879e4e8426f80210092045408347db887a1cbc37a8037089e3e0483981911a0240441238e168b7b10f439385bd0d723a541e6824b2022460412b8f0f08422efc1ef8f810fb641ac5c68b6120d91f6e4378fef00a200c41a786f301c61f6a2dec5bd04ae3c3a2ded065087a16f4397443d887a3c3c9ab907727ce41945df82551c2d10f621e907522de4f9c832443d8a06352c9f38d1128164b1ca2690651d2a00ac7878f81079e04340eb807c820f024446e91c116ce376c21e88b9020d21be113886f1d2923a6177938c90df08a483a886f071e41aa437c86f146d1f6e2209070822b08c408a41d7810e016400681d7034e085208ac079209600640068d4b229e0a6c7c08087022a1f6a46cc3c9231d234604c88328f93155c2aa90348bff17fc5c142b38c720c7c71541b383661f2405880b70e6e1844089805d084e218c96582b28f931cdc08987c90662420c22882a11f21220670e842721451f2610991be8e6f084c19886850bc206cc05b82608ceb261416f82dd14a106ce198821303661a122c2c95522ba0b2a2c0d25f23e5084e02e8589084e095c474824b25c2084c113878d00ba162470e861101ce16042c28331018a010c46b93172295084e19880c50226162430880e7046e017470e842704262512308ca3f089a46fa2ecc315237105d612492e082270cc408981750d09))) (q (q (ReplayFast.packedGroup 6 0x234608e88d08bff04742ff434b823a0d2a4b3c11d1705247e08e891e844704741114949823a252249cc11d12f1248e08e899081270474049465b823a196a48cc11d1409065e08e8196922b047448c4909823a248a474c11d1271229608e88a491b3047448a41a5823a06922b1c11d0ac5159e08e856690e30474438483f823a20fa404c11d10111c1e08e87068d2f047434b43e1823a0f82003c11d000d0d5608e8354868704741a1430d823a0c3217fc11d05fd0bde08e82f685e7047417942e9823a0ba2164c11d05910ae608e82b8856b047415a4293823a0a4a144c11d0511097608e825c842b047410a41e9823a07a2075c11d01d5079608e81e483bf04740ef419d893a07cc8ee91d3033922ae9f58f8491130a1414d8f7d1ee60e1c7ba482f8fe60a6c271476b850a0a6c7be473d823a245400f896a8e2714246d646ef83c2515a35bc1f5256d1acea8d854508222e920f7c1ef03e2279a356c2d114ad1a3e16e8b5481d3080c90c92df01d206da31bc11d04021a3a275c415080e27da0f6c6f30551028e1f384ea80ef195447440058d4a3e8c9f58f97000a216c7cd93eb1f2e1a947d18fa109563e9411a8e6500621424107872b0fd21acc34340058d4a3e8c77a863709563e949ab872f0dea12ac7d286ad1f3a47b47ae91ad000a142401b8dc91f36034c05192e70e561fa439687f10dde1c9c3d593eb1f2e1a947d1851500ee0e340f68f990a5a48542d7844d08823e8400d8f9f189622ac21886c5053a527a356cfa127d63e5c39587e90e5e1f142558fa509ee3e6c1e08427097a1ab400d865d1a72127c7188f5c8d4b4fac7cb84ab1f4a1a947328fa10d6e3e7439e8ef509ee1c4a39ec6b71f3a3e843528e65006212ac7d2850927d63e5c1e7940b0e561fa49bd801b0cba1a1c389cf9b171a0e3c7cc46b78d4a0e5c73246b38cba19fa352d3eb1f2e1a947ce86ad07163e643d481630e051ab69f5844d1f2d1a9635293eb1f2e12ac7d283cf07823bd47cd84f71f411a969f58f972742146c00d8231053a3e0a33fc44d003512ae2558fa30cfe39941258f5d04ae1a943568af91f391ab67d18e651a221c9c8c083cd08420f7c1c78f99171a2d847cd46a5872a3e5a33fc4ab1f46140c12b8ef504963d7401b820f0e4e1cbc8c086f50cfe1ae44728f9d1f3620bc2048b608cff095c77a803709563e8c281820f0e5e1df49598f96895708d444484ab1f2d18de11a8e64895739941c48f990a5a4f04313862f0e050cfe0258c3c867b126c31b876b1006480a162c0370a122fc20f1c1d9058907760fa871326590756196867e823b2eb4226811d067e0cf4570844f0d5a1adc35281d503ba1acc12a8253036212aa08ec11d089a2eb208ec11d0e7a078c1188c5e83c723640f18e4491b32dd45d6824b0dce56546928c91103e383a0f1cafb1c7e34443938031072e078c64888d909ee38ca46ccafb1c7e383c5d68df7171a0e3c6ef41e383c601445d689770036092469288d9088237dc711835101124dc239ecb75023a2bec484823118aa00c439e8e3912ce083c39587e916ea2bec8bd8e288e7b2bec5d6824b0dce2c0468e873d19112c0657d8bad0dce565464480d31c092426118890912ee2dda484c909023a2eb41cb838f054e0a445c0959512ee32cc66a8b8d16012e0665f93b91a752c065808c6496ff31d46cf490992ee24241538cca96ef0a9c612490991b22eb4373897716ee0a9c66a48d9975a1ab40ee809111b20f2426f890896ef25dc0f1852316fe2ddc1538cb896ef070c5bb4b7f88822eb25bbc977054e33125bacafb0a064f1208ecb75067e04725bacbad06c62eb40258e1d084e383c1538cbe95f708cc57d4b01999613dc65c4afb975a11344bb8afb05362c025b5c471084d2c061538d7695f7328c564c29d0035296612a8427117e55042388bea8b8b171452c8a908c931924a628b0094fb01e403d8028943b155c5c2450f8a1e00fc1078a118e5e1df48d949c3816e0f724aec2a705223bcc8b08f0892971b34a4b4935a3e20412499c38f1e6d249686f91410cbe44fa420c8410326064479048419422437a2a9c841206e21041cb855291bb0bc425b48c18aaa3d8a3d1c7a328d522fe2888589236e2226226887984661c0a3c8c2e703061e42188c4f9118a0c44341410d821a075c99147db818a1f6a27bc50909ed075e4bb81d6908b07645c0410d92ee0432415c6d3107113c635784f08f53011496541f992ba12f40fc475f83e624ca385c6ad11111aae0ff89c285eb0c9c17a4673a37624d2097c513025d196e023875e876f0ef457d83b68c9307b40f781f11339181643c88be8acb454c27c821f04fd063e5648a7d1e2e063c7c7455d924a17d423c45598402241a2a9ce710722399a294c031007639b2245c5a3105503660fe92ab01b110662a2884487770eec36686c317c50eee5cc86bf17390ea6209938b08b109169f5908c80fb0a9c887401b80364fac7da401b8136006c1e08fc91fba0f347f1807d22de3c142ae84f680373f4c03e82351cea026c00d83c91e0a034c7ee83c70aba1cf40008f6d032a091c7d3401b80fa0eec7e984191f7a2b6c1ef83a9046a39d47e4801b1e0a00b4069824508ff0954381401b9fa60eec7e4807d0a2a10647de8adb07be14b43738fe31fba11042338fd92726252c23e88a30036) (ReplayFast.packedGroup 6 0x5340ab82e88067023c04d80dd006610d410a84d3036a0934202836d013619440d682a31b21134e06e808f006610d410a840506da026c717863b1bd619440d686e0849b026c28591a70ef61f0c3bb918106da12bc25681b5093e37cc330919b1b220934690421581ba023c019809b054e0db404d8ccd036a335a06ec09b06da36dc6d595a31b3a00e463b840501ba19440d695bc81bb466404d408f8042101401c836d0136134c63b8db71b5630fc32e95a31b3a0f146ed9199095e12b40c481a1034e128c10a87bf23021eac0478d6d01ba369a269c4d3004210141b686671c5e31443828ccd007e18ec6f580910ca206840d3810b04b9199e04d82a709a60db404d803f036a335c62d8d8302b6075a269c03f086906d628581b4886b026c285803906da323c64281b5836a10d2047c091011e134a31dd43d2b4912563bd83b8807300e4202c09b06da199c38c84950c7a10d43e187eb054634e4148889f0cd6101436f4495983e1c6201cc09b0c76141424a8039247a469c3bd87c3086a385424a809b0c7600e428291a70ef61f0c21a877722fe0a8c1488d8b1a82209c20282ef19ca346224ac95d0882234431d809b092a379c6b687af0f8210d46f5449592ba18ec04d84b1095a0f045c68979092a25dc5e595c308d2119c6e5881719ea262c70d8515132314bc2a6498b896612c4290838f06e23134027944492ef11941b6882b0c76026c1e084b117a219744c54495878212541e0846512ed262eadc8e1492f31e1c37187c31ada10d470a4977895e12b45e9495d8c76026c4ae8da7183e36aa4aecdab086a1f0c3f582a31a720a446bf8d0d080a34ca468c09b0c7612cc9fd87990f8610d46d584b327f61e643e184350dc635b470a82a70892333240bc4b309624f2a31dc36d0c7636dc1b6844f19ae1c16153809a8c77026c1b6863b1c3e35b4371877b231118ee1b68e2f06da026c25784ad23121dec3e184a10322111466b44d39a1a466c6ce436d84ae026c31d825504ae026c26987050a320d9c8db802b06da0a8c639436d81361b8404d93fd096612bc04283a50f3a1bdc1b682a70955134e12a809b09a61c16073825505460a746a844d381361c1428c8367001e31b421395b309a518ee12a863b0e0b0a8c44f463b84aa0f0c1e68b7d0c7631cc14a8c6e8c7718ecade46e18546362a31dd1890eee4604151917d1b09026e04d8e472b4218ec693809b0496391a31dc08312ba37e44688c610dc236f431d83891bc118ee4688c610136391c31d8add07ce005c40b83951c811b864ae8df911a23184016809b1c8e18ec5df8b8d003637841a780530e0a569c07186e092bb25746de809b1c8e18ec5df801b11a23184016917d0f3a092c37b8d271a02064471a495da2fa1e74398919c91a3234402f82311b0635e414d801a91a3567c6f0809b1c8e18ec35c83871b790e8e978879c83cf0f140f3409b813650b46de409b813600c428483a319263a1c31d916f1c8246041c78de1171a56946fc43a38c760e8c72081cb1bf20f049db801b26ae1c9c3d595a70e0b110471243a3813618ec2598d110e4e46041c793fb1bc22e346fc409b98c20e8c04d8c930c761c146de83c11c6a13dc6fc47058136324c508809b26ae324a1d1cc612b3e318404d8c93074636f49ab863b0e4e46048be8df9070e37840f38543812a23421d1c09b192600dc284863b21e239041d18df9171a37842a182271a05150e29084b30962015c107870506e10e8e04d8c93039712cc2a193fa8137072c6de863b079e043404d82a12b31072e31d81cb1bf202441e281e712ba37820e5c4b3095e15541d181cb0f39257625984b1070e39041178d0300ae149c1b881cb0f151bee26883c52742043426f91c10766109a0a0c0750d6e1bec0a0492984aa06da46bc3ef0ecd2316773838f223d22ce0fd955e8f6f008403d80790c6d1e4601083ef00be18da3b3c00706f9051e03a81f50f9e1f44388916b028e072435b461b8a1249cc107453b8c8619c496a441986fa0dec00c942726d1088e10f821d118a088a1ccd2d90a760c42099c44d08e604ca19fc41b0f6e239a02ac05500360886147810680ab0a4402a4183854e3f7a099c5890042060c1b1921b0da619f432383610c3633b4321821f0f2208cc369802106c20d8c90d8ced0cfa190c323861b08e2087c3c882cf0d0a01743198313107219541ae853b06d21ea412382530266098c19f914908ca10643b388b304420e6451e8545146908861108a3a916719240808a3511662c0c8d78af4916715144e08ad915ee047c0ee47679ce6397c50e8e48844308840808928844339cc1108e5e8833106446b839900ea040445981bd0ece1da408f87591286278a459c9f313d6151454e4399916606f4522899d14f6165420a839891671da43b787590fee250c5218a6b1166266a4a1c16b05f5235e46b892994f22a8453493ad0379235e03a81011452535450a817313e110664948649083228f45178995146215142ca84150045106603a89c129aa10644dc413397624da48ac88bd02660ec41be479191ae0b1c00f82f68307553c36985890cfa060c3208253048e195423882ed16be250c3c8844f143a093a3c8c95d1e35047608e8790862304741884155823a05521a6c11d069920ce08e883289070474241414f823a053a4b5c11d1315)) (q (ReplayFast.packedGroup 6 0x63c1af4405a69a087c31243f785c22e8a1f2d1310cbe44ca1bcc21325b10b5e16b8a4127490db608f81f500ea0f921afc37915a20d7c36489b503f60d243b6880d06da2b7c42b8ae486f32b4416f835e86db0d7c568837905c60db4519437986be0de45718ad1172a55221bccad106be11b4519837915c90d7e56883f715ca26d445a936500e60c4c1af874487cb10241f243f795c62b9c57289b508ee28cc568846b15be047c1c3c2dd03b90de64a089b486db11bc16f8ae686bf1bf4557434d83f64f8a090d3b300b604821a5c6c70751023e023808f12b10b0e32e866321890ae60189522856302c4026424184e21bc49d3419b8482066a133cf03054e3d2a120c93d14421264513422f854e3f1a106c46307de1bba090c059034903ce1f58bc081bb0a6c56440d186f211e2004c2b901a20b9433b832d0ce203441a5867b0b7e0a0415c82bf0c5230842268009003200cc119823101ba37c41aa924281bb0a040798019040e1d3c45283f70d6903462df832d0502034470c867b01a2113400482410bc2098441f886281a3034433d844d04a6002412385bf065a090425f944f0cee19c4090869722920374289862705e5037632a8e1d045e1c4c74140d18cf6113412980090b7e0cb4140824101e612fc15c8677041a074c26780d104ce053430086551c3a16ec4ab854f01b9099e0e986af2a9a0b2a068c6770012074c26785bf065a0a040798019003e083406886af019e0fdc2ef874e81a319ec01986490cee00240e984cf089a0cb41209305057219c42e582b1029a09842f48bc30a024f5c1334009848e19ec2df832d050209049828033057219dc338820d01a20c1c4528e371c320d340a6834b0ada0b0c3008009046d0d361f8873c81a319ec12080d0860f132c10342418bca16fc129844d07b608343388677057209041ee832d084a132c39e42b9865a4e42126ca3d05be28c2120c8cf075e2012019c331006508be852829b1fa100ce34d80b7006505d68b6957a806705d401940d98aa60a84a934033897e1c7404f887f0bc201742df8263041a172c140827d11d24c140088019006607ac3088737045e240c35d8e1d00ba036427a86730ee21da437f875904824a644f285d91435090659e85d91625036602e80d9176e2c8c1608bb481b32c6c4f380c101b108be21383fd1c5a22b45548b9b290e2e444f38b1b172e032406c4097818a025a109c257109a084a116c53728121c743db4003800646120f4c0030cc9079e0018c108317000c0c541cb80064c020dac0030e41055e00186e8829b19dc33881e481bb186c9f58fb30536425204dc2010362288c0ed87b72425023636883068083016c9914033825a18da004c513057213e2001c009000616f40194003800600cc02080030012184c06e916f1b3200cc1dc87770f56569c0da4009801200cc0a6809b1b621144657808d1b4e569c97887b2829b00cc228814d19a2055c2218e1a82af569c3718494829b0e54004c033029a00241188451184e0ee43bb87ab2b4e110c6264009829a000c06e8033095e002461a86991aba017c0f3808b1b0635840f48ca507a2110c6b98d692876569a004c00900660a6c0e540098012055c14d87de80130534001803300120a6c0dac451196901062218dca80130374045803300be07a46c184430536037401080410012331a0a6c00301ba00cc116844d1b32017c0a68d8302c606d4657422d8066113461f422b811607a6010814d008207a20f3c09103cd07a645c91b508e61e4420f414d80be2d9a01ec0211195002600180dd096612bc25883c507721ddc8c087ab085e002406f83a50052017c6e04039807219ec01e80c5119900e65fc87b9007100f6241866f03d100e64668513278200e427c40038066110c01e809b0006037425784ad1b4e0e1c1c48e1b189a05341178e1f19ea205c3c387850f861e5cad28de7078a376c0c484a11c29023622180328117022c0468832807b00cc00184430c79000e04d80030066090400195a70f5a1e0c40b8ce9007a08b40dac29b1aad00f640b8ce91b620e3c1138c3e8007000c3bb87810f56569c0da4003895e12c401e842f085a000c26a91a683971144613403d8f5a1e0c01e81b5870e205c01981b5039608bc2288c98839733449e38cfa836b0e240ab8c26807b1eb43c18817071200cc1c3803d18ae30ac2898627132100f61c387ad0f06205c01e86ed045e1c6a01ec03d070e1eb43c18817036a33ec115829b1add06d640b822f029a0d7c67e414d8066189c06e93c107a2120c3dc40dda7d6026c06e80330eaa36ac1268db10a2608a4674814d1b3a45f43ce87950dee1e0c40b8d990a5a15341a68037039634346db92f52b6905366d5814d036a09546db41b5836a08a4674852d1b32205c6e8878a836b10f4019414d8eaa00cc0628d7f029a36dc0da8dd10f8d053628983c30ac205349d18623104619bc149424d81ba09343968be6849b1b8c019845108861934657424188a232ba0e5c1cb1b3908560bd87b480ef020c4db8d0100ee09020dac4af095a065433184a482af1144019414d8ac2120c6da40dd81364fac63b409b889a00ca01cc55f03d100ce01c803301ba1c1463340338066110406e836d013612bc256870519ae331c6668d6d0cba568c3d78cbb0f8213440c484a281bb113c019408f8172) (q (ReplayFast.packedGroup 6 0x3c8a072cb8d21a1028615082a300350216227844100161134042913d054e3f5a042c44f0016113407280a1077a12cc13384a3030609c41ef83b3045e021423e83a307490ece00584b084e3002c429851b1c5a12ba050c44f00161134133844d00161104072844f08ae13748a4846908ca128c206822f010a11f420f801b0766038c0c8899904e22a0437880750141107e23e80850b620a9c21687af0f2e0e941ef8e2d083e3f42117c22f22591036226800b089e137425984a3171a10348a28397227110361538fdf072e3f421d9cf4b003609060c8835e81cb002c2269143089e0a9c7ed400b89ba0394129800a83e711342278702801711341d98441089e03940f9851b07be090419c830100150d96151800480172e3400d800b05424342005c03b01c601242aa847d11461e64371842f08ae2e4c027800b01120a84124902486730c0400d82a121c50c0615182a700090906120801b05424372120c2a705463e7a0f9c25309e50396259844f0766113426980e51a0a07cc79f82a71df507ce0f9865d054e3f3c1518b850d4a155c1238f6483e70d4c8a4801b226e3b7c19c80e30322344481c824111e60a84393872f224a10346f483650ad60c0403586d881cb134c227914909660ecc2268b8d0a360f7c28581f301ca006c071819106be06dc120819122563b64688872f0dea3404123903481cb0da4282865d01ca0a9c7e282a3170a1a942ab82471ec507ce0f98f391cb63d241d188a283e715bc31f836901ca0a9c28040e58cba16c42aa847d11461e648c087f10dc61f0c3f38c4b086610b424f84a70aea17ac07281f308b5142e2858eff054e3d12285c50b1dce44a48a083a327f5142e9ab872723024fec26f44d3889e110422684d3089a110422783b30a16147c5c69127054e3f0228fcfcb054e44ba285c44d0882113c27b850a8a37214c20f450b9e820a9c77e45019df62e3477c44df9a0a0a9c5c68fc287670ecc70e44dd8f5211a41ded3a109ba4eaa1d9c465096611c423983b3089e11343d483bd146a137c78082a71e91137e0698a5a877b168c27343b384a6463c26f8049089e100c70e846510a62e4c00b80cd27660ecc10183bd099e1a841fe44e788ca11cc2388bcd17322a147358be089ab094c34244d39faa0a9c89d44b38a2a14b45cf854d001a119c9c944b1889a2e34257844f09460e5c0c1c183228912be2269139089e12961538fd0894739cc1538eec892b213c2634035853a2b1a017c035005e3932214d0d70cba434a1f9c64f06190d9637a8709032224d219cc56f06ca0bbc19c436581fe155c284803709e6513430d872f0caa1bd49c68d0086732fa489c433786720cd419b8b4e869f1f7453085f315350a0e06080db248a4b42139c325109508ae2268052838714245f9405380a604861538044822b00d40c8824080a71c0c0298ea7008a42bc01d86b9216a094c1238f1b202e064467040538e06011401790af022a42cc8b78f1b0322014c85093a70de246043d584412156038c6164053a15e45bc78d8191005e2e3484f844100a642ac0718b8d213e0d3c8b78f1b03da091c80b4115a15e01142818115071e427a08acb8d2142094c78d819117e5011645581211de63e3c0228f8b022a3e4c27b8f89078201147c581151f2604847798f8f09ee3e245c68f8703863e4424a838f1cc5070e0228f8b022a3e4c0908ef31f1e13dc7c48b8d1f0e0d3c9ab87270e6614241148b9f1e9a0044293871f03863d6c618940708824dd20e1c2ab22fe155c67287d905de09cc2d782831edd04560908ef3008a3e2c12583cd1eb604547c8822b1f12070c963850d003600e601c85dd11a908ae28c93a304aa22fa0e1c5b90e4d04560228f8b1eb6128c73183cd1a221c9c8c081c3022a3e220e1c4a31cc601147c58b8d071e3e1a090c8ab008a3e2c8b78f91079e4dec373801b08820482022c1c31f0a08ac77983651f12216c022436583863e142da81c31f0a19fc7c7847d08520e7c0e18f85008a14541158ef30b964e7c3738f930cba0fcc01083650a9a02342388af087e708ac77981c31f0a147c257404584563bcc12b81c31f0a011428d822b16a23bca022c22b1de6070c7c2918f03863e142018f911f2608ac77983c91f1209247ad8477008a398a115c1c31f0a100c1158e6309460fcc022c227008a3d321f9c22b046a398a115c1c31f0a0e5c7c8851504563e4c2528f890a12207c1c68f5b1f0e14b490a843d0a9a2b6c31583f305120152252c22b1f2600b428485b684570e5c7c8838d1f0e14b421e801b0a1a207c25241c383860e4c73141c3872208d47c841219f1a172c7c983cf0962398c9d084df04563e1c290808b236a3e3c0e18f89238e0fac8ad8697288a048437d422b879e08aa258c01b071e3e1cac88b8d1f1215547c685b106a613f48c087d90a463d34ac483df11463e3a022cf910a463e4c7c585a3072e0e2c7318f87088211347c6801b008a12bc77980370afe3e3a257c3c91f1e070c7c444a3a7d6128c7c244ad80421374273886e894b092c7ad44a3846a3e4428186e71de623947c48bf304aa063a24acf93092a0f047c484f71f1d12567c893a10a36006c01b940b0e561fa47c78d3905463d6c1238f82808b011402f8b93092a11b43d44495884e38747c544778ab6122a237c41128c511ae06e8950886b) (ReplayFast.packedGroup 6 0x14b49e041078a564f0202ac055053a041a2a7c6eb25fe097a2a6c62708f90c36466830c88532224271409b821e026a12ecb0712420e2454941ad88524362066c3ef0841031606280b7084e02dc2a8810f0a9e11e2062c1a7035a4b7c06281a10156097405b8471019a10842a64551888a02ac0d680c5021e119c32d93f305d91536119854c8a9f18bc2a6c067021a0084055865b1be1033608788f50cb603342604549892607ba29bc4f3023a37a2253c4a70595149e46291408a3f007414a84e28a370f9c1ed45198e9217bc1bf8c9f05851406a54945088fb20fc22d431189c20c4218dc31b08f91246193849080e301c42804293852622ea120c6cd04811456101931c84cf178413342b980121e22109c213006500fe01f82b8895b0b94256420984121592285c31312a50dce189837285eb062417a41278826049a282ca2d1589140617288f089d700d44a644e7882a16a20a7c047029d0ff60aa82971c110d3602282a72165041e00d8107050e015219ac19b082a20f2188c4ef0b7e211a0f7c48108f102d6010840314160eb405a83610b0e0f5205ac3ad02fe10ec4fd8363016a0f5a0eac3fd0d524a0a0ddc41500ea32340e481dc81cf05b44cf8a6f15062a1403980e715120c8c537416d82da11c4130416d88e2267c5428a6f09d616a454340e794de039c0d9899f150a10541af832124d61dbc3fb876923ae1dc437f86cd148e1654375937703761ef2073c50105da0d34273805d06be29bc190899f01ce2a14167894b0ed207542ee85e502d9039e00980e682db1d6402e835f03de1b4c537833511064b640e392c306222a04532821f02da46e413182cd148e045c0608156869b07542e5850109ce01741af8a6f0642267c54384eb150a0b3c4a587690eb2475c3b886ff03de0cb4532816b0a0a05342f4834c8a0b17942ee85cb133e29bc542888511061634467956710f6291c40384fd0f7a014444393d683ab139c02e835f14de0c8428082ed150e2a14167894b0ed21d643b6880d0da6169433e81d50c6629944a18263044a456442b8a7e8a0311c427344eb950a10544cf44e791f629bc16784f515050d66109868481d311c40e6844f089a109c42440138a320d64213847308e20d9c009800d089e019c574826104aa03a421a44d1836e13421acc067089e09540db835f039a0d62045c08b23691396129842e89bb276c20889dc89b3104c5da44d7a88e0b7416f8aaa89ab07ec0fa8a78894f48842fe842a85872d6c16143ed847222321bfc37f05be51221bfcb0905aa2c9a161cb5d05aa2eea15dc34724d209020bccb0305c628ea025cb99082a279a021c24702f100ae247848d03b24c92012c11104c22dac0888261057617e416780430096003401282370a92152c228862b005609545b28908804b08a410f8467004900ae22893eb00550aee5aa868f0d5901de51e82dd15b1003e009800f001a23d2015c04b16f2010c023802b001e083c393872f0e5645fc37a87c50fd20aec76391111e5e0b0c123807720610b0e88591111e5e13dc87d8b7904b24314161856b032a15ec2be84a9094e0004973855103fa11ec91d90f5071e548215dc02b00962de4107872b0fd21cbc37a872722fe011c15d91091e520a8c85f824700ee40aa15dc1110056012c5bc82bb06fe083c39587e90546197443b829d20f2091c80a437f80960a7484a42bb846600ac0258b79041e1cb43f880430576181c148837f0cba186c26c8c4a86ff188431680430096011c008800d221a3b147969063071e43cc15190c3048e1c2c05c902f06aa207c1bf83ed22010aee5bc820f0e4e1ccc17682ab0576443476293f7044a400a15dc2ed0556083c39587e90e4e1ccc151865d0c3621dc26b84d511f23aa415d932f1fed135617682ab048e39fc112932f1fcd134e01a893e829700fc01b8f268083052c02040cb819600a41fe809903bd13461ac835e896717e445344b189d62f1420489fe895f100c3a6842f0ec1051e209814726c512ae2f0808c863b360c38142658c72099418e82fa815322dc01480cb06ea02a4200449f8ba22dea23ec16b2631116e9e99236886720f42a28308885f113422782310e05107e59587a8881b4d7c87343bd889e00121d9c0050536538a1d2c425084e0ec420043a382fe21521b2c52d08c10ce642f83fe8603114c00242f7836e48741af42e98d560d5c56a42978d3e1a9c357935105ed0a4e14c8297003506ee29e81ba8347068c0d481de84ff194c1494271944648320f9cb6b03e5099e368883884831b243618c1c845f2aac03a8a2883e7109c28a93d317d629641b3800f22de07cc2f3883f25864b520f9c2330a2a46dc213847304c2014a0e6ce1d08e611c423284e7082a296a0c1c4eb09cd019e0c1823100cd060e12981f282ab09ec509827e8173079418282f680cf463c005844d089e02e49cf82530482502438e84e5084e03a403382250e0502e6373844d09aa13448c784e50882012405c93b310d902e68c784e1089e11349cf80490016094c12080b9030608bc0e684cb02aa0ba2120c743054618120aac2492766060c11781cd099207840e88ddd02aa1c0a117c2a11545060e1b2801a810b3e4c15390b480171134005844f010a1b9c129830100360a848744085810a0954227844d014211342278085067206dc25582a70482))))) (q (q (q (ReplayFast.packedGroup 6 0x10f4297862727a604d49b4847d03b2482c91b41358052189c9e980390a260ae4961923680af10f4297862717d6008428985cb0a7a015c2568649026a03f43fa880d0c2a0b3c0bcc12f0ad104d604986c929f204d417185eb153104d630788150ee60d240bc834681272ea459287a314f1015e014843d0a56144c31394850b9614f402b80930d121a44319860f03ca204436987f70c422b2a049c33701261b142c980fd03ce1ff42f685eb0ee62d4c5ac8ded1581024e470809317522c945758b5c81271b2404981e729f2165c16c8b0c80af00a42398056812707ec0f889be80af113401c816d0c4e172c29e864902620e7c1ea853d0b96189c324813108a200a421e852f17d6110c22685bd060e13240498135107e4e5c5af8923207a3fc4840907920f641fc809823500ae25eca9241358c4e00a4264853d0b961924098839f08a210f4221844d02da09fc0c0823514da123c0bf81d912e904c6098861529f2204c40887a50fee4b4407e8b248263175416b86c517b103f62c983d0809b2c0c56187a115ed00a621e85bd0c4e2fac226803902da144c01483df084a282c1ee83d5013e0e7c04883bf076e03f40268c17144a2dcc46380c30c321e9c604870108d21adc553404d8a7a013435d884f0c8a0bca026c131009a28a207ec44d0c4e00a41ef8235084a16f429e803902da0f541cf843d17d60f7404883bf076e282c1199451013e03f4363804d02620b544ee413181860ea207ec44d0c4e00a41ef8235084a16f429e803902da0f541cf843d17d60f7404883bf076e282c119945101fa521c18b8b7105b22ed207ec0c30ff501362c98317037e5482014c6270a2610f429584430b7a11440108beb046608d409a9485007205b4226813107ba0e940268439117214bc1b5921301fa0ae44b788a7005207bc57f85ef031d07be3138513087a14ac22185bd08a200845f58233046a04d4a42803902da113409883dd074a013421c88b90a5e0dac90980fd0572098caad81eb12de2614453840300524f4c91b93910c8e079435d84c70f9e1d4c0f7818f2a1107be31382350b7a144c010844317d611441198135290a00e40b6844d02620f741d283f88263144c31380210b7a110c5f5843d0a5611441198235026a00a4a42816d0a7a097c2128130826b07842408b6308f104c60988a0b17f62fdc50681fd17da5482098c54904bd00a61378029013e08d401c802102da110c22683db07ba10941d685bd07d6144c3139485074a10f4228852f0b9614f4119804d087225bc45c921306d6556c07e81eb05720ee430a94f9031e204c5e18ad50fa615b2014c26f088616f431380210a262fac22681ef017608cc11a8401069611e46c78b63026a04c401484250b8a5142014c5bd0c4e11440108513290a11340b6825f07620134014440184de07bc05d82330886189c2288beb089a00e40b6834b2426100421283dd01220efc8af845a8803189c0b685bd089a144ca42825f0ec60ee60b685130c4e52142de825f07620fe2137c43d0a56110c2de862708a20084289948527a6100c50588e70926074c0f0826e83df07bc1a5c4430b7a189c22880210a2652145f5844d007205b41ea84250802074c0f08b6304dd07be21e852b088616f43138451004205b4289834b076207bc1e283b907f30b3c21e852b0c4e1144297844d0a7a08d402688a70a310ee62898627004216f4221843d0a5611441dc81ef846607ba1dcc16d0b7a11341e2823504661d8a0f7d48527a6239c249823503dd0d2e21e85bd0c4e2fac226803902da10941ee8233046a02441df9451076e0b541a543b7895a51da1a5c9d906962da218bc593239e49f20b6c54d02da07ce21e86270226245a0b6c627087a245c21e84ed0c4e2fac274852f0a5616f422685130b9614f42418451088608d41198317076e109c23992c30c9204bc1638b5f03e605b403a8506876f0fe447392ad076d0c5e21084b127d60ee20bcc179062e2e2c1718a688a0f2804a7c89e687a31b142d543b99f560a8485d41f387720f440f993eb1d310f4674f844d0c5e3a621dcc44d0772392c74c80390a1e3a921dcce9907720f441e28ea51d423a74283825304923a5c73d82a10cc6237425b804516de3a221dcc3b904ae0f521dcc3cb1d4a3a642838ea107721de43f492571d2e198c4db82491cf518be1c285bd1d35045607181148c4b0cb4961462383fa104ca0a8bdd0f25188634486930b55184e03a88208c230a9c89b460186824f343b887a50c024a8c50480751519180652689cf17b62d122f9d0ff200230ec75f4335816a0cd22d2c5f30bc216942f080210bfa0cc447b45fd8c86190438645f38bc246fa207c40f1059177e950835e8bb33edc7e7838f1cd916ee9e9855107f116e6467885f11cd16de2db886b1d2516de1c4839520d100e601c85b58c4e116a01cc58900710ffe0dc8827269a22ba12fc3ff078a10020acd1d702b2097a2d8c2271be116a6239816c8aeb37c4118857528f506d606d916b036915d66f885a90536056c2ba45a99be20a5414d875d047615d6a9f88fd2a7e3ea41c58fb08adb131c41886c7104915ae2b58413082a2a922b5c9a90822269a11dce19264625ac11d45218a4614848034565879e019a2b0c5610462037485a4561889e4fac888455f8a1254b221ac1b70869068e0d180868aa3) (ReplayFast.packedGroup 6 0x3acc226857f1d710ad6a9382b5022a3ada15ace7d1d5e155c15a80130a06168c2bc87ef0e62513418042b59d720a9c1de42a58a0634449638e4c845f00a475c42158b6e418482d838f1d1907be8f392c4837f17840df41d595da08da0d6c44d0d09004e009908315da43940f781d5035907be79093eb218215940184013802607b614d800483ab00c40ea82d721c90756018856521be00c400980051e4221040db835f078213dc86740d389b60ad2009c1ed03aa004c06941ed84ae4394a16844f218100c6018842f01a74fac86040318062439408a952680633ad486a856f0a12034ca9381ed0a123ad4018820f0e561fa4a9390cf0d0e113420640d39e420754069935b000107b61e48066802707b4576842f1d6a00b48418013078e0f3486790d501a6092c810855b0b860a6c14e82d505de001425f90e683db095c79041d59e42439422781ad8a1e43020bfc7e30571052e0bf81ac81a30e541188edc816b4d0ca7f830d17de1a74353821528aa034401080b522ba06dc231844f08a211e41ee8aed11be18c205ac30d042a4d0ca7f8347076a02d40688bef0d3a1a9c0ea897f28aa2f5c010836106c611342278985144611e401084f911be07b419f874a81a30344123824b036e113c1ee40d182f64d0ca7f8347076a0c348af81d52b12515410a897f17de1a7405a80d106c6107c1b081ef089e06dc11b82cf06261d6ca4c84f9089a0d740fc83690d4e0e7c19f81ed059a465c06f814b09be0aec40d84950f9e1f2c3c7879f073626342e8865d17460a9411742bb85761804496876c867f14dc17640d1a9320f745768587002a07bc19f845111ea1d2c068430da8aa10dc010844107ba2bb41a38489042a0754a7f9459061a15d451b8e6f046d0d1e4cc844107ad0cfe49483dc842b4a1410a869d088a2fba0eac3ad133207541eb84490e7d09c60878270804f009c883839521dd0cde6dc804d0bb10c5e57684ad14310bc626e8413082a2dc2170d1a3108e11e216bc3cd00250b5616a8aed05470a8c12a83b285ab114c13742b987660a8e14a827f85420112137caed0be1046e286855e822b113408a41198232046c372424da7d600ea0f9ca4502022ab20f8c5670bb61b5a0f7c52d2b5a2a520f6c2e70fc1079e15e8866837f0cb439a4193aa16169a04ec41d0139063e073810106bd060603a862282ff17041f2414b831208c42268edf201240e479f912f006201441a981ec809b113c01dc03b2052092479382472176060487f804d029623ca026c03b20520924123819321ee30c417781bf030243fc0bf91011e4e4d5c39587e90af616842cf804d029642ea026c17f220200ec81482491e4e4d5c39687650e4e1ccc12390bb03020ca414a908d009a063c11285f2837f00ec814824702fe06fc880419382fe440401d902904923c9c27b90fc831f0a54118908c830300a48818233030105fe01d824b205100ee01d910102fe095485d417f8076440457681ee8297065487e403b807642ec0f7818f02fd00ee01d850904a63c9c0a591ea831f079c7938193031e07be14a908c831f063c0f38f2704a642ec0f79103005243fc68887270e66089480093f705561cec145905c83df079c7938253054642ea0f3c031007614248f541bf83ce42ea0c7c18f1d7e3eac01d81bf21fe3444393917f19ca3c9c0c98fab037e43fc0c78ebf1a221cac3f4887703cf198c87e41bf8052079a0c7c2311f560a6c846403b8076440c0c081bf031e3c9c17781ef01de04bc172931683df3eac01d81e7854e440a01dc1bf05de142401484bf0b7e43fc7d5803b03ce4234610827d20020aac10787270e664fdc0bf41e7837e0bbc25f829b1f5506fe0c78f2720ba0bc40c9c2532175063e17793570e5e1cac37a87e9031e020c01b938f10ed063e04f83ec83030a7484640038c12182c306800282ff08c475f4179918e4c848f7416d85be2a420acc0b7013504e612b8f130496405412a907902720a8c5f390970052424a09cc72f0dea00dc97a9090822b2bb42278159054e113c009813902da113c00d844115da045414d90aa822b113c00d8aed022a0a6c8574115889e045400d416d87a62bb40b680dd1e3505b657682a702b303740224139889e004c1e38aed02720a9c14e8044827303748504135889e11aa098c6111f9d04be062948c80ef0934170807681f3291453d8a7301f229e207ec02112ad024e3c48d37012501c6322930a80af4e9c6808f62809b030443e88b302b21da201cc57727b64f52014c62708b6015c01480210c4e4f4c5f585bd02da144c29e805d0da60cfc01c8aef1606270456c923f262601d451e807108da013201cc627005200e441f92c3087a14bc22880fd046604bc02283b3032604e207ec029087a189c239852f17d6008428982cf02f22d7a049c56916bd015e0148465007205b4226805708060f741ea80910052189c5f58093077e16d441f81c68127144c31393d3005216f4010809302d9015e01480210c4e4f4c2de816d0a2607cc02b8093867e1b4c22d40578052172c29e805708e6192404994f905c62a3c52480f91515024e4f48b1d174223b453840578052015c09a84730052113401c816d0c4e144c2e5853d0c9204c41cf83d509920bcc31980930baa0b5c4ef86c50b260cec476834f0005024e30a94f91022024c3fb80fc826b)) (q (ReplayFast.packedGroup 6 0x132c576847304de095c23f802504aa264c569410788e6119402580030126106c576825704aa10d452d80e70776150407f896c8127012c00a8aed019e145c014844d08e611941228093146e16c2067c0150731012e025801507322bb4238807904aa103406781d5079a1c9428f40cf88ea11c4206858304aa161c114834b0c560d24125804b002a2bb42b781f9128a1c0c8a783c307fe0a242e3891b091a163406787bb0fda242c41e40cf8b0a285a025c02915da1134238845100f2095419783ab1129005608a840315da012c01480cf00f2218c00a80f985f2105420889ee802b103428b8aed05ba0b442b582f1062204b42f380150ee9033e23884730096245c0a1846501f1012e20180030096033c36a8473030609540834183828604542018aed03ca01141d1834c8287135c20a94d8820f144464083f917d6162c1e59156819f012c08a800315da103403c80cf0626041c288824b0b0606bc1499151015a285c1e98e090769041e20188630532050a067c04b00f204542018aed049609548a7847f2a4e1ac40d78a1704520d94152404b822a100c025897300f2095406795270aa21ac2067c11508062bb412a847f0d62119c5878475010d012e238811508062bb4067804b296211cc26b81070aa20954450410795da095425740f9822a100c57693c10aea4eac431404b819e000c5dd8ad7177a174435e804b19ee2ebc17a847314f1033e0018415019e012c4f989b313ea33dc36285d113da0bd4239899c819f10544b180030ade0904239864929b211941a2892b14b61dc444c8cf70e2e270450f84911355000e0018a0b08e6041c0018183269e033c08a8aed030a53640c585d101f228aa0c5d097070a0e4c1c8909f1d4e4dac85941858ade105420484d517fa22645d041078006060c50580cf022a100c57680292a0e245c232810706f651ea0c1c5250005050607c8a2b08122ff207cc415080e283a067c003083e16240c1400384aa095c0c28003019e109421083c3079a162425a87e52a0d033e001818515da033c03c894509a216242389506819f000c57689450052113406c400380062bb42288944800706140778aed0496000c41a83fd1b05000e0c2844f084a10842c387e508e6132c28284650b06132407780ff15da23640d580870c92033c1048949046e22a429e82f3022e18cc10584d729b219d403b833b0b2a03040c581410576000c07c420b95da4fac09c41e595da15d46aa8862820f2bb45af89470aea4f04083852f058d06161378aed08a20a8a0a8c30703bd01ee5768079278208da00ac21f002901e612a807b00f238642068aed0496160c2c383d302a2360c41a8e0902aa453a0a8caed0e0601ee03c8e19083e089c08a840d15da095403d9323030a110c0a894b5284e0a949ba811715da079441e87bb0fda0e1c0cd415195da0ae203dc41f00f6187412b825500f21e3470c811515da016402f8e09296a176c28b840d07ee114450584251806142c456407b846a095420f840d02a201ec0c281f082a3045403c84790f1a10346c18445106a016402f81d728861a9c3578ed110be0ce4601407b84aa082a03cc47500f605440ad807906e60f5c12a871c86e708d420f843903e3145c125840d15da4cc43c4837304aa07c421d80130866256a21ccaed02b611fa21bc417223655ea20fc589081b109c12a82571c3a2bb44a2845109a1101620989be87470e4416b431795da0c5c202847885a7005c00f820880db01b416e82d313ad0e66576825512890cbe0148236861724441d142f989b227c20f2c1e505420a6c84041e5a7d63eba047c1fb1379012643f83988067094c576887f04a600cc17c82131bde13c4118808f276609243ed80490c8e08cc0f286d304a6109c06c42f98c8e0c2a019c5e1006637bca13822505f10ad61458f7280672bb4019805d018a094c70e8427065d008601082b4862f008418b42e180420b82049c021012510060108a7c87f300842dd43f7804216e21f9c0210bf90c46010831086d700841b543ed804212aa054c0210151032e01080ca87cb00841f940f5804203d21ccc021073106be01081ae84470084111408d804202321ebc0210c6d0f4e010855c87a300842ac43c7804222f21dec0210bfd0ee60108656876f00845b143b5804223d21d9c021131d0ea60108918832f00840cb439b804221ca1b7c02110d10db6010890686d300843a5434f80420dba063c021018d005601080148697008446f41c1804207021a4c0210be90d1e01088ce816700840594129804204a219fc02109f10c363f9828f04290c2e124830a86030d8c53642f785ba0fda16bc2a7212d04be17382eb157e4bf451840eb81d604ba16ac533042d0aee53d8ba306da2eaa15ac5990b3623ba152d34d0eea11e2117c22f054a3aa401782d71d6d00be1528ea90576393415a8013045e13f475982d507823ab42aa802f05ee3ae432e857d0fce11248c08d2b1d610bde1528ea908a600be15d8005005e487411782a51d520b541e08ead0aaa393475993a70de21bdc8c087ef1a56203c75884471d710b5615d82a51d52113c17b42a585760ad400982a50e5e1df46858e4c857708bc2b28ea904ae50b475b42b580523ae414e82ba845f0ad415d82b5053a08ba15dc2331d2d0ad615a824900263abc15a952704963adc2d18e4d006e) (ReplayFast.packedGroup 6 0xddc5b38451005202720b2c6d3105633b422a82c91039055e02e835f25e607ac10280e700d611c4232826102a21db40938bcf179a25044fc4151a7aa534c5f04127823e1c440808d9e821b07840f3407d80fa3ec204dd3eb0001019e1f48ec2806311342278067003600c42b282a104a64362033c44f0aca00c412b84a500ce00c42b283c91a0a197404d85550c3614a4118884881370a9c7df403184a611340ab806702a210bc05b8031013604cc0864031889e095c2b28067089a00c41e48249085e11340b28397024e3b9c32f8ee4824f198c3308126806300c44924165845e004c95e897d091500c601886610cc645120a8c44d00ce0f242b28a0b04a6055c0a882310cb20c720abc44f10f105460338253016e095c0d68335049225cc1e48257045e004c80f90cd08ee438209cc6050cba2e3a09bc093026d04d6a6d8291208104be1ee83db075a1092090c1f70df1040e0819412823324dc0d94115a4720f6a086c963082a52c45de40fb840e0d0a078c2ff02a1036e1ca801281ab0d043b886ff09ea222c98789fc817f02fc06d40a7818a30f4097409b845e0e5c009408b85ee05b4538408188a23ec202fc0950c2d00de000823501d1000603c80e917fe017c09c90950002062401b8f13010201140c89090810301e40748bff00be04e484a8001031200dc7899091032a41e412390150aae4b1c5c287270cba126c8bf87ab212e4804177844b097e423c9ef903e806f0924129808b202a41e41e2908b21220a84331804501aa237425b87b1211e40fc177847b01e203ec2e48227269a10fa000c07901d2017c0008f1304a641e4124901502722ffc849828b207e089c7f98523006e0f14086827e806f41e484a90910cc6422c1a882a1096e482402282ef0b5e12fc566400180f2424404d824720f201e402f8139212a198c01b840317fe424c96380010e5e1cb439586f50eca1fa405384b90102168493383290542259414582ef008a12fc81f409b806e04e484a8ce12029017e03c909301d200ec5ff857500be360c022944d0e561fa409c909502ca405412382a1095d01e60748115023204d4090844d046a42cc85381cd07160f2484f8f1b215e1ea46aa809b008a06442398078826b113409090a7214204d42728f1a826b155411a8c43216504862278120822b113c08a844d01090466227822a81d303a49f5844d1d3103a69f581351d31020e142821480d7020c035813b0a81020e2d4806e80d711c4037402d805a01aca09406f9636547c5cc89e7172e249c07480e70b2a030419d81fd28c610dc49d8c9f002a1f2c3eb806b00de475c8f986eb0aae020c08c959702d20aa208cc1e902ae4fdc08c873882d303040b440e9972e547c21380e882d305ac0b4854e81d32e6458d859513ce03040fe8437193e546c1ca8b9b00760bac07441298252261a0bbc7f310020d7c0c88026825f2b141e340238d2a008a046c47508e21694324812f011a05dc1678175062615ac9e68aa50d9a2bb42f086d108ce2a5c33e832d0c66299c12d82e714b905de2388182825f11c40bb80750b4a53140ba8313025e05f416e9537120905de25e81750626104ca87817d011a01d409785a5001a00740bb417d811a05f40978183059e4ccc0608b22830700741f6417d882a2ed2046c08d08ea29da0bbc175062604040c086cb08ce099c5d48baf023e1c3c0cc408d811a11d453c408d803a05d418985e10da255ec3e587590cfa0234323864505ce0bac53a8a552636298a097c5a5003a17840bb817d13662b5c365812f011905f60bb85a502ea0c4c03c950e82ef16940ba831315aa26f423a8a3900ea28e45e3811f08ce2bca0bac1750bc22bb434241758bc21b441f98680829f186c43b88c082872db40ee4137821e08b2079c09501e504ae087814e824f15847764125864a0cf2083d58908310346337853a8087092402140cf929e05f2056c1e1041902a603a8126813b06b406c40978f92186a049c16308e608040878189012611341198097013a0f3c1e081b703620b94a55842507be0074123914901da093c284820f0e4e1cbc8c086f516c2340477c828f1e1902760b18093089a08cc04b80b7021e08040d881b7012608cc226816305ca52ac4d8409788e6109c70e800b0c0a0a9c19b40938466058c0a98473003a043c0498403141638746f883dd07aa03641fa81a4812708940b18473003a043c158808f084e109405b873f07b60f441f3812a811f00eca1680d1226901ee20e83a480f313ec2088404809702b4054401d883e000a00ac41702ea1162006c3570d56023c17440038096000c5768093081a01e412b824b04aa160c2c3800d015a06bc23c83d3036e0ed41a78136801b024c025807b03e2033c049840d0b0e160c12a824b04ae012c36b807900062bb41e183cd003a01ec0f88237002a0034536809726b252940888890812f2bb4083407b812610342c3858304aa012c36b8aed005252e40834015802a024c20683cd0415007613881b722ba0f4c09b8096802b024c20683cd0786161c2c1824b04ae012c36b801515da050c27493d300f608440c182ad05c20c5c04e82d326b205dc049825500f2049400e41838ade0dfc16187490e8e17ba0a1c093081a161c2c1825500961b5c0018aed0bce0d1c083c31715f9024e083804b0006024c20d88d511fe))) (q (q (ReplayFast.packedGroup 6 0x39c1ad83bb04c219240a8817308ca01063b689f9006b1c44a77402b808e094c007847108a211cc232808715a628dc1c082ed0a6a029a013c44f005e000c4e18203099e1aec087847101fe01ac073826103ee05445bf876d023e1c4423294ef13f1003e03d802b04a6091c12a823b08a2113c93d800f006a097411987510eae01b44c1400f80f600ac11d8253089e49ec2288255048e003c02082330ea21d5c4c1806d004d010693d94db1786010441d806d8cba1c4a007c02b04a601ec0078255187a01b40128bb90476113c93d8451059e2d5c114809b05564fac041409b80da01ec0078ac5262e2c145af806707c9020e5bc829d041e401412890f4804b100c012806b01ce109c017846508e20eec52d8075024101b603d800f187a00ac227825508a22de4123831301fe495c012806b01ce0d7c0de876d0ee21c4438b814527da4fac01d881f071a409a007c07b005608ec12a82530312003c1198451089e031a007c451089e003a021c11b041d01069f59014801f00ac195807b0476010400793d3085600d2007c07b0056003c020822902160cac0d4823b04aa091c129854b0c3e18ac238803501724c5c39e84b307720ec41f48e1d0a010106015807b047606241298255018d00ae03d80ff030611448a780ef089e00ac03482350082089c41a8d83026a111448d81b303ae14744dd82590472010c1528acf09de0edc23c83690d76026c52f823d00da06040bd8a4b092e294a015c18308a2453c077807b030a000c0be822900560554124808303162b8412183b4831703bc001822902aa09248ae804300f60a920aac25902aa0a5c4aa40438406092402184ef132500ae03d818308a20614001914f089e03bc569948d088a246c12c82390056062c0ca8bb9004a1dfa0cad407042e0f72015d375160a30c4015418b8fda1eec0cd883d05ba4cfc27f8961168d0616017801d0d09060e119823102fb1144227889c826b007401780028223223c32e8f471e6a0e3c72c40c7804e1d5c44e89831002091c32e82c50ea1020e325808680f7113c03d815b02ba08a42288b5680f7056c0ae807b010600a401a407b82b6057411b847501de00a49e9916108e6057494586af02b6044409a842500f6031c1b541358766282c28040cf894e4c5a01ac0cf09d60e2401a81348107020c271417187b60b5412c4129866a3872065c375019500e60978d8e8047008c01c40018312007409d8201021e024c44090b1016e48bc78c8129008a01a400087412152209c489405381ba014a0b7c4f717d23d8a026c04d109104be00e816507b900b600e812e802b07140b78171002a00b421b417b8b0255ea0b6cee70322396a0b4c69b06b10596213851b0849021606e808482af007421283d8829b080c1b641339c3a0eb4505405f87ea017a092c417262903267b58b611f8d022604480c908e2269a064c4bd026626544ce8321019215ac92e40899352267436680c90266265404489a5135653641909497024a26b401789a70ad6496a064c089134a04cc4ca84990936269c01789ac811302242b58133132a05344d6832708ca268c238899d0c9253644d585d10bd64f8a044c133132a05344d6832702ae269c4d489970b2a11ec421899d0c9247a494888750ee21da42b985710f4a475c3ac80e719ee268406492cf25a20e7c04485ad07c6266c136926082af05344d68133132a09cc4ce414d82662654017875f134e007432289a9132e1654432951b135504ce099899d03f2055c0a689ac82af04cc4d389a90e6e169435989aa829b04cc2b589a70646543a099c02f135a26a44ce832308e226aca6c85d128221db44068b7a82330b7c27f410786620d641098379109a457408c40fd866202dcaa8837922ba2604109811881a315c404e86cb0e461e6c068933d098602f41d340d1a3de1f448b587cb0f3e07f48c18ceb19de0e3c207409d8a7e1644a0f4091893a485a045c17b07f50176113847904624d32024c3f10b3900ce910928b0012486a017c47300ba00bc024809d0bc20984228818f008900be04e844d15da189404e82330bba1794048804908420d1c2f084730da601741768745044608c401788590bc20bb42e58032805f02742ee85e50122012421083470da6178423982ed04462bb4312805d0e8a172c118802f006700240a691590bd203f2017c033013a11cc0248aed0c4a01743a280e704664b0401786db01a201fc309403395da1894024805d0e8a11cc073809d0bc2094c019802f00ea296a024c09d0bca17742f0847301221b4c32a8133083616248fc8029011608c41768225020e0124129824724f61d5c3898750824f4fac01b408b813a00a4239805d0c921624048841b026617942ee85e108061b4c0938069044e119446d804904a60f6c1cf809b29b2022c1418674824f027401491f90122106c09986d309961194228823707061cf4214410788ca2fd408340fd8c920d7c073826100d60d049eb876d024e2f3a04ec09d08e6024402e847108ca1924201835f00d6039c13081510eda049c4fc8bdb179d027604886d30266106c04e801f0b12553c1298b86813b04cc04e858902c90276048841b026611cc369805d0b1252345628b86812302440ab813324ad02460ab858902ae4dcc09983dd038e0f5404886d30d0612ec97981d310fe097c342864301fa) (ReplayFast.packedGroup 6 0x1364d78219156d0006016806500de11cc039807b0662044c02682df0a8a0002026c04d168901ee0208b4680e711cc0168065004a2d1403089ce80df00b4032806d811229440318a4d005e294c030c1fb082a0182031c047008100b6032806d03fe104423a8073005a563c3eb877306464d549438088805b01b4039849700de169400a84bd0656018c4e689c9005a4dd2031c073064601b424b806f0b4a005423a80650d9a018c68a80e714961a34524407380de01b42d2847513aa294c16e848480df01b425e801d00e606fc03d806f092e126455e406f80da12f400e8073037e01ec043806501262af455a85df0d1a102c03791871565024e03684bd003a01cc0df807b010e01949508b4116621a34205806f230e2cea043c9d5093a26ba03dc06d097a007403981bf00ca104403d89d504e626ba03dc06d00ca12f400e8073037e52cc943407380ca01b420884bd003a1b34013801502ea1b442f0808d062626bc41c89cd027a45c424c87cb24b61d6414391b8805b02dc0db8449005901b60328087082a01ec043807308e2238c596806d149a022c013832b016e024600181b6811701d40c481fb0c720c6411f876d0ee21da438886ff0eb21adc06b80bf038a072405e82fb05ba09ac081813e80db01ec0368b2c80f711c4048802700f652cc04380651a2a2ccc55b8b2d03f649a43b8871700e61a3459e84910115024655b8065010e07ec03d94b324d21da43ac80730d9a18e418d816b121e2c2c13185f905ce072c91681c929122932045c4751499021e23889ce810711944e5407380e601ee017808d139d01ce2388b4680df019455892a1166d01964e88065169602340328b4b005e2d0c4e88b4900de0c4c957406f80ca2d2c0178b43008e01bc09b8ab880df2d240328b4b005e2d0c4e88321255d01960328b4300e6293c361806313a10196037806500e7195423a804108e62d0a037c4711691019652784651cd62ce2030c5450ba20b7c0114015804e00545948315002a2ca44ea807316950056013801500c2274455c84130e290186013806500c249245564065938e278404889ae802b010400a89c713920194044806d85d60562032c9d126aa1dc43e98486802b01044058015164a018c23a8a4e80c74d8c8de9354802b0104013806100d65394013806111a655ec3e587590312018c17382eb1612291400a826480c702dc013806111a655ec3e5875903fa062431c8159148a0054132936f05fa2c2413182390bf238240e58bc9018607640e8839b163a0ec40594061882e25c2020c04100c1009e01380651485009e0318027162e01042398b1280cb271458a8b11004e250458b4063962a009c58b89c5005e2c4c08c8b10804f11c403180271631018e04689c4804f2c544e28b13004e2c42030c025169901360ba802b808e00ac55d8331026d00ae5938321164e00ac0398b48808f19d40268047005601843638a4501c22c2403181f325b9018e017801d066206cc1128359020e4b6410980ab01620f1a030cb27009b013452886cf005619d40a3404d8056011c2118119149d011e209802a808300ac0128b2902322d2a015c9d3138e0b7c0ff86b313a1009601289d313a2271c01580890646226c0b385a326fd00ae01289c913a6271c2e882df281a2734045947f135d00960128b49164e009e1918072804b00940138a4f164a0b8c0544027804a07f433a86b2804b00940fe810f0056105c04980272af61f5c3b98041008e0dfc9ea404780821ffc5844041821e080409687b72ab900ae5928093021e08040fe802b161a04b4aae80690f6e02ec9b2841323bd00ae16c8218804f02ec2408069086d00960128abb1572105c1ce8aac804b0094592841304e50096950806b25422c9c20b88d3093a02748f787cb0eb21f344018027162207f419385d10cda07bc01285730c6a03440bc868d1639009e24e86c10c720c7c0ce88290566498433485cf0b65009659281251641003e227802904660d7400780530099003e1198029089e1c0c1238135010a08d423580dd006201141538509202e207c78d400787de1092001c00f089e000c00e800702ca109c05b842507de011c07d8003003a1144003800f084e113c0b282530d0a02dc21283e702ba11d48a7891b06160c240cd883d0f760b7c2734007800600742278007004e021c0ae8451004a495c34289450252246a012c007004e021c00780610e0e11440ae806500c6000c22780ff0256387401284d30606033a013c003089e009c92b8e1d0499009e0038003003a113c00780ff08a200940238027015e0f5401e8ad3040e017c075402782562562012c01d07ba387400e86850296280c5f18bdf0d9600945f284750302039a012cbe314060464035400780060074227800f021e270c70e8007004a043c0738e1d003a03fc22881690296280c5f18bdf0d960602012c0e71c3a0c4c0fc806f05ba13d46a280d4800f094c02381a1034e031405580070d16452a001c02f0006113c00780270992132c0128465005602dc5dc811501a61d9a015c465088a009c012810f09961324017800f08e203fc06680a3133200ac031826901ce01ac49883bb04c207dc0a88173008100ae08583b501ea49fc48a40258996003c2398465010e0df420d83ef004a0d0a013c02f000611c422780ff004e00ac1ee847300d6)) (q (ReplayFast.packedGroup 6 0x1c007801d089e4524021872b0fd21c9c8c08733048e0894005847906020d840158655065a33b401682a7006a2294a39805f07de217201ac00700160a042748197006a0c2c0ab818707be01fc0648877074e3d8a01ac1db0556003c5c6809901960dbc505804f02622e247a9402d800e002c220800f003a452402187270f5600d402f88a503be23a42d7802c806b00748a480430e4e4604399815707be20dc04b803389464fdc805402d88ae02645c683a908f604cc216912e80570af436b833306060c1413a8355032d007e00381f900122bb4007801d089e4524021872d0fe21cbc37a824700020c4c08d8607023a0b9c31684670d5233b4a558b0500560624195827b04fa248c00f80190b5e0f7c4b3802d054e175c08880571a02019c7b48f6107163d92016c27b0022001c13e84e106ce16bc06f8b0500122bb4676800f003a113c8a480430e521b7439787c50e121c9c00d8105230200241128007001e2bb408d82cf04c60074302852708060f0441b85210a8e00b448e80750946281c0e18ed8805b2a7ca69950f0f921da425484a10fb21d640dd91b910a100ae173824715da0b3c00e8207066621c4177802d054e00ac013402d8a4e00ae41e87ed0f76066c9588142804b053c0644009800e000c007801d08d60374029804510920a9c1cb90b2800f000c01282330012007444a80d9005600b42df816105ca11cc00380f6805b00940048233000600ac31482ed046600ac00e803f15da54ac11282ab041e1c9c399802d05421fe4019942d010100ce00e942d1ea24fdc733402d845e004c9fb83951fed00ae00e80a112be036c1174025800600243818029003a009407480450542036c83c40098006094c016802b001218a448b80290b7e513c019801d006e4fac01a4037884e132c3da8465101205da01ac5530076387423987b5031d00ce314825507ba0f6c019816109964e5c01c84788067002422186291a6e16fca27810d036203c444b83eb012a0efa016c02b005216fca278255005a00cc01b8253006900de00e832e806b117451b853908c2117c05681df09960592019c01d105d00b600e88630536154a015c25327d600ac119802b00fa007401f8aed16f2083c3938733005a089401982a71e5e40140288b89055606e4882824706a6038c37990308067089403e801d007e2bb45bc820f0e4e00b43fc801b1ea21ccc028852317120aac0dc8fad048e04247af402d803a399c1538ec68057037409a8045010a0a9c16b850f1e3500861538220803b00740ad8231004201a40158078804f3bfc7ed8be91ecd0086001801d00d2058c013801d005a11cc010402d803a058c0348127003a04d411a847302be04bc1ed83dd0a8610941f58401114a222200ec0690462007403c944500b6016421781a30057113406e401d800608c400e802b00d20984093402b803a11c4010ce1d084e093200ec2271c3208c400e81cf03a20084015824904a605fc38182b9061e52d435382ca8057074409a806927d60f7401b84cb054a2d7a010c01d03a2089c70c82310eea00841298703296a0ae200ec23100d20074013c25327d600dc012c29503d9007600e8135044e3864118802100d24fac1ed83dd006e03cc14a828505362d7c06e81df1ee600140f19426804308d411382310041008e3b58912803b089c1188235026a078402d8b67003a1c0c15c844310ce008402e817107b9007611a805b16ce076408b82270f1a08c4011800100d202cc9f5864924ae00dc201829b29b201dc77b8faf031a0072011c05b16ce0086011813500d21f9423893eb004205941ed80370bee0ebc0e080dc804704d41ee401d867603040da4015802a0a844974015856a0012000c00100462c9c4e3801d148a07d45928015005e2ca435f8465163e151403a86752315008e2388014803b11cc00ac023000200545938025062601041988aad065a009c4e38b250d9605ac0358063082e07f400e854508de0e843e787cb161220343ac82e5006608742348b1f116200ac14694cf164201c4114803d005a10947e7402d87be1f541d68fc4805700045928023138e07f400a8b2708de1f3c4068545082e1b2c58f88b1053e4de200ac475004600044e38b25082e1b2c0128313148a00ac594801506562ab40f9849d098a07144b4402b800202344e34025804600ac0168001004a00d423a8a44806b00044e38b25082e027c0cf8aad016e00d2016c023005600b40488001138e291436081f3030100d6000806a805b008c0158475004900ae0008b29004605d40238001005611a458f402b82ea00040158b25138e07f4abd87cf101a1acc14e889280472c8c000c02d000201940118035135e250455d4035809a00d40178001005a0194030806d11d62d340d584150116009a036c061000225040324061806a00bc016800105ba019416d876d101a275424f89d2809b2724000802d00ca25045974035805a0004032813b00c601344a089ce804700d4016804d0312008a01ac321005a000416e806505b61dc438b802f006a274c5a68491165e2cfc67b8d15166900d600082af0202020c00082dd00ca0b6c01a876c800300b4032806d08e600b4000804d968a00ac02040018002008e16f800d00ca1b342a2804d0642525c3b887d3090e273c471841510f6064c011858f0b22174c2e680611031) (q (ReplayFast.packedGroup 5 0x465768165025e3874047400f80020074186400d8002007473b8e5c8017000400e81488013113400240078002007411782a105163982002c0050466000c000801d0cf100160188233000600040108aed003a03b400d82911de237744d88b8d1eee13dc7bd4001800e00c4000844d000d0006000800915da001c007801d089e028400286a3045e004c95e82a7072e13cc1c78aa3219613dc0724001803211cc004801905ca0bac00380090016054ca55816103be06e409d8aed001e0074227914900861cac3f4872d0fe21cbc38487270f5646043c0824702360b3c1319271160a00340008655065a09ec13e801101be51cc2d784e107be0d9c00f82a70bae009c2ec83c10049009e07c86730eda1d4c40682f121da0adc986812308623ee4052852306e1007e00e91490036149c0828a3f02da06444994001801e0ccc1778001054e00dc219802680030004007801d0a4e04a418482c11079002e0a994ab02c2077c576800b00be11a446b83d880330064017800915da001c007801d089e4524021872f0dea1c9c3998247044a11c417682ab0056007c0c4873f065614543da84c105020534277836322b600b4153803300ae3c02019c2a7003a452402b8032805b0734007801d2292010c39786f50e4e4604399811b005a10841ef803a803f002415e82bf0556001c576800f003a113c8a480430e4e1ccc123822506660bbc181827504ee007c1538035039a0cdc4c4842101e202e42cc859b009100d600782a7006e00741808034806f3c047b48be91fbd00d61538027001e00748a480430e4e1ccc019803502de128c9fb8f54806b003c1e080371186013c01a4037a4de218419b8139028100ce00e803d140d00ae155800708ca11c4576800f003a113c8a480430e5e1bd4393873300160c041b0802b031205343da804f108a0dec20d8033054e00d451a8f0125ce3f3a01acb891ea60e5c72e4033803a4524021872f0dea1c9c3998033146a3d249739136806700748a48039171234047f4402b857e00bc576833306060c14015885d13120c1c1f0402b80be14c448f84cd1271007e00f8f49228a2fa481d401f80360074019803917d2178c9fb8fe8803300245768007001e0074227914900861cbc37a872723021ccc12382250236110400f82ed05560afc15e8603001600ac23c830101fa062419586d7006a006413c803702ae0f7c01d82a700ae281c780803da7ee3bba01dc01d229220dc01c8bf31a0240d201cc01d140e4fdc7834033803a00ca01bc00b06c2158c2988b8d067e0ef405a8652806b02e446c85fb009500b6480900880570024103801f05da0af415f82ab15da) (ReplayFast.packedGroup 3 0xa001c001800100aa00a40114007800600140048007001500260048001003a03a414d8e6080170024000800b05360e547b9400b872a40fa003c003000d0026142828f0089001e0008005089a0152002c0050466002400580070002003400188c8801b00041ca84510029002e12980090466002c00680078006001a006c003000200541ca88c8801708cc0048225000a000c009800d0016148c576952b003a49ec10787270e66003c3148011005e11cc48b939708ca0e04155804f0435004e3148aed0002003c008802f08e634dc48b9397088611942308381059a005c353890d24760f6c52d807501cd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32052 : (runProg 6 (evenMask 217) (s32052,get4 s32052 0) p32052).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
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
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h38 h82 h84 h86 h88 h100 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u90 := (R u26 Z1288 26)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s32052 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3840,Z7355,(R u1 Z4 1)⟩,⟨(R u79 Z785 79),(R (R Z4874 u38 38) u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2029,(R Z5854 u120 120),Z2029,Z2029⟩,⟨(R u127 Z3062 127),(R Z6639 u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4080 u96 96),(R Z7639 u110 110),(R u1 Z195 1)⟩,⟨(R Z1286 u90 90),(R Z5024 u38 38),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2303,Z6079,Z2303,Z2303⟩,⟨(R Z3226 u110 110),Z6784,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4458 u120 120),Z7752,(R u26 Z471 26)⟩,⟨Z1478,Z5189,Z1478,Z1478⟩,⟨(R u49 Z2544 49),Z6290,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3399,Z6898,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z658 79),Z4714,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1815 u100 100),(R Z5676 u38 38),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u86 Z2788 86),Z6496,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3642,Z7106,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,Z7441,(R u65 Z29 65)⟩,⟨Z963,(R Z4897 u72 72),Z963,Z963⟩,⟨(R (R (R Z2079 u72 72) u100 100) u120 120),Z5942,(R (R (R Z2079 u72 72) u100 100) u120 120),(R (R (R Z2079 u72 72) u100 100) u120 120)⟩,⟨(R u108 Z3107 108),Z6668,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z269 u38 38),Z4118,Z7666,(R Z269 u38 38)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R Z5048 u120 120),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6120,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3250 127),(R Z6825 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4508,Z7794,(R u15 Z524 15)⟩,⟨(R u26 Z1512 26),(R (R Z5459 u87 87) u96 96),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2597 49),Z6343,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3464,Z6989,Z3464,Z3464⟩⟩,⟨⟨Z702,(R Z4743 u72 72),Z702,Z702⟩,⟨Z1886,(R (R Z5729 u96 96) u120 120),Z1886,Z1886⟩,⟨Z2870,Z6543,Z2870,Z2870⟩,⟨Z3683,(R Z7124 u110 110),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3974 u72 72),Z7569,(R u65 Z62 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z4953 u87 87),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5992,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3151 127),Z6707,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4178 u120 120),Z7694,(R u15 Z308 15)⟩,⟨Z1376,Z5121,Z1376,Z1376⟩,⟨(R Z2475 u44 44),Z6143,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3267 63),(R Z6844 u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4548 u96 96),(R Z7850 u110 110),(R Z587 u44 44)⟩,⟨(R Z1627 u24 24),(R Z5502 u87 87),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u36 Z2653 36),(R Z6435 u110 110),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3521,Z7026,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z730 15),(R Z4766 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1951,(R Z5791 u38 38),Z1951,Z1951⟩,⟨(R u113 Z2952 113),Z6571,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3745,Z7146,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4030 u72 72),Z7594,(R u65 Z127 65)⟩,⟨(R Z1154 u24 24),Z4989,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2224 108),Z6027,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3196,Z6735,Z3196,Z3196⟩⟩,⟨⟨(R u1 Z414 1),(R Z4354 u87 87),(R Z7728 u110 110),(R u1 Z414 1)⟩,⟨(R u26 Z1410 26),(R Z5160 u38 38),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2527 113),Z6242,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3323,Z6871,Z3323,Z3323⟩⟩,⟨⟨(R u108 Z610 108),Z4680,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u106 Z1755 106),(R Z5619 u38 38),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2732 113),Z6463,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3595,Z7073,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4838 u72 72) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1978,(R (R Z5814 u38 38) u120 120),Z1978,Z1978⟩,⟨(R u106 Z3003 106),Z6599,(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3773,Z7171,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,Z7382,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4879 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z2037 36),Z5858,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z3075,Z6644,Z3075,Z3075⟩⟩,⟨⟨(R u1 Z213 1),Z4090,Z7643,(R u1 Z213 1)⟩,⟨(R u26 Z1292 26),(R Z5028 u38 38),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2338,Z6090,Z2338,Z2338⟩,⟨(R u63 Z3232 63),Z6806,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u106 Z489 106),Z4466,(R Z7764 u110 110),(R u106 Z489 106)⟩,⟨Z1494,(R (R Z5432 u87 87) u96 96),Z1494,Z1494⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6304,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3418,Z6959,Z3418,Z3418⟩⟩,⟨⟨Z671,(R Z4722 u120 120),Z671,Z671⟩,⟨(R u36 Z1822 36),Z5704,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u86 Z2799 86),Z6508,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3649,Z7110,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3884,Z7446,(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4901 u72 72) u120 120),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2083,Z5960,Z2083,Z2083⟩,⟨(R u108 Z3113 108),(R Z6690 u110 110),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4138,Z7675,(R (R Z273 u22 22) u38 38)⟩,⟨(R u26 Z1311 26),Z5053,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6127,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3254 127),Z6829,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4520 u38 38) u96 96),(R Z7814 u110 110),(R u79 Z539 79)⟩,⟨(R Z1524 u22 22),(R (R Z5463 u87 87) u96 96),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2621 113),Z6348,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3489,(R Z6997 u110 110),Z3489,Z3489⟩⟩,⟨⟨Z709,(R (R Z4748 u72 72) u120 120),Z709,Z709⟩,⟨(R Z1896 u38 38),(R (R Z5740 u96 96) u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2883 u24 24),Z6548,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3694,Z7128,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3980 u72 72),Z7576,(R u65 Z68 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4958 u87 87),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u106 Z2171 106),Z6002,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3162 127),Z6713,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4188,Z7702,(R u15 Z320 15)⟩,⟨Z1390,Z5134,Z1390,Z1390⟩,⟨(R u108 Z2497 108),Z6148,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u63 Z3271 63),Z6848,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4600 u38 38),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1631 u24 24),(R (R Z5506 u87 87) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u84 Z2682 84),Z6445,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3538,Z7035,Z3538,Z3538⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4804 u38 38) u72 72) u87 87),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1957,(R Z5802 u38 38),Z1957,Z1957⟩,⟨(R u113 Z2958 113),Z6578,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3756,Z7151,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4038 u72 72) u120 120),Z7602,Z141⟩,⟨(R u26 Z1239 26),(R Z4999 u120 120),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6032,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3200,Z6739,Z3200,Z3200⟩⟩,⟨⟨(R u1 Z426 1),(R Z4362 u87 87),Z7732,(R u1 Z426 1)⟩,⟨Z1430,(R Z5164 u38 38),Z1430,Z1430⟩,⟨(R u113 Z2531 113),Z6255,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3327,Z6881,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z619 15),Z4688,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1765,Z5628,Z1765,Z1765⟩,⟨(R u113 Z2744 113),Z6471,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3614,Z7079,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4851 u72 72) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2006,Z5824,Z2006,Z2006⟩,⟨Z3018,Z6608,Z3018,Z3018⟩,⟨Z3813,Z7306,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,Z7422,(R u65 Z21 65)⟩,⟨Z917,(R Z4889 u72 72),Z917,Z917⟩,⟨(R u36 Z2047 36),Z5865,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3093,Z6651,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z227 65),Z4102,(R Z7648 u110 110),(R u65 Z227 65)⟩,⟨(R u26 (R u18 Z1297 18) 26),Z5034,(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨(R Z2344 u110 110),Z6098,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3237 63),(R Z6814 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4478 u38 38),Z7768,(R u106 Z500 106)⟩,⟨Z1499,(R (R Z5443 u87 87) u96 96),Z1499,Z1499⟩,⟨(R u113 Z2568 113),Z6316,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3434,Z6971,Z3434,Z3434⟩⟩,⟨⟨Z689,Z4730,Z689,Z689⟩,⟨(R u36 Z1830 36),(R (R Z5717 u38 38) u96 96),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u63 Z2811 63),Z6527,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3658,Z7115,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3903,Z7452,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4910 u96 96),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z2107 u42 42),Z5978,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3119,(R Z6696 u110 110),Z3119,Z3119⟩⟩,⟨⟨(R u86 Z290 86),(R Z4148 u96 96),Z7685,(R u86 Z290 86)⟩,⟨Z1355,(R Z5094 u87 87),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6132,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),Z6833,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4532 u96 96),(R Z7828 u110 110),(R u79 Z551 79)⟩,⟨(R u86 Z1546 86),(R (R Z5480 u38 38) u87 87),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2632 113),Z6410,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3496,(R Z7005 u110 110),Z3496,Z3496⟩⟩,⟨⟨(R Z719 u110 110),(R Z4756 u72 72),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1901,(R Z5745 u96 96),Z1901,Z1901⟩,⟨(R u49 Z2920 49),Z6559,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3703,Z7134,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4003 u72 72),Z7581,(R u1 Z91 1)⟩,⟨(R u86 Z1112 86),(R Z4964 u87 87),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6015 u110 110),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3166 127),Z6722,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z357,(R (R Z4326 u87 87) u96 96),Z7711,Z357⟩,⟨(R u26 Z1395 26),(R (R Z5139 u38 38) u96 96),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2509 49),Z6159,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),Z6853,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4614 u38 38),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5589 u38 38),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2701 49),Z6451,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3572,Z7058,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1966,(R Z5806 u38 38),Z1966,Z1966⟩,⟨(R u26 Z2978 26),(R Z6587 u110 110),(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3761,Z7156,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z4046 u72 72),Z7622,(R u36 Z154 36)⟩,⟨Z1247,(R Z5004 u96 96),Z1247,Z1247⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6056,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3210,Z6745,Z3210,Z3210⟩⟩,⟨⟨(R u65 Z441 65),Z4422,Z7738,(R u65 Z441 65)⟩,⟨Z1452,Z5178,Z1452,Z1452⟩,⟨(R u113 Z2535 113),Z6267,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3372,Z6888,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z632 15),Z4696,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1791,(R Z5647 u120 120),Z1791,Z1791⟩,⟨Z2755,Z6484,Z2755,Z2755⟩,⟨Z3618,Z7096,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2013,Z5830,Z2013,Z2013⟩,⟨(R u63 Z3031 63),Z6620,(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3823,Z7332,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,Z7434,(R u65 Z25 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z4893 u72 72),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R Z2054 u38 38),(R Z5870 u120 120),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R Z3097 u44 44),Z6662,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4110 u120 120),Z7653,(R u65 Z238 65)⟩,⟨(R u26 Z1301 26),(R Z5044 u120 120),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2352,Z6107,Z2352,Z2352⟩,⟨(R u63 Z3244 63),Z6819,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4498,Z7781,(R u15 Z513 15)⟩,⟨Z1504,(R Z5453 u87 87),Z1504,Z1504⟩,⟨(R u113 Z2573 113),(R Z6335 u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3458,Z6979,Z3458,Z3458⟩⟩,⟨⟨Z693,(R Z4738 u72 72),Z693,Z693⟩,⟨(R (R u36 Z1839 36) u44 44),(R (R (R Z5722 u38 38) u96 96) u120 120),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R u127 Z2846 127),Z6535,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3666,Z7119,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3939 u38 38),Z7473,(R u1 Z42 1)⟩,⟨Z1023,Z4917,Z1023,Z1023⟩,⟨(R u106 Z2113 106),Z5986,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3128 63),Z6702,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z295 u72 72),Z4168,Z7689,(R Z295 u72 72)⟩,⟨Z1364,(R (R Z5099 u87 87) u120 120),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6138,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),Z6838,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z562,(R Z4540 u96 96),Z7832,Z562⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5496 u87 87) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),Z6418,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3505,Z7015,Z3505,Z3505⟩⟩,⟨⟨(R Z723 u110 110),(R Z4762 u72 72),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1919,(R Z5749 u96 96),Z1919,Z1919⟩,⟨Z2935,Z6564,Z2935,Z2935⟩,⟨Z3721,Z7139,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4016 u38 38) u72 72),Z7587,(R u65 Z115 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4983,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2205,Z6020,Z2205,Z2205⟩,⟨Z3189,Z6729,Z3189,Z3189⟩⟩,⟨⟨(R Z377 u24 24),(R Z4338 u87 87),Z7717,(R Z377 u24 24)⟩,⟨Z1401,(R Z5146 u96 96),Z1401,Z1401⟩,⟨(R u49 Z2518 49),Z6164,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3317,Z6862,Z3317,Z3317⟩⟩,⟨⟨(R u108 Z604 108),(R Z4638 u120 120),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5602 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2718 49),Z6456,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3589,Z7069,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z747 79),(R Z4830 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1974 u110 110),(R Z5810 u38 38),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2992,Z6592,Z2992,Z2992⟩,⟨Z3765,Z7162,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4070,Z7633,(R u84 Z175 84)⟩,⟨Z1277,(R (R Z5009 u96 96) u120 120),Z1277,Z1277⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6064,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3218,Z6778,Z3218,Z3218⟩⟩,⟨⟨(R u65 Z450 65),Z4446,Z7745,(R u65 Z450 65)⟩,⟨Z1468,(R Z5184 u120 120),Z1468,Z1468⟩,⟨(R u113 Z2540 113),(R Z6280 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3392,Z6893,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z647 79),Z4704,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1811,(R Z5659 u96 96),Z1811,Z1811⟩,⟨(R (R Z2776 u22 22) u38 38),Z6491,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3635,Z7100,Z3635,Z3635⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4870 u38 38) u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2024,Z5834,Z2024,Z2024⟩,⟨(R u127 Z3051 127),Z6627,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3830,Z7346,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3847,Z7360,(R u1 Z5 1)⟩,⟨(R u79 Z788 79),(R (R Z4875 u38 38) u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2030,Z5855,Z2030,Z2030⟩,⟨(R u127 Z3063 127),(R Z6640 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4086 u38 38),Z7640,(R u1 Z200 1)⟩,⟨Z1287,(R Z5025 u38 38),Z1287,Z1287⟩,⟨Z2304,Z6080,Z2304,Z2304⟩,⟨(R Z3227 u110 110),Z6786,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4460 u120 120),Z7753,(R u26 Z473 26)⟩,⟨Z1479,(R Z5190 u120 120),Z1479,Z1479⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6291,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3412,Z6899,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z659 79),Z4716,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1817,(R (R Z5677 u38 38) u120 120),Z1817,Z1817⟩,⟨(R u86 Z2789 86),Z6498,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3644,Z7107,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,Z7442,(R u65 Z30 65)⟩,⟨(R Z969 u87 87),(R (R Z4898 u72 72) u120 120),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R Z2080 u72 72) u120 120),Z5955,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨Z3108,Z6670,Z3108,Z3108⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4119,Z7670,(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 (R u18 Z1306 18) 26),Z5050,(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨(R Z2371 u42 42),Z6122,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3251 127),Z6826,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4510,Z7795,(R u15 Z529 15)⟩,⟨(R u26 Z1513 26),(R (R Z5460 u87 87) u96 96),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2598 49),Z6344,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,Z6991,Z3465,Z3465⟩⟩,⟨⟨Z703,(R Z4745 u72 72),Z703,Z703⟩,⟨(R Z1892 u38 38),(R Z5730 u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2871,Z6544,Z2871,Z2871⟩,⟨Z3684,Z7125,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3975 u72 72),Z7571,(R u65 Z63 65)⟩,⟨(R u86 Z1057 86),(R Z4954 u87 87),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5994,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3152 127),Z6708,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4182,Z7695,(R u15 Z309 15)⟩,⟨Z1382,Z5125,Z1382,Z1382⟩,⟨(R Z2477 u44 44),Z6144,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3268 63),Z6845,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4550 u96 96),(R Z7851 u110 110),(R Z588 u44 44)⟩,⟨(R Z1628 u24 24),(R (R Z5503 u87 87) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u36 Z2659 36),(R Z6436 u110 110),(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3524,(R Z7031 u110 110),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z731 15),(R Z4767 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1953,(R Z5792 u38 38),Z1953,Z1953⟩,⟨(R u113 Z2953 113),Z6572,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3746,(R Z7148 u110 110),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4032 u72 72),Z7595,(R u65 Z129 65)⟩,⟨Z1235,(R Z4991 u96 96),Z1235,Z1235⟩,⟨Z2241,Z6028,Z2241,Z2241⟩,⟨Z3197,Z6736,Z3197,Z3197⟩⟩,⟨⟨(R u1 Z415 1),(R Z4355 u87 87),(R Z7729 u110 110),(R u1 Z415 1)⟩,⟨Z1413,(R Z5161 u38 38),Z1413,Z1413⟩,⟨(R u113 Z2528 113),Z6244,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3324,(R Z6878 u110 110),Z3324,Z3324⟩⟩,⟨⟨(R u108 Z611 108),(R Z4682 u120 120),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u106 Z1756 106),(R Z5621 u38 38),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2738 113),Z6464,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3596,Z7074,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z752 79),(R Z4843 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2001,(R (R Z5815 u38 38) u120 120),Z2001,Z2001⟩,⟨(R u106 Z3005 106),Z6600,(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3774,Z7172,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3858,Z7397,(R (R u1 Z18 1) u17 17)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4880 u72 72) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2038,(R Z5860 u120 120),Z2038,Z2038⟩,⟨Z3084,Z6647,Z3084,Z3084⟩⟩,⟨⟨(R u65 Z221 65),Z4092,Z7644,(R u65 Z221 65)⟩,⟨(R u26 (R u18 Z1293 18) 26),Z5030,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2341,Z6091,Z2341,Z2341⟩,⟨(R u63 Z3233 63),Z6807,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4468,(R Z7765 u110 110),(R u106 Z492 106)⟩,⟨Z1495,(R Z5439 u87 87),Z1495,Z1495⟩,⟨(R u49 Z2549 49),Z6310,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3420,Z6960,Z3420,Z3420⟩⟩,⟨⟨Z679,(R Z4724 u120 120),Z679,Z679⟩,⟨(R u36 Z1824 36),(R Z5705 u120 120),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2800 u120 120),(R Z6519 u110 110),(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3651,Z7111,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,Z3885,(R Z7449 u110 110),Z35⟩,⟨(R u84 Z1004 84),(R (R Z4902 u72 72) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2096,Z5967,Z2096,Z2096⟩,⟨(R u108 Z3114 108),(R Z6691 u110 110),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u86 Z281 86),Z4140,Z7677,(R u86 Z281 86)⟩,⟨Z1341,(R Z5054 u120 120),Z1341,Z1341⟩,⟨Z2401,Z6128,Z2401,Z2401⟩,⟨(R u127 Z3255 127),Z6830,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4522 u96 96),Z7816,(R u79 Z543 79)⟩,⟨(R u86 Z1534 86),(R (R Z5476 u38 38) u87 87),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2622 113),Z6402,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3491,Z6998,Z3491,Z3491⟩⟩,⟨⟨Z711,(R Z4749 u72 72),Z711,Z711⟩,⟨Z1897,(R Z5741 u96 96),Z1897,Z1897⟩,⟨(R Z2884 u24 24),(R Z6555 u110 110),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3697,Z7130,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3990 u72 72) u87 87),Z7577,(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4961 u87 87),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u106 Z2172 106),Z6004,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3163 127),Z6719,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4318 u87 87),Z7704,(R u79 Z341 79)⟩,⟨Z1392,(R Z5135 u120 120),Z1392,Z1392⟩,⟨(R u108 Z2498 108),(R Z6154 u110 110),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u63 Z3272 63),Z6849,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z593,(R Z4602 u38 38),Z593,Z593⟩,⟨Z1659,(R (R Z5507 u87 87) u120 120),Z1659,Z1659⟩,⟨(R u84 Z2688 84),Z6446,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3540,Z7036,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4807 u72 72) u87 87),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1960,(R Z5803 u38 38),Z1960,Z1960⟩,⟨Z2965,Z6579,Z2965,Z2965⟩,⟨Z3758,Z7152,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4040 u72 72) u120 120),Z7604,Z146⟩,⟨(R u26 Z1241 26),Z5000,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u108 Z2274 108),Z6040,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3201,Z6740,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z434 65),(R Z4363 u87 87),Z7733,(R u65 Z434 65)⟩,⟨(R u84 Z1440 84),Z5167,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2532 113),Z6256,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3328,Z6882,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z621 15),Z4690,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u36 Z1770 36),Z5630,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2745 113),Z6472,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3615,Z7080,Z3615,Z3615⟩⟩,⟨⟨Z758,(R (R Z4853 u72 72) u96 96),Z758,Z758⟩,⟨Z2007,(R Z5825 u120 120),Z2007,Z2007⟩,⟨(R u63 Z3024 63),(R Z6615 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3814,Z7320,Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,Z7423,(R u65 Z22 65)⟩,⟨Z934,(R Z4890 u72 72),Z934,Z934⟩,⟨(R u36 Z2048 36),(R Z5867 u120 120),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z3094 u44 44),Z6652,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z232 65),Z4104,Z7649,(R u65 Z232 65)⟩,⟨(R u26 Z1298 26),Z5035,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2345 u110 110),Z6099,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3238 63),Z6815,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4482,Z7773,(R u106 Z503 106)⟩,⟨Z1500,(R Z5450 u87 87),Z1500,Z1500⟩,⟨(R u113 Z2569 113),Z6323,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3437,Z6972,Z3437,Z3437⟩⟩,⟨⟨Z690,Z4732,Z690,Z690⟩,⟨(R u36 Z1831 36),(R (R Z5719 u38 38) u96 96),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u63 Z2814 63),Z6531,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3661,Z7116,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3915 u87 87),Z7458,(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4912 u38 38),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2108 u42 42),Z5980,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3124,(R Z6698 u110 110),Z3124,Z3124⟩⟩,⟨⟨Z291,(R Z4154 u38 38),Z7686,Z291⟩,⟨Z1356,(R Z5096 u87 87),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6134,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),(R Z6835 u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4534 u96 96),(R Z7829 u110 110),(R u79 Z555 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5484 u87 87),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2633 113),Z6411,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3498,Z7006,Z3498,Z3498⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z4757 u72 72) u96 96),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1905,(R Z5746 u96 96),Z1905,Z1905⟩,⟨(R u49 Z2921 49),Z6560,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3706,Z7135,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4006 u72 72) u96 96),(R Z7584 u110 110),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4965 u87 87),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u106 Z2182 106),(R Z6016 u110 110),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3175,Z6724,Z3175,Z3175⟩⟩,⟨⟨Z366,(R (R Z4327 u87 87) u96 96),(R Z7714 u110 110),Z366⟩,⟨(R u26 Z1397 26),(R Z5143 u96 96),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2510 49),Z6160,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3293 127),Z6854,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4616 u38 38),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5592,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2705 49),Z6452,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3575,Z7061,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4811 u72 72) u87 87),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1969,(R Z5807 u38 38),Z1969,Z1969⟩,⟨(R u26 Z2980 26),(R Z6588 u110 110),(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨Z3762,Z7157,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4052,(R Z7629 u110 110),(R u36 Z156 36)⟩,⟨Z1248,(R Z5006 u96 96),Z1248,Z1248⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6059,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3212,Z6746,Z3212,Z3212⟩⟩,⟨⟨(R u65 Z446 65),(R Z4426 u96 96),Z7739,(R u65 Z446 65)⟩,⟨Z1464,Z5179,Z1464,Z1464⟩,⟨(R u113 Z2536 113),Z6268,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3375,Z6889,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z634 15),(R Z4698 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1808,Z5648,Z1808,Z1808⟩,⟨Z2764,Z6487,Z2764,Z2764⟩,⟨Z3619,Z7097,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4857 u72 72) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2015,Z5831,Z2015,Z2015⟩,⟨(R u63 Z3037 63),Z6623,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3826,Z7333,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,Z7436,(R u65 Z26 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z4894 u72 72),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2058,Z5871,Z2058,Z2058⟩,⟨Z3099,Z6663,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z239 65),(R Z4112 u120 120),Z7657,(R u65 Z239 65)⟩,⟨(R u26 (R u18 Z1302 18) 26),Z5045,(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2358,Z6108,Z2358,Z2358⟩,⟨(R u63 Z3247 63),Z6820,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4500,Z7784,(R u15 Z517 15)⟩,⟨(R u26 Z1506 26),(R (R (R Z5455 u38 38) u87 87) u96 96),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2575 113),(R Z6336 u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3460,Z6981,Z3460,Z3460⟩⟩,⟨⟨Z694,(R Z4739 u72 72),Z694,Z694⟩,⟨(R (R u36 Z1840 36) u44 44),(R (R Z5723 u38 38) u96 96),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u127 Z2849 127),Z6536,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3668,Z7120,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3955,Z7487,(R u18 (R u1 Z43 1) 18)⟩,⟨Z1037,(R Z4918 u120 120),Z1037,Z1037⟩,⟨(R u106 Z2115 106),Z5988,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3137 63),Z6703,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z300,Z4170,Z7690,Z300⟩,⟨Z1369,(R Z5100 u87 87),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6139,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,Z6839,Z3264,Z3264⟩⟩,⟨⟨Z565,(R (R Z4542 u96 96) u120 120),(R Z7839 u110 110),Z565⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5498 u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2645,Z6422,Z2645,Z2645⟩,⟨Z3506,(R Z7018 u110 110),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z726 15),(R Z4763 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1920,(R (R Z5750 u96 96) u120 120),Z1920,Z1920⟩,⟨(R u113 Z2940 113),Z6566,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3733,Z7142,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4018 u72 72),Z7588,(R u65 Z116 65)⟩,⟨Z1141,Z4985,Z1141,Z1141⟩,⟨(R Z2214 u44 44),Z6023,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3191,Z6730,Z3191,Z3191⟩⟩,⟨⟨(R Z378 u24 24),(R Z4346 u87 87),Z7720,(R Z378 u24 24)⟩,⟨Z1404,(R Z5147 u96 96),Z1404,Z1404⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6166,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3318,Z6866,Z3318,Z3318⟩⟩,⟨⟨(R u108 Z606 108),Z4674,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5604 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),Z6458,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3591,Z7070,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z748 79),(R Z4834 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1975 u110 110),(R (R Z5811 u38 38) u120 120),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u106 Z2994 106),Z6595,(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3767,(R Z7168 u110 110),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4072,Z7634,(R u84 Z181 84)⟩,⟨(R Z1282 u90 90),(R Z5010 u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2295,Z6066,Z2295,Z2295⟩,⟨Z3221,Z6781,Z3221,Z3221⟩⟩,⟨⟨(R u65 Z452 65),Z4450,Z7747,(R u65 Z452 65)⟩,⟨Z1470,Z5185,Z1470,Z1470⟩,⟨Z2541,Z6283,Z2541,Z2541⟩,⟨Z3394,Z6894,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z648 79),Z4706,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1812 u100 100),(R (R Z5660 u96 96) u120 120),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6492,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3637,(R Z7103 u110 110),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4871 u38 38) u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2025,(R Z5835 u120 120),Z2025,Z2025⟩,⟨(R u127 Z3056 127),Z6628,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3831,Z7351,Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3848,Z7361,(R u1 Z8 1)⟩,⟨(R u79 Z791 79),(R Z4877 u72 72),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u36 Z2035 36),Z5856,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3068,Z6642,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z201 1),(R Z4087 u38 38),Z7641,(R u1 Z201 1)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R (R Z5026 u38 38) u120 120),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2318,(R Z6087 u110 110),Z2318,Z2318⟩,⟨(R Z3228 u110 110),Z6790,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R Z481 u42 42),Z4462,Z7758,(R Z481 u42 42)⟩,⟨Z1480,(R Z5191 u120 120),Z1480,Z1480⟩,⟨(R u49 Z2546 49),Z6292,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3415,Z6900,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z660 79),Z4718,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u36 Z1819 36),(R Z5678 u38 38),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u86 Z2797 86),Z6503,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3645,Z7108,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,Z7443,(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4899 u72 72),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),Z5958,(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,⟨(R u108 Z3109 108),Z6671,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4120,Z7671,(R (R Z271 u22 22) u38 38)⟩,⟨(R u26 Z1307 26),(R Z5051 u120 120),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2372 u38 38),Z6123,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3252 127),Z6827,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4518 u38 38) u96 96),Z7802,(R u15 Z530 15)⟩,⟨Z1516,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1516,Z1516⟩,⟨(R u49 Z2609 49),Z6346,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3467,Z6992,Z3467,Z3467⟩⟩,⟨⟨Z705,(R Z4746 u72 72),Z705,Z705⟩,⟨(R Z1893 u38 38),(R Z5731 u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2881 u24 24),Z6546,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3686,Z7126,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3976 u72 72),(R Z7574 u110 110),(R u65 Z65 65)⟩,⟨(R Z1075 u87 87),(R (R Z4955 u87 87) u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5996,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3153 127),Z6710,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4184,Z7696,(R u15 Z314 15)⟩,⟨Z1388,(R Z5127 u96 96),Z1388,Z1388⟩,⟨Z2478,Z6146,Z2478,Z2478⟩,⟨(R u63 Z3269 63),Z6846,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4552 u96 96),Z7852,(R Z589 u44 44)⟩,⟨Z1629,(R Z5504 u87 87),Z1629,Z1629⟩,⟨(R u36 Z2664 36),Z6438,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3525,(R Z7033 u110 110),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4801 u72 72) u87 87),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1954,(R (R Z5793 u38 38) u120 120),Z1954,Z1954⟩,⟨(R u113 Z2955 113),Z6575,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3747,Z7149,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4034 u72 72),Z7596,(R u65 Z130 65)⟩,⟨(R u26 Z1236 26),(R Z4993 u38 38),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6030,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3198,Z6737,Z3198,Z3198⟩⟩,⟨⟨(R u1 Z421 1),(R Z4356 u87 87),Z7730,(R u1 Z421 1)⟩,⟨(R u84 Z1428 84),(R (R Z5162 u38 38) u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2529 113),Z6246,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3325,(R Z6879 u110 110),Z3325,Z3325⟩⟩,⟨⟨Z612,(R Z4684 u120 120),Z612,Z612⟩,⟨(R u106 Z1758 106),(R Z5624 u38 38),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2739 113),Z6467,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3602,Z7075,Z3602,Z3602⟩⟩,⟨⟨(R u79 Z753 79),(R Z4845 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2002,(R Z5816 u38 38),Z2002,Z2002⟩,⟨(R u106 Z3008 106),Z6604,(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3794,Z7296,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,Z7411,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4881 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2039,(R Z5863 u120 120),Z2039,Z2039⟩,⟨Z3086,Z6648,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z225 65),Z4098,Z7645,(R u65 Z225 65)⟩,⟨(R u26 Z1295 26),Z5032,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R Z2342 u110 110),Z6092,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3234 63),Z6808,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z496,(R Z4470 u96 96),Z7766,Z496⟩,⟨Z1496,(R (R Z5440 u87 87) u120 120),Z1496,Z1496⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6311,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3432,Z6963,Z3432,Z3432⟩⟩,⟨⟨Z680,(R Z4726 u120 120),Z680,Z680⟩,⟨(R u36 Z1825 36),(R Z5706 u120 120),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2806,Z6522,Z2806,Z2806⟩,⟨Z3652,Z7112,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3886,Z7450,(R u1 Z36 1)⟩,⟨(R u84 Z1005 84),(R Z4903 u72 72),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z2104 u42 42),Z5968,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u108 Z3116 108),(R Z6692 u110 110),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z282,Z4142,(R Z7683 u110 110),Z282⟩,⟨Z1343,(R (R Z5091 u87 87) u96 96),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6130,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),Z6831,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4524 u96 96),Z7817,(R u79 Z544 79)⟩,⟨(R u86 Z1535 86),(R (R Z5477 u38 38) u87 87),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2623 113),Z6404,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3493,Z6999,Z3493,Z3493⟩⟩,⟨⟨Z714,(R Z4750 u72 72),Z714,Z714⟩,⟨Z1899,(R Z5743 u96 96),Z1899,Z1899⟩,⟨(R Z2885 u24 24),(R Z6556 u110 110),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3699,Z7131,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z3998 u72 72),Z7578,(R Z87 u82 82)⟩,⟨(R u86 Z1110 86),(R Z4962 u87 87),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6007,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3164 127),Z6720,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4320 u87 87),(R Z7708 u110 110),(R u79 Z344 79)⟩,⟨Z1393,Z5136,Z1393,Z1393⟩,⟨(R u108 Z2499 108),(R Z6155 u110 110),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u63 Z3273 63),Z6850,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z594,(R Z4606 u38 38),Z594,Z594⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5508 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6447,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3542,Z7056,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4808 u72 72) u87 87),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1962,(R (R Z5804 u38 38) u120 120),Z1962,Z1962⟩,⟨(R u26 Z2969 26),Z6580,(R u26 Z2969 26),(R u26 Z2969 26)⟩,⟨Z3759,(R Z7154 u110 110),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4042 u72 72),Z7611,(R u36 Z150 36)⟩,⟨(R u26 Z1242 26),Z5001,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u108 Z2275 108),Z6043,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3203,Z6741,Z3203,Z3203⟩⟩,⟨⟨(R u65 Z437 65),(R Z4364 u87 87),Z7734,(R u65 Z437 65)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5169 u120 120),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2533 113),Z6260,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,Z6883,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z622 15),Z4692,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1783,Z5639,Z1783,Z1783⟩,⟨Z2750,Z6482,Z2750,Z2750⟩,⟨Z3616,Z7081,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4854 u72 72) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2009,Z5826,Z2009,Z2009⟩,⟨(R u63 Z3025 63),(R Z6616 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3816,Z7321,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,Z7424,(R u65 Z23 65)⟩,⟨Z935,(R (R Z4891 u72 72) u120 120),Z935,Z935⟩,⟨(R u36 Z2049 36),Z5868,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z3095 u44 44),(R Z6659 u110 110),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z233 65),Z4106,Z7650,(R u65 Z233 65)⟩,⟨(R u26 (R u18 Z1299 18) 26),Z5042,(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2347,Z6100,Z2347,Z2347⟩,⟨(R u63 Z3241 63),Z6817,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z506 u90 90),Z4490,Z7779,(R Z506 u90 90)⟩,⟨(R u26 Z1501 26),(R (R Z5451 u87 87) u120 120),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2570 113),Z6324,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3452,Z6973,Z3452,Z3452⟩⟩,⟨⟨Z691,(R Z4733 u72 72),Z691,Z691⟩,⟨(R u36 Z1834 36),(R (R Z5720 u38 38) u96 96),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u63 Z2815 63),Z6532,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3663,Z7117,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3923,Z7467,(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4913,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2109,Z5983,Z2109,Z2109⟩,⟨(R u63 Z3125 63),(R Z6699 u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4155 u38 38),Z7687,(R u86 Z292 86)⟩,⟨Z1361,(R Z5097 u87 87),Z1361,Z1361⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6135,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),Z6836,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4536 u96 96),Z7830,(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5486 u87 87),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),Z6412,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3500,Z7007,Z3500,Z3500⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4759 u38 38) u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1906,(R (R Z5747 u96 96) u120 120),Z1906,Z1906⟩,⟨(R u49 Z2927 49),Z6562,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3716,Z7136,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4008 u72 72) u96 96),Z7585,(R u1 Z102 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4980 u96 96),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6018,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3177,(R Z6727 u110 110),Z3177,Z3177⟩⟩,⟨⟨Z368,(R (R Z4328 u87 87) u96 96),Z7715,Z368⟩,⟨(R u26 Z1398 26),(R Z5144 u96 96),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2511 49),Z6162,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3296 127),Z6855,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z602,(R Z4618 u38 38),Z602,Z602⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5599 u38 38) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),Z6454,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3578,Z7066,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4812 u72 72) u87 87),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1971 u110 110),(R (R Z5808 u38 38) u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u26 Z2983 26),Z6590,(R u26 Z2983 26),(R u26 Z2983 26)⟩,⟨Z3763,(R Z7159 u110 110),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4062 u87 87),Z7631,(R u36 Z159 36)⟩,⟨Z1273,(R Z5007 u96 96),Z1273,Z1273⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6062,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3214,Z6747,Z3214,Z3214⟩⟩,⟨⟨(R u65 Z447 65),(R Z4428 u96 96),Z7740,(R u65 Z447 65)⟩,⟨Z1465,(R Z5180 u120 120),Z1465,Z1465⟩,⟨(R u113 Z2537 113),Z6271,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3378,Z6890,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z645 79),(R Z4700 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1809,(R Z5650 u120 120),Z1809,Z1809⟩,⟨(R Z2774 u38 38),Z6488,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3620,Z7098,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4858 u72 72) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2016,(R Z5832 u120 120),Z2016,Z2016⟩,⟨(R u127 Z3045 127),Z6624,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3828,Z7342,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,Z7437,(R u65 Z27 65)⟩,⟨(R u84 Z951 84),(R (R Z4895 u72 72) u120 120),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5872 u120 120),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u108 Z3100 108),Z6664,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z244,Z4114,Z7658,Z244⟩,⟨(R u26 (R u18 Z1303 18) 26),Z5046,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2364,Z6112,Z2364,Z2364⟩,⟨(R u127 Z3248 127),Z6821,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4502 u120 120),(R Z7791 u110 110),(R u15 Z518 15)⟩,⟨(R u26 Z1507 26),(R (R Z5456 u87 87) u96 96),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2593 u82 82),Z6338,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3462,Z6982,Z3462,Z3462⟩⟩,⟨⟨Z695,(R (R Z4740 u72 72) u96 96),Z695,Z695⟩,⟨(R (R u36 Z1843 36) u44 44),(R (R Z5724 u38 38) u96 96),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6539,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3670,Z7121,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3963 u120 120),Z7567,(R u1 Z44 1)⟩,⟨Z1038,Z4919,Z1038,Z1038⟩,⟨(R u106 Z2116 106),Z5990,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3139 63),Z6704,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4174,Z7691,(R u15 Z302 15)⟩,⟨Z1370,(R Z5101 u87 87),Z1370,Z1370⟩,⟨Z2454,Z6140,Z2454,Z2454⟩,⟨(R u63 Z3265 63),Z6840,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z579,(R (R Z4544 u96 96) u120 120),Z7842,Z579⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5499 u87 87),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2647,Z6423,Z2647,Z2647⟩,⟨Z3517,Z7019,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z727 15),(R Z4764 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1922,(R (R Z5751 u96 96) u120 120),Z1922,Z1922⟩,⟨(R u113 Z2943 113),Z6567,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3739,Z7144,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4026 u72 72),Z7590,(R u65 Z117 65)⟩,⟨Z1142,Z4987,Z1142,Z1142⟩,⟨(R u108 Z2217 108),Z6024,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3194,Z6732,Z3194,Z3194⟩⟩,⟨⟨(R Z379 u24 24),(R Z4348 u87 87),Z7722,(R Z379 u24 24)⟩,⟨(R u26 Z1406 26),(R Z5157 u38 38),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2525 113),Z6167,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,Z6867,Z3320,Z3320⟩⟩,⟨⟨(R u108 Z607 108),Z4676,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1712,(R (R Z5605 u96 96) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2727 113),Z6459,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3593,Z7071,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4835 u72 72) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1976 u110 110),(R Z5812 u38 38),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u106 Z2997 106),Z6596,(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3769,(R Z7169 u110 110),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z4076,Z7636,(R (R Z189 u72 72) u100 100)⟩,⟨(R Z1283 u90 90),(R Z5011 u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2300,Z6068,Z2300,Z2300⟩,⟨(R Z3224 u110 110),Z6782,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z455,Z4454,(R Z7750 u110 110),Z455⟩,⟨Z1471,(R Z5187 u120 120),Z1471,Z1471⟩,⟨(R u49 Z2542 49),Z6287,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,Z6895,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z656 79),(R Z4710 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1813 u100 100),(R Z5661 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6494,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3639,Z7104,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4872 u38 38) u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2027,(R Z5836 u120 120),Z2027,Z2027⟩,⟨(R u127 Z3057 127),Z6631,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3832,Z7352,Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3849,Z7369,(R u1 Z9 1)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z4878 u72 72),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u36 Z2036 36),(R Z5857 u120 120),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3071,Z6643,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z211 1),(R Z4088 u38 38),Z7642,(R u1 Z211 1)⟩,⟨(R u26 Z1291 26),(R Z5027 u38 38),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2319,(R Z6088 u110 110),Z2319,Z2319⟩,⟨(R Z3229 u110 110),Z6792,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z486,Z4464,(R Z7763 u110 110),Z486⟩,⟨Z1492,Z5192,Z1492,Z1492⟩,⟨(R u49 Z2547 49),Z6298,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3417,Z6931,Z3417,Z3417⟩⟩,⟨⟨Z669,Z4720,Z669,Z669⟩,⟨(R u36 Z1821 36),(R Z5679 u38 38),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u86 Z2798 86),Z6507,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3647,Z7109,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,Z7444,(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4900 u72 72),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),Z5959,(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,⟨(R u108 Z3111 108),Z6672,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4130 u87 87),Z7672,(R (R Z272 u22 22) u38 38)⟩,⟨(R u26 (R u18 Z1308 18) 26),Z5052,(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6124,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3253 127),Z6828,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4519 u38 38) u96 96),Z7807,(R u15 Z531 15)⟩,⟨(R u26 Z1519 26),(R (R Z5462 u87 87) u96 96),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2610 49),Z6347,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3488,Z6994,Z3488,Z3488⟩⟩,⟨⟨Z708,(R Z4747 u72 72),Z708,Z708⟩,⟨(R Z1894 u38 38),(R Z5738 u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2882 u24 24),Z6547,(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3688,Z7127,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3978 u72 72),Z7575,(R u65 Z66 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z4957 u38 38) u87 87),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u106 Z2170 106),Z6000,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3154 127),Z6711,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4186,Z7698,(R u15 Z317 15)⟩,⟨Z1389,(R Z5129 u38 38),Z1389,Z1389⟩,⟨(R Z2479 u44 44),Z6147,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3270 63),Z6847,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4598 u38 38),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1630 u24 24),(R Z5505 u87 87),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2669 u20 20),Z6440,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3536,Z7034,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1956,(R Z5795 u38 38),Z1956,Z1956⟩,⟨(R u113 Z2956 113),Z6576,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3749,Z7150,Z3749,Z3749⟩⟩⟩,⟨⟨⟨Z139,(R Z4036 u72 72),(R Z7601 u110 110),Z139⟩,⟨(R u26 Z1238 26),Z4998,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6031,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3199,Z6738,Z3199,Z3199⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4358 u87 87) u120 120),Z7731,(R u1 Z424 1)⟩,⟨(R u84 Z1429 84),(R Z5163 u38 38),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2530 113),Z6248,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3326,(R Z6880 u110 110),Z3326,Z3326⟩⟩,⟨⟨Z618,Z4686,Z618,Z618⟩,⟨(R Z1761 u100 100),Z5627,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2743 113),Z6468,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3613,(R Z7078 u110 110),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4850 u38 38) u72 72) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2004,Z5823,Z2004,Z2004⟩,⟨(R Z3013 u90 90),Z6607,(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3810,Z7297,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,Z7412,(R u65 Z20 65)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R Z4882 u72 72),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z2040,Z5864,Z2040,Z2040⟩,⟨(R Z3092 u44 44),Z6650,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z226 65),Z4100,Z7646,(R u65 Z226 65)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z5033 u120 120),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨(R Z2343 u110 110),Z6095,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3235 63),Z6809,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4472 u96 96),Z7767,(R u106 Z498 106)⟩,⟨Z1497,(R Z5441 u87 87),Z1497,Z1497⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6312,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3433,Z6970,Z3433,Z3433⟩⟩,⟨⟨Z688,(R Z4728 u120 120),Z688,Z688⟩,⟨(R u36 Z1828 36),Z5707,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u63 Z2808 63),Z6524,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3654,(R Z7114 u110 110),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3895 u72 72),Z7451,(R u1 Z37 1)⟩,⟨(R u84 Z1006 84),(R Z4906 u87 87),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2105 u42 42),Z5972,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u108 Z3117 108),(R Z6695 u110 110),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4146 u96 96),(R Z7684 u110 110),(R u86 Z283 86)⟩,⟨Z1349,(R (R Z5093 u38 38) u87 87),Z1349,Z1349⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6131,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),Z6832,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4530 u96 96),Z7822,(R u79 Z550 79)⟩,⟨Z1536,(R (R Z5479 u38 38) u87 87),Z1536,Z1536⟩,⟨(R u113 Z2624 113),Z6407,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3495,Z7000,Z3495,Z3495⟩⟩,⟨⟨Z718,(R (R Z4753 u72 72) u87 87),Z718,Z718⟩,⟨Z1900,(R (R Z5744 u96 96) u120 120),Z1900,Z1900⟩,⟨Z2912,Z6558,Z2912,Z2912⟩,⟨Z3701,(R Z7133 u110 110),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z88,(R Z4002 u72 72),Z7580,Z88⟩,⟨(R u86 Z1111 86),(R (R Z4963 u87 87) u120 120),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6008,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3165 127),Z6721,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4322 u87 87),Z7709,(R (R Z349 u72 72) u87 87)⟩,⟨Z1394,Z5137,Z1394,Z1394⟩,⟨(R Z2504 u110 110),(R Z6156 u110 110),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u63 Z3274 63),(R Z6852 u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4610 u38 38) u120 120),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5587 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,Z6448,Z2700,Z2700⟩,⟨Z3566,Z7057,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4809 u72 72) u87 87),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1963,(R Z5805 u38 38),Z1963,Z1963⟩,⟨Z2976,(R Z6586 u110 110),Z2976,Z2976⟩,⟨Z3760,Z7155,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z152,(R Z4044 u72 72),Z7617,Z152⟩,⟨(R u26 Z1245 26),(R (R Z5003 u38 38) u96 96),(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨(R u108 Z2278 108),Z6055,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3208,(R Z6744 u110 110),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z440 65),(R Z4366 u87 87),(R Z7737 u110 110),(R u65 Z440 65)⟩,⟨Z1447,Z5170,Z1447,Z1447⟩,⟨(R u113 Z2534 113),Z6264,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,Z6885,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z630 15),Z4694,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1785,(R Z5640 u120 120),Z1785,Z1785⟩,⟨Z2753,Z6483,Z2753,Z2753⟩,⟨Z3617,Z7095,Z3617,Z3617⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4855 u72 72) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2010,Z5828,Z2010,Z2010⟩,⟨(R u63 Z3030 63),Z6618,(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3817,Z7331,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,Z7433,(R u65 Z24 65)⟩,⟨(R (R Z938 u17 17) u20 20),(R Z4892 u72 72),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨Z2050,(R Z5869 u120 120),Z2050,Z2050⟩,⟨(R Z3096 u44 44),(R Z6660 u110 110),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z237 65),Z4108,Z7651,(R u65 Z237 65)⟩,⟨(R u26 Z1300 26),Z5043,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2351,Z6106,Z2351,Z2351⟩,⟨(R u63 Z3242 63),Z6818,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z512,Z4494,Z7780,Z512⟩,⟨Z1503,(R Z5452 u87 87),Z1503,Z1503⟩,⟨(R u113 Z2572 113),Z6328,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3456,(R Z6978 u110 110),Z3456,Z3456⟩⟩,⟨⟨Z692,(R (R Z4736 u72 72) u87 87),Z692,Z692⟩,⟨(R u36 Z1837 36),(R (R Z5721 u38 38) u96 96),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u63 Z2826 63),Z6534,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3665,Z7118,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z3931 u96 96),Z7471,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4916,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u106 Z2110 106),Z5984,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3127 63),(R Z6700 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u86 Z293 86),Z4158,Z7688,(R u86 Z293 86)⟩,⟨Z1363,(R Z5098 u87 87),Z1363,Z1363⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6136,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),Z6837,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4538 u96 96),Z7831,(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5487 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),Z6414,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3501,Z7008,Z3501,Z3501⟩⟩,⟨⟨(R Z722 u110 110),(R Z4760 u72 72),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1918,(R Z5748 u96 96),Z1918,Z1918⟩,⟨(R u49 Z2932 49),Z6563,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3719,Z7138,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4014 u38 38) u72 72),Z7586,(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4982 u38 38),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2189,Z6019,Z2189,Z2189⟩,⟨Z3185,Z6728,Z3185,Z3185⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4334 u38 38) u87 87),Z7716,(R Z376 u24 24)⟩,⟨Z1400,(R (R Z5145 u96 96) u120 120),Z1400,Z1400⟩,⟨(R u49 Z2514 49),Z6163,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6860,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z603,Z4634,Z603,Z603⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5600 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),Z6455,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3579,Z7067,Z3579,Z3579⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4827 u72 72) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1972 u110 110),(R Z5809 u38 38),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2986 u42 42),Z6591,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3764,Z7161,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4064 u87 87),Z7632,(R Z162 u20 20)⟩,⟨Z1274,(R Z5008 u96 96),Z1274,Z1274⟩,⟨(R u108 Z2287 108),Z6063,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3216,Z6766,Z3216,Z3216⟩⟩,⟨⟨(R u65 Z449 65),(R Z4434 u38 38),Z7741,(R u65 Z449 65)⟩,⟨Z1467,Z5181,Z1467,Z1467⟩,⟨(R u113 Z2538 113),Z6272,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3380,Z6891,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z646 79),Z4702,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1810,(R (R Z5654 u38 38) u96 96),Z1810,Z1810⟩,⟨(R Z2775 u22 22),Z6490,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3632,Z7099,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4868 u38 38) u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2022,Z5833,Z2022,Z2022⟩,⟨(R u127 Z3049 127),Z6626,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3829,Z7343,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R Z7440 u110 110),(R u65 Z28 65)⟩,⟨(R u84 Z952 84),(R Z4896 u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2078 u72 72) u100 100),Z5915,(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,⟨(R u108 Z3105 108),Z6667,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z247,Z4116,Z7659,Z247⟩,⟨(R u26 Z1304 26),Z5047,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6118,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3249 127),Z6822,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4506,(R Z7793 u110 110),(R u15 Z519 15)⟩,⟨Z1510,(R (R Z5458 u87 87) u96 96),Z1510,Z1510⟩,⟨Z2594,Z6340,Z2594,Z2594⟩,⟨Z3463,Z6985,Z3463,Z3463⟩⟩,⟨⟨Z697,(R (R Z4742 u38 38) u72 72),Z697,Z697⟩,⟨Z1871,(R Z5726 u96 96),Z1871,Z1871⟩,⟨Z2860,Z6540,Z2860,Z2860⟩,⟨Z3680,Z7122,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3967,Z7568,(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R Z1046 u17 17) u22 22),Z4920,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2135,Z5991,Z2135,Z2135⟩,⟨(R u63 Z3140 63),Z6706,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4176,(R Z7693 u110 110),(R u15 Z305 15)⟩,⟨Z1371,(R Z5116 u96 96),Z1371,Z1371⟩,⟨Z2468,Z6142,Z2468,Z2468⟩,⟨(R u63 Z3266 63),Z6841,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z586,(R Z4546 u96 96),(R Z7849 u110 110),Z586⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5501 u87 87),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2652,Z6424,Z2652,Z2652⟩,⟨Z3519,Z7021,Z3519,Z3519⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4765 u72 72) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1923,(R Z5752 u96 96),Z1923,Z1923⟩,⟨(R u113 Z2947 113),Z6568,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3742,Z7145,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4028 u72 72),(R Z7593 u110 110),(R u65 Z118 65)⟩,⟨(R Z1153 u24 24),(R Z4988 u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2223 108),Z6026,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3195,Z6733,Z3195,Z3195⟩⟩,⟨⟨Z406,(R Z4350 u87 87),(R Z7727 u110 110),Z406⟩,⟨(R u26 Z1407 26),(R Z5159 u38 38),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2526 113),Z6168,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3321,Z6868,Z3321,Z3321⟩⟩,⟨⟨(R u108 Z609 108),Z4678,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5606 u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2731 113),Z6460,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3594,Z7072,Z3594,Z3594⟩⟩,⟨⟨(R u79 Z750 79),(R Z4836 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1977,(R Z5813 u38 38),Z1977,Z1977⟩,⟨Z3002,Z6598,Z3002,Z3002⟩,⟨Z3771,Z7170,Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z194,(R Z4078 u96 96),Z7637,Z194⟩,⟨(R Z1285 u90 90),(R Z5023 u38 38),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2302,Z6071,Z2302,Z2302⟩,⟨Z3225,Z6783,Z3225,Z3225⟩⟩,⟨⟨Z459,Z4456,Z7751,Z459⟩,⟨Z1473,Z5188,Z1473,Z1473⟩,⟨(R u49 Z2543 49),Z6288,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,(R Z6897 u110 110),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z657 79),(R Z4712 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1814 u100 100),(R Z5662 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6495,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3641,Z7105,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4873 u38 38) u72 72) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2028,Z5853,Z2028,Z2028⟩,⟨(R u127 Z3061 127),Z6632,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3837,Z7354,Z3837,Z3837⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32052 ok32052)
