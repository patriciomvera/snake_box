import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s17981 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102260219002908) (lf 57349) (lf 57349)) (node (lf 127554691580040) (lf 103365502009386) (lf 127554691580040) (lf 127554691580040)) (lf 778331) (lf 3277077)) (node (node (lf 79174032212100) (lf 11677630510) (lf 79174032212100) (lf 79174032212100)) (node (lf 1548437) (lf 127557845188696) (lf 1548437) (lf 1548437)) (lf 136904835915945) (lf 3195211)) (node (node (lf 936836693155233932) (lf 1062930883168428052) (lf 936836693155233932) (lf 936836693155233932)) (lf 1581247) (lf 1153054011731837160) (lf 107212048400400)) (node (node (lf 85835946946058649289785356) (lf 747674507715854348) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 43435743043599) (lf 2056315) (lf 105562780467216))) (node (node (node (lf 1204363) (lf 6715389554328785485864) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 127555295051826) (lf 1417261) (lf 1417261)) (lf 1990885) (lf 3260711)) (node (node (lf 13624500363) (lf 9150449853951027707962) (lf 13624500363) (lf 13624500363)) (node (lf 35737953558569) (lf 1044953867785797688) (lf 35737953558569) (lf 35737953558569)) (lf 7181262891) (lf 3195235)) (node (node (lf 14161436819) (lf 14094426194) (lf 14161436819) (lf 14161436819)) (lf 680003) (lf 16309182643) (lf 1116999921246863400)) (node (node (lf 1269911) (lf 7231871355800711905300) (lf 1269911) (lf 1269911)) (lf 1974481) (lf 1056891) (lf 864783491727163416))) (node (node (node (lf 13221601413) (lf 113260972589096) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 115461338054716) (lf 1433647) (lf 1433647)) (lf 15906709733) (lf 3326259)) (node (node (lf 1140973579) (lf 963875879414054976) (lf 1140973579) (lf 1140973579)) (node (lf 32439015923739) (lf 9002983993249698086980) (lf 32439015923739) (lf 32439015923739)) (lf 16175177963) (lf 3375473)) (node (node (lf 12282159251) (lf 1098993765584617535) (lf 12282159251) (lf 12282159251)) (lf 127008023109831) (lf 16712130803) (lf 688163)) (node (node (lf 417827) (lf 882786895388934164) (lf 417827) (lf 417827)) (lf 48933972369429) (lf 2023615) (lf 12214255640))) (node (node (node (lf 11208417415) (lf 9150422824656682041388) (lf 11208417415) (lf 11208417415)) (node (lf 11289920815357025861650) (lf 127556637229126) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 15638257863) (lf 3473729)) (node (node (lf 9346855575561) (lf 1015898) (lf 9346855575561) (lf 9346855575561)) (node (lf 68723839311931) (lf 8707908156658962727000) (lf 68723839311931) (lf 68723839311931)) (lf 16040911023) (lf 3375485)) (node (node (lf 84628054252200188107210772) (lf 107761266884616) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1941707) (lf 113643749955258445950812216) (lf 117660831137878)) (node (node (lf 100616656707719) (lf 11140530214) (lf 100616656707719) (lf 100616656707719)) (lf 119311441649815) (lf 3187075) (lf 1015832)))) (node (node (node (node (lf 548869) (lf 105558753935388) (lf 548869) (lf 548869)) (node (lf 58827026571307) (lf 127554758180906) (lf 58827026571307) (lf 58827026571307)) (lf 1712289) (lf 3424537)) (node (node (lf 92368641532036) (lf 864791190053584950) (lf 92368641532036) (lf 92368641532036)) (node (lf 134153036513428) (lf 134155988795496) (lf 134153036513428) (lf 134153036513428)) (lf 136905372803241) (lf 3162451)) (node (node (lf 1543675923) (lf 860290894329774122) (lf 1543675923) (lf 1543675923)) (lf 1581121) (lf 1153054011597586640) (lf 1597464)) (node (node (lf 270359) (lf 9395699724) (lf 270359) (lf 270359)) (lf 1071971074416656526) (lf 16846315707) (lf 131951059927056))) (node (node (node (lf 872488965) (lf 774711503206318120) (lf 872488965) (lf 872488965)) (node (lf 59927477723149) (lf 13288128568) (lf 59927477723149) (lf 59927477723149)) (lf 1892547) (lf 3244331)) (node (node (lf 9887580933094851559428) (lf 102262903570490) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 66524279136297) (lf 7969885255928744820796) (lf 66524279136297) (lf 66524279136297)) (lf 15906726059) (lf 3178857)) (node (node (lf 10182728842672787832836) (lf 15838576703) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1728707) (lf 68727597867093) (lf 878304193596047406)) (node (node (lf 855771900466610318) (lf 93468420816916) (lf 855771900466610318) (lf 855771900466610318)) (lf 50033618231379) (lf 1007735) (lf 1116985074618007576))) (node (node (node (lf 1105927) (lf 136350717116456) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594819598) (lf 134153036005436) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 16443613413) (lf 3277113)) (node (node (lf 5301723143) (lf 13825163342) (lf 5301723143) (lf 5301723143)) (node (lf 103916399583387) (lf 9002947965552190685254) (lf 103916399583387) (lf 103916399583387)) (lf 1957999) (lf 3539313)) (node (node (lf 14429905047) (lf 1062977068226936936) (lf 14429905047) (lf 14429905047)) (lf 1035945575395639430) (lf 16577880279) (lf 16107724912)) (node (node (lf 1417349) (lf 7674728321559367811092) (lf 1417349) (lf 1417349)) (lf 64327403610181) (lf 8658067569) (lf 12482723864))) (node (node (node (lf 13745036271623) (lf 864785694777147436) (lf 13745036271623) (lf 13745036271623)) (node (lf 12550824083) (lf 118760812511306) (lf 12550824083) (lf 12550824083)) (lf 16577781959) (lf 3178821)) (node (node (lf 10035172900632860393480) (lf 1117010363385856086) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 35738221912093) (lf 62129856946281) (lf 3359103)) (node (node (lf 3959660571) (lf 118756383326216) (lf 3959660571) (lf 3959660571)) (lf 14027366541) (lf 136905775554793) (lf 864770297587499024)) (node (node (lf 1035927981531660455) (lf 114360350015526) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1108003719927611542) (lf 3350935) (lf 1117024657037197336)))) (node (node (node (node (lf 77978150488493595035746308) (lf 737308) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102815948431499) (lf 7969885246033140170794) (lf 102815948431499) (lf 102815948431499)) (lf 876645) (lf 3490077)) (node (node (lf 2885804043) (lf 117659958689846) (lf 2885804043) (lf 2885804043)) (node (lf 65424633258023) (lf 8707836078174203740210) (lf 65424633258023) (lf 65424633258023)) (lf 1117020816129425576) (lf 3277145)) (node (node (lf 5570453523) (lf 1564728) (lf 5570453523) (lf 5570453523)) (lf 11806492703664705568800) (lf 16577896691) (lf 1597468)) (node (node (lf 221199) (lf 114358605185036) (lf 221199) (lf 221199)) (lf 62127843434513) (lf 70926889558125) (lf 79173159387152))) (node (node (node (lf 4630618117) (lf 9150404808059149271080) (lf 4630618117) (lf 4630618117)) (node (lf 11611234445) (lf 14496235576) (lf 11611234445) (lf 11611234445)) (lf 1089999768121016514) (lf 3440943)) (node (node (lf 9887652997286160605188) (lf 12885590080) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 66524816023577) (lf 7969885260326791331908) (lf 66524816023577) (lf 66524816023577)) (lf 15772246187) (lf 3342697)) (node (node (lf 10182981046451145187332) (lf 1044940128856637490) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 1459221259480481796) (lf 13724936101522781798484) (lf 107214061666350)) (node (node (lf 2214797329) (lf 107762072190996) (lf 2214797329) (lf 2214797329)) (lf 133605092909203) (lf 115457138689183988937637950) (lf 94563637493784))) (node (node (node (lf 4764803079) (lf 9150666016837537234984) (lf 4764803079) (lf 4764803079)) (node (lf 855780147877691534) (lf 115461874925636) (lf 855780147877691534) (lf 855780147877691534)) (lf 1876165) (lf 3391803)) (node (node (lf 11745239183) (lf 16107044948) (lf 11745239183) (lf 11745239183)) (node (lf 7010609527555859234970) (lf 8707836089169320017990) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 110620845065368920025317422) (lf 3252619)) (node (node (lf 18143619751945) (lf 81372987424776) (lf 18143619751945) (lf 18143619751945)) (lf 12175328519691862294538) (lf 16577650871) (lf 113262784577614)) (node (node (lf 30239724216359) (lf 9002902902068126203924) (lf 30239724216359) (lf 30239724216359)) (lf 1761367) (lf 8657969217) (lf 1116998268757737496))) (node (node (node (lf 9739988966106397196292) (lf 11543461932) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 133602945163411) (lf 118761215164496) (lf 133602945163411) (lf 133602945163411)) (lf 1908841) (lf 3293509)) (node (node (lf 10035389081661512712200) (lf 12818907144) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 12953559227) (lf 13577312605488510992464) (lf 3539327)) (node (node (lf 6107389979) (lf 7969876220142187741192) (lf 6107389979) (lf 6107389979)) (lf 1941701) (lf 141303956283609) (lf 837748699420655632)) (node (node (lf 1384489) (lf 134151559610406) (lf 1384489) (lf 1384489)) (lf 66526426882073) (lf 3260681) (lf 92364614205468)))) (node (node (node (node (lf 1597573) (lf 8322187292) (lf 1597573) (lf 1597573)) (node (lf 1053944579064430763) (lf 107764085456946) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 942187) (lf 3490079)) (node (node (lf 11476770955) (lf 12214829110) (lf 11476770955) (lf 11476770955)) (node (lf 855784546461073558) (lf 1098986069003108408) (lf 855784546461073558) (lf 855784546461073558)) (lf 7449976939) (lf 3539291)) (node (node (lf 14161191059) (lf 13557555274) (lf 14161191059) (lf 14161191059)) (lf 1597507) (lf 16577880275) (lf 878304193193394216)) (node (node (lf 1319067) (lf 134149814779916) (lf 1319067) (lf 1319067)) (lf 1712335) (lf 14020102025499227619388) (lf 229400))) (node (node (node (lf 1122437) (lf 864783493069537320) (lf 1122437) (lf 1122437)) (node (lf 12684992653) (lf 107764756545596) (lf 12684992653) (lf 12684992653)) (lf 7047258181) (lf 3195187)) (node (node (lf 11611021453) (lf 136352327729216) (lf 11611021453) (lf 11611021453)) (node (lf 11511308765289750265880) (lf 7969939303522319876164) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 68727060930605) (lf 3309933)) (node (node (lf 1677910023) (lf 1062957271447494724) (lf 1677910023) (lf 1677910023)) (lf 1630279) (lf 136355885498596) (lf 13087752250)) (node (node (lf 1319057) (lf 118757188632596) (lf 1319057) (lf 1319057)) (lf 133055068520594) (lf 2105535) (lf 864786790262095896))) (node (node (node (lf 11208302727) (lf 819749695819005996) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 134153572876356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 7047274535) (lf 3350935)) (node (node (lf 11745222791) (lf 136353804124246) (lf 11745222791) (lf 11745222791)) (node (lf 9224227823600260169882) (lf 9002956978249003581520) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16175194287) (lf 3506553)) (node (node (lf 31338296188937) (lf 93467615510536) (lf 31338296188937) (lf 31338296188937)) (lf 14027415693) (lf 66528306077753) (lf 113262784905294)) (node (node (lf 88859811120682653817520134) (lf 8707809040083765051412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 103367511432038939215151126) (lf 2105585) (lf 14362001432))) (node (node (node (lf 9740061028098951421956) (lf 1116987273641623596) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 12685041813) (lf 118761349382226) (lf 12685041813) (lf 12685041813)) (lf 13282196226605860044840) (lf 3227975)) (node (node (lf 114908697043081) (lf 860280997248581652) (lf 114908697043081) (lf 114908697043081)) (lf 532543) (lf 132507192107241) (lf 13087408144)) (node (node (lf 33537051025429) (lf 9002956938666584981512) (lf 33537051025429) (lf 33537051025429)) (lf 1062963874826322060) (lf 1153058410315284696) (lf 92368640737296)) (node (node (lf 57728185999369) (lf 9002893904764476096550) (lf 57728185999369) (lf 57728185999369)) (lf 16711885015) (lf 3457297) (lf 11543085084))))) (node (node (node (node (node (lf 90117) (lf 1080966172666970140) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 107763548586026) (lf 1400875) (lf 1400875)) (lf 778327) (lf 3293461)) (node (node (lf 756683911430455428) (lf 136351119769646) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 2007229) (lf 129756868477016) (lf 2007229) (lf 2007229)) (lf 136905372803301) (lf 3244363)) (node (node (lf 936836693155233928) (lf 12819152934) (lf 936836693155233928) (lf 936836693155233928)) (lf 1564859) (lf 1085498367919587536) (lf 107213658325016)) (node (node (lf 10478020867438799962132) (lf 7969741114352389636108) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 100949364644900102929465358) (lf 8389615707) (lf 864770298930003984))) (node (node (node (lf 1597579) (lf 7084324435803647606824) (lf 1597579) (lf 1597579)) (node (lf 33538124898317) (lf 129754318340146) (lf 33538124898317) (lf 33538124898317)) (lf 1876163) (lf 3309863)) (node (node (lf 1155085) (lf 12482936890) (lf 1155085) (lf 1155085)) (node (lf 35737953558553) (lf 1098997064119550008) (lf 35737953558553) (lf 35737953558553)) (lf 16040960235) (lf 3260771)) (node (node (lf 7748434236364146507923) (lf 14496235583) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1614019) (lf 9224480056519836713138) (lf 13087637548)) (node (node (lf 1269903) (lf 7748380189865518874644) (lf 1269903) (lf 1269903)) (lf 1712273) (lf 1056887) (lf 11274616856))) (node (node (node (lf 1220741) (lf 11274977320) (lf 1220741) (lf 1220741)) (node (lf 61026049777679) (lf 118759872987196) (lf 61026049777679) (lf 61026049777679)) (lf 16443580645) (lf 3359031)) (node (node (lf 3154255887) (lf 1080969472007602240) (lf 3154255887) (lf 3154255887)) (node (lf 67623924949035) (lf 8707908145663846449220) (lf 67623924949035) (lf 67623924949035)) (lf 16175177957) (lf 3457393)) (node (node (lf 14429642899) (lf 1044953867785855064) (lf 14429642899) (lf 14429642899)) (lf 1035945575865442498) (lf 16712130791) (lf 1597524)) (node (node (lf 1417385) (lf 1098959680723943444) (lf 1417385) (lf 1417385)) (lf 64327135158341) (lf 1958079) (lf 100061598367768))) (node (node (node (lf 13355901063) (lf 105564659515436) (lf 13355901063) (lf 13355901063)) (node (lf 12550856883) (lf 129755660517446) (lf 12550856883) (lf 12550856883)) (lf 15638257831) (lf 3506497)) (node (node (lf 44531361898509) (lf 136355548954736) (lf 44531361898509) (lf 44531361898509)) (node (lf 33539064438813) (lf 9003056061838852423768) (lf 33539064438813) (lf 33539064438813)) (lf 16040714415) (lf 3391869)) (node (node (lf 84628054252196339615170568) (lf 108860778528776) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1663117) (lf 113643491687329514818043960) (lf 117660831416406)) (node (node (lf 127005875314855) (lf 103365233573926) (lf 127005875314855) (lf 127005875314855)) (lf 1108004270019068102) (lf 3219847) (lf 113255335444504)))) (node (node (node (node (lf 90119) (lf 1080969471201902620) (lf 90119) (lf 90119)) (node (lf 90068884478223274941366282) (lf 129753781469226) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14564335777) (lf 3490073)) (node (node (lf 1812045835) (lf 9150449851752004452406) (lf 1812045835) (lf 1812045835)) (node (lf 1499191) (lf 134156257230956) (lf 1499191) (lf 1499191)) (lf 1117024664621465828) (lf 3424599)) (node (node (lf 3422724115) (lf 945860936517435434) (lf 3422724115) (lf 3422724115)) (lf 11806208975238779568160) (lf 7852679251) (lf 113262784528408)) (node (node (lf 270351) (lf 103363488743436) (lf 270351) (lf 270351)) (lf 1071971074416623758) (lf 16846250171) (lf 136349106503696))) (node (node (node (lf 1409359877) (lf 95668786282536) (lf 1409359877) (lf 1409359877)) (node (lf 11068532865973856059404) (lf 13556596792) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 1990891) (lf 3391789)) (node (node (lf 9887652990688889487364) (lf 1080966173472718906) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 66524279136281) (lf 7969939299124273365052) (lf 66524279136281) (lf 66524279136281)) (lf 16040943819) (lf 3211625)) (node (node (lf 10182981046451145187346) (lf 15839256684) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1613893) (lf 66528306045013) (lf 13087653934)) (node (node (lf 2214830105) (lf 97866467393556) (lf 2214830105) (lf 2214830105)) (lf 50033618214931) (lf 1007727) (lf 819749693805658136))) (node (node (node (lf 1006706695) (lf 11275305000) (lf 1006706695) (lf 1006706695)) (node (lf 96218744414351) (lf 108864805060676) (lf 96218744414351) (lf 96218744414351)) (lf 1941733) (lf 3309881)) (node (node (lf 5301985295) (lf 13825441870) (lf 5301985295) (lf 5301985295)) (node (lf 138001394393259) (lf 7969939304621831503942) (lf 138001394393259) (lf 138001394393259)) (lf 7584211023) (lf 3178869)) (node (node (lf 31337759301653) (lf 1099005865245966440) (lf 31337759301653) (lf 31337759301653)) (lf 8486466157489704943750) (lf 16577880247) (lf 16644595832)) (node (node (lf 1876141) (lf 7748515297854340235284) (lf 1876141) (lf 1876141)) (lf 48933972254741) (lf 8658067521) (lf 102262903357464))) (node (node (node (lf 13745036271621) (lf 113261241024556) (lf 13745036271621) (lf 13745036271621)) (node (lf 16308986035) (lf 129755928952906) (lf 16308986035) (lf 16308986035)) (lf 16577781927) (lf 3195205)) (node (node (lf 10035389073414974177288) (lf 117656066408534) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 68723839311917) (lf 62129722695761) (lf 3383707)) (node (node (lf 6107144219) (lf 127552476479496) (lf 6107144219) (lf 6107144219)) (lf 1941713) (lf 136905775554777) (lf 9663873040)) (node (node (lf 1035923583082487942) (lf 118758396592166) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1777753) (lf 3178761) (lf 837761893560287260)))) (node (node (node (node (lf 1106053) (lf 16107044892) (lf 1106053) (lf 1106053)) (node (lf 102816082649227) (lf 9002902914162754109482) (lf 102816082649227) (lf 102816082649227)) (lf 942181) (lf 3522845)) (node (node (lf 5033517067) (lf 12214550582) (lf 5033517067) (lf 5033517067)) (node (lf 93694038668630720082395158) (lf 972880879511109688) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1117024664621465768) (lf 3391835)) (node (node (lf 10134659219) (lf 12819333180) (lf 10134659219) (lf 10134659219)) (lf 106115624304800) (lf 16846332147) (lf 113262784528412)) (node (node (lf 188431) (lf 118756651761676) (lf 188431) (lf 188431)) (lf 184723389923344) (lf 68727329366077) (lf 94560953008152))) (node (node (node (lf 4630683653) (lf 7084387486198430908456) (lf 4630683653) (lf 4630683653)) (node (lf 15906218155) (lf 15570108472) (lf 15906218155) (lf 15906218155)) (lf 1876069) (lf 3457327)) (node (node (lf 9731940491) (lf 117660629778496) (lf 9731940491) (lf 9731940491)) (node (lf 66524279021593) (lf 9002902928456405270596) (lf 66524279021593) (lf 66524279021593)) (lf 9224444023324234301610) (lf 3178861)) (node (node (lf 10000416900) (lf 127556167467064) (lf 10000416900) (lf 10000416900)) (lf 11953940565910645915652) (lf 13724936103172250566740) (lf 878307492667850806)) (node (node (lf 4362346521) (lf 108861583835156) (lf 4362346521) (lf 4362346521)) (lf 133055269986498) (lf 2105595) (lf 1116987273641295896))) (node (node (node (lf 4765048839) (lf 95669054717996) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260774) (lf 118760409858116) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1892455) (lf 3440955)) (node (node (lf 13892722831) (lf 16643981396) (lf 13892722831) (lf 13892722831)) (node (lf 9224227824150620029098) (lf 9002983994349209714758) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16175194347) (lf 3408249)) (node (node (lf 31337759285257) (lf 7231790284410349322248) (lf 31337759285257) (lf 31337759285257)) (lf 15772278987) (lf 2039929) (lf 963883583041880142)) (node (node (lf 56628540203047) (lf 7748569341049868779540) (lf 56628540203047) (lf 56628540203047)) (lf 48934106587207) (lf 17249018097) (lf 105561438289944))) (node (node (node (lf 9740061023700435124228) (lf 131952938975276) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 133603213598867) (lf 127557308317776) (lf 133603213598867) (lf 133603213598867)) (lf 66528037642281) (lf 3342661)) (node (node (lf 79724190736521) (lf 9127583752) (lf 79724190736521) (lf 79724190736521)) (lf 12685107373) (lf 13577380161132323242064) (lf 1597475)) (node (node (lf 12550627475) (lf 9002893888271801679880) (lf 12550627475) (lf 12550627475)) (lf 1613965) (lf 136905641238745) (lf 864770297587531792)) (node (node (lf 31338833174537) (lf 891803990382542886) (lf 31338833174537) (lf 31338833174537)) (lf 66526426865689) (lf 3293449) (lf 92367298560028)))) (node (node (node (node (lf 1138823) (lf 117653784674332) (lf 1138823) (lf 1138823)) (node (lf 1053937981860438154) (lf 108863597101106) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 106994141370981130044981282) (lf 3522847)) (node (node (lf 13624254603) (lf 105565599039546) (lf 13624254603) (lf 13624254603)) (node (lf 1107989974220161190) (lf 1098992666072973368) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7315742795) (lf 3318163)) (node (node (lf 14161207443) (lf 13959299135) (lf 14161207443) (lf 14161207443)) (lf 565315) (lf 16577880243) (lf 878307491728326696)) (node (node (lf 1319063) (lf 882782497342423052) (lf 1319063) (lf 1319063)) (lf 16174948559) (lf 14020102025499227553852) (lf 8321728536))) (node (node (node (lf 13221568645) (lf 8855301938875533361192) (lf 13221568645) (lf 13221568645)) (node (lf 15906349229) (lf 108864268189756) (lf 15906349229) (lf 15906349229)) (lf 7852630117) (lf 3227955)) (node (node (lf 11610988677) (lf 12885917760) (lf 11610988677) (lf 11610988677)) (node (lf 11511308769138242289688) (lf 8707809066472044118084) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 13429788193594314408036) (lf 3342701)) (node (node (lf 3691192343) (lf 1044943978019749958) (lf 3691192343) (lf 3691192343)) (lf 47834057990151) (lf 8121147479) (lf 13087801408)) (node (node (lf 1581217) (lf 127553281785876) (lf 1581217) (lf 1581217)) (lf 1089988771729391762) (lf 2056439) (lf 11677319192))) (node (node (node (lf 13355786375) (lf 9150404810258172526636) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 114362497499206) (lf 1466419) (lf 1466419)) (lf 6912794663) (lf 3375425)) (node (node (lf 13892706439) (lf 14362312790) (lf 13892706439) (lf 13892706439)) (node (lf 1548349) (lf 8560262143176444936274) (lf 1548349) (lf 1548349)) (lf 16040943823) (lf 3539321)) (node (node (lf 48932092846089) (lf 97865662087176) (lf 48932092846089) (lf 48932092846089)) (lf 1663173) (lf 66528305946681) (lf 131954482479188)) (node (node (lf 100617059377319) (lf 8560262109091584475156) (lf 100617059377319) (lf 100617059377319)) (lf 119311441748167) (lf 17248952513) (lf 737304))) (node (node (node (lf 92918464454791) (lf 94566322176044) (lf 92918464454791) (lf 92918464454791)) (node (lf 16443220147) (lf 127557442535506) (lf 16443220147) (lf 16443220147)) (lf 13282196226605860028456) (lf 3293511)) (node (node (lf 720655664502898824) (lf 12819005460) (lf 720655664502898824) (lf 720655664502898824)) (lf 516155) (lf 141303419347177) (lf 927848735286345744)) (node (node (lf 18143888187405) (lf 9002983960264349253640) (lf 18143888187405) (lf 18143888187405)) (lf 1695823) (lf 1121531563521933528) (lf 94567664025616)) (node (node (lf 11342766217) (lf 9002956955159259398182) (lf 11342766217) (lf 11342766217)) (lf 16644776150) (lf 3490065) (lf 94563637493788))))) (node (node (node (node (node (lf 155653) (lf 1116994970222805020) (lf 155653) (lf 155653)) (node (lf 32438747504683) (lf 114360618450986) (lf 32438747504683) (lf 32438747504683)) (lf 778319) (lf 3326229)) (node (node (lf 92368171745412) (lf 11677958190) (lf 92368171745412) (lf 92368171745412)) (node (lf 16443220117) (lf 134154915053656) (lf 16443220117) (lf 16443220117)) (lf 132506789388457) (lf 3490127)) (node (node (lf 936836693155217544) (lf 12819185706) (lf 936836693155217544) (lf 936836693155217544)) (lf 1564855) (lf 1153054011731837136) (lf 107214597963800)) (node (node (lf 10478020867438799962124) (lf 93467883945996) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 1071971074416656582) (lf 8389615675) (lf 9664364560))) (node (node (node (lf 1597587) (lf 94569274638376) (lf 1597587) (lf 1597587)) (node (lf 59927477723179) (lf 12616958008) (lf 59927477723179) (lf 59927477723179)) (lf 1925351) (lf 3326247)) (node (node (lf 15944059559947) (lf 136351925076026) (lf 15944059559947) (lf 15944059559947)) (node (lf 66524816023607) (lf 1062977062656868408) (lf 66524816023607) (lf 66524816023607)) (lf 16846266603) (lf 3309923)) (node (node (lf 1220629) (lf 15570108479) (lf 1220629) (lf 1220629)) (lf 1630403) (lf 2007157) (lf 107213927120940)) (node (node (lf 1237135) (lf 7969741118750436147220) (lf 1237135) (lf 1237135)) (lf 16174948497) (lf 1056879) (lf 963862685005709336))) (node (node (node (lf 13221666949) (lf 11275026472) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594852390) (lf 127555966140476) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 15638241477) (lf 3424567)) (node (node (lf 5301739535) (lf 1116998269026631744) (lf 5301739535) (lf 5301739535)) (node (lf 94905178124558541550665754) (lf 9003056050843736145988) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16175177901) (lf 3482023)) (node (node (lf 12282159239) (lf 1062968266563772504) (lf 12282159239) (lf 12282159239)) (lf 963883583311200390) (lf 16712130775) (lf 14362894422)) (node (node (lf 1384581) (lf 7969840197942238478356) (lf 1384581) (lf 1384581)) (lf 46734814781461) (lf 1153058960071049406) (lf 1116992771199516696))) (node (node (node (lf 13356032135) (lf 864785692092792876) (lf 13356032135) (lf 13356032135)) (node (lf 12282388627) (lf 134153707094086) (lf 12282388627) (lf 12282388627)) (lf 16040911047) (lf 3522881)) (node (node (lf 44531361882121) (lf 16107143280) (lf 44531361882121) (lf 44531361882121)) (node (lf 68723570860077) (lf 9003074076237361938520) (lf 68723570860077) (lf 68723570860077)) (lf 8855513644349823500462) (lf 3416479)) (node (node (lf 84628054252200188107210760) (lf 111059801817096) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 15906463885) (lf 113643749955258445145505848) (lf 13087244378)) (node (node (lf 127005875298439) (lf 107763280150566) (lf 127005875298439) (lf 127005875298439)) (lf 1108004270019068054) (lf 3285391) (lf 136347495596056)))) (node (node (node (node (lf 155655) (lf 1116998268757737500) (lf 155655) (lf 155655)) (node (lf 90068884532266470469812234) (lf 7305793452179133595690) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 140751985574048) (lf 3522841)) (node (node (lf 2885787659) (lf 113261912113206) (lf 2885787659) (lf 2885787659)) (node (lf 31339772796967) (lf 7969840214434912895026) (lf 31339772796967) (lf 31339772796967)) (lf 9150666052579048063144) (lf 3490135)) (node (node (lf 5570207763) (lf 1044940128319766570) (lf 5570207763) (lf 5570207763)) (lf 96718788228421268288241696) (lf 7852679219) (lf 136352529055768)) (node (node (lf 778273) (lf 107761535320076) (lf 778273) (lf 778273)) (lf 1071970524325265550) (lf 138004951548090) (lf 9664692240))) (node (node (node (lf 4630585349) (lf 7084369471799921393704) (lf 4630585349) (lf 4630585349)) (node (lf 1351139265865949196) (lf 13959299128) (lf 1351139265865949196) (lf 1351139265865949196)) (lf 1925315) (lf 3359023)) (node (node (lf 9887652997286160605194) (lf 1116994970491748410) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 35737953443865) (lf 8560262131081817030716) (lf 35737953443865) (lf 35737953443865)) (lf 16040943787) (lf 3228009)) (node (node (lf 10182981044251920580612) (lf 16376127604) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1459221260487139394) (lf 13724936103172250681428) (lf 927848737299611694)) (node (node (lf 2214830097) (lf 9932570644) (lf 2214830097) (lf 2214830097)) (lf 102158438002440724053245970) (lf 1007711) (lf 864785690750451736))) (node (node (node (lf 1543577607) (lf 1116985074618368040) (lf 1543577607) (lf 1543577607)) (node (lf 131403384971431) (lf 111063828348996) (lf 131403384971431) (lf 131403384971431)) (lf 16443547845) (lf 3326265)) (node (node (lf 9731956875) (lf 14362001492) (lf 9731956875) (lf 9731956875)) (node (lf 138001260109979) (lf 9002956972751445442630) (lf 138001260109979) (lf 138001260109979)) (lf 7584210991) (lf 3277173)) (node (node (lf 31337759301641) (lf 76974940848136) (lf 31337759301641) (lf 31337759301641)) (lf 1663051) (lf 16577781975) (lf 1015875)) (node (node (lf 125355869667460) (lf 7969876226739257507860) (lf 125355869667460) (lf 125355869667460)) (lf 64327403610133) (lf 8658034801) (lf 12885426200))) (node (node (node (lf 22541129293829) (lf 11543412780) (lf 22541129293829) (lf 22541129293829)) (node (lf 16308920467) (lf 134153975529546) (lf 16308920467) (lf 16308920467)) (lf 15503777959) (lf 3227973)) (node (node (lf 10035389081661512728588) (lf 860280996443275272) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 68723839311901) (lf 70926084186193) (lf 3408255)) (node (node (lf 3959644179) (lf 129751499767816) (lf 3959644179) (lf 3959644179)) (lf 1712269) (lf 136905775456473) (lf 927820693310210064)) (node (node (lf 1035927981128999046) (lf 127554489745446) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 66526426882133) (lf 3211529) (lf 864783491727163420)))) (node (node (node (node (lf 1138821) (lf 16643981340) (lf 1138821) (lf 1138821)) (node (lf 129205167055019) (lf 11945836594) (lf 129205167055019) (lf 129205167055019)) (lf 827427) (lf 3359007)) (node (node (lf 9597722763) (lf 131953610063926) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855638) (lf 945863679390810168) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1117024664621449384) (lf 3473755)) (node (node (lf 10403094675) (lf 13154902084) (lf 10403094675) (lf 10403094675)) (lf 1153027620231151776) (lf 16443662547) (lf 13087244316)) (node (node (lf 778263) (lf 127552744914956) (lf 778263) (lf 778263)) (lf 1513271052884099088) (lf 14020102025499227619436) (lf 102258473926680))) (node (node (node (lf 9463472261) (lf 837761897989619752) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884139) (lf 15838576696) (lf 130304812884139) (lf 130304812884139)) (lf 7315726437) (lf 3506479)) (node (node (lf 11610988683) (lf 12885639232) (lf 11610988683) (lf 11610988683)) (node (lf 11511056563710617518104) (lf 9002920942854914785348) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 1941613) (lf 3195245)) (node (node (lf 1237015) (lf 1044940129527726140) (lf 1237015) (lf 1237015)) (lf 11953940565910645915652) (lf 16712114419) (lf 13087719478)) (node (node (lf 4362346513) (lf 114359142055956) (lf 4362346513) (lf 4362346513)) (lf 117661905731730) (lf 2105591) (lf 94566321848344))) (node (node (node (lf 9597689991) (lf 7084369473998944649260) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664260750) (lf 127556503011396) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 7449944167) (lf 3473723)) (node (node (lf 11745222795) (lf 1015892) (lf 11745222795) (lf 11745222795)) (node (lf 9224227824150620029082) (lf 9002947967751213940810) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16175194343) (lf 3424633)) (node (node (lf 48929945329673) (lf 7969660047360073564168) (lf 48929945329673) (lf 48929945329673)) (lf 13893197963) (lf 66528440295481) (lf 113262784626766)) (node (node (lf 88859811120685952419553314) (lf 9002947938064399990804) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 65426781003847) (lf 2105593) (lf 13825064984))) (node (node (node (lf 9740061028098481635332) (lf 136350985551916) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1089973376620322962) (lf 129756331606096) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 13282160193960349040680) (lf 3162439)) (node (node (lf 114908697059469) (lf 1044940126038065160) (lf 114908697059469) (lf 114908697059469)) (lf 12953559213) (lf 13577380161132323209296) (lf 878297594512916496)) (node (node (lf 12550627467) (lf 7969885227341442498568) (lf 12550627467) (lf 12550627467)) (lf 15906414733) (lf 141303956185305) (lf 9663905808)) (node (node (lf 57728185999399) (lf 7969840207837843128358) (lf 57728185999399) (lf 57728185999399)) (lf 12691900403601495457816) (lf 3326217) (lf 819749693805658140)))) (node (node (node (node (lf 1204359) (lf 131949717749788) (lf 1204359) (lf 1204359)) (node (lf 1053944578930204810) (lf 114361155321906) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 1892581) (lf 3162407)) (node (node (lf 11476787339) (lf 864793388674187322) (lf 11476787339) (lf 11476787339)) (node (lf 1107989974220161174) (lf 972892974139195448) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 7315742763) (lf 3514795)) (node (node (lf 12013756563) (lf 13960208464) (lf 12013756563) (lf 12013756563)) (lf 581699) (lf 16846315731) (lf 13087604776)) (node (node (lf 1319055) (lf 1044912086343680012) (lf 1319055) (lf 1319055)) (lf 14027448465) (lf 14020088513050675347516) (lf 774711497837576216))) (node (node (node (lf 10000375941) (lf 9150449844055423057960) (lf 10000375941) (lf 10000375941)) (node (lf 15906218125) (lf 111063291478076) (lf 15906218125) (lf 15906218125)) (lf 7315693637) (lf 3277107)) (node (node (lf 774698310208405636) (lf 927847081992372288) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1531963) (lf 9002956971651933814852) (lf 1531963) (lf 1531963)) (lf 13429734148749317144620) (lf 3211631)) (node (node (lf 5838675991) (lf 1098992666072973375) (lf 5838675991) (lf 5838675991)) (lf 12027736546106338197510) (lf 8121147447) (lf 1116999922857476160)) (node (node (lf 319523) (lf 129752305074196) (lf 319523) (lf 319523)) (lf 48933972369477) (lf 2056431) (lf 837769590141796376))) (node (node (node (lf 11208351879) (lf 819749698503360556) (lf 11208351879) (lf 11208351879)) (node (lf 11289668611578869858322) (lf 115462009143366) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 16040927463) (lf 3408193)) (node (node (lf 13892968591) (lf 16107044954) (lf 13892968591) (lf 13892968591)) (node (lf 35738222026797) (lf 8707836095766389784658) (lf 35738222026797) (lf 35738222026797)) (lf 16040943791) (lf 3187075)) (node (node (lf 84626873552489231146975240) (lf 9127264264) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 15906463941) (lf 66527500640313) (lf 136352529055828)) (node (node (lf 96218610196615) (lf 8707836061681529323540) (lf 96218610196615) (lf 96218610196615)) (lf 119311441748119) (lf 2105537) (lf 16107044888))) (node (node (node (lf 92918464454789) (lf 1116987273910353964) (lf 92918464454789) (lf 92918464454789)) (node (lf 1466517) (lf 129756465823826) (lf 1466517) (lf 1466517)) (lf 136905372803303) (lf 3342663)) (node (node (lf 7674566190327676371080) (lf 1044940126843371540) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 516151) (lf 132507057856721) (lf 107212048072720)) (node (node (lf 33537319477269) (lf 81373255860236) (lf 33537319477269) (lf 33537319477269)) (lf 44535523139655) (lf 1153058410315186392) (lf 95667175669776)) (node (node (lf 15637749927) (lf 8560262118987189125158) (lf 15637749927) (lf 15637749927)) (lf 12765696389844703002650) (lf 3178773) (lf 1116987273641295900))))) (node (node (node (node (node (lf 286725) (lf 12885426204) (lf 286725) (lf 286725)) (node (lf 25841543503883) (lf 118758665027626) (lf 25841543503883) (lf 25841543503883)) (lf 1777873) (lf 3375385)) (node (node (lf 92368641532038) (lf 105565330604086) (lf 92368641532038) (lf 92368641532038)) (node (lf 2007189) (lf 129757942218856) (lf 2007189) (lf 2007189)) (lf 136904835899561) (lf 3244369)) (node (node (lf 1204243) (lf 105014769418282) (lf 1204243) (lf 1204243)) (lf 1564847) (lf 1153054011731804368) (lf 107215269134360)) (node (node (lf 270363) (lf 6567806579146423091212) (lf 270363) (lf 270363)) (lf 936862535504150670) (lf 8255135803) (lf 9664413712))) (node (node (node (lf 873778601320824964) (lf 9150359772062875484200) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 59926403964941) (lf 13153894456) (lf 59926403964941) (lf 59926403964941)) (lf 1990887) (lf 3162411)) (node (node (lf 24740957921293) (lf 12483264570) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339772715033) (lf 1099008059235991608) (lf 31339772715033) (lf 31339772715033)) (lf 15906726091) (lf 3342691)) (node (node (lf 46731190542357) (lf 15570821224) (lf 46731190542357) (lf 46731190542357)) (lf 1663171) (lf 68727597867109) (lf 878301994572759086)) (node (node (lf 1564823) (lf 9002758786880050085908) (lf 1564823) (lf 1564823)) (lf 16174948497) (lf 1056863) (lf 1080956277062172696))) (node (node (node (lf 1613957) (lf 131952670539816) (lf 1613957) (lf 1613957)) (node (lf 11142328850567594852366) (lf 129754989428796) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1908965) (lf 3178809)) (node (node (lf 5301723147) (lf 13825114190) (lf 5301723147) (lf 5301723147)) (node (lf 94905178124558541550600218) (lf 9003074065242245660740) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1080994218402152620) (lf 3506545)) (node (node (lf 14429642887) (lf 1098997064119550015) (lf 14429642887) (lf 14429642887)) (lf 1035941177349128326) (lf 16712130743) (lf 1597530)) (node (node (lf 1876137) (lf 7305793440084505690132) (lf 1876137) (lf 1876137)) (lf 64327135158293) (lf 8658067577) (lf 864793387331960856))) (node (node (node (lf 1122313) (lf 9150449846254446313516) (lf 1122313) (lf 1122313)) (node (lf 16308953267) (lf 114362765934666) (lf 16308953267) (lf 16308953267)) (lf 16040911015) (lf 3547567)) (node (node (lf 44532435656717) (lf 16644014200) (lf 44532435656717) (lf 44532435656717)) (node (lf 68723570860061) (lf 9003074085033454960744) (lf 68723570860061) (lf 68723570860061)) (lf 1974385) (lf 3539325)) (node (node (lf 84628054252200188107194376) (lf 114358336749576) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1712325) (lf 113643749955257345633878072) (lf 79166716444688)) (node (node (lf 819750800968704134) (lf 108862791794726) (lf 819750800968704134) (lf 819750800968704134)) (lf 1108004270018969750) (lf 3293443) (lf 117653784674328)))) (node (node (node (node (lf 155659) (lf 688156) (lf 155659) (lf 155659)) (node (lf 102816082665643) (lf 7748524317148222898218) (lf 102816082665643) (lf 102816082665643)) (lf 843877) (lf 3375389)) (node (node (lf 5033271307) (lf 12214501430) (lf 5033271307) (lf 5033271307)) (node (lf 30239992635415) (lf 8560262125584258891826) (lf 30239992635415) (lf 30239992635415)) (lf 1080992019110461608) (lf 3211609)) (node (node (lf 5570256915) (lf 12819251250) (lf 5570256915) (lf 5570256915)) (lf 11806492703664705601568) (lf 7718199347) (lf 13087244312)) (node (node (lf 221207) (lf 111060070252556) (lf 221207) (lf 221207)) (lf 1712209) (lf 68727732084845) (lf 1116971880478834704))) (node (node (node (lf 1409392645) (lf 100066832859176) (lf 1409392645) (lf 1409392645)) (node (lf 12684992683) (lf 14093533240) (lf 12684992683) (lf 12684992683)) (lf 1990851) (lf 3408175)) (node (node (lf 9887652997285959254020) (lf 113262583201856) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 66524816023593) (lf 9002983988851651575868) (lf 66524816023593) (lf 66524816023593)) (lf 16846250155) (lf 3309929)) (node (node (lf 10182981046450943836164) (lf 16375513183) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1459212463387459588) (lf 13724918087124272316500) (lf 1080971124630487086)) (node (node (lf 4362346525) (lf 103364025614356) (lf 4362346525) (lf 4362346525)) (lf 102158438020455122562727954) (lf 974943) (lf 11543085080))) (node (node (node (lf 2617319431) (lf 92367298920488) (lf 2617319431) (lf 2617319431)) (node (lf 131403384971407) (lf 114362363281476) (lf 131403384971407) (lf 131403384971407)) (lf 2007269) (lf 3359035)) (node (node (lf 9731956871) (lf 737364) (lf 9731956871) (lf 9731956871)) (node (lf 138001260044443) (lf 8560262136579375169606) (lf 138001260044443) (lf 138001260044443)) (lf 7449731119) (lf 3309941)) (node (node (lf 48929945346057) (lf 630578718380752904) (lf 48929945346057) (lf 48929945346057)) (lf 12175328513094792527882) (lf 16577781943) (lf 1597564)) (node (node (lf 1368103) (lf 8707745989688981749780) (lf 1368103) (lf 1368103)) (lf 64327135043605) (lf 8658034753) (lf 105559156588568))) (node (node (node (lf 22541666230281) (lf 117659287601196) (lf 22541666230281) (lf 22541666230281)) (node (lf 133603213631667) (lf 115462680232016) (lf 133603213631667) (lf 133603213631667)) (lf 9076870068535266164902) (lf 3260741)) (node (node (lf 10035389081661512728584) (lf 9127321608) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 68723570745373) (lf 13577380161132323242088) (lf 3506559)) (node (node (lf 3959644171) (lf 134149546344456) (lf 3959644171) (lf 3959644171)) (lf 15906513037) (lf 141303956283625) (lf 79170474541072)) (node (node (lf 1035927981531652230) (lf 129753513033766) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 48934106603545) (lf 3227913) (lf 11274616860)))) (node (node (node (node (lf 1204357) (lf 1015836) (lf 1204357) (lf 1204357)) (node (lf 837765199746654346) (lf 103366038880306) (lf 837765199746654346) (lf 837765199746654346)) (lf 942183) (lf 3473695)) (node (node (lf 10403029131) (lf 136351656640566) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730989123407757334) (lf 972885277557686328) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1925227) (lf 3490139)) (node (node (lf 12013707411) (lf 13289119814) (lf 12013707411) (lf 12013707411)) (lf 140750441922720) (lf 16443662515) (lf 878297596123529256)) (node (node (lf 86441664369572614215221262) (lf 129751768203276) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 184725470322704) (lf 114852675792889672658419772) (lf 105557411463192))) (node (node (node (lf 10000343173) (lf 105564391079976) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125901) (lf 16375513144) (lf 130303739125901) (lf 130303739125901)) (lf 7852597349) (lf 3162419)) (node (node (lf 9731940485) (lf 131954281152576) (lf 9731940485) (lf 9731940485)) (node (lf 11511308769138242404392) (lf 9002947964452679057476) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 68727060930661) (lf 3244397)) (node (node (lf 1677910035) (lf 1044942878508122180) (lf 1677910035) (lf 1677910035)) (lf 125357547602052) (lf 16712114405) (lf 927848737836482614)) (node (node (lf 12953329809) (lf 115458653700116) (lf 12953329809) (lf 12953329809)) (lf 1089988771729391762) (lf 2105583) (lf 819750793317302296))) (node (node (node (lf 10134560903) (lf 100067101294636) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664227982) (lf 129755526299716) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 7047274567) (lf 3506491)) (node (node (lf 13892706443) (lf 14362034262) (lf 13892706443) (lf 13892706443)) (node (lf 9224227824150619963546) (lf 9002983996548232970314) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16175194319) (lf 3449251)) (node (node (lf 48932092846101) (lf 91268592222216) (lf 48932092846101) (lf 48932092846101)) (lf 1053955576127045770) (lf 66528306077785) (lf 1080977173353726030)) (node (node (lf 88859811084653856798556166) (lf 7969939277134040809492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 47834326425623) (lf 17249018049) (lf 688152))) (node (node (node (lf 9740061028098951421958) (lf 11543740460) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1548467) (lf 134154378182736) (lf 1548467) (lf 1548467)) (lf 13282196222757368004648) (lf 3211591)) (node (node (lf 88520417976457) (lf 12818939916) (lf 88520417976457) (lf 88520417976457)) (lf 105565801365676) (lf 13577380161132188991568) (lf 878301992559493136)) (node (node (lf 15944730714125) (lf 7969939270536971042824) (lf 15944730714125) (lf 15944730714125)) (lf 1941645) (lf 1153058410315284712) (lf 79170474573840)) (node (node (lf 57727112241161) (lf 7748515307749944885286) (lf 57727112241161) (lf 57727112241161)) (lf 1549304248486494232) (lf 3326221) (lf 864785690750451740)))) (node (node (node (node (lf 1597575) (lf 136347764326428) (lf 1597575) (lf 1597575)) (node (lf 1053944579064422538) (lf 118759201898546) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 1925349) (lf 3211559)) (node (node (lf 11476885643) (lf 8855301948771138011194) (lf 11476885643) (lf 11476885643)) (node (lf 1107989974220062870) (lf 1098993765584617528) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 8255266859) (lf 3162467)) (node (node (lf 14161240211) (lf 13959422032) (lf 14161240211) (lf 14161240211)) (lf 614467) (lf 16846315699) (lf 107213658685480)) (node (node (lf 1564833) (lf 91269397528596) (lf 1564833) (lf 1564833)) (lf 132505178595473) (lf 14020102025498824900668) (lf 819747494782369816))) (node (node (node (lf 1155205) (lf 864783495753891880) (lf 1155205) (lf 1155205)) (node (lf 1062952877763674252) (lf 114361826410556) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 7852564549) (lf 3309875)) (node (node (lf 1171471) (lf 105561438453824) (lf 1171471) (lf 1171471)) (node (lf 33539064487979) (lf 8707836088069808390212) (lf 33539064487979) (lf 33539064487979)) (lf 13429788191944845590572) (lf 3285391)) (node (node (lf 5838921751) (lf 1062964968028889170) (lf 5838921751) (lf 5838921751)) (lf 12027736550504384708614) (lf 7986667575) (lf 13826023502)) (node (node (lf 352291) (lf 134150351650836) (lf 352291) (lf 352291)) (lf 64327403610195) (lf 2023663) (lf 864791188308672536))) (node (node (node (lf 13355835527) (lf 102266124582956) (lf 13355835527) (lf 13355835527)) (node (lf 11289920813158002606098) (lf 118760544075846) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 16577798375) (lf 3440961)) (node (node (lf 1187857) (lf 16643981402) (lf 1187857) (lf 1187857)) (node (lf 35738222026781) (lf 9002984000946279481426) (lf 35738222026781) (lf 35738222026781)) (lf 16040911055) (lf 3219847)) (node (node (lf 84628054144109948558278664) (lf 103363220307976) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 13624713357) (lf 113643749955258445950943288) (lf 13087244372)) (node (node (lf 127005338443943) (lf 9002983966861419020308) (lf 127005338443943) (lf 127005338443943)) (lf 135804250415303) (lf 3162371) (lf 16643981336))) (node (node (node (lf 756683911430455428) (lf 105564793733166) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 2007219) (lf 134154512400466) (lf 2007219) (lf 2007219)) (lf 132506789404841) (lf 3162443)) (node (node (lf 936828446616682632) (lf 1044916484390510612) (lf 936828446616682632) (lf 936828446616682632)) (lf 516143) (lf 9445818464107210014928) (lf 1080971122617221136)) (node (node (lf 33537050976269) (lf 6272640659568023879692) (lf 33537050976269) (lf 33537050976269)) (lf 61028197556295) (lf 1153058410180968664) (lf 100065222246416)) (node (node (lf 15637749897) (lf 11408965674) (lf 15637749897) (lf 15637749897)) (lf 12765696389844702937114) (lf 3195157) (lf 12482723868))))))
set_option maxRecDepth 524288 in
private def p17981 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x92617f8248863f0c7c1a7429385fa0a4a122c2ff048909860e08260861b0be4186430b85f20c2a198c31b0661199e0198aea865b0c6c19643ad86420eb219ec31d06790e0e20283828c2b199c30a46658cce1992306c6670c19065e34e81968c231a7430846858d3a1a1232cc69d0d2d17ee34e85fa8c171a7430545f78cb217da2fac6590be9190632c864080231a6c00846c38d8a1b0a319c6c50c651a2e36b868a8d7f1b9437146938dca1a4a328c6e50ca118ae372862a8d471bac35145e78dd6179a327c6eb0c9d190e37586428d7b1afc36646918d7e1a42324c6bf0c911a1e36886868d071b4434144d18dbe1342347c6df0d1d1a7e36e869e8bbf1b742ef46898dba1a222d8c6f10b611a9e37685b08d4b1bbc2d846a38dd216c2268c6bd09a1106e351841a8d431a8420d469f8d3e106a30dc6a708351866352841a832f18640cb46178c2e065a30ac61b032d179e30a81968023179c00845df8bbe0042162c2fb05890b1e17d82c687fb10041fe43d988060f621a8c31f06a10ebe19083ae905b07f4416403b864600ea18bc1bb062d2de61948b7896b712845ad4b1386362c4a593c31d164d2dd6222863a822b0c0c08a4253860e094a12cc30704b10d5e193835685370c1414d429f860a0a7a1d9c32907650b6618182d885a70c0c16942d186060b421dac32907690d26192834885330c1414c429d860a0a721a5c32506950d1e192834686870c941a14345864a0d121dcc32907710c4e1808312907b112c41e4b15860a2c525b9c4d90a0d2d5e081805d03d5182636b8608957300cc1994a7f825e27ee5ac83328d1b1a7434646458dae19124fcc06f12b927de297833313eb19c4367498382161f423f2c9830fc9275e30186ce939b11ac23185769397036406a802686670c6c19949a58032108c0e649a38852007c0f549a193420efc1e683c9139526864d083c7078627324d0c9d7079e2ae2417c9a113461e8c151882e93470ab45b949a18f9a221c153883687770ca41dd49839306268c1e789f693070f1c1e189a08c4b0c1c0688624905b118c59d801303d9184e2208490866f199c309403b80760cda3dfc46309211e864d289f502fe260a3cfc4d509a610c236ac6d70da91c6e38d87bf0f420a943cf47bf85620aac416471b85660aa415787be8e0727e438182b10e3527e615982af0e0d269e231848c909b11445ab47d1863600cc0968b5906650eee29083ba8f8b1f443e247e5934e27ec1e289f88f1f29644df83c514fd1cf642687e500de1e3a390c7df00de1e2a386c7210e7a0ab4386488b864e12c4218486196ea219c16f8860907b00fc11e81cc906310a400f81ec85ab0c0c16a47d18fa20ab415188308fa320f4153888a8f8b1f143d482a10fa12de608c83b880ff006400f807e96ef11ac23385c484bf070412f4b7585c60ba445043b786520eda5b9c7c105421f325b8c45700a211dc03a86af8d5e17ce34d85f2956b0c94230834695672acc55a837d156d2dbe23181e896db030c12442d786060b5a5b5c4b10142087212bc30704ad26164c2898b044a265a5b4c43908ed2d9e12984e189c213742184b6587a60fd2197c31b065d0c5e2ee831696c710e41994b6192ba03944c44b5f935a25740aa8a3096bb16ec2d9857c866b00c419a4b5b837e024c1064335887a0cd2338c69b0ce1180e34d860296b319cc302c6590c092d5e02381cc95e711b45794b55873a2d4e069838896a317745a7c1bb06292d3626682ff0186091a5a5c0d102012d2626684b909e52d1e2e5830c968b06dc18a4b0788762c1a5a1c50d079a042c096825f020a17f2597c1b9165d2d062ee8b408c6f05541e6812c820b1b7431b40ff820a067407f4b418376103259fc0d301f90eee09083ba852b0bf414a4071805a0cc40388b3d8bda19aa59dc44703992ce6016833084e3009c57a827105392cde2238b3584622cce01f81cc9663196c316c6eb0c592cbe0688102965b0c042eb831696570c0418b43ff82d60ffa33fc0dd0cfd2ca61e7810b025d2c9e22d8053067d17b636f85ec8aff1364282457b8afe16d42bd4b2589d62c8e24d84bc9643127411384bc963f0b240d44b1d866212fc58dc66d0d6f1b4435b4b1981ee02f258bc5930a6117962f286cd0a612c562a8814905392c4e21f8033079e0cd2588c3c7021a04ba587c55102920f92300c6bf0c012c362b4856f0b892c26305869d0db12c061cd86cb89ae1412312c4d904ad022604c80bc810f022400980868a1315b42ba85c48a07140c2db8508822b162c1694007800e00143124113822a044c0d446b38c6e1b74365461d9612187233fc4e3071109561838254801300240018b008c4b143412f45e98bd2189233dc69b0cf5189e35986268ceb1b7433f45e18bc219d2585c67516131b7435446818dba189a33bc6770d012c1e2c984be8c9b17a43264b058012000422b833c8d5711dc2f1c5e30d5518f62f2863c8cef178c33b4b038aae2662580c49b069d2bfe33f86b38dba1aca30fc6df0c3d0946183825095fb1b7430e4afb8c3a1b74323463b86460cda314c63b0da218a257cc45908ed17e636285f895ef050c0a3802695eb05140a08026862b0c0418a4af380ca07b2187c2f9061d2bc603d807d004d2bbe52384eb14892bb602e806103512bae18d83cb065d2ba611482251309) (ReplayFast.packedGroup 6 0x8c46034009986e23dc47a8525181e0c0c2dc85c1060220f411e827d04ee002447c890b120e242401983cf021a081c588812d02a623b40ff8577121a156443042078c0219bc58940099222244c11e883d0636149418185b90b820c0447d892100660f3c285810d001207fc2bb89270ab2218429789d7025d002647d8009037a0c1418388f1009e054c09687b90bfa30242ef87ab040e1eda61bcc35087e245261ac27f1259308e2f9807493ef154c4fb46718ce22c4a58bc3c70a162c5a5fdc5590a5d2c161e283328cef014433b493388ae24762758474922f01cc481c6af08e91ef622b805106fa178419e467786fa0cf2004c90317f61ef461c87bd001200b44998902801330d41b189031846246448b8c370f7a002448e8369122900261be80090cee2c1261bc7bd186e240c5fd8c3991e200a447b4c37920630dc0168932986f24541ba892a8f7b1ef460689149867115c23a4c1f8cee0c7a5d3c6c512211ef64818bfb11e230d46198c1f186a240c1958ba70f7a1a6c33585e31846245c47d8c0312221564143892c986b2e9c4934c1f974e307c4788927186707e44884c1f91e2240c1958ba70f7a308c34d86730bea307c0288916983f01d40a98910974f240c182830703fa2dba4a5c515076d252644382ab117124ee2b9848a926f07e401686730cd617d42f1807505562da2350c50d0d4124d615582b110a924ce5fd88f09263004c0e648fd86060c141838219183e085a3decc33126e10f44a487bd121a23d61198ba68f7b30cc49b843f1296308c49d8bfb11ea00b4209893311ea0c0c182830104fe0a0c1438931126a23f415f815302161f1c3de8261054218fc2f98c2c986710e448a4bfb83f62fea584cb0902c130c62868c2f8d7a14ba4c1c3cf130530b60288074985701440a98074985302340554c278962028410f4c2589420c7a609c10b1826275c31b4c13886e14346094c23860a0c1c610c46d00ca07ba60fc425003607ba60ecbb70305306e0ad80749833016c1a44c17812612841a84c158ce20cca609c557079a14ba608c5150a71303e18183050242148413a4045808a2dd23dcc303060e0c043e387b9040a1eb2603c303060e301a606c0471817114431d485b90ce0a8c42d4ba786060c1c5d34c09854a0a8c09689d70a5d301e04c8216980b115c19fc051067d300e22b8b68875b143c08883ac9803113401d4bff8a1a14ba5fec44500752fee182830700b2079a5f4c3f117d12fe617d85850d45190e321865a973317440da8b988b6319942d843b1884e0d1c1d883e88a37147c28d4bf783720e9c2ec840c97eb16d42df850097e7013c0168075167a0cba5f8c5d50af12fbe06680cf004d2fb65c28310858b05a42c282c497d714fc09f8296836f06dc5964bab85de08145d54be9827a14ec1ec4be788e61f7a5f2caf5004e099414e4aa7855604ec29e8296954b2a9c552855b15cd2a9e2ab855d154d047e0a483e88237047c08d81a8965706dc2ed8b2a97c7138c06e838a97c30b1c1878bdf8ca219725eec09917992f065e08330979b12a410d4b4d836a2d342e8862d0cb60c4224ac5871799124e249841d0929185e30b80ec97b7013c0ec4bd189c62f425ecc4af0439166e2c1859a979f2f3c0c14bd7806e02025eac14907cd2f4e4e5825697a3037412b4bcd840a2d345e682c696d719fc5b58b1c866f0cdc0c24bcf8c22195a5e6c6510c5d2f2e19b8598979300f405e46a18bc61a825e3c46d00ca0d225e2c20f163b037458e4bc3815617dc3394bc188ee2efe2f1866a973f2e7c1884bb186062ec25dec1a302052eee304865f06212ee61878185176f184433146eb8bb21baa5a2c5db16892ea60b482e717512ed609d81648c2f17e430b46bb8bee1aea5d9c20514012ec62c482d50a37146c2e24baf899e091a5d6c2ed0b960c3a5d5c169175316141634ba7895208625d2c30f1747166c35f865c89ef02fc0c884f69743178c35a44dd84a2095c26e821c973f2d240b24b9d95ea0a7a5cdc4c50a052e661878b8501d909ce2c48272972f033c081427382e609cc16c4b95899a2e2436484f28dcf0d5c1bc4337866e1b9a5c9c05903d52e4610d82d8971f135c0698b0102020d941c44b8d88c607aa5c5c13d02c91b762c286dd099a08145a3c6c10c5a193c5a382468327064c0ae460d824e060a2d2c15f0c1a1a6227bc2c704060952278c4f70b4a13c25c4c1af170f17441874b858bf6198a5c1c0d104a92e060688b2896ff110c2484b7d8d8613d25bdc9f50a651b2633286c896db177c3344b6794620f245134b63855a0c2a5a4c60b0cc52d1e0c882c6968705ac2c18b3987520ff2594c4d904a92c7627182549633133c1244aeb8b060ff23e2c6bf0b350c5e18083168c3319c430c471b827a058202ac05500ae06a2386c44109191a960cb86a48e0710fc4fb46f18b060ffa377c0c501dd1bb61e189b08dd713142bf46e992da10f44b04271860a09c2372c31b16391b8e1838b668dbf07045a14071863601c231bc02b0c6d1b762e48b488daf00b45b146d18e061c32366c2ff16d91b1638d87c48d3b0be45a3469b86362ce21ffc40107fd1a5e01a8b18869f00cc594425d83820972188c2f90621091e17f8246841b06fc106420b837e082a19fc31d067d0a5e17e829683b306f40ec41d5837a07520ebc1bd03ad)) (q (ReplayFast.packedGroup 6 0x340e2e884ef0d922e1a05bc0b3016d2ee60a486d9195e2ee2456c0b906f1207e05c818e900b207c17082ed1009207e40f82df1159158e3db85629a03014c0ec477185c20bb43b84773836606ac3b945958d7e165267fc121077133f617a8b4e99c316f42df82f304c6338416a4cfb806a0202382c707054a1c1267cc2f304c6084267bc1b901a60e740804cf1864a33c267ac11902650a4e09d829299e70b843ff4cf1864e1394677c0d3070d321e21e8c8699db22dc47182b10fb9312e6258be499d70fcc1f888cc99d31f5c3ec83ed0fbd230e0dc840c913f11941a1480b9186202c173889e912304f409d8890999b066c6664ce7817203fa5bbc43d18fd139621484e48353170c2de85b716ed025e04b80950351322e2e1824d049e322a58fc5c319aa32ac58f405f80be0d1a672c4ad04352dde5bb81ee99c709dc16c4bbd83322ef2670c1a10539337e010813299630aac6584ccb8336332a66ec2b107e6060a66dc01b068d33660b5819699af019c0b24cd5895a0862658c5c703560fcc093852919a91cce01f80888e0f1c1c155873293b332c4281469d835e0bb434e87b713b1060e09381b305da1a7432f86630c1218440c14cd5827614f45844cd383360f92668cb33039a00e407f4145853a0a6c0a281ea999f0b4c632cc6505a933360d28102999706940804cc9874a03fa663c4d50921139621684e4998b01cc2f9863e9987128c2634b43895a30da0c1c18302c11a4e2018b430b061a4c3534cc188ba123254dca9b080e2a8a622c4df188932fe13582d493b3171c2948560939f27641de89ce965b06ec5964cbd90ea1ebc1f9886c9977076c65b4cb9807a04ca65bc2670535159e2db85bf0acd32d61f283e3028e0d1a659c8630546215a49ac329064a0f8a42dc93510b532c61bb80fe995f099c14e40ad854a02b22c3c0350109159e29a857687fb161c0b883fc8ac7159c2d18562995b130c5c9414387ce050c1f14cab813a086a5c9c3a50a05059e093816696af2e4c5ab4b0996121582654c3a10a05329e1318b14994b16fc2db85768287050c1dc4c8f86ee063a14ac13b0529322e64781a8989301446458c32912b22dc1518894816f02dc57a45658a7a0aac2b2406381a6025c04d8c4900c60e1a651c17307711b660a4829e8c170fe42be459b803a020219bc6930cb9063e0dc83a3020106260b583370b35059e2b386d90c16058e0b3818902c5060e0c7818299430d1c06c8250993f22dc44a82a30fb9018603081ec993b025c05e4c8d80ca07aa59ecb3d00f1035606a8c8c954f173c0d98aa69937013c63f4c8f8346323c128406380c60f841a44c998a7a04ec35240c9802603222f4c5e91571325e01686e498f3005463c4c9590ea0ac44314aa7954e190c1864c93854a1eaa648c5b70b7e14dc2438576991f0b2404f84dc991b02641284c8b8d5e01ca644c4591781321e0288c7e990b15645724c83804202f2058c1db053d02b629e8564800702c400180ac98ff00b463f4c8180b62ad263fc07318fb2cf434d4c7b81a2094263cc01b010131de01983cf18eb14343814c7380b60d1a638c50d02160982637c03118db242c1984c6b8bd20cc2634c83f05de1fb2633c10b1879319604f821a978310e45e0452f887214ba138c42f04e11b9621e86e497f710dc5fd4b0580662c1248ec4351239318e0188330972b17445ca46dd85ca1b725c7c3a5171d31861e48c58989f11746274ab988722ae262fc031066524ce21a8932964b10d45924b6383622d8a62dc22718b5312e0a28c4a98a70ba45c442c585ce0b125d6c1af17590cd618d83348daf0c6c36b4bdd8072314a11bc23717b9317621c869a98b7023424e820a98b310fc1994bd58aa22f5262bc45d08be171214ac53d0529315604c809504a9314e0ff8b3a98a316fc2de85230f3d12ae0318344876300740a183b086af12ac1ab4c4f894611042184c4d88ca0d1a625c1e1053d2cc659886cc9893034c0d44c47836605823b3c1af036a06cc3b34c4589b610c2621c5170a71310604c821c987f06e41d38100987b143412f4c2b805630aa61dc033066619a4082810b04be2a9c3e84c398bda17fa25dc6b70975020e05c8082986f026410d4c358bea19f25b4cbbf16d130a633985f7185123de1be88f6981f12a410e43ab87560cec2ef4c09806202bc2fb86730661241e25484c691ef014c22d833c8d071a0c48345e58bca19ba1ebc0a109620d5a1eac03311ee2c4a1c0c3d707aa0e041bf86a48193006c05e40c7818e03242ef4c07853a0a7c1338bb983c610c25d7c66711ef23dc3394ba581962eba347c68f0cd52df62e884cb036a0e4458bc31116fa19824ebc0590109249e02d83448f8f0bb417387c69243172c2c18ba4921b174c2be490b977e11d2087c55d03ea11da045c321021e022c2ef4907811e241a484c45700a20cf2483c49b063d19de22b867691f3115c23b48f78c0a04b208fc551023d0846108817505a123d6173853091e30c343db856091db2eb42f3865a90c306bc5dc43af8222143c1d747b982aa01d23dbc6650db51906130861b8c82186a35cc6db0cca0c42338c41f0bfb10ac29c45e98bd219ca2e0c41704bd16e633886b9097d002661a8277001209f461b8c0f122a23ec4908913162e19c4367452f82a61f42004c27f125a2454004892a840f) (ReplayFast.packedGroup 6 0x357a42dc4890a05121e24084870861169e2d3885a903710f421c843f15cd1f9e21c843f15c51f3e212841f09190f961f28ab08f872f5464686d88f6f0c1c2ec84d90b891b4e2a3829c8d3b099414c45af8f3e14022d6c02f02fe02ba2d3c309192516562b98b7e87830f044ee8abf078a2b721e0c9cf07960f0455d455f865a27d45fd425f88b20a340fa84770d522bf408281d9001a097a28bc043167506fe0df808d0bbd13fe5e1869a87cb2b4c1e18aca84171a0410543e38a8a0f8a1a9c79f0a0d0636202818d1ad90c562308342832b0a0c13f82d4831b06540c683e5080217743ed82b1116906360ca85d9080223740ca85dd07ca235c29285af0802169c18a83eb0ac21b6c33288b5031a169c1884315832a17741f2835311ae100445a84ff089a112418a8901119d0c5646b85250b5e06342d384eb062913fe1f2855306a614e446b43e5832a175420088de86a7065420085d511be0f9446b8525032a145c2ea85dd07d60d4c20084ff162a157c15882a50f85157e3e782ab111113fe0ca88d707ca17741f58401116a16bc2d385250ac21b6c332818d06210d4e2d78401031a169c20188eb118223a427f835311e10f961f28d6289ff100420182ed10350f960ca85d90baa235c28a8421084e2c3c24588d70a4a16bc2d684010b4e233c46f88dd11c2224c3ed82ab07e615844a186d309d616520cac1951ad50d4e200840311820ac43f341a7854a1a720cacd6308020e3c0d3819d032a10341fc88de832b069c0ce838f032a103218ac3110f6e157a0ddcbcb0c19069e0d3840107f2237c0cac3f907d6235c20087db0376065213dc4430a7106ee1a982b1116a06ec13d8314832b100446f88d70a4a16bc0c681950b4e2c24093881086a70aac58a8892834f235c1c781a70b7e0d4c28a83e5033610321a9c5bf126a235c2278c44834f235c1c783890716069c1a0893f127212d41a9844309fe0e3c5a084010fb622d440888dd11c2049c2758cdd11fe237c5bc892e86a70c9c1a9493f864e11341a9493986c2240649c894507960ef44808b79127d069e6a685150a22069c1f2492f9a7a1514669430d97460c3246bc92f1ade100420188d70a8a2fc2497cd67125d0d4e1a984309ae30e141c385bf034a0fa26b7cd63125e0fe46b3c4011acd35b620088c89ad710044674d6989ae0e226b3c8cf11c214a446f4cdf802a337a31dc03f01790106020863a9acb00740994d638802100c46b4095812a026c1c44d618232009a1c9cd510725357e287825e9abb08cc5e6435189360d4249bc459009e19a449b8afd17b5335666a8c270711356e18285470b8935560328d549ab3120c23e84309aaf15142bb4aed95da07ba6aac46d068d0f9e2a683e697b30b2c5ec4bcf87422d025d4c7ef00de1e6228ec169179e2ea228cc51d0a3217126a9c3971aa31a1c3364d4f8742141a6a6c5130a2217125f6c5d30afd2c660658b189547110424545418a8615042184a9d899a1b32279c4cb072213ca077c1b501dd2a5e54e8aa307862a5a077cbed01dd2fa62ec8506969304f429d85cf0622197c304868b0daa311c5f483c70ac101e65a4870680ef15141f3400180f2000403b4d4b80822dd21dcc42508560ee265ac41d084232d40a183b9877200741a34d4988d2171244fcbc704ae138c44f4059804e272c02c82569a8f06d418745fd889217f42634d3188c6122a68fc427091534766988d1f1a39351639180269a87109c02f4d41883a10942634d3f94f629541e289ba831306b417780a703112f8625284c6970f2bbc51f42478b7a16cc282418785ba08142e884cd030e091c0c5819117c1061e317862d0ca2196c1638187170d34f62ea840c82631224095c5d30a0d00160988005025534ee230848e8fd70b843f5483f85ea2d42419c7ed107e0b9c419481d85c2207265dc43d18c51dce0d88772995f152c65745498a9632ea14ac2ab05290ec62a483b098c300b463046d98aa21b62646c46d19190e06202838087570c741d546418382190269cc6ed10d9345627c8d14985300c461483309a6f341c2ad855d151134d600b801d010934ce22e8445091d34c668e8d1987920f2c4df4b7b80b63132185c16516920c2a3c7c43f00660f3c5bd46ed9a321bb43c74d2f8896073259fc1b9073a2cfa07dc0d101f5119e23381e88d931b243834d29906e34a44244d0b9a161c1a696c95d146607dc4f04d2b88ba345a694c2b10f452146411879d0562209a364c6c91a0920ee6858b868f4f214441d82b10f4d349e45b82af11c5342e3648d0a984b024c6124b7b96f60cc2692c10d078a1f4263ac02d18e9348e01687029a4313ac4b64d1f950a0f3c4dc4d1d94b2294c1e689b09a3700f467a4d198f1e0f1c1e78a5093a70ea409389d29a2f111c2474d1588ba11042474ceb85be33aa689c24d19c925e61de83c912f12cf634d802d1679344601983cf0e0533fe2908cfe8fff1ffc403886305c6226a687ca01044e291a574c22315d2282a42dc85b0f591ffe3ff82e905be217a3ffc7f905ba1ffa675c16910c133a60e280269927216c64987b28cab19543198ba48ac7173c2b1831091b333a467588d307de236264acc950f5d34360d981af0f311c1e2e883108e0b1c1415887069a17174427946ed8dda26da684c1b302bd341e5188a810ab22a12682c5d109dd))) (q (q (ReplayFast.packedGroup 6 0x143c34784c90d260df43364693878a009400c832502662742264c74b0e9e171c192868f085e108c29c8329159a1adc1be8941071e0c9c36887470e7e1c443a283850a7613243494689989a1cfa287c42f084614e43a583230652143c3448abc8a1f0c8c21784230a72143c193838f064a2acc3a5866d8cda1b46192832706520f446b883bf0eb21c4c658870a8a1f1adc1c7842f084614e43a5802500320c9419383290a520f1c3b283a90ec635c43ac81330a1d1ade21784230a720c9c536868f8e961a26294874e8cdb1d141d487468ac30cec1938ad5080e2b5a267c53d054a1582130c4cf04c21cb231cc3990e7d18a60d987068c3f132c26686fb19261bd2267c4cb099e1cba2afcb0b11f1143e1be850e8a3b27541e189c88a1f0c8c19289d10786271a1d5c325064e0eaa20dc2fb05fe1ca2208c40308021d821f9c325064e24fa1e0c5d9074e14121dfc32506521cdc08f875280ff0cec03f43af8996207a1d6c3bf07920ef454f41118a1e04421d5c0d307190e06347832e86a3174427a433b86761c241f7874286771d143a183eb126a1c241f9874a863f2d4439d42c5983a351a130c4cd0ead08265ef82c4815f1b44055c5470535020e146831f111101fe518808300fe02bc104826080ff020c5188a5319de01fc1108bdd06761f9c4d281fb064a0ca456d8acf13fa116c055408399de01fc1108bdd067615ec6838a1f04fa020a19dca3100fe08844d281f119de2f7419280af0a3a0984146820911122b3c18fc6390c3e277a130ccef00fe08844d281fb13d50826529843908b202ae14680aa815f0ca453c40ab837a01fc11089a503e2008c2168319064a143c44486390c7a187c20d89df03aa0824120821b1421020e4d0875c80ff294c1d6807f19de020c5ee81ff063d020e19d826100fe020c1948c630cde1af4055857b015e04941408b7f138a2aac549850b07862fea057c9a10e4a070c11d84c50e3e2ab2055c083011e00c4130833b18c619cc2fb80ab015e06b433786bd0cd216b4192832914be2a0453c8a8513720f0c28583ab04fa157c50a433b850614941308083011e00c40518cef06320c94194827f050e0cec4e28aab15522a3408683c5160a07043348673020a177c302888900a604bc14587a103f620c219dc28704c2020c04783510bee19cc19d8c5e86a3020c2d689b886770a1c344426199de10e419d81ff1501044608882bf04c218a45ad433b810600c4047833b00fe0c7c4d2433b887210542088319064a0ca43f38adb159e0a1c13f89db151e0f1419d431f884610a4262848e80ff020c047803106320c8c192832900fe104420a843f087a2b945688add050e09fc1e0833b152101fe541849b0106023c0188cef06621b9433486730cda178433a85f70d6e0c7c1a880ab015e2c8c2c1816b01be06b42e4807f19de0c9419481fb14be29e449189eb07022c9a041c3af003e33bc4c989a50032020a344c3291372294c1e28a788a3b09fc50f43af83861c8a1d6c32714d10cee088832f0cd219d434485df063e0cec1d643ab8a1614c43448675020a070408883af04c20eb41d588f5184a1472529c32314a52406131829b053216ec4804cef92d233bc5428287137228c40a9870899df0ca453c832314a60f0c3a14c7d887a089c25e8b1b0d352b7e63e8074958316ec2d9857893bf116c68049a186460ca44d08ac113be0f1456f4c4d87360c941938c4c927f0e74677475b89b224fa38fc71f0eb611cc3ae4d51862e1cea66cc2f116a133562eb8cfc99a717ac03a49358a8a24d265fc6a908ed324e2718325064e03741c64c85864a0c9c26b838c989b135c1c245af883a109c23e85ae939b151c14d89cd0289306e5e88c4d04ad2fa613186d2872b35441ca4bcb8a0a141c230861296f711a42a88c1891570e9c5f4481d89ae2dea405c1b91a79128e25184a50b89200e405881d10060bb4455481d85be20725e1c19d0b6e0952570c5bf0b6e15f254acc8515c1242e0dc8100877f2a541df8a98865b0cb422c890a9777164c3c74bb58ba60d4a04ec4a901392ebe0198330974707ec0e64b89806210e422c8c6c955f02e459949c5938a277c1408aae938b0a1c14189c4970b00cc08583cb02ae2eba5bfc28115592da62da85bf0a0d02766078219013a095a5aaca7714e20f245274b0981a2095a57fc0390101097e286825e93f727ec0024ae985b62ba44c24ae7904a1dec03787ae95c72da462e410f88b2043a569c15b18592b2e02781f318352afe22781cc8d0b120c2a044f383da2dbc02e8254897f076c12b40ed818a06bc17c84050e0e2df43318cd901d90e0e06284050cbe198c30485fb032e05740bb80e881db198436186630d0a17ec2e881b509e6132c0628435070603b424d80a7014a12fc57f835081d72e140754abb85be2e22313c225097e189c5ad4ab1842e035c66a49dd85462ed24e7c427084212424a2c51b04e9250e2ec84c50742141249fc0d1187e17641d383770a09207e1c8883a8c33034440f418b8a1e1862031c1b901362d542db85c309be018c46140f1806e3582075c0eb031603c249cc2fd02761852480c1a105a923fe2e5816b10c118be315862e91e3175c5a745db8bb62d3a475c589197d1c366a0870c91d3119c5b7850691af151c2be48c199fe047a0b1c163112706cc5dd48898222) (ReplayFast.packedGroup 6 0xaae5898669020a042c2ce42a985560aa4616459f82a60f522cec50d18ce10fc58983d50cde0aac617459982ae1f422c0c463091d15c601989fa8adf039427f455f8abe205a147c28f18b915ae2df85b709be136c2b0c50f0af1157e67988068a931f1c3ca82e10f2d15060ed8549038a071c0a0837f08b5147626084c3064d143e29b8535064d139609884890ace0d42270cc0503f2157a26ec5d507120e140ce840d07f20d22264c2050caa2eaa258c441098d028605084b1043512fe06d802688f73294280447988c6110c2b78b0d1a9a12bc193440f88f6103c23c449580561ee2232c4651a9100460088bb4890f00442d7445b80222f4a218c0110d0903c600880f0885f0044243435380220d4a02cc01100b110b60088540885300445ce441b8022356205bc011016d10460088c06880700445dc43f3802233a21f2c01118950efe0088c44875f004462843ab8022313a1d4c01117dd0e360088be486ff0044270435180221e7a19ec0110dc50cee0088af4865f004457b432980222bc2013c011004d0c9e0088430864b0c6c631803116d90c8e085850d0c810c2e0d9830a863316f4283415f8b96057a161c4cd06a10ade018832e85230bb447f4063873a018a147c1f3126d0646645819084e3136425f4245836a1c1a0a0c1410d3908ae1fc892e843f063448f421d8022272a0d0c2fd1931064e0d5860c832312b458f418f8a9609c20c3c2a3154d02b62e780ac830b05c424a416f943a0afc50240ef85860a3c14886a4818b0314077416d836a0eba0afc2e11a8d05760d8806f02b905662cf85a10b39047e10284cd168e13ba074c43f005a0a3463589de81970f6c5e340bd85aa0b442578c36815f06c40c980e8810b18bc115401f8996007a03fc56b0ae2171203cc0b9109901a62a1846e804b00442c4858b1ab1008e0a9815712d1007e2e88b16803306cc03c8c4680233544384874300220cec3a781830e210046384801100321c7415683e50e750066008806900321d2403f83a70912276200cc01100fe06dc39d82a307e617540578025003e008c00c84e70e721cd405e84e50e56356c2c0818702d901a600f8019010a070c00c801f002201fc0db873b054602bc012802300d21d6c6a282f7004610b410e87390e561ffc5d94069874610b4011821d085e163403f85d50032007c04281fb18f633c46ad8734802300444d28011019601a439d40cb99aa01fa034c2ad0e390046057807f004600446a882a300d21cd205ec07f004601a60ed8423034a070c26e4011867602bc1928329083602f408f80110e721be4395874500d206c40618403027a179c303815f0e86049c388406b8cea3092008c72b0022073c0a68159064a0ca405e811f015e106c39c86f90e8a030c201806b0e9201a40cb863516321a22035c0c3099a092431a819700d305c43a34011829a056403f80bd064a0ca408f828b004602bc216821f08360cec00f8019010233bc01286f900d201ac39c872b0e8a100c100857300221d0c065820502db070c6a240cb86460c941948a0f141a0f0c509401181861bcc0f8807f0aa60c6423884890ae61d2426680cb13be116c31186210cf6192419e82b707220d44363819702da05bc00840cb8e8600941918019065204cc3f240bd8df21cac05782450e761cd403f85d7003e10a40f78025085e09d4011842d043e006439c8cfd0e2202f43918205014e261c146897e815f0dfc1518735015e01fc5f4837f01960c94194811f0e2204d420881b305f21d1c0b585e70c1e1d3c17681850c1a1bf20c2c1b305f204d40b585e70c1e069417681850146063a057c07f06fe0ab40c8832706520c9408f837f055a0c2415e80af0e8a1cac03f82630156073c5f481a1026a008c2168b190c6218b4345865b071a351c16d82d10386086a1c6c33b0b46172c1ec876507521d7a193c07f00460c941938be904c606840d280ab0e7e143c1c6426185f205ac47640cb81960dfc122c2a30e69032e1bf82a303660ab4065807f0323098c05581db0e39032e26480cb017e01fc011842d064a0c9c06180c50e5a2fa413182608197132405f83ab03223214122807f017e032c38b83a7191e216a065c0bf190a032c39f42458dea032c37d4191899202fc03f8023085a0c9419382450dea1bfc30f8be904c60644130c1a1071a16f46708b90848b13241f982610e5606462e5807f0322032c3aa83bf17d2098c0d080ab0ea2073c1d48aeb0d2a1a643198665048a0c3c10182db05a10eae03f80230e621c040658be904c61d640d080ab0756143e2de8ce11a260b62264c7270186032c37b83f30e6d108e2a3829e87cb06dc03f437f8e760bc4478807e863f00b456f407f8e9e01fc31c833b085e108c29c84c90e861d2c29483e50ac2147418f837f0b8e101419283290b321b84351853d0a1e047c39a450f8676007c00c83fb0a1e33bc1d1808087cb251c203893c863f0cec191832506520f942038ac880ff01fc16d831f0cda1d0c3a58529099210bc211853906760c243828a9a8cdb0c94194811f080e143a31cc5830e8d02be4d1871904c602ba28ec6390e861d2c368850f8e8613243a5802500320ca428785290ec61c3c3b2813313a61c52287c743099210bc2118539004a0c8c00c8329156e2b641e281330a3913263a1838f085e108c29c874b0d6e)) (q (ReplayFast.packedGroup 6 0x2ce28180b702c21a940f1851d03c201f40c780b3199632ba0b0c3190a0602dc0e78747165601ac0b080ff177a08dc3d7886310ee21d442b818705b60b8416b885e82c302dc352807b035222aa05bc3a516d2058410080b70e8e01ac59585a70566019c43186f3061505863a38b2b0e7201ac411879d1052209c38b82b300d62cac39c8823056206cc5b484e701be27841888a330cbe182436a8165053e05844104165826a335c6664161856206cc09d84cf02ca058429386868e93099c1a847478e8e0e943a1474789121a923a1c5d309aa141a243c5d3090d0ec60f483b103cd02de14f80b719951ce60f886a485430ab415087aa8c3b187443c47178b9e172c43e46f5827a2e7a379c87705da1fe235bc863055a1eba30ec8670f661ff40c1887c85670fac5fb42af855e219c15687b2855f0abc15987ac8617218c42b830b0f5d04ce01b8d35026515de411879d0546208226ac4d309aa1ada166c87710c61fe4148887080d7088403586a484eb18743e682af0fbd0476166811d04e90c2e09d830a8023174c5b48011089215da359c11302651a762e78cea8293052465783268a9b353429c446f8a9a11ba012c42d00491a564ff8a2d13c228ac2508a288d0f00ac343468b9aa6318a343c1f70de51a0e34182f68433319410c4625883a109c29c461d85660ab445c44a18942024c1be8c1f11ed17be182832704a6146c0a244e58ba6121c5fa85010aee136e269850e8763107449842198432085c20f8015039908964ff8a35044a28921cbc989146a08a451242dd95d2343c4c241758a921e6a035c175168a0ba403542158432085c2128cda826304c445d82e5113504c617582dd114d01ae09883a502ea0ec407f861d074a0ec45de80ff02ea257c03580df09ce07c4110802d072e291421c86f313c6136c6aa846d170208545b5439782ea0ec44af802d074a28fc06f84e703e207f44f1804f00e617bc3438396876301ac0ba83a5168a139c0f8822100fa07ec5ee881d0a06141c2da8371148a278c22c8a3907621bd436c842913160254493406b82ea0e9406f84e703e228ec272895f01fe01ac52285030d5a0dd451c406b82ea28fc02880df03e208840fe86250d160d941ba86b3147a28e40358a008d17014406f8a4716ee18761b98a3889cb05d41d28b4509ce07c411081fb17ba278c2818371148a28e41d88439051630cc30e89de80d70df403543b1944a09c63a187df0d161f020bac17502630e94098848909ca32920bac271170208840ba8717076205d41388b81044209dc1d28bbd0d2a091c16c869c82eb0ec4138822100f603e45ee831902ea1a721d8ccc90e72088403e844b17ba2fdc2ec8c3f074e33dc1a983a907620fea3a2c9eb150a17a450f474392920a8c15888968e731ce4664473f9206000239dc439086a295a39cc22117ba2e4a39bc45308b2115c1a389e68e6327fc51a8227131109c6398837704e11cc6664873103f61892398c271095208846558c3e84e32e4c398862504420344138882c8e6b1f843e6879905221f6a398c73117251c9607b87248e6308845ee8cc904422d0c1e0472f8a36106a396c25305391cae67182f687af0f5c1bc43d5879e0f52394c4410e391c9e2238b328e4b03cc08983288e230b642c487108af316fc2db85788b1716242c5842e8d2b08dc34a869d0e47162416c44b38b7612ca272c537074a139238fc3a310151c7625184c6896712cc12943f388b2115c4f9417584ee0b640ba817307e51c6658a8bc686ab0d541c4447b8ba611ea38bc3a50a0603fc5de82370632338c34e43198b660c620d3c53d034d1c5647e819d1956109457645c584a617120f6c50f0aed017602e81ec80b3006c00980588e2717646a744e18ab21382388c58b064d0ede5528a948593046c1db42538a9e152c193409d813a094a04fc2c9013e303a387c94505111c2e050837889b7071c6108bc71aaa019458a85510806136c04a826507e51ab60168439189112ee25d86ac8e1310b42bb425f8ab2097a382c099017a085a380c44b120d085610a85d7838e175a02cc01d00b11be62dd85b30aed0ba617486f9100d0ba617582e9102d0bbe17786ff85d60ba440c42ef917e0bbc40446fd98d20ba417587f2872b0e5462e46fb88ae1bda37cc2ef11751bde21c8c6c8deb10e463746b389f22f34254809d013e1aca379c04f08b2245a371c4f90d651b4643f87bb0562220a035c02d00e601ac2f546b78a1e3292359c47f088213ec5d88326822f045c01346a5874a33442238cac8d3b2cac17b4097860609a404b80268d2b11fc28e46938b6a16fc282468f803a33ea342c1570d091a2e15287cc86430c741908a5c8d1322bc1c888b688bb124422e85048b47134c2d14627893a189a342c28d0dbd009618180250b891a0e0ba867f82e6009a33dcbed0f7d19e62f1840e873f0e7c365466d911612a41bc456f805a15ba32ac05103f21952332c43715f119560a9802b00e9097e21b825e8c8300e455f434f879e0d3c5ac8c588c73135c1cd83890cfe32aa31ac5470aed18ce68f85388c6317546ab462f8ab61c0a30fc1ff1079183e01887028c1b109c210848e8c0f23dc1be86830cf101c60728070891b108424645e98a1a0a3463386b317f5175e47583268b5f10fc4c145a3898214122d0c7810ee21e322cec5e913bd) (q (ReplayFast.packedGroup 6 0x15ec5ae85d50afa11243a58b411a7a0ddc0cc842d095220bc395848c850b067c13c82b30eb509e60cf82790af61d2c18b882f0ebe0a0c1cb4279909a067c13c82850a5a2fc2142c283062e067c13a870104ea09e418b819f0ad2110c247846304fe0a6c417427987420c5c0cf85d50aa634f40cd82190e2a0a7c51a82750a66008c14282790a210a7e417854708462fc4231850e8433141423e84db0af1008e5af87630045067e14f819f04320bbc25a831705b6133c4ae83a107460e6416585390e410b2e3bc8837108205b4423429f833e0bbc1bb831706e203fc2678a3312ba26245138a2d01ca10e43bc878b08e61a2a0cfc2ef062e086422084931a2a184c3df85d909fa2f2c22f840d0336067c14f8c5705ee1b141b082cb0d290bbe17783170432133c519854d05022d7c3d183a10cfd0bbe4268513062e133c1774513862e0864393884d0ebe149c13b85128a9b28d45198503145a13ac47185398506149a177c2190a2e0a0c2d5421996a208642a685890a720bbc2c4cb51099e08642a6884d0ebe149c28887df04fa2d7a2a6c06b09250d0e6aa834285df2d441774539899e12364268d2f00861232177c4cf072d09d65128a350e4e08a44c4421996a2086413a884d08960f9c1778b51109a1d7c267848d944a28cc4d68b5f1312289c39c84390eb909d628b8b51091a086438684fb09f211045a8874f0a9908665a8821904ea2134143827d0a4e144e26785118b1228dc50a8a2718ea257213ac21916a2144413a848c85df347417745118dfa29144d78a430e5e289213acb510ebe09d41cb42198a2e2d4410c848d85de213468e42ef85de290c4af8a251492156c39e42198886310c29c842b091a144428987270f6e0862159c4c105651e563a38aa0804728c401189b88f272b9c4ae477181b62e32364cb61145912ae36489c1079a2a62234c4eb081d0d0e36c8343095611a414f45ab93122d7c51a85ab045209dc51244f388c613ca1fac25305350e061c083f48ecb111c2c0476382b6055c4a84761828a2dba3afc44f16651d760bf85708eb71c5425846c987920f2c4e1467f97ce1f722d5c9ad144e28dc2d78a148a8712b42578b0c8a671f7425c87e084b3068c12c4113822632e2296c5431a2d104e29984130a59161e61c800487cf010c0e6406195e6018403b41a989721b242d581a883cf151448641478f86079c64681e9028e0f9a222c4451a750b560688caa84270efc1c241a785a60b54109867e8167069c05940f7846e200c2c3847301ee228417388c48eb333e433f82d0884310ac21042e1917211cc45b413382660b8445f82e711391d4642582ed0fdd1bce45888d505da203a2c3c237100611cc402413385c20bb416f88a8823b0bbc43d886505da1fea07bc805101901e603c8305060220bc48840798266021c379807901ed03e63a88a3281ef1d6c379808701ee161c02a805701f201ac01a89d710161d642b98423023a1c9a3acc75b0de620f42c38057010e03e406f803513ae06dc211882f144e26b45168a33146a10f43ac411d847234ac144811d0a111d6e18b80870de602e437983730de600d404380f900d6124c06f84cf107a07342198a33144e26b45168a350eb32ebc2758d528eaf08e411881d08eab13ac4de44b38b7e12ca3a9c03314fd1d462758a348e9f0c145d3474b8baa235a3a3c82510ea11cc439471d88921c721dec3cb077a26da39cca31144e0f2c4d644df924e306426f8b528e670c142a384a287e321bc3d783f110e91cbe2ae81570f51171618285c48aef23ec48782ab879e0aaa150c2a10aed02b6212841f01591c5e69387a68e2b109420f848e8e0320bc2a38bf08de71bcc1d180868de734d404380390752242a16eca35145a13ac51942a18542215415387ac8433086416e46eb948608a44c9448d884e123235cc1d119460b42352ca37135a0f3c5134687855a1f5a336c839109e0bb43f8461d85da226a2d3ca27135a0f14517458996ce28da170c80110320b8440444218842131a2b0c6f310c5149e69b8d071466155c51b451f877e0e2a27fc37f04ad133e13a8d288863289c4c48a33080727fc21c8c2884c306bc130435783660d5a125c24b0e290d3e019834e87db173c26743e98aa2100a0e8c58903a10f061188732874f08cc380423587421baa08ec51f0239027e11a809e870706c41c142c5835a0b12076c39101d906ee0d581ba874b00b427f4261880209821cfc49d18f90d5e1f68b48855f0abc42840ad885619b2035c3a700d62e6c03584c5015a01ac5fe80b900d60e9c2ec839f078230fc066835711590cee19d829c865f174c27c872e861b13e427d84630bdd0c2e65b832685af239c3f082b111750ace23e85d30862158211bc23710660bb416f8834846f1fcc3f587ec83c309a416841d184d60b4a0d4c5cb0619069e2af82ed031f0b7c453416580fa0ca4197811b07d102ce41b887f03a2221a056c3a519ce01ae3ad8b2b00d61d1c05983a505662fdc0dc85d907f62e3c05b81610b4e187405687ad10d21fdc4328cb110a902b603585d90e8e0acc59580b317ee0fec1d281b9171e02dc0b085a70c3a11c438b81650366063c35c80ac831f21743fa8cdd10b105963da87ab0f26069c3d8416191822c5205bcab519022e5a059c3a5016e140c0b086a503c614740598ccd195d) (ReplayFast.packedGroup 6 0x2fe436086e109de15642cb426784ce12fa152c5d105f20a9429e85b10489027609e81ab013a049c2d2444d86d20f661b885b886d3131403585ba80831134020433d83fa1602183c443127509d624987bf004909ce5bd829a81171a340cb808b07b109661b4850284af10f413a425189be02020eec43508ea2e8459040eb81d60912091c1c300f102760b58b388043008404e844b0d15011e01187d68043112c0108039008e048c13b8025074e0942091c021008e00e4012844b024609ac483833c8247241c12c402188961a2c22582731a5e0c1c22d825702e600840d283a70d5e0a0409181dd0a3a176428c41dd88b6112c1398d2f074e11fc0ee46af889609cc254845b02e60e9c37181dd802e08020d3c1dd03be069c193468b89b2330a344c6890f011906320801e8c7701e400f463380f2040a30ec56b0715083624e820c8c2715e4660420984122eb2305c1ff00f117be1fc880a8bcb110c31945bb810e007a2dcc1fd03fe00922d9c78b014e2052039c0730d5e23e22d5c79905da1f322d1c8151172237c14888e684d322dc40988dd05222392010c02104d2303a0c3c87510ae218c0c387ae87bb101c68e42c987ba0b222d0c02b16e1166e21d8435151104fe44887d9027e1f02232c45903b10d2623283488b3310745994577922215dc496458d83f2289a2c4c7ef102a11cc4094587935e29041e28a388acf22c444782a511a50efe2b38c91077d15f640d857d158a10ec561457d886a10dc56341d1822a07422b4c43b0b7115860c78a2488d70a6414e846b16ad157e21f85e48a9b16ec2d9871c83a30744193438380de0e0a159ca4f056629c22a5c1db17a114e60d981b50edd14b652083c31491147e4b080e5131912b63b3879685670f2c4da4175856605d21abc2b106ad02562ea80948497068c125424f895a093a077c2fb01dd0046008850283db151c0f64513879616620d3c26b034d14465a78bc3062507be0f786948963129c258424f849e32aa27ec1db0db112fe213854b028909561bf825482df05bc51f4111945e28944ff8a2b02222852074c1f301d110461298410897b148409080d6891b12344c941e583a21d640f2832681af035c1df8388891b05544a6445d82aa1172244cb031329094619e825103461c8a00bc0170b3512162da814288fb035c1c54355804e035c1aa434598420b9e58e82e681b3227c06c80dd068909ce19e827304390b9e1738d55083a3282237c97b078625da22ec58700e90f061e78a4e843b0874128439f91a6210c23988d085cf2c746aa833d1a8609420c7c55f031e187415e82e70abd035e06b84be868f0efc1a0846e86171e0c3c882ed0eed0c163c688e50722232a177c3f90689063e0c788ba85a3069428f42cb82ea08dc159c06f0b410a863eb884300de1e1214fccff0d7109660e882d106fe096213cc0131ac909d616584bc847f27944ef8a4a8433262c51f80e512bd02ce00b8c82812b15143054025804a025426a8712812b009410080950166130c18b86c505661d2411f40b38166009414f40bb85d21582059c377012b32a4012c0950176009423f8489062e1104260851d04e2099c1fa4095804a11fc05d84f909fa1764273851d012a24446a68218812b009423f80bb098a13e427e806b06ca02541e08694804b02ec059827508fa0c5c22084f90bb21314260801f004a15cc17b809d0bde0a840988913068d09d605980bb062e110427c823f8d8a0c142ec84c10566171428d82630b1902ce05d823f08fa0c5c22084f90bb213142608025013a0bdc2f780b2847f02ec27e823f0c26139c31282198d92086211fc377017508665138a2d146e262421f868a81770e842ec82ef091202ec23e8483062e0c2c41740bb87420bbc244821907f2120c18b8bed04ea08fc18b82ef091208645f682750906176428283510ada02ec3ab8239016509d6123806b12ba2b9c13a8279073d08fe2ec850509a61b2c1eb86e7047e00841da828304ee0eba177c2ef03860e8422385d908b90bbe246847f090a0bbc18b85d907420c2c138448d85de0c5c10c86c50db20fea185c5a30d260c2a177c5d909ce0e8424686cb07ae289c1778a34891b1764580806b01920e841e0863b01362ad434a40bb816a02ec214445f91761f84151889887e332cc3d7427584ea2b9a1d6c48910790e7e3858730816727840598a24868f2cec28b80170e1d025631d80c9012a0d1a1cbc955079e25ea16fc97d01ca26d214fcd2d09ce0b7c14f42ef92ba26241cf89fe85bf289c4f08b8914650a7e14f899c85972c6c19842b38d8a13041fa429f929e266c016898108b20a7a157c51b1a9a0a2214fc99d0dee266a13cc03f193a0f04395421999520e8413c85d9043109e613c8317099d09e62ec83a116021a4c13c8a31196a236213cc01f198e250a0cfc3ad152d066628c83b282eb15240ba87d305be1f2a00fc19f04f2066400f857b028f1ebc1438022803f0c5c0cc82af0f2a20940cc8317055e1e4c1f88d2d028e2cbc3a3838f073a007a142c7af07de21ba0cfc279033d007e3d7886310e621ac0d9801e833f0c5c14283a3033d0a1624985d50e2a0c5c0cc880b081a2b9c0cd829f12b909e60358317033f0664573895d0d6e20920ccc279033e0a143a5857b03320c5c141882f091906660cc836f04f106660cf8279050a))))) (q (q (q (ReplayFast.packedGroup 6 0x29607989670fae12d43a088d5119e203c2c180f7129a03fc3c280e3014a30344a6816b035623cc47789610dd20de41a683ff0d32185409b8139064903de40788cf11aa028c14880f5862e22c2079c36b12da203c46a838f07460e841cc878511a2231c0d686ef097217e44368661175a20fc45840cd867a0332067c59304ad03360668d2d03f207cc4f640cd92ae25ac0fa8d2c817b2f8c050824e816f182c07f409787222342048c20f05cd017e069805f1aaa037c07a80d101e6088401f83a900be025c05b81a5033a0994235828103e2069406f80f501a203cc110803f0752017c04b80b701ee0994369828b05060b6c04880c7017a25ac22b8962818f29cc22b8a5a817b037c05e8a8913762984510802b18ce014466240bd80d6115c5318a2914ca26cc27581530ab21fa2048c0f70122125c06381c1082a286c5108a1d017a256a063c0cf018e25b44b3896312de256c2cd8933063a1a82063c0cd14ea296c5168a77136a166c06340cf950e2a241d289bb14c228842cd8c67063a186a066c0cd0b3610dc54540cd817a298c51489b309d6054c39f40bd817a28d454589bd018f054c2ac85a0817b13ac48e8c490d5200ac08289bf000e26aa048cc37020e024205bc30105060b6c07b8107033a068c1d8824b15da30840f88453050209dc048c09112da25ac4b3896312de256c4ac859b093a0c7449981c10d41024610f83730afa024405e80b7136226f464389b2817b2a2c5328c8714b102de01580bd079e02dc2cf8a14817b289c525855900e502de1e780c70b3e28d2048ca8913762824510809114a9025e110805f01ee00fc1d480cf01e6034c06880f5019a067403580df012e0c4c05b8a3f12be289457780bd193d03de0fe8726817b29145778a2503f200fc07b8265071a2c54259854f06960d7c51d86ad147102de0ce831305d1025e0d1870504ca092a02fc221007e0ea40a08097019e03cc06980df00be10cc22881c7088e007c05b81e112ba28cc4f081f7144d02de2a981b7105e25745198a271a5a1cdc571405f844200fc1d48141012e03cc06980d100d60734100805f091606dc05b80bd02620924523845b144902f6035848b016e08840db82f6816f0c04035848b044200fc0e680d1034a06740d180bd0e22162c0c885090e3d017e0688221084a30dc079803f039a0804240805f012e03d41b184250d2a0c5c1fa405f81e6034c07a819d016e017c1008598812f0dcc06880cd034a0674067803f04fe025c13b83a90242045c08386ed1102088410b88a3040a28045018a0b13520b8c21e87528637224c623430386ea1dcc2564301981a0c6c1818301031e244a18dc28104ee2454141857685fb0f3c2f442c780561172121c4630ec106861ed894a82a3265c0728a7481230f3c18d850d0056042c0e0834f0b5e2c4c68884c902a2055433485c7020a02446338c7102d21062063c43b0a1a00ac2648b131a2216442c786690ce619ac302834f0b5e06ac0828c7102d2319c286810b03820f3c019831b0c6e031c163849d0d3e024420c84550341024602580910bbd031e29e82fd0276042c0e080330636194c32b86510c8a1b540cb86a718761594063845509d2126412184d0811f08a424d808f160e1aec2d644df94ee03944cc441992721b6c2b2425784ae10642b444c98abe316223fcba90ee90cb621c832c874b2a2419ac50d144101ce028807285830f243074257887614c44fa833483ef013c0fb8c7e84931ebc3dd87d50fc21e6426487c8810b02145d24237899a09220f0c3fb062e2c5413841bf83e6267a0bdc1c3046d0426046843d0ade0c6c24e817b02ee00a437282570d360e942e4866901c21a0462d84cd09ea1b1c0cb8109009a06fa004c0090e4905ce0b981e081df0b04077446f92f211ba08ac06b05aa045426343e58a8e0f921ecc50707b214121fac3f504e10dd60d581ad035e1da20c4c785119e21b446a8189101d0b5611984a905aa323a1acc3df01b10cf60f88078859725ac0728a7284c3233c46a88b104c2203a164c3fb0819096657f8200840f111c19e41eb83f215740ad8b7083d30dd412c41e583f601e203bc3f900ed05d60728c9a828b30342dc41118a2a0b2202ec1a5053a017201ec03d19be2f2207bc41d038e07aa01ec1c301ee00f411c8231039609f408881e5028a01e451282cb12b903de01e827d022203dc2a38cdf067503de01e82390462072c13e811103ca051403c81e90e2e0ebc103823701ee05d44b5420783d2072c13e8111075e08e4118823d007a2e1c1ac80b5040d0ebe4d387cf07e9079608a81e5120105160a28313084a066c396411184722d4413e8231047208841b18d1b105e04420a2cb4f0a2209f42da814483d309f4118823d050e072c0e1807908fe174c2728487075e0d7c1ac802517da27340f443af8ba601e401e8cf5008a0ebc01284f3040e31544e6447f8386072c11e847f0f7e12fe1b6850288ff01e415fc3730049081e259833a8013028c1b983630502081c0048915050e0ddc489892d121e24144958919087e0afc2c98626831b11046a0818d091511d62e185b70b7e13e4394445b80d6117c1f884b911290e1e03585330f5d0e16068863285cb17645b9424f870a093c1c3418d8aea15b4394411f8dba063425c85cd099a0b942c2845b0aaa047a22dc5850b9a) (ReplayFast.packedGroup 6 0xec5398c0d04a10436537810d050e08544da410d821a00ec51682b305410436086828713690436537810d0076259c0158a2d02a604b42ff85ed057a29cc29781d4857b00ec173817982f2259a159c5730c4a0b8201dcc0d145a09cc4da8a4f0c1629cc1598a1d007629dc17e82b583ca27a201dc273136a0acc3058a7300f2293c01981f100760122159c2b304fe29da159ca4f04e626d43058a7300660f3c19e804884e7182c1438a7714e607944f48a2d04be097613e8a1c84a3293c4b38471005a28b41508048849f0f6c08c83b48003000414689e88093293c12789b5145a03ec53b827f143a042c297896700f2079402489e881f7156407d424f949e10e4199866f0d7a09f41438a1d14ee14345fd8a2c811f0d6c1b98a67011e264210ac3c503ab303452741ab8c1629dc5278a6f078a04344b3859f145905f62238461064905e66168a5a826f07c402489e903fa3034026412f87a22f1a026ca7312ce054c50e810b149e0c0421c852f0b5e0f145388a7714de145409b81ab14b5000650e810b149e054c2d78a77050628fc015891b000204a4300866f18b900060a9802b021605f40bc817f000217ac2f881050c92097415c869d0569000603a8001009601341274049943a042c0f8828d0092259c0158153009e0c4c6694049943a00e40ff8a73009204bc1418a76825f0bf46058a4e809304941448471039e080401d8a3f08b22874146810b03e2300452784390066167452d82730386216402481d5048204bc31f825d057a05bc5588214825f00cc60a40498216188c31086030c7a04bc171825c8077113c0fd89e9145a07fc0f880390076300452783c514de0a0c0248553182101265278a7308722874146810b08b232fc50e845915fa04144ef846503aa097452d804904820af40b783db184e094201dc12500760aca087c10f177e03f20efc4410649073601c8ba28243070c24940b7860e2e3205ac1df039a0c9204bc079012e30340124097888e025c55780b6812f111c2478461181a1c54216832f0582025c59b872719aa02d41b18694816b00fc41780b50851025e03c848f08c218341a4812105a2008c2b9809685a31f743b58317072220bc3ea82d1084504864a882df02421de204bc15312de25841e7809686931b244d68a270ed6008c2b98a37079e1e12160c0790aa6049401e828104fa0a1c478829b105e1b244c48a37144e28543b587890f021dfc28685d102760b0418d432f80f2293c516896714b627a40f987a30ef2054c4da803d04fa0a1c26f80e914390c96248814509150c76279846709b2184a189cafd020a17045ed43078bb211341d0857e80c32f5403043018872144a173c46105c30c1c0a2859483db1ccc0f642cf879e295215bca8b0ab22a1a0bbc177032d0abe0a2850281b70e2406d84dc854b0b2c4ca42a194e607e44b3414387c614540a1429180ba2ca2135c2f304d60a22008c01108f6004424385d309b6140213dc39b1aaa05960a2806b02ca0962132c2810506149c01187de8143355412c40558386028201ac5d907b1009e01a8c79193a1a5c02a868f004d04261f483fa8107286452889e50106292a081c1030211095e08182a48117040c04540ef820603ba127c1030c2d065e0818196849b040c2f3424b82061a9a116c1030d45087e51689b5018e259c52d833f186a30aa0b2c05b040104ae1508096802304ac0088573089900461b780110a6a04ae1b783ad194a04aa081c103043d03ce1d58443154603cc193413787b60eca08ec1f7198601fc2fe4103880a10041cc88c881fb10e419940f3894a03ca07dc43f18b21c0c33584170d5503d63f082ad117503560f8883d14e9034630582748113220430c808901a2210a02fc05f0205034643680f50112220434380d101aa03ec07e81b30fad03f603587070cc21b0c3eb80fd118e132c1d185ef11aa0e7c25c8d0481fb1c1c32e862b0cbe18240dc8309119a04dc5c58067074603f405188d5023a12e4116413787d61c7c46c40fb80d6234206ac39d03720e12044c0f51102070c06a808910da1bfc1418a248113059404481b901f502262a083090ace14d429b8089026d059606883090a82159c29a853703f613fa06ac88107462cbc0fd8b2f00f6182c068890b03722c2460d80d50b7e16dc0b2840d194a0fea124c4b905d620ea10dc7d507221daa088c3010221085e18086b2831b0c040c641138602044a107c301069106661808198840b0c0415741f7860215320fac301065d0596180816480ff0c0403f41e18602128a0efc3010a1107361808c56835b0c0428d411b8602046a02ac30100a903ce1808b0c81331e14079886c81130c040d682310132080468981cd03be12bc03f803f0e3e02220efc21b03be143a0e6c1ad0462026431286711882086c0e381c50506175c16781a7040106b618081cd035a07340a285e4839b110c59a41c18602093423c41bf939e09ea0d6c5430a6a10ba0d5c051063d068e2d988748313101c541402183f600820a0c1b313b904de1bf8b82824306fc4a8411792da054c4de40a585c220da004c00900f1025e052809700d61e14262886d06ee2534079c0a7101d025e04b836112c9025e079896711a20ddc07f8785012e253425a837112c20adc33488d50cea1724612818904662562052c0a512d903de2dc844704e9)) (q (ReplayFast.packedGroup 6 0x36606c8c8d02230dc401240d981ba0d6406c8bd107c20d04579829d07362e6c5b5826f0a390376262806b0b7603741a18165073604420b2cbc702c9044606e8343089a04445878b150a42112c19384a7038a12f206ec1a70bb6131422684e702ca2f1c6aa8c2103ce0dec06e8273073635a41b281e504e200044ae86c9144e0e5451941a7889a069c5cd863b035a112c11d81cd02c906b60d3844d16d2243413241a784f60da200ac1ad028a2cec28b882d002a081412985c517b20a4204dca2914661bec5134073834e333a02ac2a317d5014e0198c88808700042a98a551496115c021807903f607c44f2805300e6263404d873b14ae11dc27581dd0c0e1aa45018a4d15fa075c12080548137010c03c87430136293425381c30896131a04dc04300f207ec4f28743149600042508a0304660b42039ca55000201cc275837714ad01ce021807903f607c4513874314aa154c20786a915fa08fc1458b2d193d010e513874314962954000855312c207e403988470fba103c0a986a9136217840218677149a0b7c01e809b036e0f9464f42df81fe147c3c4407392c2154c2758a5700e610dc52c82df0cfa17d432a828713610b7e2758a5712c2154c33b8909149a0e441b280ff0ed6054c16f89b080e725840fc807311f20d9435487bd14990b7e143803d04fa296450c843704be27940f28073931a258428f807285a3071c5258001074e131c50184a709422932167c7750f021e340c98786858f0d9c00042c18f021de4156876a832f05a40cb42bd857a25cc4a983cd12e10af668c839685731b641dd80aa856b0e8c00040b981720e8c07f402f805e0dbc51a42a981560eba150c95f148a07e4512428580d6327c25c845e80e707e40148072828715140a1420b899e1d2c4174209893a082a067c3cf019d074610487e081b715ac06d415582aa26b20c0c43d03a1044e0708180806f034c0dc8113042e00dc59f427386ba2c74254863884131f3410487c88223109c0f1811084bb218c43b892110e10946403881712422042107c05b041d093e3df8b6f0ba6099c1a88d5a83b30a340ec8afb0571087e0b5810c842b34844b5421391720bb440a41df883e10ac253821283ab164c43b41d1975e19cc2fb817f0b5a003c3a9415782ae15ec42441bf88c2077a0d5c4cd107506962c1809c83272eb419b86f082f32a2416789ba82df15fc5c64157954a0edc518410b82160a34189413794aa26c452c89e50bd22862096c377097e05143934129888e34c208cc30d16dd04561e4862e813b0fbc04e4111883a0d1a087c1a5022104365d682ed176e064a02fc05f01fd041e244899281d310e408740d59a82241c0e840c78e3202aa05bc0b70049023e2ea8634809b12ac518404984f22f5a01dc547085100be1b58730803f0a1443640078cf21ad2002c44306490006606800514ee000413f8a1c800328b45278001000e26d45c28a70800b001401d8a4e800b001c4da802f12ce00ac00289e9000229c451681570a4a11440248a3f04ee287409b8c130dbe007c539828b045e0c72024c007136a0dc40478a748077001c4da802f12ce00ac0008a71145a055c2ad83cd087e31842d785710f1e167c3398a1d001a17d413b8075147e164c0bf80d5132100be15a8005800e26d40028033005e075452740058076259c19e800114e2001c4da8a2d02ae156c3428a1d04ee28fc01d8967079a0134002817f13220dcc527804914e6187c5dd8a74809b00045388a2d0ab600ec4b385ff0bc619943058a728077001c4da800114e228b40ab855b079a00ac02781f30d0a287413b8a3f0076192c36782bb08260bb4163403b800e26d4015800114e228b40ab8c22800f30340038a75050e29dc21d827312ce00045388a4f16aa318433786bd145a156c5ff825c800f00ec305800114e200ec5168967089a081c4f4828714ee09740f9815b0ab60a3415c86470c9604142f98007159500ee14380010af609f45388a7714e6155c140844b007600f411e82d5022a05bc452403b850e29dc13e8a1d0a1a00045388a730aae26441b88a4f16aa183a000c04d03563034527804d050e29dc51680010076259c52d80c703fa27a4074825c818f01341438a77181a293c01d8967145a00040f88a73018e1564571404d821a26d4000803b145a04dc1dd83db14b60f444b38153005607c40bc85eb043e17840fe8b2713d10006606812d0002013453b8a4f079e26d4021812d149e0434000804d14ee0f3c67a89b4809b15cc0df4001821a01341ed83bb143a04644da8a730076259c6068a2d01960a84000404d823229cc01d8967020e01340fc8a2c820f26d40968a77181a0f02026c1190076259c5398a5b136a00ac0868a2d043e054c32a83d10be2252c1dd8601020e04a41418a3f02fe26441b9804c823328b408c81ab849e043208cc28714ee29cc01d8437021a04644b38a5b09c20f441da412d825a08544da803b12ce0114527802d04a2154c2b98a77087e06ac13e866f18622872128c215136a011422380d0842b00ec4b387d702a628b20eac373132106ae62c8a4e821b043453b81ab136a00ec6068a6f149e0f0c1288a73145a259c016850b03aa296c62c8d230cd219cc08285f50552222412e41d5888e10fc016846113ee0c920d5c10d03aa30340d541d5821a29dc53783c7025b) (ReplayFast.packedGroup 6 0x122013c009004d03ae004812a81d3002418140df801211fa01ec00900790326004830481670024185409f801202ca043c0090e41020e0048ae6810300243b6407d80121e1203dc0090f0101a6004878c80c700243bc405f80121daa02dc0090efd0166004877a80af00243be403b80121e0a01cc78b00130e8c00480ff074606e403d800901460ddc18b805f0599008617d8196802f002404381c30076037c02d8009010e00840ff8017080e149a00bc009062e015c51280390102005c02c803b010e070c05e8021071e019c3ef878b10ea220c45c81b301d613341148d0a80af016c0048087004207fc0f28056802f016c0048087038e070c010803503fe31e40f2801719ca015c51b8a25198628d411281d480af0a0413b8c0d080e018a00bc05b0012021c0e180210072020402b81ff002e079410e83170192027c05d840b0322289202dc03b0012021c0e18283062e026c05d8a2480770024043802103fe00ec2038ae0807700e4004808100b6015c03b831718f2079401d8087038602f4010838f03fe07c400b805900d203a4143827f1296143c606849701f60fc422f8083097201f41de836b031101f61f8845f097222c4440853900fa06aa07dc321146627845138a2f135a28542d383f3157206f421c818a81d30024010808703fe101c2bd40218012021c0ff80390102016c05e8001006a005c63c81e50386008406f803b01d20c5c34480f10546086a078c77f07222232074c3bf08f9037e18b809a8043070c00081ff001228cc2758a35004235741b0869481a7070c04d40638a4e018c4d68a27142a31dc51b40639a3a04dc069803300c626fa069c0cd01a626ec4f68a8115121a1451040d381a603a407d89f081a71d144dc40bf8d2619ec12140bd816a01aa05ccd1d025502be15689f8815b1e340da8309016a212c07a83110cc617ec32f86090fc201bc40b88d5024e058c0ae8085015e0fac09d88db014e226443b82350f85027e0e1809f131102260d887cc80fb0fc4175845e80d701ac03e408587de1c6a035c8e500d61f7203ec317116d01ee00480b880d7204c46e816b021a2342031c99f1376097c4d5405389d6103c21a84ba8087133c047882e806f0d6c535400980f2070c3058009012a0e8c0dc8d3d00f201f403d83170176014c01b8cdf042e03c417783e5017e04fc1308c0d05020a1c296804280a701e418b800900a60bdc1d180bb03e20ad403d807d0c1602542ea8c0d03ca071c13b82830d0602ac65286f90e120b640cc820f04060b5405680bd0dda028c43681030112231c142808480a7002403c8317017607c42a9860b135e303452281e51472014c4f140098746000418b809b00120e8c03580d31a8210840318c731462230c24288d881a70c5c04d8009181a182c1d180df01a60f5c5138a3313121cc420140d3862e026c305806b014628cc51a84eb04d1018e18b809b00120e8c03582d51a8231cc031836503ca1a52031c00900d6350463982d500f20c5c04d807b03720e8c5a583fb06c205840f7400980f2034c0dc83a302020c5c04d80d306f606e4606860b01be018c5138a3300120ca421c89ad023600cc2d383930665040e5138a3313c228d4275832c811b023421e81031811039e0a983d4806b0e840358035010d038e00a857e818f0054282409b85ae031c04d8c9501c6173436884cd05fe09c408f84b901ce226c65388b3017614ec45a85830f8a092a073c0c70972026c07186d100ca0ac41758b950f31038e36880c7099a22e43ef80650366092416b40c7818e33b206ec7cd0ed61f743ea853302d9036600a8ca8818f133c05ac01507420aba050c0150a05026e267854104e101961c782f904e2133c03282b10b9e1f8404d876b016a1f242c2815f0cb6031c3dd84fd0142096c0e88798818f18b413880c3018e1f742668237045a073c29d86d90fb1031e01a84ce816b0194158838f099e02d401a87dc816b09c426780650562329c13180a10da21f6429d87e10b9e0be426687db0b0608b432d8bad0f3102861c781db05320a6c0cd85b50591026e15887e1099e09c403585410fba1b4426681c3192a0e1c1758d0d0b9e0c3c681865d0ab20282032c8e700ca1e2c267806b11c61f7c0d982130386325425c892111bd019647382130fbe237c47385cb03660c3c32d82f9102a168c0b580e3058a052c1264035855e005600a844d00e60e3c5b4890d098a019403584e70bb20c5c20681e106ee16ec0cd81f106e2130c01a809a81431afc0ac4015898a005201ac41104e10056096801506e200d403c802500e60e3c26185d905ca0d4c13388e8813726245138031013500d600a8073062e02ec26084c300d612d405a80a1006902d63ba87810f1a1e1c0d78920806b0e3c01a8317131213540848270814302ec0738251014e097200ac14500f20dc40a284fb09f21304261802504ea046423180150835027e2bd8527034501ce1b5800080cb01946aa811100ca01e402d806b19020282032c06503ca019403c814500d6016c12c4065816a051410084c5016a112c5e3806508da051426b809f07360c640e284c10a3a0d541f4826d184201cc5b5409f816a112c06e8bc707be032c236814509820e6c28e8319029230841a2827716d6027c0ca8522816b135c06c80dd088213ec05a81bf094a07d40638af30221))) (q (q (ReplayFast.packedGroup 6 0x19344c582eb057500ae4ca8c0d13262534246898d131200ac07e866f0d2215741fb4037800a032201ac4eb002100ce113808c805300142494025804a00cc159802904722d4411e82310442028c00b80410de6001446880111402257c51c8aef148a01f44588b990dae030c06082090cd100ce014803d002e011a014c017000a00a4203802506e608e45a88231047a00f4110806b056600040088b8701e208542758d3f14aa282414f849d01f2325c0a9854880530dcc11c8b51007a00a40e1820b0e7100a60028025089e00f4103873904fe070c154882e804b303411e823904620094008803f007a028c1b6836316a2001400088d1044200a409980b304d605cc0e581c30722035c03c866d117a02bc3f14029800a23442768a3d135e28e45248a01144a024c5898033055619a43398a170d0219d43028cff041a309460b8a4102e20e44588886100750096606803d04721bb467f8288803b0114009803d003a0a045a88379069a02ec10c80fe803b034400281c30221004e0ae8005040e025a008c011002e25b2008c013050e007400882b714690076009801d04fa288a00ec01d151630340088a8714ae317433585e3146a07e46018a63002600f44cb80291782105c14789ef0cde1af439d8bff022a0f0c54180cb14f9007614380128023004c13e8005003a11c451a820713de07cc0088a6302fa111c230848f004a288c055828d0386215a012c0130502291c5a882e8803b0114009c005002e25b451a801303e207e40f98a870eca27ba00ac09f0341004e0098a83137a005c4b68a3502a600ac6068a57004a19cc2fa8c2d00ea298c006804f01ce27bc54582b3150e1cec0658d2514f9004e00b896d137a28d400989ef03e6013c1f58153002a2a1c100855d08b2055c0ec827f1445005600b896d137a28d4015801313de2b2c2fa8673002a054c00e4013800a004c5318a35181a081c4de8a570796005c4b6815300562a1c2ae812f070100b60028206803b017c00b896d1a960d9c0a84013800a0ce400b83eb137a25b451a8153005a2a1c00e8a57002a0f2c0098b850cde07c40f98a230d2227bc23181290aa601845b283bb14f900761b38005005a2a1c19c801707d626f44b68a3502a600740f881f313de04a401a803701020dcc0a8403797c61dc430e403580020df401b401d800a00b4543801712da014419c83eb137a28d40a984950bd6178400e833f164e114c4f781fd025201843d2401d802e25b402889bd092a17c434885eb005a2a1c51a815307a20f4c53e801d15160f342ad83f6803b00142238a35002e25b44de851512960eec00e8a23021627bc0fe8463171a04a40e0805c805b26f400b896d146a00ac0f58c0d0e75009652b89bd00662c4c54582b3150e1cec19840158cce295a008c005150e014452b802d1252019c0088a8b087e0c7c63f8331036219a42f08afd002628d408b814d007a265c07280e100d6081c27889ef0d8e06f459389df0a7e022a009ca57005a0044545843f066219cc2fa8ad31469004601682b3146a2a0c56985f50ce6199c14389bc800b17640a280d908e2004400280b5062e004c26780150fbe22e440a818311a5005626785c7002a22c43e6807b100e20dc294806f02cd005626780e90ac614a4075401391ce22ec2e780ac8023004406c8013090602d403c83a1002a303413b80bf0049004e1d0801501ee0acc1fc80b50512303404c401187422f3c05a8079000a000400d80d900220c5400980350f32017c3ea87cd0fc21f6c39a819301ca0df44ba4035979e00d403d88bb1166201c45a806f034900d61568a30803720dc3d187ef1086212c10f8844800b0e842ec8005018d004e3eb88b10de60ab446687d71162203c03e88c7027a2d8c17c8382800b0fac06c80b500f2134c60683a1000a02d400a86e7003602da008c3a10bb210340cd8005002a01dc1158ab50772004c00d8b750dcd001601a800506da174c06380050022120c05a85bd09b2093c15f409987761bb407540118022001604c836d016a0094096811d0f6e17640718005016a32340b083fa800b00940508463016a02dc13c8005017102666a581e8801301ac08082a3001101361b88221023e01342208159064a02641cc80da81330c5c110804d0882047c19280e908ea052c2ea8d5b002a11c41b5800102020324174806b01ba002415181a8809b0ddc18b8221027e15ec04d8099009a2de40cf40bd944e25741b3800100f2048430580bd1465001e2758007164902f627580bc82430dc451a40978242070c04b40d18396070c06840cf819e2532029c49b00a5057e33f87a281d701e407540e381c623a2032c30900c9057600a818c811306d40444159802a12c20a5c01517c1052600a8cc2828b0054580410f8336043a09fc015084104de00a81f6825b0054349412b802a0e9a08fc0151a81047600a824681a30114068411b82f61ffa079c01501e5033e11480ce820f0f3c2b8409991a602640834119802a112408e4111840e025a086c017040103c607889ba80bb0dfc12a84f30a8e0172084c6d905720fea081c7e1109601bc03440f78c16011401280f70aea051413c816e81ef182c02280f681e31d540004009801203c2080c0090d1102e600480b8815b002405640ff80120b3a07dc0090581037600480dc8133002404c40498012) (ReplayFast.packedGroup 6 0x6c00a81c3002e00b4606801b007e003466a8283004e0a8417680210005005600a89ac807f29542c689608007003403581c3002212dc66a8027004a005c1108baf0ce617dc3cc80af055a000c4c4402d805a00240e1857b007e072c2168bf0805b070c66a8c0d01d61a9468e86ed105e0424016808e807726b40088a271312289435281808067009400b8925148a08bc52a8995137625ac0198a0880271504009403797a2004a015c463005500c600383f0805f019c02c885710c61ebc1f882450c860a4a015c4430055006e18b801a803b0a8c02a86430489004e00e8013038620aa009c1f1003a00bc17a8012805f2d44009401d800e214a009c057004e20ac3dd8079015d003e0ad81548017021c4244009803a101c02480091466004c0088001007a09f4606899514422954165800a8013101c00080130011002e01e8995002e25ac003843d0ade00bc005800f0cd201c463f8105054e30f41438a88805f32ec34d894c803b101c024801c800b0e3c23880050069009e013883700f601bc3e64027900e01ac01b800710c622c4018800d0b92009c03c87cd005e22d4459858302d60fe401d8525028606ec048818e80770fe419582bd0c6211bc0208b78806322c4018803707f201e43e1882f12b900de03c8045005225aa013c07900d600dc013819d008600041b8821500a600ec1c5808080871024013403780f22582013c079004e34f41b38960804f01e4013804507f222c4018c7cd116600be00688b5034a201a013c00d116a22c4403858312d600a41fc87cd013a22ca00cc153020d001e1108007004e005c00c84b5009a04ac0ae802f0009009e00c80070506289413f844f0442017418b8130800f009c00c844b044205240188377000d00c61108137062e01fc04d4027802e0064110804d02ba00862038004802b25440fc89ba800f001c00a80190506013200ac9930dd6290c00882230256281a003c00707d60052003c00707d60884143897d004200441148283135d008632081f1050e0c5c0958137050609fc169811b135d00560268018800f04941f58015000e00843cc400780320fac110813f023e01340798017000d0086053805e8033004400684b900d5005600b8022802701240098004801b1f8418b8015001a01a403588bb05ae03d422f884b0386098c43b88170156314c0e781db0cb622143168a9c802b003403481b100d6229c40b8317117603d422f818f1576212c32f86630cb6182431688d50032049c46d813d07de0054684400d862e01ac45d85d1008601a440b800d006e232c076814f0189003640b8021001a01a403588bb048a196c31682f9036223840b58027110a030c11b804b0499009e5e285608043003443b82e914490036013806900d622ec122865b0c5a198c00681b105e6205c4538031110a030c11b80210097073c09d813d11321b6446d403185e6229c16d806900d6091432d864f0cbe191433181b1006203b401088cb17a2138c2a581cf09ee22642d48296804f205c0348877014e010c1f58989004e0a04011404380d206c403580430096229c02888bb0ba2091437a865f11b618240a08ca7113101460258cd9114d012e021806900d602f418b88bb0ba209140b186630cb223541e283fd11c1010e025804311761774034806b19fa2d4443b82db05e2229c0c288e08087235402188e700d6012c2668069048a196c31686cd039e197c36a8645169a174406181b10e9a0d5c46d86d911320fb409d829503a6095c295831b01de127c191404380d201ac122865f0c1206c451883f911b623540218084809701ac18b88bb0ba22214081803106362354021c127102d00c609a813b027a226446d855101610066034806b0db213f40e78a9d11090056308816902260082006c07902062572002c31706e2001441e8063044208cc00680fb086100360028063047620f4000831716c208640e4800d105e010c2a3827f031e084419d400d800a000441e801516c10016035805100020c5c0f8800d00320e445b080d3089617541fc8bc700621c2400281df0fa900c60e18118800b1754384808f03be001200cc1f100d60dc418b83eb00f6006403285d500be0a8c02d81e303d9006617c895d1466289c4c48c5d087200c459e8c7f0ce606cc314800b0272012c2fb8663015205dc00c406386e2112c18b83e700c603ec03e81190d49018e41e8001062e024a00ac3170002005441e8065008a0a9403d4051819a018a00ac31701a500361bb8c0d00d6004401e8025000203e410a80f109d6054c52a843d063e003402883d514c22a24692801514f5018e000820100ea02344268063107a1d7c01e801101f2085407884eb02a629544f6817917e5018e100808d109a01d40008063002213ac52a843d0115018e100808d00c60c5c100800101272d8408c8042811b080403a8001004a0234275801104760c5c03182190ea220da046c9950596018a045c96b132a05d44f64009806a01aa002c00500110206002810080d700140354077800a0aa203ac005108d019e002887280c300140af405d800a0352029c0050889013e0028588808f00141cf4045800a0292020c0050c1900fe002871480770014699402b800a123a003c993091a00ac4ca894d07960f344c6899906b60dc44c78011131215740fc82c7000e11a402986b10506)) (q (ReplayFast.packedGroup 4 0x14009810d039e001c001887710c6061c0178c0d146e289c176834e8007000408680050026073c0038067012a000a006c001000a004c0184005800204340e7800700ce1334002886300b21ebc5988628800b0004003800900160014606828304fe0fc443686d3021e02ec2c3400b8002026a002c001000e023c1f8400390c601643d78857003a21ba000c0010006070c01480050016291400b8025050e25ac4ca89bb02fe037a005c06b0002000c0e18029002e00941438019001a11cc00a801100162572008c1c3000607e4008894c8033070c00b8005000600a4150801a802305fc02740058506000600181c3005200040048c0d0a4e00140918849007229545448a3312d62a0413e806d066a0452002c0010012000c0e180290a4e048c4248039062e009c05780608003000400181c30052005c0128c0d000a29544dd8a45151228cc4ca896b087e05fc00c4005802e070c001800500460182002c01700d600140398003038600a46068025002e000411080110076003400a82a1007e07e4067896e801b070c00d4001850201ac11d8003038600a416d8011181a00cc01a800107ba011a001c02d050e00b400182b30886070c0158c0d19aa09fc0758077105e1ce2001c1c30036000c00b802d001a335414182a1004616aa001c0170386) (q (ReplayFast.packedGroup 3 0x6c0048027000e00044ae82ad00090026001807880030004041400580021eba001c003000a00240008a31000e32f2004c00b00070004001800508e2001c03380091462005c0fe895d00b2218c04487af0e0e2df4007866110d600f4361803716c20b0a004c001000a000c003800907e207f413f80aa801300042ea80070af22b046ad83f0800b001400182b3181a000400480070d4a21b2002c0010136000400182b30012303400381fd07e2000400382b91a71000e0008007000600145188cbd0002025400f40058006002c2bd8001000e005c0a34003801a000c000800700ce046420382dc80070004004800d135a) (ReplayFast.packedGroup 0 0x3170006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17981 : (runProg 6 (evenMask 217) (s17981,get4 s17981 0) p17981).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h88 h90 h92 h100 h102 h110 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u102 Z2376 102) 110) 112)
  have u106 := (R u112 (R u110 (R u102 Z2385 102) 110) 112)
  have u126 := (R u112 (R u110 (R u102 Z2388 102) 110) 112)
  have u78 := (R u112 (R u110 (R u102 Z2389 102) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s17981 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5131 u78 78) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z7400 u24 24) u88 88),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,(R u63 (R u15 Z2417 15) 63),Z3417⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z5466 u36 36) u100 100) u106 106),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R Z7558 u24 24) u88 88),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,Z2682,Z3663⟩,⟨⟨(R Z403 u88 88),Z6163,(R Z403 u88 88),(R Z403 u88 88)⟩,(R u127 (R u79 Z1589 79) 127),(R Z2907 u88 88),(R Z4048 u126 126)⟩,⟨⟨Z692,(R Z6920 u92 92),Z692,Z692⟩,Z1990,Z3124,(R (R Z4849 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5195,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,(R (R Z7498 u24 24) u88 88),Z1076,Z1076⟩,(R u113 Z2527 113),Z3503⟩,⟨⟨(R u65 Z239 65),Z5661,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1399,(R Z7679 u92 92),Z1399,Z1399⟩,(R u49 Z2719 49),Z3767⟩,⟨⟨(R u65 Z452 65),(R (R Z6378 u24 24) u88 88),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u49 (R u1 Z1679 1) 49),(R u113 Z2958 113),Z4248⟩,⟨⟨(R u79 Z747 79),Z7058,(R u79 Z747 79),(R u79 Z747 79)⟩,(R u112 (R u102 Z2070 102) 112),(R u63 Z3232 63),(R Z4926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5269 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,(R (R Z7516 u24 24) u88 88),Z1129,Z1129⟩,(R u113 Z2568 113),Z3561⟩,⟨⟨(R u15 Z302 15),(R Z5738 u109 109),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1464,Z7762,Z1464,Z1464⟩,(R u102 Z2782 102),Z3826⟩,⟨⟨(R u79 Z550 79),Z6669,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1808,(R u127 Z3045 127),(R (R (R Z4561 u36 36) u100 100) u106 106)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z7108 u92 92),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2140,(R u127 Z3259 127),(R (R (R Z4981 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5361,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1260 u26 26),(R (R Z7536 u24 24) u88 88),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u113 Z2623 113),Z3617⟩,⟨⟨Z354,(R (R (R (R Z5782 u36 36) u100 100) u109 109) u126 126),Z354,Z354⟩,⟨Z1504,Z7846,Z1504,Z1504⟩,(R u127 Z2850 127),Z3873⟩,⟨⟨Z588,(R (R Z6796 u24 24) u88 88),Z588,Z588⟩,(R u110 (R u102 Z1958 102) 110),Z3094,(R Z4676 u109 109)⟩,⟨⟨Z951,(R (R (R Z7308 u24 24) u88 88) u92 92),Z951,Z951⟩,Z2224,Z3318,(R (R (R (R Z5020 u36 36) u76 76) u100 100) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5141 u78 78) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1027,(R (R Z7408 u24 24) u88 88),Z1027,Z1027⟩,(R u112 (R u110 Z2495 110) 112),Z3434⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z5603 u109 109),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R Z7565 u24 24) u88 88),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,Z2691,Z3697⟩,⟨⟨(R u1 Z408 1),Z6306,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1606,(R Z2911 u88 88),(R (R (R Z4084 u36 36) u76 76) u100 100)⟩,⟨⟨(R u15 Z727 15),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u15 Z727 15),(R u15 Z727 15)⟩,(R Z2027 u111 111),(R u127 Z3163 127),(R (R Z4865 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5207 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1096,(R (R (R Z7503 u24 24) u88 88) u92 92),Z1096,Z1096⟩,(R u113 Z2532 113),Z3521⟩,⟨⟨(R Z269 u38 38),(R (R Z5692 u106 106) u126 126),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1403,Z7700,Z1403,Z1403⟩,(R u113 Z2733 113),Z3793⟩,⟨⟨(R Z480 u26 26),(R (R Z6393 u24 24) u88 88),(R Z480 u26 26),(R Z480 u26 26)⟩,(R u113 (R u65 Z1705 65) 113),Z2977,Z4324⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z7068 u24 24) u88 88),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,Z2084,(R u63 Z3237 63),(R Z4935 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z5275 u36 36) u100 100),Z88,Z88⟩,⟨(R Z1154 u24 24),(R (R Z7521 u24 24) u88 88),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2572 113),Z3585⟩,⟨⟨(R u15 Z318 15),(R (R (R Z5763 u36 36) u100 100) u109 109),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1481,Z7781,Z1481,Z1481⟩,Z2806,Z3832⟩,⟨⟨(R u79 Z557 79),Z6702,(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1815 u100 100),(R u127 Z3056 127),(R (R Z4580 u36 36) u100 100)⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z7130,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,Z2150,(R u63 Z3266 63),(R (R (R Z4992 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨Z146,(R Z5372 u126 126),Z146,Z146⟩,⟨(R u90 Z1267 90),(R (R Z7541 u24 24) u88 88),(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u113 Z2634 113),Z3632⟩,⟨⟨(R Z374 u24 24),(R Z5855 u109 109),(R Z374 u24 24),(R Z374 u24 24)⟩,Z1514,Z2860,Z3880⟩,⟨⟨(R u15 Z621 15),(R (R Z6801 u24 24) u88 88),(R u15 Z621 15),(R u15 Z621 15)⟩,(R u102 Z1963 102),Z3099,(R Z4740 u76 76)⟩,⟨⟨(R Z965 u81 81),(R (R Z7313 u24 24) u88 88),(R Z965 u81 81),(R Z965 u81 81)⟩,(R Z2241 u111 111),Z3328,(R Z5054 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z5152 u36 36) u78 78) u100 100) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1057,Z7456,Z1057,Z1057⟩,(R u49 Z2510 49),Z3456⟩,⟨⟨(R u1 Z206 1),(R (R Z5611 u36 36) u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1356,Z7625,Z1356,Z1356⟩,(R Z2697 u100 100),Z3729⟩,⟨⟨(R u1 Z426 1),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1631 u24 24),(R u113 Z2940 113),(R (R (R Z4152 u36 36) u78 78) u100 100)⟩,⟨⟨(R u15 Z732 15),(R (R Z6952 u24 24) u88 88),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2040,Z3188,(R (R Z4888 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5245,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z1108 82),(R (R (R Z7507 u24 24) u88 88) u92 92),(R u82 Z1108 82),(R u82 Z1108 82)⟩,(R u113 (R Z2540 u81 81) 113),Z3539⟩,⟨⟨(R Z273 u38 38),(R (R (R Z5710 u36 36) u100 100) u106 106),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1413,Z7736,Z1413,Z1413⟩,(R u113 Z2745 113),Z3800⟩,⟨⟨(R Z485 u26 26),Z6438,(R Z485 u26 26),(R Z485 u26 26)⟩,(R (R Z1735 u36 36) u38 38),(R Z2990 u26 26),(R Z4368 u126 126)⟩,⟨⟨(R u15 Z763 15),(R (R Z7085 u24 24) u88 88),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2125,(R u63 Z3247 63),(R (R Z4945 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5310,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1176 u88 88),(R (R Z7525 u24 24) u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u113 (R u82 Z2577 82) 113),Z3591⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5771 u36 36) u100 100) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1494,Z7789,Z1494,Z1494⟩,Z2829,Z3854⟩,⟨⟨Z576,(R (R Z6734 u24 24) u88 88),Z576,Z576⟩,(R Z1896 u38 38),(R u127 Z3063 127),(R Z4624 u106 106)⟩,⟨⟨Z922,Z7144,Z922,Z922⟩,Z2189,(R u63 Z3273 63),(R Z5010 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z5377 u36 36) u100 100) u109 109),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1277,(R (R Z7547 u24 24) u88 88),Z1277,Z1277⟩,Z2647,Z3639⟩,⟨⟨(R Z379 u24 24),(R (R Z5974 u24 24) u88 88),(R Z379 u24 24),(R Z379 u24 24)⟩,(R u90 Z1527 90),(R Z2882 u24 24),Z3886⟩,⟨⟨(R u15 Z634 15),Z6843,(R u15 Z634 15),(R u15 Z634 15)⟩,(R u110 (R u102 Z1967 102) 110),Z3109,(R Z4756 u78 78)⟩,⟨⟨Z970,(R (R Z7319 u24 24) u88 88),Z970,Z970⟩,Z2252,Z3355,(R (R Z5066 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5177 u78 78) u106 106) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1071 u81 81),(R (R Z7491 u24 24) u88 88),(R Z1071 u81 81),(R Z1071 u81 81)⟩,(R u49 Z2518 49),Z3465⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5616 u36 36) u100 100) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1388 u92 92),(R Z7651 u92 92),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u49 Z2701 49),Z3741⟩,⟨⟨(R u65 Z441 65),(R (R Z6370 u24 24) u88 88),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1659,(R u113 Z2952 113),Z4208⟩,⟨⟨(R u79 Z742 79),(R (R Z6958 u24 24) u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u112 (R u102 Z2058 102) 112),(R Z3200 u46 46),(R (R (R (R Z4911 u36 36) u76 76) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z5261 u106 106),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1119 82),(R (R Z7512 u24 24) u88 88),(R u82 Z1119 82),(R u82 Z1119 82)⟩,(R u49 Z2544 49),Z3555⟩,⟨⟨(R u102 Z289 102),(R (R Z5715 u36 36) u100 100),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1418 u26 26),Z7754,(R Z1418 u26 26),(R Z1418 u26 26)⟩,Z2768,Z3816⟩,⟨⟨(R u15 Z517 15),Z6563,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1765,(R (R Z3012 u106 106) u126 126),(R (R Z4476 u36 36) u100 100)⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R Z7090 u24 24) u88 88),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,(R (R Z2134 u106 106) u109 109),(R u127 Z3252 127),(R Z4955 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5345 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1181,(R (R Z7530 u24 24) u88 88),Z1181,Z1181⟩,(R u49 Z2598 49),Z3613⟩,⟨⟨(R u79 Z343 79),(R (R Z5777 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1499,Z7822,Z1499,Z1499⟩,(R u127 Z2841 127),Z3863⟩,⟨⟨Z582,(R (R Z6779 u24 24) u88 88),Z582,Z582⟩,(R u102 Z1954 102),Z3086,(R Z4648 u126 126)⟩,⟨⟨Z941,Z7161,Z941,Z941⟩,Z2212,(R u127 (R u112 Z3298 112) 127),(R (R (R Z5015 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z5401 u106 106),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u90 Z1320 90),(R (R Z7552 u24 24) u88 88),(R u90 Z1320 90),(R u90 Z1320 90)⟩,(R Z2672 u36 36),Z3645⟩,⟨⟨Z392,Z6110,Z392,Z392⟩,(R u63 (R u15 Z1563 15) 63),Z2886,(R (R Z4012 u36 36) u100 100)⟩,⟨⟨Z677,Z6873,Z677,Z677⟩,(R u102 Z1973 102),(R Z3120 u92 92),(R (R Z4774 u36 36) u100 100)⟩,⟨⟨Z990,Z7361,Z990,Z990⟩,(R u112 Z2274 112),Z3395,(R (R (R Z5078 u36 36) u78 78) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5135 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,(R (R Z7401 u24 24) u88 88),Z1023,Z1023⟩,(R u63 (R u15 Z2420 15) 63),Z3418⟩,⟨⟨(R Z190 u100 100),(R (R Z5471 u36 36) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z7559 u24 24) u88 88),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,Z2684,Z3665⟩,⟨⟨(R Z404 u88 88),(R (R Z6238 u24 24) u88 88),(R Z404 u88 88),(R Z404 u88 88)⟩,(R u127 (R u79 Z1595 79) 127),(R Z2908 u88 88),(R Z4056 u76 76)⟩,⟨⟨(R Z694 u46 46),Z6927,(R Z694 u46 46),(R Z694 u46 46)⟩,Z2001,(R u63 Z3127 63),(R Z4852 u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5197,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1084,(R (R Z7499 u24 24) u88 88),Z1084,Z1084⟩,(R u113 Z2528 113),Z3505⟩,⟨⟨Z247,(R (R (R Z5665 u36 36) u100 100) u106 106),Z247,Z247⟩,⟨Z1400,(R Z7681 u92 92),Z1400,Z1400⟩,(R u113 Z2727 113),Z3771⟩,⟨⟨Z455,(R (R Z6381 u24 24) u88 88),Z455,Z455⟩,(R u113 (R u65 Z1695 65) 113),Z2961,(R (R Z4276 u36 36) u100 100)⟩,⟨⟨(R u79 Z748 79),Z7062,(R u79 Z748 79),(R u79 Z748 79)⟩,(R u112 (R u102 Z2071 102) 112),(R u63 Z3233 63),(R (R (R Z4927 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R (R Z5270 u36 36) u100 100) u106 106),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1148,(R (R Z7517 u24 24) u88 88),Z1148,Z1148⟩,(R u113 Z2569 113),Z3572⟩,⟨⟨(R u15 Z308 15),(R Z5751 u126 126),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1465,Z7766,Z1465,Z1465⟩,(R u102 Z2791 102),Z3829⟩,⟨⟨(R u79 Z551 79),Z6679,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1812 u100 100),(R u127 Z3049 127),(R (R (R Z4564 u36 36) u100 100) u106 106)⟩,⟨⟨(R u90 (R u82 Z901 82) 90),(R Z7117 u92 92),(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,Z2144,(R u127 Z3261 127),(R (R Z4986 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5363 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 Z1262 90),(R (R Z7537 u24 24) u88 88),(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u113 Z2624 113),Z3618⟩,⟨⟨Z357,(R (R Z5786 u36 36) u100 100),Z357,Z357⟩,⟨Z1508,Z7847,Z1508,Z1508⟩,(R u127 Z2852 127),Z3874⟩,⟨⟨Z589,(R (R Z6797 u24 24) u88 88),Z589,Z589⟩,(R u110 (R u102 Z1959 102) 110),Z3095,(R Z4692 u126 126)⟩,⟨⟨Z952,(R (R Z7309 u24 24) u88 88),Z952,Z952⟩,(R Z2236 u111 111),Z3320,(R (R Z5029 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5145 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1046,(R (R Z7409 u24 24) u88 88),Z1046,Z1046⟩,(R u112 Z2498 112),Z3437⟩,⟨⟨(R u1 Z199 1),Z5606,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1341,(R (R Z7566 u24 24) u88 88),Z1341,Z1341⟩,(R Z2694 u100 100),Z3719⟩,⟨⟨(R u1 Z414 1),Z6326,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1627 u24 24),(R u49 Z2920 49),(R Z4092 u76 76)⟩,⟨⟨(R u15 Z728 15),(R (R Z6948 u24 24) u88 88),(R u15 Z728 15),(R u15 Z728 15)⟩,(R Z2028 u111 111),(R u127 Z3165 127),(R (R Z4866 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5212 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1100 u24 24),(R (R (R Z7504 u24 24) u88 88) u92 92),(R Z1100 u24 24),(R Z1100 u24 24)⟩,(R u113 Z2534 113),Z3528⟩,⟨⟨(R Z270 u38 38),(R Z5706 u126 126),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1404,Z7718,Z1404,Z1404⟩,(R u113 Z2738 113),Z3794⟩,⟨⟨(R Z482 u26 26),(R (R Z6394 u24 24) u88 88),(R Z482 u26 26),(R Z482 u26 26)⟩,Z1712,Z2979,(R (R Z4332 u36 36) u100 100)⟩,⟨⟨(R u15 Z759 15),(R (R Z7082 u24 24) u88 88),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2096,(R u63 Z3238 63),(R Z4939 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5276 u36 36) u100 100) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1167,(R (R Z7522 u24 24) u88 88),Z1167,Z1167⟩,(R u113 (R u82 Z2574 82) 113),Z3586⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5767 u36 36) u100 100) u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1482,Z7782,Z1482,Z1482⟩,(R u63 Z2814 63),Z3842⟩,⟨⟨Z568,Z6706,Z568,Z568⟩,Z1817,(R u127 Z3057 127),(R (R Z4584 u36 36) u100 100)⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z7131,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,Z2151,(R u63 Z3268 63),(R (R Z5001 u76 76) u126 126)⟩⟩,⟨⟨⟨Z152,(R (R Z5374 u36 36) u100 100),Z152,Z152⟩,⟨(R u90 Z1268 90),(R (R Z7544 u24 24) u88 88),(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u113 Z2635 113),Z3633⟩,⟨⟨(R Z376 u24 24),(R (R Z5856 u109 109) u126 126),(R Z376 u24 24),(R Z376 u24 24)⟩,Z1515,Z2871,Z3881⟩,⟨⟨(R u15 Z622 15),(R (R Z6803 u24 24) u88 88),(R u15 Z622 15),(R u15 Z622 15)⟩,(R u110 (R u102 Z1964 102) 110),Z3100,(R (R (R Z4741 u36 36) u76 76) u100 100)⟩,⟨⟨(R Z966 u81 81),(R (R Z7315 u24 24) u88 88),(R Z966 u81 81),(R Z966 u81 81)⟩,Z2242,Z3351,(R Z5061 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5154 u36 36) u78 78) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1063,Z7460,Z1063,Z1063⟩,(R u49 Z2511 49),Z3458⟩,⟨⟨(R u1 Z213 1),(R (R (R Z5612 u36 36) u100 100) u109 109),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1362,(R Z7638 u92 92),Z1362,Z1362⟩,(R Z2698 u100 100),Z3735⟩,⟨⟨(R u65 Z434 65),(R (R Z6358 u24 24) u88 88),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1653 u88 88) u92 92),(R u113 Z2943 113),(R Z4160 u78 78)⟩,⟨⟨(R u15 Z735 15),(R (R Z6954 u24 24) u88 88),(R u15 Z735 15),(R u15 Z735 15)⟩,(R (R (R Z2052 u36 36) u38 38) u48 48),Z3195,(R (R Z4905 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5247,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1109 82),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u82 Z1109 82),(R u82 Z1109 82)⟩,Z2541,Z3540⟩,⟨⟨(R u102 Z277 102),(R (R Z5711 u36 36) u100 100),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1414,Z7740,Z1414,Z1414⟩,Z2750,Z3810⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z6482 u92 92),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,(R Z1736 u36 36),(R Z2991 u26 26),Z4428⟩,⟨⟨(R u15 Z764 15),(R (R Z7086 u24 24) u88 88),(R u15 Z764 15),(R u15 Z764 15)⟩,(R (R Z2130 u106 106) u109 109),(R u127 Z3248 127),(R Z4950 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5317 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1177 u88 88),(R (R Z7526 u24 24) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2594,Z3593⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5772 u36 36) u100 100) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1495,Z7790,Z1495,Z1495⟩,(R u127 Z2834 127),Z3859⟩,⟨⟨Z579,Z6738,Z579,Z579⟩,(R u102 Z1900 102),Z3071,Z4628⟩,⟨⟨Z935,Z7152,Z935,Z935⟩,Z2191,(R u127 Z3295 127),(R (R Z5011 u76 76) u126 126)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5379 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1280,(R (R Z7549 u24 24) u88 88),Z1280,Z1280⟩,Z2665,Z3641⟩,⟨⟨Z380,(R (R Z5975 u24 24) u88 88),Z380,Z380⟩,(R u90 Z1531 90),(R Z2883 u24 24),(R (R Z3934 u36 36) u100 100)⟩,⟨⟨(R u79 Z656 79),Z6847,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u110 (R u102 Z1968 102) 110),Z3111,(R Z4757 u78 78)⟩,⟨⟨Z978,(R Z7334 u92 92),Z978,Z978⟩,Z2258,Z3357,(R (R Z5072 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5178 u78 78) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1072 u81 81),(R (R Z7492 u24 24) u88 88),(R Z1072 u81 81),(R Z1072 u81 81)⟩,(R u49 Z2524 49),Z3467⟩,⟨⟨(R u65 Z227 65),(R (R Z5653 u36 36) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1389 u92 92),(R Z7672 u92 92),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u49 Z2706 49),Z3756⟩,⟨⟨(R u65 Z447 65),(R (R Z6373 u24 24) u88 88),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2953 113),Z4212⟩,⟨⟨(R u79 Z743 79),(R Z6972 u92 92),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u102 Z2059 102),(R Z3201 u46 46),(R (R (R Z4920 u76 76) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5265,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z1120 82),(R (R Z7513 u24 24) u88 88),(R u82 Z1120 82),(R u82 Z1120 82)⟩,(R u49 Z2546 49),Z3557⟩,⟨⟨(R u102 Z292 102),(R (R (R Z5716 u36 36) u100 100) u126 126),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1420 u26 26),Z7757,(R Z1420 u26 26),(R Z1420 u26 26)⟩,(R Z2774 u38 38),Z3817⟩,⟨⟨(R u15 Z518 15),Z6590,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1783,(R u63 Z3024 63),(R (R Z4516 u36 36) u100 100)⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R (R Z7092 u24 24) u88 88),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,(R Z2135 u109 109),(R u127 Z3253 127),(R (R (R Z4956 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5350,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1235,(R (R Z7532 u24 24) u88 88),Z1235,Z1235⟩,(R u49 Z2610 49),Z3614⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5778 u36 36) u100 100) u126 126),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1500,Z7834,Z1500,Z1500⟩,(R u127 Z2846 127),Z3864⟩,⟨⟨Z585,(R (R Z6793 u24 24) u88 88),Z585,Z585⟩,(R u110 (R u102 Z1955 102) 110),Z3087,(R Z4664 u106 106)⟩,⟨⟨Z948,Z7164,Z948,Z948⟩,Z2217,(R u127 Z3299 127),(R (R (R (R Z5016 u36 36) u76 76) u100 100) u109 109)⟩⟩,⟨⟨⟨Z173,(R (R Z5402 u106 106) u126 126),Z173,Z173⟩,⟨(R u90 Z1321 90),(R (R Z7554 u24 24) u88 88),(R u90 Z1321 90),(R u90 Z1321 90)⟩,(R Z2673 u36 36),Z3649⟩,⟨⟨(R Z400 u88 88),(R (R Z6114 u24 24) u88 88),(R Z400 u88 88),(R Z400 u88 88)⟩,(R u63 (R u15 Z1569 15) 63),Z2896,Z4020⟩,⟨⟨Z682,Z6877,Z682,Z682⟩,Z1977,(R Z3121 u92 92),(R (R Z4789 u36 36) u100 100)⟩,⟨⟨(R u82 Z999 82),Z7387,(R u82 Z999 82),(R u82 Z999 82)⟩,(R (R (R Z2292 u76 76) u100 100) u106 106),Z3397,(R (R Z5081 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5136 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1025,(R (R Z7404 u24 24) u88 88),Z1025,Z1025⟩,(R u63 (R u15 Z2421 15) 63),Z3420⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z5472 u36 36) u100 100) u126 126),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u90 Z1333 90),(R (R Z7560 u24 24) u88 88),(R u90 Z1333 90),(R u90 Z1333 90)⟩,Z2686,Z3686⟩,⟨⟨(R Z405 u88 88),(R (R Z6294 u24 24) u88 88),(R Z405 u88 88),(R Z405 u88 88)⟩,(R u127 (R u79 Z1598 79) 127),(R Z2909 u88 88),(R Z4072 u76 76)⟩,⟨⟨(R Z695 u46 46),(R (R Z6932 u24 24) u88 88),(R Z695 u46 46),(R Z695 u46 46)⟩,(R Z2024 u111 111),(R u63 Z3128 63),(R (R (R Z4861 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5198 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1085,(R (R (R Z7501 u24 24) u88 88) u92 92),Z1085,Z1085⟩,(R u113 Z2530 113),Z3506⟩,⟨⟨Z249,(R (R Z5670 u36 36) u100 100),Z249,Z249⟩,⟨Z1401,(R Z7685 u92 92),Z1401,Z1401⟩,(R u113 Z2731 113),Z3773⟩,⟨⟨Z459,(R (R Z6389 u24 24) u88 88),Z459,Z459⟩,(R u113 (R u65 Z1701 65) 113),Z2965,(R Z4288 u106 106)⟩,⟨⟨(R u79 Z751 79),Z7063,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u102 Z2072 102),(R u63 Z3234 63),(R Z4931 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5272 u36 36) u100 100) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1151 u24 24),(R (R Z7519 u24 24) u88 88),(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R u113 Z2570 113),Z3575⟩,⟨⟨(R u15 Z309 15),(R Z5752 u126 126),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1470,Z7767,Z1470,Z1470⟩,(R u102 Z2795 102),Z3830⟩,⟨⟨(R u79 Z555 79),Z6683,(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1813 u100 100),(R u127 Z3050 127),(R (R Z4568 u36 36) u100 100)⟩,⟨⟨(R u90 (R u82 Z904 82) 90),Z7123,(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,Z2145,(R u127 (R Z3263 u111 111) 127),(R Z4989 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5366 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1264 90),(R (R Z7538 u24 24) u88 88),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u113 Z2632 113),Z3619⟩,⟨⟨Z366,(R (R (R Z5787 u36 36) u100 100) u126 126),Z366,Z366⟩,⟨Z1509,Z7848,Z1509,Z1509⟩,Z2855,Z3875⟩,⟨⟨Z590,(R (R Z6798 u24 24) u88 88),Z590,Z590⟩,(R u102 Z1960 102),Z3096,(R (R Z4708 u109 109) u126 126)⟩,⟨⟨Z963,(R (R Z7310 u24 24) u88 88),Z963,Z963⟩,(R Z2238 u111 111),Z3324,(R (R Z5040 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5146 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1048,Z7444,Z1048,Z1048⟩,(R u112 (R Z2505 u111 111) 112),Z3439⟩,⟨⟨(R u1 Z200 1),(R (R Z5609 u36 36) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1343,Z7583,Z1343,Z1343⟩,Z2695,Z3722⟩,⟨⟨(R u1 Z415 1),Z6338,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1629,(R u49 Z2921 49),(R Z4116 u76 76)⟩,⟨⟨(R u15 Z730 15),(R (R Z6949 u24 24) u88 88),(R u15 Z730 15),(R u15 Z730 15)⟩,(R Z2029 u111 111),(R (R Z3175 u109 109) u126 126),(R (R (R Z4867 u36 36) u100 100) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5236,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R (R Z7505 u24 24) u88 88) u92 92),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,(R u113 Z2535 113),Z3536⟩,⟨⟨(R Z271 u38 38),(R Z5707 u126 126),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1411,Z7724,Z1411,Z1411⟩,(R u113 Z2739 113),Z3795⟩,⟨⟨(R Z483 u26 26),(R (R Z6398 u24 24) u88 88),(R Z483 u26 26),(R Z483 u26 26)⟩,(R (R Z1733 u36 36) u38 38),(R Z2988 u26 26),Z4340⟩,⟨⟨(R u15 Z760 15),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2107,(R u63 Z3239 63),(R Z4941 u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5296 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1168,(R (R Z7523 u24 24) u88 88),Z1168,Z1168⟩,(R u113 Z2575 113),Z3587⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5768 u36 36) u100 100) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1492,Z7786,Z1492,Z1492⟩,(R u63 Z2815 63),Z3847⟩,⟨⟨Z573,(R (R Z6717 u24 24) u88 88),Z573,Z573⟩,Z1871,(R u127 Z3061 127),(R (R (R Z4587 u36 36) u100 100) u126 126)⟩,⟨⟨(R u82 (R Z913 u81 81) 82),Z7132,(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,Z2152,(R u63 Z3269 63),(R (R (R Z5002 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨Z153,(R (R (R Z5375 u36 36) u100 100) u106 106),Z153,Z153⟩,⟨(R u90 Z1271 90),(R (R Z7545 u24 24) u88 88),(R u90 Z1271 90),(R u90 Z1271 90)⟩,(R u113 Z2636 113),Z3635⟩,⟨⟨(R Z377 u24 24),Z5970,(R Z377 u24 24),(R Z377 u24 24)⟩,Z1516,Z2873,Z3882⟩,⟨⟨(R u15 Z630 15),(R (R Z6804 u24 24) u88 88),(R u15 Z630 15),(R u15 Z630 15)⟩,(R u110 (R u102 Z1965 102) 110),Z3105,(R Z4743 u76 76)⟩,⟨⟨(R Z967 u81 81),(R (R Z7317 u24 24) u88 88),(R Z967 u81 81),(R Z967 u81 81)⟩,Z2245,Z3352,(R Z5062 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5155 u36 36) u78 78) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1064,(R (R (R Z7489 u24 24) u88 88) u92 92),Z1064,Z1064⟩,(R u49 Z2513 49),Z3460⟩,⟨⟨(R u65 Z221 65),(R (R Z5614 u36 36) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1364,(R Z7646 u92 92),Z1364,Z1364⟩,(R Z2699 u100 100),Z3738⟩,⟨⟨(R u65 Z437 65),(R (R Z6362 u24 24) u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1656 u88 88),(R u113 Z2946 113),(R (R Z4188 u78 78) u126 126)⟩,⟨⟨(R u15 Z737 15),(R (R Z6956 u24 24) u88 88),(R u15 Z737 15),(R u15 Z737 15)⟩,(R (R Z2053 u36 36) u38 38),(R Z3198 u46 46),(R (R Z4909 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5257 u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1111,(R (R (R Z7510 u24 24) u88 88) u92 92),Z1111,Z1111⟩,(R u49 Z2542 49),Z3542⟩,⟨⟨(R u102 Z283 102),(R (R (R Z5712 u36 36) u100 100) u109 109),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1415 u26 26),Z7747,(R Z1415 u26 26),(R Z1415 u26 26)⟩,Z2753,Z3811⟩,⟨⟨Z512,Z6522,Z512,Z512⟩,(R Z1737 u38 38),(R u90 Z2995 90),(R (R Z4432 u36 36) u100 100)⟩,⟨⟨(R u15 Z766 15),(R (R Z7088 u24 24) u88 88),(R u15 Z766 15),(R u15 Z766 15)⟩,(R (R Z2131 u106 106) u109 109),(R u127 Z3249 127),(R (R Z4951 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5341,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1179 u88 88),(R (R Z7528 u24 24) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u49 Z2595 49),Z3594⟩,⟨⟨(R u79 Z340 79),(R (R (R (R Z5773 u36 36) u100 100) u106 106) u126 126),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1496,Z7802,Z1496,Z1496⟩,(R u127 Z2837 127),Z3860⟩,⟨⟨Z580,Z6743,Z580,Z580⟩,(R u102 Z1901 102),Z3080,(R Z4632 u109 109)⟩,⟨⟨Z939,Z7157,Z939,Z939⟩,Z2203,(R u127 (R u112 Z3296 112) 127),(R (R (R Z5013 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5380 u36 36) u100 100),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1287 u81 81),(R (R Z7550 u24 24) u88 88),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R Z2670 u36 36),Z3642⟩,⟨⟨Z383,Z6018,Z383,Z383⟩,(R u90 Z1537 90),(R Z2884 u24 24),Z3992⟩,⟨⟨(R u79 Z658 79),Z6851,(R u79 Z658 79),(R u79 Z658 79)⟩,(R u102 Z1969 102),Z3114,(R (R (R Z4758 u36 36) u78 78) u100 100)⟩,⟨⟨Z979,Z7348,Z979,Z979⟩,(R Z2266 u36 36),Z3359,(R Z5075 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5191 u78 78) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1074 u81 81),(R (R Z7494 u24 24) u88 88),(R Z1074 u81 81),(R Z1074 u81 81)⟩,(R u113 Z2525 113),Z3498⟩,⟨⟨(R u65 Z232 65),(R Z5656 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1390 u92 92),(R Z7673 u92 92),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u49 Z2707 49),Z3763⟩,⟨⟨(R u65 Z449 65),(R (R Z6374 u24 24) u88 88),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2955 113),(R (R Z4216 u36 36) u100 100)⟩,⟨⟨(R u79 Z744 79),(R Z6979 u92 92),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u112 Z2065 112),(R Z3202 u46 46),(R Z4921 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5266,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1121 82),(R (R Z7514 u24 24) u88 88),(R u82 Z1121 82),(R u82 Z1121 82)⟩,(R u49 Z2547 49),Z3559⟩,⟨⟨(R Z294 u78 78),(R Z5725 u106 106),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1447,Z7758,Z1447,Z1447⟩,(R Z2776 u38 38),Z3820⟩,⟨⟨(R u15 Z519 15),Z6649,(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z1788 u36 36),(R u63 Z3025 63),Z4548⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z7093 u24 24) u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2138,(R u127 Z3254 127),(R Z4979 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5351 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1256 u26 26),(R (R Z7533 u24 24) u88 88),(R Z1256 u26 26),(R Z1256 u26 26)⟩,(R u113 Z2621 113),Z3615⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5780 u36 36) u100 100) u109 109),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1502,Z7835,Z1502,Z1502⟩,(R u127 Z2847 127),Z3866⟩,⟨⟨Z586,(R (R (R Z6794 u24 24) u88 88) u92 92),Z586,Z586⟩,(R u102 Z1956 102),Z3091,(R Z4668 u106 106)⟩,⟨⟨Z949,Z7165,Z949,Z949⟩,Z2219,(R u127 (R u112 Z3300 112) 127),(R (R (R Z5018 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨Z179,(R Z5417 u126 126),Z179,Z179⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z7555 u24 24) u88 88),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,Z2678,Z3651⟩,⟨⟨Z401,Z6158,Z401,Z401⟩,(R u63 (R u15 Z1572 15) 63),Z2897,(R Z4024 u106 106)⟩,⟨⟨Z683,(R (R Z6887 u24 24) u88 88),Z683,Z683⟩,Z1978,(R Z3122 u92 92),(R (R Z4803 u36 36) u100 100)⟩,⟨⟨(R u82 Z1000 82),Z7389,(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R Z2318 u46 46),Z3412,(R Z5086 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5138 u36 36) u78 78) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1026,(R (R Z7406 u24 24) u88 88),Z1026,Z1026⟩,(R u112 (R u110 Z2491 110) 112),Z3432⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z5598 u36 36) u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z7564 u24 24) u88 88),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,Z2688,Z3691⟩,⟨⟨Z406,(R Z6302 u92 92),Z406,Z406⟩,(R u127 (R u79 Z1599 79) 127),(R Z2910 u88 88),(R Z4080 u76 76)⟩,⟨⟨(R u15 Z726 15),Z6933,(R u15 Z726 15),(R u15 Z726 15)⟩,(R Z2025 u111 111),(R u63 Z3140 63),(R (R (R Z4863 u36 36) u100 100) u109 109)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z5206,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1086,(R (R (R Z7502 u24 24) u88 88) u92 92),Z1086,Z1086⟩,(R u113 Z2531 113),Z3517⟩,⟨⟨Z261,(R (R (R Z5671 u36 36) u100 100) u126 126),Z261,Z261⟩,⟨Z1402,(R Z7687 u92 92),Z1402,Z1402⟩,(R u113 Z2732 113),Z3774⟩,⟨⟨Z472,(R (R Z6390 u24 24) u88 88),Z472,Z472⟩,(R u113 (R u65 Z1704 65) 113),Z2976,Z4320⟩,⟨⟨(R u79 Z752 79),Z7067,(R u79 Z752 79),(R u79 Z752 79)⟩,(R u112 Z2076 112),(R u63 Z3235 63),(R Z4934 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z5274 u36 36) u100 100),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1153 u24 24),(R (R Z7520 u24 24) u88 88),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u113 (R u82 Z2571 82) 113),Z3581⟩,⟨⟨(R u15 Z315 15),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1471,Z7768,Z1471,Z1471⟩,(R Z2801 u126 126),Z3831⟩,⟨⟨(R u79 Z556 79),Z6685,(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1814 u100 100),(R u127 Z3051 127),(R (R (R Z4572 u36 36) u100 100) u109 109)⟩,⟨⟨(R u90 (R u82 Z905 82) 90),Z7128,(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,Z2146,(R u63 Z3265 63),(R Z4991 u76 76)⟩⟩,⟨⟨⟨Z141,Z5371,Z141,Z141⟩,⟨(R u90 Z1265 90),(R (R Z7539 u24 24) u88 88),(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u113 Z2633 113),Z3620⟩,⟨⟨Z368,(R (R (R Z5788 u36 36) u100 100) u126 126),Z368,Z368⟩,⟨Z1510,Z7852,Z1510,Z1510⟩,Z2859,Z3879⟩,⟨⟨Z591,(R (R Z6799 u24 24) u88 88),Z591,Z591⟩,(R u110 (R u102 Z1961 102) 110),Z3097,(R (R Z4733 u76 76) u78 78)⟩,⟨⟨(R Z964 u81 81),(R (R Z7311 u24 24) u88 88),(R Z964 u81 81),(R Z964 u81 81)⟩,(R Z2240 u111 111),Z3325,(R (R Z5042 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R (R Z5150 u36 36) u78 78) u100 100) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1051,Z7455,Z1051,Z1051⟩,(R u49 Z2509 49),Z3451⟩,⟨⟨(R u1 Z201 1),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1355,Z7624,Z1355,Z1355⟩,(R Z2696 u100 100),Z3726⟩,⟨⟨(R u1 Z424 1),(R (R Z6350 u24 24) u88 88),(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1630 u24 24),(R u49 Z2932 49),(R (R Z4120 u76 76) u126 126)⟩,⟨⟨(R u15 Z731 15),(R (R Z6951 u24 24) u88 88),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2030,Z3182,(R Z4887 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5237 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z1107 82),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u82 Z1107 82),(R u82 Z1107 82)⟩,(R u113 Z2537 113),Z3538⟩,⟨⟨(R Z272 u38 38),(R (R Z5709 u36 36) u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1412,Z7726,Z1412,Z1412⟩,(R u113 Z2744 113),Z3799⟩,⟨⟨(R Z484 u26 26),(R (R Z6399 u24 24) u88 88),(R Z484 u26 26),(R Z484 u26 26)⟩,(R (R Z1734 u36 36) u38 38),(R Z2989 u26 26),Z4360⟩,⟨⟨(R u15 Z761 15),(R (R Z7084 u24 24) u88 88),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2108,(R u63 Z3242 63),(R (R (R Z4942 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5297 u106 106) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1171,(R (R Z7524 u24 24) u88 88),Z1171,Z1171⟩,(R u113 (R u82 Z2576 82) 113),Z3589⟩,⟨⟨(R u79 Z331 79),(R (R (R (R Z5769 u36 36) u100 100) u106 106) u109 109),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1493,Z7788,Z1493,Z1493⟩,(R u63 Z2826 63),Z3848⟩,⟨⟨Z574,(R Z6719 u92 92),Z574,Z574⟩,(R Z1894 u38 38),(R u127 Z3062 127),(R (R (R Z4588 u36 36) u100 100) u126 126)⟩,⟨⟨Z917,Z7135,Z917,Z917⟩,Z2156,(R u63 Z3271 63),(R (R Z5007 u76 76) u109 109)⟩⟩,⟨⟨⟨Z158,(R (R Z5376 u36 36) u100 100),Z158,Z158⟩,⟨Z1274,(R (R Z7546 u24 24) u88 88),Z1274,Z1274⟩,Z2645,Z3637⟩,⟨⟨(R Z378 u24 24),(R (R Z5973 u24 24) u88 88),(R Z378 u24 24),(R Z378 u24 24)⟩,Z1520,(R Z2881 u24 24),Z3885⟩,⟨⟨(R u15 Z632 15),(R (R Z6805 u24 24) u88 88),(R u15 Z632 15),(R u15 Z632 15)⟩,(R u102 Z1966 102),Z3108,(R (R Z4744 u76 76) u106 106)⟩,⟨⟨(R Z969 u81 81),(R (R Z7318 u24 24) u88 88),(R Z969 u81 81),(R Z969 u81 81)⟩,Z2246,Z3353,(R (R (R Z5063 u36 36) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5156 u36 36) u78 78) u100 100) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1070 u81 81),(R (R Z7490 u24 24) u88 88),(R Z1070 u81 81),(R Z1070 u81 81)⟩,(R u49 Z2515 49),Z3464⟩,⟨⟨(R u65 Z225 65),(R (R Z5615 u36 36) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1366,(R Z7647 u92 92),Z1366,Z1366⟩,Z2700,Z3739⟩,⟨⟨(R u65 Z440 65),(R (R Z6366 u24 24) u88 88),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1657 u88 88) u92 92),(R u113 Z2947 113),Z4196⟩,⟨⟨(R u15 Z741 15),(R (R Z6957 u24 24) u88 88),(R u15 Z741 15),(R u15 Z741 15)⟩,(R (R (R Z2056 u36 36) u38 38) u48 48),Z3199,(R (R Z4910 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5258 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1112,(R (R (R Z7511 u24 24) u88 88) u92 92),Z1112,Z1112⟩,(R u49 Z2543 49),Z3553⟩,⟨⟨(R u102 Z286 102),(R (R Z5714 u36 36) u100 100),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1416 u26 26),Z7753,(R Z1416 u26 26),(R Z1416 u26 26)⟩,Z2764,Z3813⟩,⟨⟨(R u15 Z513 15),Z6558,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1762 u100 100) u106 106),(R u90 Z3006 90),Z4440⟩,⟨⟨(R u79 Z792 79),(R (R Z7089 u24 24) u88 88),(R u79 Z792 79),(R u79 Z792 79)⟩,(R Z2133 u106 106),(R u127 Z3250 127),(R Z4953 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5342 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1180 u88 88),(R (R Z7529 u24 24) u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u49 Z2597 49),Z3595⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5774 u36 36) u100 100) u109 109),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1497,Z7811,Z1497,Z1497⟩,(R u127 Z2840 127),Z3861⟩,⟨⟨Z581,(R (R Z6765 u24 24) u88 88),Z581,Z581⟩,(R Z1923 u109 109),Z3085,Z4640⟩,⟨⟨Z940,Z7158,Z940,Z940⟩,Z2204,(R u127 Z3297 127),(R (R (R (R Z5014 u36 36) u76 76) u100 100) u106 106)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R (R Z5381 u36 36) u100 100) u126 126),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R Z7551 u24 24) u88 88),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,(R Z2671 u36 36),Z3644⟩,⟨⟨Z390,(R (R Z6046 u24 24) u88 88),Z390,Z390⟩,(R (R Z1550 u78 78) u126 126),(R Z2885 u24 24),Z4000⟩,⟨⟨Z676,Z6869,Z676,Z676⟩,(R u110 (R u102 Z1970 102) 110),(R Z3119 u92 92),(R (R Z4761 u78 78) u106 106)⟩,⟨⟨Z980,Z7356,Z980,Z980⟩,(R (R Z2268 u36 36) u48 48),Z3380,(R Z5077 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5192 u78 78) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1075 u81 81),(R (R Z7496 u24 24) u88 88),(R Z1075 u81 81),(R Z1075 u81 81)⟩,(R u113 Z2526 113),Z3500⟩,⟨⟨(R u65 Z237 65),Z5660,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1392 u92 92),(R Z7677 u92 92),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u49 Z2718 49),Z3765⟩,⟨⟨(R u65 Z450 65),(R (R Z6375 u24 24) u88 88),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u49 (R u1 Z1678 1) 49),(R u113 Z2956 113),(R Z4228 u106 106)⟩,⟨⟨(R u79 Z745 79),(R (R Z7054 u24 24) u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2066,(R Z3203 u46 46),(R Z4924 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z5267 u126 126),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1126 u88 88),(R (R Z7515 u24 24) u88 88),(R Z1126 u88 88),(R Z1126 u88 88)⟩,(R u49 Z2549 49),Z3560⟩,⟨⟨Z300,(R (R Z5737 u106 106) u126 126),Z300,Z300⟩,⟨Z1452,Z7761,Z1452,Z1452⟩,(R Z2778 u38 38),Z3823⟩,⟨⟨(R u15 Z531 15),Z6667,(R u15 Z531 15),(R u15 Z531 15)⟩,(R Z1789 u36 36),(R u63 Z3037 63),(R (R Z4560 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z7094 u24 24) u88 88),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2139,(R u127 Z3257 127),(R Z4980 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5353 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1259 u26 26),(R (R Z7534 u24 24) u88 88),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u113 Z2622 113),Z3616⟩,⟨⟨Z353,(R (R (R Z5781 u36 36) u100 100) u109 109),Z353,Z353⟩,⟨Z1503,Z7836,Z1503,Z1503⟩,(R u127 Z2849 127),Z3868⟩,⟨⟨Z587,(R (R Z6795 u24 24) u88 88),Z587,Z587⟩,(R u102 Z1957 102),Z3093,(R (R Z4672 u106 106) u126 126)⟩,⟨⟨Z950,Z7166,Z950,Z950⟩,Z2223,Z3317,(R (R (R Z5019 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5454 u36 36) u100 100),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z7556 u24 24) u88 88),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,Z2680,Z3661⟩,⟨⟨(R Z402 u88 88),Z6159,(R Z402 u88 88),(R Z402 u88 88)⟩,(R u63 (R u15 Z1573 15) 63),Z2906,Z4040⟩,⟨⟨Z688,Z6917,Z688,Z688⟩,Z1989,(R Z3123 u92 92),(R (R Z4828 u36 36) u100 100)⟩,⟨⟨(R u82 Z1012 82),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u82 Z1012 82),(R u82 Z1012 82)⟩,(R Z2319 u46 46),Z3413,(R (R (R Z5128 u36 36) u78 78) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17981 ok17981)
