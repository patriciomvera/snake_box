import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s21146 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080963973643681816) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 860288693024784392) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 738671708118220820) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1056879)) (node (node (lf 1812045835) (lf 1134992876326535196) (lf 1812045835) (lf 1812045835)) (node (lf 102266125508746) (lf 1062954526829281322) (lf 102266125508746) (lf 102266125508746)) (node (lf 102158438002440724053245970) (lf 882795691481989156) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3309861)) (node (node (lf 79724123619464) (lf 837764094328520748) (lf 79724123619464) (lf 79724123619464)) (node (lf 33538930286613) (lf 1062977068226936936) (lf 33538930286613) (lf 33538930286613)) (node (lf 2007277) (lf 108863999754296) (lf 2007277) (lf 2007277)) (lf 3490139)) (node (node (lf 12550627475) (lf 1080963973643763766) (lf 12550627475) (lf 12550627475)) (node (lf 101717040857256) (lf 7748299120674179547148) (lf 101717040857256) (lf 101717040857256)) (node (lf 7852679251) (lf 8707746009480191049784) (lf 7852679251) (lf 7852679251)) (lf 6346436645261274316816))) (node (node (node (lf 1409359877) (lf 119852807929880) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 12818939916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829174300683) (lf 115458653700116) (lf 58829174300683) (lf 58829174300683)) (lf 1153058960071049406)) (node (node (lf 13624500363) (lf 783718702192640040) (lf 13624500363) (lf 13624500363)) (node (lf 130303739125925) (lf 14765514844) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327135043605) (lf 9003001990056021557284) (lf 64327135043605) (lf 64327135043605)) (lf 3326259)) (node (node (lf 12013723795) (lf 1135001672419835948) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 7748299118475156291592) (lf 134702591025317) (lf 134702591025317)) (node (lf 13282196226605860044840) (lf 16375513148) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3482023)) (node (node (lf 85837127663781805736280076) (lf 113255469662272) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227823600260169882) (lf 101164465455116) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13724936103172250435636) (lf 1098989367538040892) (lf 13724936103172250435636) (lf 13724936103172250435636)) (lf 8043591143241168617488))) (node (node (node (lf 13221666949) (lf 6862963500321660567580) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241161) (lf 1062926485121916940) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241738765) (lf 7748515297854340235284) (lf 6241738765) (lf 6241738765)) (lf 3178761)) (node (node (lf 774698310208405636) (lf 927833887450071080) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403384971407) (lf 105015708975160) (lf 131403384971407) (lf 131403384971407)) (node (lf 1126020867820241050) (lf 882796791798988838) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3506497)) (node (node (lf 99516339626131) (lf 819754092523339828) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107957911) (lf 115457848393736) (lf 101717107957911) (lf 101717107957911)) (node (lf 7584194605) (lf 134153975529546) (lf 7584194605) (lf 7584194605)) (lf 3375485)) (node (node (lf 270351) (lf 119852807929940) (lf 270351) (lf 270351)) (node (lf 68723839311901) (lf 8707691942095406694412) (lf 68723839311901) (lf 68723839311901)) (node (lf 8389615675) (lf 8117513256112264724548) (lf 8389615675) (lf 8389615675)) (lf 1134986279256752144))) (node (node (node (lf 7305658333200028598407) (lf 6863008536317934354460) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044936279962468516) (lf 891802892548751396) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100949364644900102929465358) (lf 8560054952304818077732) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3490073)) (node (node (lf 13892706443) (lf 981877085797302312) (lf 13892706443) (lf 13892706443)) (node (lf 102266796671155) (lf 945864786217418822) (lf 102266796671155) (lf 102266796671155)) (node (lf 16980353181) (lf 7453367404769078444074) (lf 16980353181) (lf 16980353181)) (lf 3359055)) (node (node (lf 13745439023113) (lf 1080962874132299828) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524816023607) (lf 8707745983091911983112) (lf 66524816023607) (lf 66524816023607)) (node (lf 16175194287) (lf 828760191998033970) (lf 16175194287) (lf 16175194287)) (lf 131948912214083)) (node (node (lf 1237135) (lf 105014769737770) (lf 1237135) (lf 1237135)) (node (lf 11806208975238779568160) (lf 8707773006888699510796) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 114852675792889672658419772) (lf 9003002015344788996178) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 810742494416699416)))) (node (node (node (node (lf 155659) (lf 102262634922008) (lf 155659) (lf 155659)) (node (lf 10773132750418740527108) (lf 1044940126038065160) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1630405) (lf 91269397528596) (lf 1630405) (lf 1630405)) (lf 1007711)) (node (node (lf 5033287691) (lf 6641602578033813061672) (lf 5033287691) (lf 5033287691)) (node (lf 24741897609229) (lf 1564732) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728658) (lf 7453367401470543560740) (lf 1728658) (lf 1728658)) (lf 3326247)) (node (node (lf 1204243) (lf 94566053576748) (lf 1204243) (lf 1204243)) (node (lf 64325255864341) (lf 6051162634893771505672) (lf 64325255864341) (lf 64325255864341)) (node (lf 2007205) (lf 120958627840056) (lf 2007205) (lf 2007205)) (lf 3309923)) (node (node (lf 14698373275) (lf 102260219052090) (lf 14698373275) (lf 14698373275)) (node (lf 12416614568) (lf 90169349013516) (lf 12416614568) (lf 12416614568)) (node (lf 7718199347) (lf 8707773031077955321912) (lf 7718199347) (lf 7718199347)) (lf 8855193839290336739344))) (node (node (node (lf 2483134469) (lf 131949449314328) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360903) (lf 76972189777932) (lf 100617059360903) (lf 100617059360903)) (node (lf 119860593516682) (lf 134150351650836) (lf 119860593516682) (lf 119860593516682)) (lf 8658034801)) (node (node (lf 1946296333) (lf 810740297675210792) (lf 1946296333) (lf 1946296333)) (node (lf 129753983303844) (lf 15839256684) (lf 129753983303844) (lf 129753983303844)) (node (lf 51133398278171) (lf 101166210285606) (lf 51133398278171) (lf 51133398278171)) (lf 3326265)) (node (node (lf 14161436819) (lf 819750793988456494) (lf 14161436819) (lf 14161436819)) (node (lf 1098979476296319140) (lf 738665109706276872) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1974505) (lf 115461874925636) (lf 1974505) (lf 1974505)) (lf 3195253)) (node (node (lf 121506572230805) (lf 8053751872) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311931) (lf 111060070252556) (lf 68723839311931) (lf 68723839311931)) (node (lf 8121147447) (lf 990907372917112892) (lf 8121147447) (lf 8121147447)) (lf 819734301314039824))) (node (node (node (lf 2617319431) (lf 8855211860285916020764) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999369) (lf 12819005460) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436383245) (lf 9002893894868871446548) (lf 5436383245) (lf 5436383245)) (lf 3457291)) (node (node (lf 1140973579) (lf 1134999473396121640) (lf 1140973579) (lf 1140973579)) (node (lf 1071961176664227982) (lf 107764957872188) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241869909) (lf 909818389563260966) (lf 6241869909) (lf 6241869909)) (lf 3195205)) (node (node (lf 98966516703378) (lf 8855274923874838855732) (lf 98966516703378) (lf 98966516703378)) (node (lf 100617327796375) (lf 134149546344456) (lf 100617327796375) (lf 100617327796375)) (node (lf 16175177901) (lf 15838576720) (lf 16175177901) (lf 16175177901)) (lf 3506557)) (node (node (lf 516123) (lf 1080983764853276756) (lf 516123) (lf 516123)) (node (lf 68723570745373) (lf 990868890009960460) (lf 68723570745373) (lf 68723570745373)) (node (lf 16846119099) (lf 8560280149878373056580) (lf 16846119099) (lf 16846119099)) (lf 774704900767711256))) (node (node (node (lf 22541666230281) (lf 837755300651417628) (lf 22541666230281) (lf 22541666230281)) (node (lf 1400875) (lf 1044940127917113380) (lf 1400875) (lf 1400875)) (node (lf 113813011087502) (lf 107763145932836) (lf 113813011087502) (lf 113813011087502)) (lf 3440925)) (node (node (lf 7600842263877932630150) (lf 1134999473396580392) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482805) (lf 1044946177043005514) (lf 1482805) (lf 1482805)) (node (lf 778319) (lf 8707746001783609655338) (lf 778319) (lf 778319)) (lf 3162451)) (node (node (lf 10330428900450345598996) (lf 1080962874132316212) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35737953542185) (lf 9002920909869565952008) (lf 35737953542185) (lf 35737953542185)) (node (lf 62129856946281) (lf 8117450195821876772914) (lf 62129856946281) (lf 62129856946281)) (lf 810727101253746704)) (node (node (lf 2214830097) (lf 12818571344) (lf 2214830097) (lf 2214830097)) (node (lf 11806492703664705568800) (lf 1098955282677628940) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 114852675792886373586534460) (lf 1080958476085461016)))) (node (node (node (node (lf 1138821) (lf 131948912050200) (lf 1138821) (lf 1138821)) (node (lf 12148088997) (lf 1098983321566609416) (lf 12148088997) (lf 12148088997)) (node (lf 1613961) (lf 8117333085738890510356) (lf 1613961) (lf 1613961)) (lf 2105591)) (node (node (lf 80396297311661228071944203) (lf 7600833269868454576168) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 59926403964941) (lf 13289119814) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327672045651) (lf 8707745998485074772004) (lf 64327672045651) (lf 64327672045651)) (lf 3326251)) (node (node (lf 3422740499) (lf 94566053740588) (lf 3422740499) (lf 3422740499)) (node (lf 64324987297813) (lf 7231754255613330292744) (lf 64324987297813) (lf 64324987297813)) (node (lf 7986815079) (lf 13153894460) (lf 7986815079) (lf 7986815079)) (lf 3309929)) (node (node (lf 33537051025429) (lf 1135009369000771642) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124558541550665754) (lf 738667310071709708) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66528306159669) (lf 8707854095871248138296) (lf 66528306159669) (lf 66528306159669)) (lf 774698305040252944))) (node (node (node (lf 4630814725) (lf 756690503600504860) (lf 4630814725) (lf 4630814725)) (node (lf 100066833784966) (lf 891817738975625228) (lf 100066833784966) (lf 100066833784966)) (node (lf 5436432453) (lf 828743699323617300) (lf 5436432453) (lf 5436432453)) (lf 2105597)) (node (node (lf 95117487743115) (lf 6863008542915004121128) (lf 95117487743115) (lf 95117487743115)) (node (lf 1433647) (lf 105015306321970) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357895706) (lf 115459861659686) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3506491)) (node (node (lf 15944596496389) (lf 95665565204526) (lf 15944596496389) (lf 15944596496389)) (node (lf 1499191) (lf 93467615510536) (lf 1499191) (lf 1499191)) (node (lf 7315742795) (lf 134153572876356) (lf 7315742795) (lf 7315742795)) (lf 3252619)) (node (node (lf 121506840682637) (lf 131949449314368) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064438813) (lf 127552744914956) (lf 33539064438813) (lf 33539064438813)) (node (lf 70926621122665) (lf 1098999263142838332) (lf 70926621122665) (lf 70926621122665)) (lf 1080943082922835984))) (node (node (node (lf 10134560903) (lf 6715425576528734748700) (lf 10134560903) (lf 10134560903)) (node (lf 101716168335497) (lf 891817739512496148) (lf 101716168335497) (lf 101716168335497)) (node (lf 7315628101) (lf 9002956945263654748180) (lf 7315628101) (lf 7315628101)) (lf 3490065)) (node (node (lf 5301723147) (lf 92364748783656) (lf 5301723147) (lf 5301723147)) (node (lf 92487031319406406334308386) (lf 115455096930364) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 6241869853) (lf 11408998442) (lf 6241869853) (lf 6241869853)) (lf 3342661)) (node (node (lf 1237015) (lf 1080962874132135988) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 882780298319200264) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1957999) (lf 129756465823826) (lf 1957999) (lf 1957999)) (lf 3408255)) (node (node (lf 86441664369572614215221262) (lf 119854821228630) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564735) (lf 7453367388276404027404) (lf 1564735) (lf 1564735)) (node (lf 70926889558125) (lf 9003056050843736145988) (lf 70926889558125) (lf 70926889558125)) (lf 810740295393411096))) (node (node (node (lf 9740061028098951421956) (lf 85769960554524) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 90068884532266470469812234) (lf 12819152934) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5436465169) (lf 115459727441956) (lf 5436465169) (lf 5436465169)) (lf 3440927)) (node (node (lf 10035172900632860393480) (lf 810742496564248620) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325255864371) (lf 127556167467088) (lf 64325255864371) (lf 64325255864371)) (node (lf 876647) (lf 107764085456946) (lf 876647) (lf 876647)) (lf 3359063)) (node (node (lf 6107144219) (lf 981883682867068980) (lf 6107144219) (lf 6107144219)) (node (lf 66524279119913) (lf 9003001974662858768392) (lf 66524279119913) (lf 66524279119913)) (node (lf 13577380161132323209296) (lf 8707854092572713254962) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 79170474541072)) (node (node (lf 4362346513) (lf 860264503768612872) (lf 4362346513) (lf 4362346513)) (node (lf 680003) (lf 8560280119092047478796) (lf 680003) (lf 680003)) (lf 9445872513900345131228) (lf 95663149137944)))) (node (node (node (node (lf 1204363) (lf 5772050456) (lf 1204363) (lf 1204363)) (node (lf 30239724216359) (lf 860277698176778252) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107553867) (lf 9932603412) (lf 6107553867) (lf 6107553867)) (lf 2056431)) (node (node (lf 13624254603) (lf 8855211866882985787432) (lf 13624254603) (lf 13624254603)) (node (lf 59927477723149) (lf 1564752) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327135158293) (lf 1044925280483409956) (lf 64327135158293) (lf 64327135158293)) (lf 3506479)) (node (node (lf 10134659219) (lf 8855419034664868462636) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 9002641686692668473352) (lf 99517816152213) (lf 99517816152213)) (node (lf 1908841) (lf 14093533244) (lf 1908841) (lf 1908841)) (lf 3211631)) (node (node (lf 51131384569877) (lf 1135009369000935482) (lf 51131384569877) (lf 51131384569877)) (node (lf 855786745484361882) (lf 8560036924712169029644) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68727329169461) (lf 1044942872669356092) (lf 68727329169461) (lf 68727329169461)) (lf 810727102059282448))) (node (node (node (lf 10000375941) (lf 8855193845887406506012) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 945832893937762316) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241738821) (lf 909808493555843092) (lf 6241738821) (lf 6241738821)) (lf 3219847)) (node (node (lf 95118293082253) (lf 837761895305265192) (lf 95118293082253) (lf 95118293082253)) (node (lf 11142328850567594852366) (lf 990896933328093234) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510733373595) (lf 134151559610406) (lf 121510733373595) (lf 121510733373595)) (lf 3375425)) (node (node (lf 46732801187861) (lf 1080959575597416494) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633258023) (lf 101164197019656) (lf 65424633258023) (lf 65424633258023)) (node (lf 1941613) (lf 13556645962) (lf 1941613) (lf 1941613)) (lf 3506553)) (node (node (lf 990879889489084556) (lf 1080977167783460942) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738221977629) (lf 7231952416195958210572) (lf 35738221977629) (lf 35738221977629)) (node (lf 13872528070710259417144) (lf 8707773037675025088580) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 79170609250320))) (node (node (node (lf 13355835527) (lf 810733700605444124) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160357) (lf 11006631972) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249124504285399777292) (lf 9003056024455457079316) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 3277077)) (node (node (lf 9731956871) (lf 1134999473396285480) (lf 9731956871) (lf 9731956871)) (node (lf 100617462112403) (lf 1062957271447494724) (lf 100617462112403) (lf 100617462112403)) (node (lf 68725718556701) (lf 120957688315946) (lf 68725718556701) (lf 68725718556701)) (lf 3342663)) (node (node (lf 5838921751) (lf 8855364995867386429492) (lf 5838921751) (lf 5838921751)) (node (lf 31339772813337) (lf 7453367386077380771848) (lf 31339772813337) (lf 31339772813337)) (node (lf 7584210991) (lf 134155183489116) (lf 7584210991) (lf 7584210991)) (lf 92364614205475)) (node (node (lf 1564833) (lf 138546787582038) (lf 1564833) (lf 1564833)) (node (lf 516143) (lf 8560172032700990390284) (lf 516143) (lf 516143)) (node (lf 68727329366077) (lf 1044950569250865232) (lf 68727329366077) (lf 68727329366077)) (lf 92364614205464))) (node (node (node (lf 11342520453) (lf 1134992876326518812) (lf 11342520453) (lf 11342520453)) (node (lf 102816082649227) (lf 891817740988891178) (lf 102816082649227) (lf 102816082649227)) (node (lf 1728595) (lf 134151425392676) (lf 1728595) (lf 1728595)) (lf 3178789)) (node (node (lf 10035389081661512712200) (lf 6863008545114027376684) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 29140480991253) (lf 1098993770618060882) (lf 29140480991253) (lf 29140480991253)) (node (lf 1941737) (lf 129754318340146) (lf 1941737) (lf 1941737)) (lf 3490135)) (node (node (lf 10537361555) (lf 837769590544482358) (lf 10537361555) (lf 10537361555)) (node (lf 66524816023577) (lf 81373255860236) (lf 66524816023577) (lf 66524816023577)) (node (lf 132507124990184) (lf 7453367412465659838520) (lf 132507124990184) (lf 132507124990184)) (lf 6641530507245635469328)) (node (node (lf 303139) (lf 860280996443275272) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 6272631656766815633428) (lf 1630279) (lf 1630279)) (lf 1139548161054703836) (lf 1080962874132037656))))) (node (node (node (node (node (lf 90117) (lf 100063611633688) (lf 90117) (lf 90117)) (node (lf 10773132750418941878306) (lf 891817738707189768) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 12027736550504384708614) (lf 7748371182666264117268) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1056863)) (node (node (lf 2885787659) (lf 1080949680529866780) (lf 2885787659) (lf 2885787659)) (node (lf 102266259726474) (lf 1098983323848310826) (lf 102266259726474) (lf 102266259726474)) (node (lf 102158438020455122562727954) (lf 909817289648865316) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3326245)) (node (node (lf 87970662170764) (lf 9297996777246626889772) (lf 87970662170764) (lf 87970662170764)) (node (lf 64325524332597) (lf 1099005865245966440) (lf 64325524332597) (lf 64325524332597)) (node (lf 1941701) (lf 111063023042616) (lf 1941701) (lf 1941701)) (lf 3318163)) (node (node (lf 14698111123) (lf 100063611715638) (lf 14698111123) (lf 14698111123)) (node (lf 12416630964) (lf 8559955859918876213260) (lf 12416630964) (lf 12416630964)) (node (lf 7852679219) (lf 9002893914660080746552) (lf 7852679219) (lf 7852679219)) (lf 756683906530738192))) (node (node (node (lf 2483101701) (lf 131948912230424) (lf 2483101701) (lf 2483101701)) (node (lf 100617059377319) (lf 860285394758287372) (lf 100617059377319) (lf 100617059377319)) (node (lf 99740291233317385788735498) (lf 120956211920916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8658067577)) (node (node (lf 1155085) (lf 810740296198815784) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 14764728412) (lf 130303739125901) (lf 130303739125901)) (node (lf 12618104422856248672278) (lf 8707908128071660404772) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3424567)) (node (node (lf 14161207443) (lf 810743594733699118) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 8707529810309797806088) (lf 134702591025301) (lf 134702591025301)) (node (lf 1621357445551800360) (lf 108864805060676) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 3506545)) (node (node (lf 85837127663780156267462668) (lf 1080977167783411776) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738222026805) (lf 9395732492) (lf 35738222026805) (lf 35738222026805)) (node (lf 16980549813) (lf 120952453726268) (lf 16980549813) (lf 16980549813)) (lf 8855247882485865283600))) (node (node (node (lf 7231862348606289805445) (lf 774704902110019612) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31338833158153) (lf 1098983321835044876) (lf 31338833158153) (lf 31338833158153)) (node (lf 7315480589) (lf 8117450179329202356244) (lf 7315480589) (lf 7315480589)) (lf 3211529)) (node (node (lf 774704907479523466) (lf 92364614402088) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 855780147877691534) (lf 891817741928415288) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1126020867820175514) (lf 7748515307749944885286) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3522881)) (node (node (lf 99516339626117) (lf 819754096281436212) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669491) (lf 120955406614536) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389500973) (lf 14093533264) (lf 8389500973) (lf 8389500973)) (lf 3391869)) (node (node (lf 778273) (lf 131948912230484) (lf 778273) (lf 778273)) (node (lf 33538661785629) (lf 882782497342455820) (lf 33538661785629) (lf 33538661785629)) (node (lf 8255135803) (lf 8560235113882099269700) (lf 8255135803) (lf 8255135803)) (lf 1080943082923016208))) (node (node (node (lf 1122313) (lf 837755296893321244) (lf 1122313) (lf 1122313)) (node (lf 1044928033423917192) (lf 909817291058266148) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929432590) (lf 97867541135396) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3277083)) (node (node (lf 11745222791) (lf 9298140890235679752232) (lf 11745222791) (lf 11745222791)) (node (lf 100067639189650) (lf 1062958376529264710) (lf 100067639189650) (lf 100067639189650)) (node (lf 138553297944732) (lf 7748515309948968140842) (lf 138553297944732) (lf 138553297944732)) (lf 3457359)) (node (node (lf 18143619751945) (lf 98964100251700) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339772715033) (lf 9002893888271801679880) (lf 31339772715033) (lf 31339772715033)) (node (lf 16040714415) (lf 990889780730888242) (lf 16040714415) (lf 16040714415)) (lf 702640708586242064)) (node (node (lf 1564815) (lf 1564767) (lf 1564815) (lf 1564815)) (node (lf 11806492703664705601592) (lf 990868890010124300) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 114852675792889672658288700) (lf 9003056058540317540434) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 819749693805658136)))) (node (node (node (node (lf 548875) (lf 1135009369000722456) (lf 548875) (lf 548875)) (node (lf 99517413531813) (lf 1062954524547579912) (lf 99517413531813) (lf 99517413531813)) (node (lf 1908935) (lf 93468420816916) (lf 1908935) (lf 1908935)) (lf 974943)) (node (node (lf 2885902347) (lf 6715389554328785485864) (lf 2885902347) (lf 2885902347)) (node (lf 59926403964965) (lf 13153894463) (lf 59926403964965) (lf 59926403964965)) (node (lf 14631461010) (lf 882795692287361060) (lf 14631461010) (lf 14631461010)) (lf 3162411)) (node (node (lf 1812111379) (lf 1135001672419377196) (lf 1812111379) (lf 1812111379)) (node (lf 33538661720085) (lf 6124949611188743929864) (lf 33538661720085) (lf 33538661720085)) (node (lf 1613989) (lf 127555697705016) (lf 1613989) (lf 1613989)) (lf 3342691)) (node (node (lf 8043618171440365453450) (lf 102260353269818) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1531963) (lf 738667308729532428) (lf 1531963) (lf 1531963)) (node (lf 2007157) (lf 990893079265935416) (lf 2007157) (lf 2007157)) (lf 756683910288834576))) (node (node (node (lf 4630618117) (lf 6346436651858344083484) (lf 4630618117) (lf 4630618117)) (node (lf 819750800968704134) (lf 882782497342480396) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 13826089098) (lf 7231925398996240449556) (lf 13826089098) (lf 13826089098)) (lf 8658034753)) (node (node (lf 3020038157) (lf 8855247895680004816936) (lf 3020038157) (lf 3020038157)) (node (lf 129753983303820) (lf 15838576735) (lf 129753983303820) (lf 129753983303820)) (node (lf 67626072694811) (lf 11140562982) (lf 67626072694811) (lf 67626072694811)) (lf 3359035)) (node (node (lf 7748434236364146507923) (lf 819750795330633774) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319124) (lf 7231862342004387381256) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1908905) (lf 120959433146436) (lf 1908905) (lf 1908905)) (lf 3228021)) (node (node (lf 121506572230797) (lf 138546787287104) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064504365) (lf 9395896332) (lf 33539064504365) (lf 33539064504365)) (node (lf 7986667575) (lf 1044950569250865212) (lf 7986667575) (lf 7986667575)) (lf 819734305072136208))) (node (node (node (lf 4764803079) (lf 774704905868115996) (lf 4764803079) (lf 4764803079)) (node (lf 101716168335525) (lf 860285395295158292) (lf 101716168335525) (lf 101716168335525)) (node (lf 7315628113) (lf 8707754996888236507156) (lf 7315628113) (lf 7315628113)) (lf 3375377)) (node (node (lf 3154255887) (lf 927833887852838952) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 108864469516348) (lf 1466419) (lf 1466419)) (node (lf 68725718605909) (lf 8707773021182350671910) (lf 68725718605909) (lf 68725718605909)) (lf 3227973)) (node (node (lf 98966046916740) (lf 837768494790950964) (lf 98966046916740) (lf 98966046916740)) (node (lf 7010591510958326464662) (lf 7748434226463977652232) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139104396091565) (lf 16375513168) (lf 139104396091565) (lf 139104396091565)) (lf 3539325)) (node (node (lf 778267) (lf 131949449314388) (lf 778267) (lf 778267)) (node (lf 95507501207548606221221916) (lf 1044912086343712780) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 2072701) (lf 8707854102468317904964) (lf 2072701) (lf 2072701)) (lf 810733698323546136))) (node (node (node (lf 9740061023700435124228) (lf 9297996768450533867548) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 32438747504683) (lf 1062954526426628132) (lf 32438747504683) (lf 32438747504683)) (node (lf 130855776895118) (lf 108862657576996) (lf 130855776895118) (lf 130855776895118)) (lf 3473693)) (node (node (lf 1187857) (lf 783720898799976492) (lf 1187857) (lf 1187857)) (node (lf 33538930286643) (lf 1044946171204460618) (lf 33538930286643) (lf 33538930286643)) (node (lf 2105565) (lf 8707908131370195288106) (lf 2105565) (lf 2105565)) (lf 3195219)) (node (node (lf 10330428900450345598984) (lf 98964100268084) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35737953542169) (lf 1062924286098538504) (lf 35737953542169) (lf 35737953542169)) (node (lf 70926084186217) (lf 8707746006181656166450) (lf 70926084186217) (lf 70926084186217)) (lf 819734300642705424)) (node (node (lf 4362346525) (lf 120959097626716) (lf 4362346525) (lf 4362346525)) (node (lf 565315) (lf 8117513225325939146764) (lf 565315) (lf 565315)) (lf 139105067180253) (lf 94566053412888)))) (node (node (node (node (lf 1204357) (lf 8053587992) (lf 1204357) (lf 1204357)) (node (lf 12148121765) (lf 1098953083654496264) (lf 12148121765) (lf 12148121765)) (node (lf 1908873) (lf 8707628896098669903892) (lf 1908873) (lf 1908873)) (lf 2105583)) (node (node (lf 9597722763) (lf 774711500521963560) (lf 9597722763) (lf 9597722763)) (node (lf 33538124849165) (lf 13557555274) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132995624981) (lf 9002893903664964468772) (lf 51132995624981) (lf 51132995624981)) (lf 3391789)) (node (node (lf 3422773267) (lf 1135001672419541036) (lf 3422773267) (lf 3422773267)) (node (lf 101716973740197) (lf 7453115184498247565320) (lf 101716973740197) (lf 101716973740197)) (node (lf 7047274567) (lf 13288128572) (lf 7047274567) (lf 7047274567)) (lf 3342697)) (node (node (lf 33537319477269) (lf 981886979388637242) (lf 33537319477269) (lf 33537319477269)) (node (lf 94905178124558541550600218) (lf 8560027917512914272268) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68727597867093) (lf 909834881834975292) (lf 68727597867093) (lf 68727597867093)) (lf 774698306382430224))) (node (node (node (lf 9463472261) (lf 7600815248872875294748) (lf 9463472261) (lf 9463472261)) (node (lf 100067236438150) (lf 891789698409218060) (lf 100067236438150) (lf 100067236438150)) (node (lf 6241787979) (lf 7231952420594004721684) (lf 6241787979) (lf 6241787979)) (lf 2105585)) (node (node (lf 95118293049483) (lf 819747495453573160) (lf 95118293049483) (lf 95118293049483)) (node (lf 25841409253391) (lf 891817741525762098) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510733439179) (lf 120957419880486) (lf 121510733439179) (lf 121510733439179)) (lf 3178813)) (node (node (lf 29139004497941) (lf 927837186387722286) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772796967) (lf 7231889363602151653384) (lf 31339772796967) (lf 31339772796967)) (node (lf 7315742763) (lf 13288210502) (lf 7315742763) (lf 7315742763)) (lf 3375481)) (node (node (lf 121506572181645) (lf 1135039055815114816) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570860077) (lf 129751768203276) (lf 68723570860077) (lf 68723570860077)) (node (lf 66528306077753) (lf 8707755023276515573828) (lf 66528306077753) (lf 66528306077753)) (lf 79172890787856))) (node (node (node (lf 11208302727) (lf 6862999529118679597084) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160359) (lf 990873288258060308) (lf 128105521160359) (lf 128105521160359)) (node (lf 6241689613) (lf 8560280123490093989908) (lf 6241689613) (lf 6241689613)) (lf 3522833)) (node (node (lf 5301723143) (lf 981877083783987240) (lf 5301723143) (lf 5301723143)) (node (lf 92487031301390908245950482) (lf 909834883244310596) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725718605853) (lf 107763548586026) (lf 68725718605853) (lf 68725718605853)) (lf 3162439)) (node (node (lf 3691192343) (lf 98964100087860) (lf 3691192343) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 990866690986704904) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7584211051) (lf 134154512400466) (lf 7584211051) (lf 7584211051)) (lf 3441023)) (node (node (lf 1319067) (lf 1135026961187029078) (lf 1319067) (lf 1319067)) (node (lf 532543) (lf 882782498147827724) (lf 532543) (lf 532543)) (node (lf 70926889558077) (lf 9003074065242245660740) (lf 70926889558077) (lf 70926889558077)) (lf 819747494782369816))) (node (node (node (lf 9731907719) (lf 1134992876326354972) (lf 9731907719) (lf 9731907719)) (node (lf 102816082665643) (lf 12819185706) (lf 102816082665643) (lf 102816082665643)) (node (lf 62127843434513) (lf 120957285662756) (lf 62127843434513) (lf 62127843434513)) (lf 3473695)) (node (node (lf 10035389073414974177288) (lf 8855247897879028072492) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 33538661834789) (lf 1044950569250971730) (lf 33538661834789) (lf 33538661834789)) (node (lf 942183) (lf 11946033202) (lf 942183) (lf 942183)) (lf 3408215)) (node (node (lf 6107127819) (lf 1080962874669400116) (lf 6107127819) (lf 6107127819)) (node (lf 66524279119897) (lf 9003074032256896827400) (lf 66524279119897) (lf 66524279119897)) (node (lf 132507192107241) (lf 882806686598266936) (lf 132507192107241) (lf 132507192107241)) (lf 1080943082922508304)) (node (node (lf 10805813393) (lf 630578720997998600) (lf 10805813393) (lf 10805813393)) (node (lf 1613893) (lf 9003001976861882023948) (lf 1613893) (lf 1613893)) (lf 1153060609606975724) (lf 819754091852234776)))) (node (node (node (node (lf 80273610948740) (lf 131948912214040) (lf 80273610948740) (lf 80273610948740)) (node (lf 30239724199943) (lf 738667311078342668) (lf 30239724199943) (lf 30239724199943)) (node (lf 7181295691) (lf 107762072190996) (lf 7181295691) (lf 7181295691)) (lf 2056383)) (node (node (lf 11476787339) (lf 774711502937882664) (lf 11476787339) (lf 11476787339)) (node (lf 11068532865973856059404) (lf 778320) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327672045637) (lf 1062939679261327396) (lf 64327672045637) (lf 64327672045637)) (lf 3162419)) (node (node (lf 10403094675) (lf 9298140892434703007788) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573477) (lf 6051198663690790535176) (lf 134702322573477) (lf 134702322573477)) (node (lf 66528037642343) (lf 14764703804) (lf 66528037642343) (lf 66528037642343)) (lf 3285391)) (node (node (lf 51131384569869) (lf 1080966173204283450) (lf 51131384569869) (lf 51131384569869)) (node (lf 1126004372998078634) (lf 93467883945996) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 13724936103172250681396) (lf 1062957271447273532) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 7600869285471334072336))) (node (node (node (lf 11074117765) (lf 756690507358601244) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 1044940126306500620) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315480645) (lf 81369229656084) (lf 7315480645) (lf 7315480645)) (lf 3285391)) (node (node (lf 95118293049477) (lf 8855274917277769089064) (lf 95118293049477) (lf 95118293049477)) (node (lf 11142328850567594819598) (lf 1044940128856637490) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 138003542139035) (lf 882796790993616934) (lf 138003542139035) (lf 138003542139035)) (lf 3408193)) (node (node (lf 83417800140907063963435012) (lf 95665565368366) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730989123407855638) (lf 9127297032) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68727060930667) (lf 120959835799626) (lf 68727060930667) (lf 68727060930667)) (lf 3539321)) (node (node (lf 990878240020267148) (lf 981897974504931406) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 68723839311925) (lf 7453313345080875483148) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389615731) (lf 990899676335702084) (lf 8389615731) (lf 8389615731)) (lf 981863889644453904))) (node (node (node (lf 11208417415) (lf 8855247889082935050268) (lf 11208417415) (lf 11208417415)) (node (lf 128104447385737) (lf 860285396368900132) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249124504285802430476) (lf 91270471270436) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 3293461)) (node (node (lf 11745239183) (lf 1080956277062549544) (lf 11745239183) (lf 11745239183)) (node (lf 102816485367955) (lf 909835989198389318) (lf 102816485367955) (lf 102816485367955)) (node (lf 8389369885) (lf 127554758180906) (lf 8389369885) (lf 8389369885)) (lf 3162443)) (node (node (lf 12282159251) (lf 927840487338524724) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136309) (lf 882780299124572168) (lf 66524279136309) (lf 66524279136309)) (node (lf 7449731119) (lf 129757942218856) (lf 7449731119) (lf 7449731119)) (lf 1135001672419401772)) (node (node (lf 1269911) (lf 1080983765390327898) (lf 1269911) (lf 1269911)) (node (lf 1564859) (lf 8707745985290935238668) (lf 1564859) (lf 1564859)) (node (lf 68727329235005) (lf 1098999263142838352) (lf 68727329235005) (lf 68727329235005)) (lf 1080956277062172696))) (node (node (node (lf 11342585993) (lf 981870486714236956) (lf 11342585993) (lf 11342585993)) (node (lf 837765199746654346) (lf 909832139498405930) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 50033618231379) (lf 6789203550022498926628) (lf 50033618231379) (lf 50033618231379)) (lf 3195173)) (node (node (lf 79724190736521) (lf 819749694476828716) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412517) (lf 1044956066809110620) (lf 64324987412517) (lf 64324987412517)) (node (lf 2007273) (lf 134152364916786) (lf 2007273) (lf 2007273)) (lf 3539287)) (node (node (lf 10537361547) (lf 837769591886659638) (lf 10537361547) (lf 10537361547)) (node (lf 66524279021593) (lf 666609714691473420) (lf 66524279021593) (lf 66524279021593)) (node (lf 140753663541484) (lf 882806687403638840) (lf 140753663541484) (lf 140753663541484)) (lf 702640711002193936)) (node (node (lf 319523) (lf 12818907144) (lf 319523) (lf 319523)) (node (lf 56630687948871) (lf 90169885884436) (lf 56630687948871) (lf 56630687948871)) (lf 1153060609204256988) (lf 98964099989528))))) (node (node (node (node (node (lf 155653) (lf 102258876825624) (lf 155653) (lf 155653)) (node (lf 10773096719422698307588) (lf 945860934235734024) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13893165191) (lf 8707601874500905631764) (lf 13893165191) (lf 13893165191)) (lf 1007735)) (node (node (lf 5033271307) (lf 9298239962830412316700) (lf 5033271307) (lf 5033271307)) (node (lf 1417261) (lf 12819251250) (lf 1417261) (lf 1417261)) (node (lf 1786067) (lf 990882084149493796) (lf 1786067) (lf 1786067)) (lf 3162407)) (node (node (lf 87970662170760) (lf 94563637657644) (lf 87970662170760) (lf 87970662170760)) (node (lf 31339638464533) (lf 1099008064269221996) (lf 31339638464533) (lf 31339638464533)) (node (lf 1941669) (lf 12348686392) (lf 1941669) (lf 1941669)) (lf 3514795)) (node (node (lf 12550627467) (lf 1080963973643927606) (lf 12550627467) (lf 12550627467)) (node (lf 101717040857256) (lf 8707529812508821061644) (lf 101717040857256) (lf 101717040857256)) (node (lf 7986896947) (lf 909828285167910968) (lf 7986896947) (lf 7986896947)) (lf 756683907872915472))) (node (node (node (lf 4630585349) (lf 8053768216) (lf 4630585349) (lf 4630585349)) (node (lf 96218610196615) (lf 860288693293219852) (lf 96218610196615) (lf 96218610196615)) (node (lf 120410416439435) (lf 127553281785876) (lf 120410416439435) (lf 120410416439435)) (lf 8658067569)) (node (node (lf 1946263563) (lf 7600869298665473605672) (lf 1946263563) (lf 1946263563)) (node (lf 130303739076749) (lf 15570821224) (lf 130303739076749) (lf 130303739076749)) (node (lf 12618104422856248573974) (lf 93469628776486) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3506487)) (node (node (lf 12013756563) (lf 810743596075876398) (lf 12013756563) (lf 12013756563)) (node (lf 134702322458773) (lf 9002677715489687502856) (lf 134702322458773) (lf 134702322458773)) (node (lf 1621361843598311464) (lf 111063828348996) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3539313)) (node (node (lf 85837127663781805736230924) (lf 5772050496) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738222026797) (lf 107761535320076) (lf 35738222026797) (lf 35738222026797)) (node (lf 16913440948) (lf 129749620490300) (lf 16913440948) (lf 16913440948)) (lf 810727105817378832))) (node (node (node (lf 1105927) (lf 774704903452196892) (lf 1105927) (lf 1105927)) (node (lf 57728185999397) (lf 738671709124853780) (lf 57728185999397) (lf 57728185999397)) (node (lf 6241787973) (lf 8560172037099036901396) (lf 6241787973) (lf 6241787973)) (lf 3293449)) (node (node (lf 774704907278172292) (lf 1080956277062369320) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1071961176664260774) (lf 105015709139000) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1126020317460381850) (lf 8707745999584586399782) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3547567)) (node (node (lf 810733704834072708) (lf 837768491032854580) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107859607) (lf 127552476479496) (lf 101717107859607) (lf 101717107859607)) (node (lf 13429788193594314407980) (lf 14764703824) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3416479)) (node (node (lf 221207) (lf 8053768276) (lf 221207) (lf 221207)) (node (lf 68723570810925) (lf 76971183144972) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980599003) (lf 8707809066472044118084) (lf 16980599003) (lf 16980599003)) (lf 1080943083460100112))) (node (node (node (lf 13745036271623) (lf 837755298235498524) (lf 13745036271623) (lf 13745036271623)) (node (lf 1044936279962468488) (lf 105014366961700) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 113813078204559) (lf 101166076067876) (lf 113813078204559) (lf 113813078204559)) (lf 3375389)) (node (node (lf 13892706439) (lf 1080956277599633448) (lf 13892706439) (lf 13892706439)) (node (lf 102266662445202) (lf 1062958370959122502) (lf 102266662445202) (lf 102266662445202)) (node (lf 778331) (lf 8117450191423830261802) (lf 778331) (lf 778331)) (lf 3490127)) (node (node (lf 31337759285257) (lf 1135006070466052148) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136297) (lf 909801896888844296) (lf 66524279136297) (lf 66524279136297)) (node (lf 131957436039342) (lf 1098976173398392882) (lf 131957436039342) (lf 131957436039342)) (lf 756683904919994384)) (node (node (lf 855771900466610318) (lf 107764958093380) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 96718788228421268288241696) (lf 1044912086343876620) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 114852675792889672121417788) (lf 9003056064037875679324) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 94562295316504)))) (node (node (node (node (lf 77978150488493595035746308) (lf 5637668888) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611218085) (lf 1062924286098661384) (lf 11611218085) (lf 11611218085)) (node (lf 1630345) (lf 7231889370199221420052) (lf 1630345) (lf 1630345)) (lf 115457138689183988937637950)) (node (node (lf 5033385995) (lf 6862963506918730334248) (lf 5033385995) (lf 5033385995)) (node (lf 33538124898317) (lf 13154902084) (lf 33538124898317) (lf 33538124898317)) (node (lf 14631461010) (lf 7748515306650433257508) (lf 14631461010) (lf 14631461010)) (lf 3244331)) (node (node (lf 3422724115) (lf 927836086876094508) (lf 3422724115) (lf 3422724115)) (node (lf 64325524299813) (lf 76974940848136) (lf 64325524299813) (lf 64325524299813)) (node (lf 1099008067021340836) (lf 129754720993336) (lf 1099008067021340836) (lf 1099008067021340836)) (lf 3178857)) (node (node (lf 1286173) (lf 1080966172667019322) (lf 1286173) (lf 1286173)) (node (lf 33539064487979) (lf 7231862344203410636812) (lf 33539064487979) (lf 33539064487979)) (node (lf 68727597867123) (lf 1062950674377605176) (lf 68727597867123) (lf 68727597867123)) (lf 9297915697060171284496))) (node (node (node (lf 2483200005) (lf 6641584557038233780252) (lf 2483200005) (lf 2483200005)) (node (lf 100067236446375) (lf 882810539720867852) (lf 100067236446375) (lf 100067236446375)) (node (lf 14631395466) (lf 7453286327881157722132) (lf 14631395466) (lf 14631395466)) (lf 8657969217)) (node (node (lf 3020136461) (lf 810740299956912168) (lf 3020136461) (lf 3020136461)) (node (lf 1062944631225090188) (lf 16376127604) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 104576584825608357357961290) (lf 107763280150566) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3391803)) (node (node (lf 1220629) (lf 837765193840148526) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 91268592222216) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16175145129) (lf 127556503011396) (lf 16175145129) (lf 16175145129)) (lf 3277173)) (node (node (lf 88521223348365) (lf 119852807929920) (lf 88521223348365) (lf 88521223348365)) (node (lf 33539064504349) (lf 115458116829196) (lf 33539064504349) (lf 33539064504349)) (node (lf 2023606) (lf 1044956066809086012) (lf 2023606) (lf 2023606)) (lf 927820693310537744))) (node (node (node (lf 4765048839) (lf 9297933718055750565916) (lf 4765048839) (lf 4765048839)) (node (lf 92919941079177) (lf 81370236289044) (lf 92919941079177) (lf 92919941079177)) (node (lf 6241787917) (lf 8117513229723985657876) (lf 6241787917) (lf 6241787917)) (lf 3408145)) (node (node (lf 5301739535) (lf 927833887987056680) (lf 5301739535) (lf 5301739535)) (node (lf 63225878470707) (lf 111057050353724) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133398294557) (lf 1062940778772955174) (lf 51133398294557) (lf 51133398294557)) (lf 3260741)) (node (node (lf 810733704834072708) (lf 9297996781644673400884) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 8707664918298619166728) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980484269) (lf 120960372670546) (lf 16980484269) (lf 16980484269)) (lf 3359103)) (node (node (lf 188431) (lf 1135039055815114836) (lf 188431) (lf 188431)) (node (lf 95509714830349899919687724) (lf 1062926485121630220) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 68727732084845) (lf 9003002007648207601732) (lf 68727732084845) (lf 68727732084845)) (lf 1080949679992307736))) (node (node (node (lf 9740061028098481635332) (lf 85767544635420) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 58827026554891) (lf 1062939679261450276) (lf 58827026554891) (lf 58827026554891)) (node (lf 130855776862350) (lf 111061680865316) (lf 130855776862350) (lf 130855776862350)) (lf 3490077)) (node (node (lf 44531361898505) (lf 6862999537914772619308) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638579237) (lf 1062960575552520266) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810593) (lf 101167015591986) (lf 1810593) (lf 1810593)) (lf 3277139)) (node (node (lf 1946378251) (lf 1135006070466068532) (lf 1946378251) (lf 1946378251)) (node (lf 66524816023605) (lf 8117513223126915891208) (lf 66524816023605) (lf 66524816023605)) (node (lf 62129722695761) (lf 990889780731052082) (lf 62129722695761) (lf 62129722695761)) (lf 79169132363792)) (node (node (lf 2214797329) (lf 127556167467103) (lf 2214797329) (lf 2214797329)) (node (lf 581699) (lf 8560235083095773691916) (lf 581699) (lf 581699)) (lf 141304224653533) (lf 810743593928343576)))) (node (node (node (node (lf 1138823) (lf 113255469662232) (lf 1138823) (lf 1138823)) (node (lf 810742502202318980) (lf 860268902083624972) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 127556637982856) (lf 97866467393556) (lf 127556637982856) (lf 127556637982856)) (lf 2105535)) (node (node (lf 10403029131) (lf 774711500656181288) (lf 10403029131) (lf 10403029131)) (node (lf 59927477723173) (lf 13556768842) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327135158341) (lf 909817290051633188) (lf 64327135158341) (lf 64327135158341)) (lf 3457325)) (node (node (lf 5570256915) (lf 1080958476085805100) (lf 5570256915) (lf 5570256915)) (node (lf 101716973740181) (lf 8559919828922833928200) (lf 101716973740181) (lf 101716973740181)) (node (lf 7047274535) (lf 13556596796) (lf 7047274535) (lf 7047274535)) (lf 3178861)) (node (node (lf 33537050976269) (lf 1080966172667183162) (lf 33537050976269) (lf 33537050976269)) (node (lf 102816351084699) (lf 91268860657676) (lf 102816351084699) (lf 102816351084699)) (node (lf 68727597867061) (lf 107757508788284) (lf 68727597867061) (lf 68727597867061)) (lf 774698308798349328))) (node (node (node (lf 10000343173) (lf 756690504942682140) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 909832137485139980) (lf 1384489) (lf 1384489)) (node (lf 7315529803) (lf 7748461254658811691028) (lf 7315529803) (lf 7315529803)) (lf 3162371)) (node (node (lf 86321394720901) (lf 819747499211669544) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026049810471) (lf 105015306485810) (lf 61026049810471) (lf 61026049810471)) (node (lf 138003542139091) (lf 127554489745446) (lf 138003542139091) (lf 138003542139091)) (lf 3277117)) (node (node (lf 46731190542357) (lf 95663283666990) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508519) (lf 8707628889501600137224) (lf 65424767508519) (lf 65424767508519)) (node (lf 8255266859) (lf 129755660517446) (lf 8255266859) (lf 8255266859)) (lf 3424633)) (node (node (lf 720662262378037388) (lf 138546787582016) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 68723570860061) (lf 134149814779916) (lf 68723570860061) (lf 68723570860061)) (node (lf 13872528070710259515496) (lf 909834882237677636) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 927820693713305616))) (node (node (node (lf 13355786375) (lf 810733699129049116) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402121) (lf 1062930883168428052) (lf 128104447402121) (lf 128104447402121)) (node (lf 7315431437) (lf 9003001981259928535060) (lf 7315431437) (lf 7315431437)) (lf 3178773)) (node (node (lf 5301985295) (lf 1080956277062533160) (lf 5301985295) (lf 5301985295)) (node (lf 92487031319405306755432466) (lf 990899676537126980) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8389369941) (lf 111062083518506) (lf 8389369941) (lf 8389369941)) (lf 3211591)) (node (node (lf 5838675991) (lf 1135006070465888308) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 1044909887320457224) (lf 1515577) (lf 1515577)) (node (lf 7584211047) (lf 127558113624156) (lf 7584211047) (lf 7584211047)) (lf 3506559)) (node (node (lf 1319063) (lf 131949449314390) (lf 1319063) (lf 1319063)) (node (lf 516155) (lf 7748515293456293724172) (lf 516155) (lf 516155)) (node (lf 70926889492541) (lf 1062960569982255178) (lf 70926889492541) (lf 70926889492541)) (lf 92363272028184))) (node (node (node (lf 11342520455) (lf 927827290917290012) (lf 11342520455) (lf 11342520455)) (node (lf 96218878664843) (lf 860285396771553322) (lf 96218878664843) (lf 96218878664843)) (node (lf 7583965201) (lf 127554355527716) (lf 7583965201) (lf 7583965201)) (lf 3490079)) (node (node (lf 10035389081661512728588) (lf 810742498980167724) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 33538661834773) (lf 1062964973599031378) (lf 33538661834773) (lf 33538661834773)) (node (lf 942187) (lf 115460666966066) (lf 942187) (lf 942187)) (lf 3424599)) (node (node (lf 6107389979) (lf 9298239976024551850036) (lf 6107389979) (lf 6107389979)) (node (lf 35737953443865) (lf 6051198665889813790732) (lf 35737953443865) (lf 35737953443865)) (node (lf 1153054011731837160) (lf 945857082320977976) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 79172890460176)) (node (node (lf 1319069) (lf 860277697908342792) (lf 1319069) (lf 1319069)) (node (lf 5704818693) (lf 8707908114877520871436) (lf 5704818693) (lf 5704818693)) (lf 1153060609606975708) (lf 98960341893144)))) (node (node (node (node (lf 1089541) (lf 8053751832) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 860280996711710732) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302214667) (lf 111060607123476) (lf 5302214667) (lf 5302214667)) (lf 2023663)) (node (node (lf 11476885643) (lf 9297933724652820332584) (lf 11476885643) (lf 11476885643)) (node (lf 11068532865973856010252) (lf 14094426194) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 51132995510293) (lf 8117513238520078680100) (lf 51132995510293) (lf 51132995510293)) (lf 3227955)) (node (node (lf 12013707411) (lf 1080958476622889004) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573461) (lf 81372987424776) (lf 134702322573461) (lf 134702322573461)) (node (lf 62129454243881) (lf 15570108476) (lf 62129454243881) (lf 62129454243881)) (lf 3375473)) (node (node (lf 85837127537679366701088780) (lf 9298239979323086733370) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1126004372998078618) (lf 7231889365801174908940) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13724918087124272185396) (lf 111056043720764) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 810727103401459728))) (node (node (node (lf 13221601413) (lf 9297915703657241051164) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174537) (lf 1044912086343999500) (lf 31338833174537) (lf 31338833174537)) (node (lf 5033730061) (lf 1098959680723976212) (lf 5033730061) (lf 5033730061)) (lf 3293443)) (node (node (lf 6346382602072256233604) (lf 837761897721184296) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96218744414351) (lf 1062954527366152242) (lf 96218744414351) (lf 96218744414351)) (node (lf 1126020867820241098) (lf 1044926379994873894) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3440961)) (node (node (lf 83418980840614172431630340) (lf 1135002771931168814) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407757334) (lf 107761266884616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7584194667) (lf 127556905664586) (lf 7584194667) (lf 7584194667)) (lf 3187075)) (node (node (lf 990879889489035404) (lf 1135020364117229646) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 35738221912093) (lf 828739302619283468) (lf 35738221912093) (lf 35738221912093)) (node (lf 8389615723) (lf 1044942872669454404) (lf 8389615723) (lf 8389615723)) (lf 1080943082922999824))) (node (node (node (lf 13355901063) (lf 810733702887145500) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160329) (lf 860288694903832612) (lf 128105521160329) (lf 128105521160329)) (node (lf 1695823) (lf 747687702123823140) (lf 1695823) (lf 1695823)) (lf 3326229)) (node (node (lf 13892722831) (lf 92367030501416) (lf 13892722831) (lf 13892722831)) (node (lf 102816619585683) (lf 909835982755938374) (lf 102816619585683) (lf 102816619585683)) (node (lf 16980353243) (lf 129753781469226) (lf 16980353243) (lf 16980353243)) (lf 3391821)) (node (node (lf 12282159239) (lf 98961818550324) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558569) (lf 7748515291257270468616) (lf 35737953558569) (lf 35737953558569)) (node (lf 110620845065368920025317422) (lf 134155988795496) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 95663149137955)) (node (node (lf 1269903) (lf 105012756471820) (lf 1269903) (lf 1269903)) (node (lf 1564855) (lf 9002893890470824935436) (lf 1564855) (lf 1564855)) (node (lf 68726792364093) (lf 1099005860212703312) (lf 68726792364093) (lf 68726792364093)) (lf 92367030124568))) (node (node (node (lf 756683911430455428) (lf 1080949679992782876) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102266259734699) (lf 945860936517435434) (lf 102266259734699) (lf 102266259734699)) (node (lf 50033618214931) (lf 801730897652367396) (lf 50033618214931) (lf 50033618214931)) (lf 3227941)) (node (node (lf 88520417976457) (lf 819749698234925100) (lf 88520417976457) (lf 88520417976457)) (node (lf 64324987412501) (lf 1062970471157170268) (lf 64324987412501) (lf 64324987412501)) (node (lf 1908933) (lf 12348522552) (lf 1908933) (lf 1908933)) (lf 3359067)) (node (node (lf 12550643867) (lf 9297996782744185028662) (lf 12550643867) (lf 12550643867)) (node (lf 94300641405253634983526424) (lf 7231790286609372577804) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 140753663541480) (lf 7748515317645549535288) (lf 140753663541480) (lf 140753663541480)) (lf 702640712344371216)) (node (node (lf 352291) (lf 9127583752) (lf 352291) (lf 352291)) (node (lf 12027736550504854511682) (lf 6567779561946705330196) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1056891) (lf 1135006070465789976))))) (node (node (node (node (node (lf 155655) (lf 102260219002904) (lf 155655) (lf 155655)) (node (lf 10773132748219717271556) (lf 990896930509520904) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13826056326) (lf 9002749779680795328532) (lf 13826056326) (lf 13826056326)) (lf 1007727)) (node (node (lf 2885804043) (lf 1134992876326813724) (lf 2885804043) (lf 2885804043)) (node (lf 33538124898341) (lf 12819300408) (lf 33538124898341) (lf 33538124898341)) (node (lf 14631461010) (lf 1044925280483246116) (lf 14631461010) (lf 14631461010)) (lf 3309863)) (node (node (lf 87970662154376) (lf 1080958476085624876) (lf 87970662154376) (lf 87970662154376)) (node (lf 64325255864357) (lf 5460866824533992112136) (lf 64325255864357) (lf 64325255864357)) (node (lf 2007237) (lf 115461069619256) (lf 2007237) (lf 2007237)) (lf 3162467)) (node (node (lf 14698111115) (lf 1080963974181027894) (lf 14698111115) (lf 14698111115)) (node (lf 12416630952) (lf 9002677717688710758412) (lf 12416630952) (lf 12416630952)) (node (lf 8255332403) (lf 8117477220718175928376) (lf 8255332403) (lf 8255332403)) (lf 756683908007133200))) (node (node (node (lf 1409392645) (lf 138546787303448) (lf 1409392645) (lf 1409392645)) (node (lf 100616656707719) (lf 105012756185100) (lf 100616656707719) (lf 100616656707719)) (node (lf 14631420107) (lf 129752305074196) (lf 14631420107) (lf 14631420107)) (lf 8658067521)) (node (node (lf 24740957921293) (lf 810740297540993064) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119165653132) (lf 15570108511) (lf 95119165653132) (lf 95119165653132)) (node (lf 1794139) (lf 97867675353126) (lf 1794139) (lf 1794139)) (lf 3522871)) (node (node (lf 14161240211) (lf 810743598491795502) (lf 14161240211) (lf 14161240211)) (node (lf 828761849185206420) (lf 90169080578056) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1621361844068098088) (lf 13153992772) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3178869)) (node (node (lf 86322065875085) (lf 131948912214080) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738222026781) (lf 108861046964236) (lf 35738222026781) (lf 35738222026781)) (node (lf 8121147479) (lf 134148203872316) (lf 8121147479) (lf 8121147479)) (lf 9297969740255699828752))) (node (node (node (lf 1006706695) (lf 774704903586414620) (lf 1006706695) (lf 1006706695)) (node (lf 57727112224777) (lf 860280997248581652) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315529797) (lf 8707745989688981749780) (lf 7315529797) (lf 7315529797)) (lf 3326217)) (node (node (lf 774704907479523460) (lf 92367030321192) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1071961176664260750) (lf 1044940129259290680) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810525) (lf 891803991053746214) (lf 1810525) (lf 1810525)) (lf 3178821)) (node (node (lf 85771907383428) (lf 837768492375031860) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669479) (lf 129751499767816) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980517101) (lf 15570108496) (lf 16980517101) (lf 16980517101)) (lf 3441021)) (node (node (lf 221199) (lf 138546787303508) (lf 221199) (lf 221199)) (node (lf 68723570810909) (lf 945832893065166860) (lf 68723570810909) (lf 68723570810909)) (node (lf 16980598971) (lf 9002956971651933814852) (lf 16980598971) (lf 16980598971)) (lf 756690501989793816))) (node (node (node (lf 13745036271621) (lf 8855274910680699322396) (lf 13745036271621) (lf 13745036271621)) (node (lf 1044936279962452104) (lf 945846088077295652) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130855776895174) (lf 11006345252) (lf 130855776895174) (lf 130855776895174)) (lf 3391773)) (node (node (lf 13892968591) (lf 9298239969427482083368) (lf 13892968591) (lf 13892968591)) (node (lf 102266796662930) (lf 1098987173548294214) (lf 102266796662930) (lf 102266796662930)) (node (lf 778327) (lf 8560172049193664806954) (lf 778327) (lf 778327)) (lf 3293521)) (node (node (lf 84626873552489231146975240) (lf 981883680853770292) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524279136281) (lf 8707773004689676255240) (lf 66524279136281) (lf 66524279136281)) (node (lf 1974385) (lf 882803388868755506) (lf 1974385) (lf 1974385)) (lf 774698303697911824)) (node (node (lf 2214830105) (lf 108864469721158) (lf 2214830105) (lf 2214830105)) (node (lf 11806492703664705601568) (lf 1062926485121794060) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 114852565098911132447113276) (lf 9003074078436385194076) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 94563637493784)))) (node (node (node (node (lf 1106053) (lf 5771886616) (lf 1106053) (lf 1106053)) (node (lf 99517145063557) (lf 1098953083654234120) (lf 99517145063557) (lf 99517145063557)) (node (lf 1908933) (lf 7748398204264028389396) (lf 1908933) (lf 1908933)) (lf 2105595)) (node (node (lf 5033517067) (lf 774711499179786280) (lf 5033517067) (lf 5033517067)) (node (lf 59927477723179) (lf 13154115652) (lf 59927477723179) (lf 59927477723179)) (node (lf 51132995625029) (lf 8117450188125295378468) (lf 51132995625029) (lf 51132995625029)) (lf 3260715)) (node (node (lf 5570207763) (lf 1080958476085788716) (lf 5570207763) (lf 5570207763)) (node (lf 64325524299797) (lf 630578718649188360) (lf 64325524299797) (lf 64325524299797)) (node (lf 7449944167) (lf 134152767569976) (lf 7449944167) (lf 7449944167)) (lf 3211625)) (node (node (lf 15944730714125) (lf 102262634971194) (lf 15944730714125) (lf 15944730714125)) (node (lf 67624059232307) (lf 7453223273088327909388) (lf 67624059232307) (lf 67624059232307)) (node (lf 66528306159701) (lf 9002956965054864048184) (lf 66528306159701) (lf 66528306159701)) (lf 6862963493724590800912))) (node (node (node (lf 4630683653) (lf 6862945485923151052828) (lf 4630683653) (lf 4630683653)) (node (lf 95668787273862) (lf 882782499154460684) (lf 95668787273862) (lf 95668787273862)) (node (lf 119860593516682) (lf 9002812830075578630164) (lf 119860593516682) (lf 119860593516682)) (lf 17249050865)) (node (node (lf 86321394720907) (lf 9297969753449839362088) (lf 86321394720907) (lf 86321394720907)) (node (lf 129753983254668) (lf 16375513183) (lf 129753983254668) (lf 129753983254668)) (node (lf 104576584825608357357961242) (lf 11140726822) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3440955)) (node (node (lf 46730922074131) (lf 95663149285422) (lf 46730922074131) (lf 46730922074131)) (node (lf 1098979476296204436) (lf 747672308961034248) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 7449976939) (lf 129755526299716) (lf 7449976939) (lf 7449976939)) (lf 3309941)) (node (node (lf 121506840682645) (lf 8053768256) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570860085) (lf 120955675049996) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528440393833) (lf 1062970465587003452) (lf 66528440393833) (lf 66528440393833)) (lf 79170474868752))) (node (node (node (lf 9597689991) (lf 783712102706954268) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402149) (lf 882786897200971796) (lf 128104447402149) (lf 128104447402149)) (node (lf 7315529741) (lf 8560235087493820203028) (lf 7315529741) (lf 7315529741)) (lf 3457297)) (node (node (lf 3154239499) (lf 927833890268758056) (lf 3154239499) (lf 3154239499)) (node (lf 92484965266054652776169490) (lf 6375997500) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8389369947) (lf 101166478721066) (lf 8389369947) (lf 8389369947)) (lf 3293509)) (node (node (lf 98966516703364) (lf 98961684168756) (lf 98966516703364) (lf 98966516703364)) (node (lf 9076653869361651925142) (lf 9002812823478508863496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138554573168812) (lf 127557442535506) (lf 138554573168812) (lf 138554573168812)) (lf 3383707)) (node (node (lf 778263) (lf 1080983764853276758) (lf 778263) (lf 778263)) (node (lf 95509714816837451367415836) (lf 1098955282677465100) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 68727732019261) (lf 8707908145663846449220) (lf 68727732019261) (lf 68727732019261)) (lf 774711497837576216))) (node (node (node (lf 9740061028098951421958) (lf 1080949679992602652) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 90068884532267570048622626) (lf 1098983323445657636) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 7583965263) (lf 11006509092) (lf 7583965263) (lf 7583965263)) (lf 3522845)) (node (node (lf 44531361882121) (lf 810742495222071340) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638579221) (lf 1062960569982378058) (lf 31339638579221) (lf 31339638579221)) (node (lf 17181671584) (lf 11945869362) (lf 17181671584) (lf 17181671584)) (lf 3342675)) (node (node (lf 3959660571) (lf 8855419039062914973748) (lf 3959660571) (lf 3959660571)) (node (lf 31339638497305) (lf 9002956938666584981512) (lf 31339638497305) (lf 31339638497305)) (node (lf 13577380161132323242064) (lf 1062947375842721842) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 927820693310210064)) (node (node (lf 4362346521) (lf 129755190755423) (lf 4362346521) (lf 4362346521)) (node (lf 614467) (lf 9002956940865608237068) (lf 614467) (lf 614467)) (lf 139104664527069) (lf 95661806960664)))) (node (node (node (node (lf 1204359) (lf 1080977167783411736) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 666609717040283660) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 101165002326036) (lf 1663051) (lf 1663051)) (lf 2056439)) (node (node (lf 11476770955) (lf 8043555127638289121320) (lf 11476770955) (lf 11476770955)) (node (lf 59926403915789) (lf 655423) (lf 59926403915789) (lf 59926403915789)) (node (lf 46734814781461) (lf 8707773020082839044132) (lf 46734814781461) (lf 46734814781461)) (lf 3359023)) (node (node (lf 5570453523) (lf 1135001672419557420) (lf 5570453523) (lf 5570453523)) (node (lf 134702591025331) (lf 8707493781512778776584) (lf 134702591025331) (lf 134702591025331)) (node (lf 6912794663) (lf 655420) (lf 6912794663) (lf 6912794663)) (lf 3244397)) (node (node (lf 51129237020685) (lf 102262635135034) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001260109995) (lf 747674507984289804) (lf 138001260109995) (lf 138001260109995)) (node (lf 66528305913909) (lf 990899676335603772) (lf 66528305913909) (lf 66528305913909)) (lf 783705505637187600))) (node (node (node (lf 11074084997) (lf 756690505076899868) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174565) (lf 945860934504169484) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436432397) (lf 9002839851673342902292) (lf 5436432397) (lf 5436432397)) (lf 3187075)) (node (node (lf 95117487743109) (lf 837761893963087912) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026049777679) (lf 945860937054306354) (lf 61026049777679) (lf 61026049777679)) (node (lf 138003542139083) (lf 129753513033766) (lf 138003542139083) (lf 138003542139083)) (lf 3350935)) (node (node (lf 46732801155093) (lf 981880382318870574) (lf 46732801155093) (lf 46732801155093)) (node (lf 30239992635415) (lf 9002776794681489833992) (lf 30239992635415) (lf 30239992635415)) (node (lf 7181262891) (lf 134153707094086) (lf 7181262891) (lf 7181262891)) (lf 3449251)) (node (node (lf 990879889489084564) (lf 113255469711438) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738221977645) (lf 8560090967907697573900) (lf 35738221977645) (lf 35738221977645)) (node (lf 13872528070710259515448) (lf 8560199085085080240196) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 927820696129224720))) (node (node (node (lf 11208351879) (lf 810733700471226396) (lf 11208351879) (lf 11208351879)) (node (lf 101716168319113) (lf 12819136548) (lf 101716168319113) (lf 101716168319113)) (node (lf 7315628045) (lf 8707908119275567382548) (lf 7315628045) (lf 7315628045)) (lf 3195157)) (node (node (lf 9731956875) (lf 92367030485032) (lf 9731956875) (lf 9731956875)) (node (lf 102816619602099) (lf 1044942872669577284) (lf 102816619602099) (lf 102816619602099)) (node (lf 6241820701) (lf 11409162282) (lf 6241820701) (lf 6241820701)) (lf 3293511)) (node (node (lf 5838659603) (lf 927840484922605620) (lf 5838659603) (lf 5838659603)) (node (lf 35737953558581) (lf 1062924286098374664) (lf 35737953558581) (lf 35737953558581)) (node (lf 7584211023) (lf 129757136912476) (lf 7584211023) (lf 7584211023)) (lf 3539327)) (node (node (lf 1319055) (lf 1135039055815114838) (lf 1319055) (lf 1319055)) (node (lf 516151) (lf 8117450174931155845132) (lf 516151) (lf 516151)) (node (lf 68727329366109) (lf 990907372917112912) (lf 68727329366109) (lf 68727329366109)) (lf 927833887449874456))) (node (node (node (lf 9731907717) (lf 1080949679992766492) (lf 9731907717) (lf 9731907717)) (node (lf 102815948431499) (lf 882810541734133802) (lf 102815948431499) (lf 102815948431499)) (node (lf 1513271052884099088) (lf 129753378816036) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 3522847)) (node (node (lf 10035389081661512728584) (lf 9297969755648862617644) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 64325524299827) (lf 1062964968028889170) (lf 64325524299827) (lf 64325524299827)) (node (lf 13060808272824844697634) (lf 120958225186866) (lf 13060808272824844697634) (lf 13060808272824844697634)) (lf 3473751)) (node (node (lf 85232590957988797898440714) (lf 1135006070466347060) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 66524816023593) (lf 6272559594774731063308) (lf 66524816023593) (lf 66524816023593)) (node (lf 1153054011731837160) (lf 1098979471933276216) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 6198808649475800924176)) (node (node (lf 1319057) (lf 738665112055087112) (lf 1319057) (lf 1319057)) (node (lf 1459212463387459588) (lf 9003056020057410568204) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 1153060609606910172) (lf 98961684070424)))) (node (node (node (node (lf 872488965) (lf 138546787287064) (lf 872488965) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 765688908842614796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7181262859) (lf 9932767252) (lf 7181262859) (lf 7181262859)) (lf 1958079)) (node (node (lf 13624369291) (lf 783718699776720936) (lf 13624369291) (lf 13624369291)) (node (lf 95119232770189) (lf 14093639762) (lf 95119232770189) (lf 95119232770189)) (node (lf 64327672045589) (lf 9002956954059747770404) (lf 64327672045589) (lf 64327672045589)) (lf 3309875)) (node (node (lf 14161191059) (lf 9298239971626505338924) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 7231790284410349322248) (lf 101716973625493) (lf 101716973625493)) (node (lf 66528037642281) (lf 15838576700) (lf 66528037642281) (lf 66528037642281)) (lf 3457393)) (node (node (lf 85837127663781805736280084) (lf 1135009369001230394) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1126004372998013082) (lf 8560054939110678544396) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 13724936101522781667380) (lf 990902974870536252) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 810727103535677456))) (node (node (node (lf 11074183301) (lf 6641602571436743295004) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999399) (lf 1062954524816015372) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315628107) (lf 7453367392674450538516) (lf 7315628107) (lf 7315628107)) (lf 3350935)) (node (node (lf 702640716170477700) (lf 9297996775047603634216) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384971431) (lf 1098983324385181746) (lf 131403384971431) (lf 131403384971431)) (node (lf 990912328639266970) (lf 7453367402570055188518) (lf 990912328639266970) (lf 990912328639266970)) (lf 3473729)) (node (node (lf 83418980840616371454885892) (lf 6863008549512073887796) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101717107957927) (lf 9127460872) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389533805) (lf 129755928952906) (lf 8389533805) (lf 8389533805)) (lf 3219847)) (node (node (lf 270363) (lf 1080977168320561230) (lf 270363) (lf 270363)) (node (lf 68723839311917) (lf 8117396131735627300876) (lf 68723839311917) (lf 68723839311917)) (node (lf 8389615707) (lf 1062957271447371844) (lf 8389615707) (lf 8389615707)) (lf 79172890951696))) (node (node (node (lf 13356032135) (lf 9297969746852769595420) (lf 13356032135) (lf 13356032135)) (node (lf 828755251310133384) (lf 105014366797860) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535523139655) (lf 93469494558756) (lf 44535523139655) (lf 44535523139655)) (lf 3424537)) (node (node (lf 11745222795) (lf 1134999473396301864) (lf 11745222795) (lf 11745222795)) (node (lf 837769598330101906) (lf 108864469598278) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14832853149) (lf 134151828045866) (lf 14832853149) (lf 14832853149)) (lf 3490125)) (node (node (lf 100065692762246) (lf 981883680853753908) (lf 100065692762246) (lf 100065692762246)) (node (lf 35737953558553) (lf 8117450172732132589576) (lf 35737953558553) (lf 35737953558553)) (node (lf 16175194319) (lf 134156257230956) (lf 16175194319) (lf 16175194319)) (lf 131948912214051)) (node (node (lf 1564827) (lf 105014367084580) (lf 1564827) (lf 1564827)) (node (lf 1564847) (lf 909804095912099852) (lf 1564847) (lf 1564847)) (node (lf 114852675792889672658419804) (lf 8560280157574954451026) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 1134999473395925016))) (node (node (node (lf 1138699) (lf 85769960734748) (lf 1138699) (lf 1138699)) (node (lf 95669055742090) (lf 990896932791222314) (lf 95669055742090) (lf 95669055742090)) (node (lf 102158438020456222141603906) (lf 828752495416639524) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 3260709)) (node (node (lf 720655664502898824) (lf 837764092986343468) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33538930286629) (lf 1062970465587028060) (lf 33538930286629) (lf 33538930286629)) (node (lf 1908901) (lf 107764488110136) (lf 1908901) (lf 1908901)) (lf 3391835)) (node (node (lf 14698127515) (lf 100061195796534) (lf 14698127515) (lf 14698127515)) (node (lf 101717107974313) (lf 666609716033650700) (lf 101717107974313) (lf 101717107974313)) (node (lf 140753663525096) (lf 8117450199120411656248) (lf 140753663525096) (lf 140753663525096)) (lf 702640712478588944)) (node (node (lf 417827) (lf 860285394489851912) (lf 417827) (lf 417827)) (node (lf 12027664488512300269574) (lf 7231862348601457147924) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1056887) (lf 100059853537304))))))
set_option maxRecDepth 524288 in
private def p21146 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb421f2c3d307c90f8e1e983e287c30f4c1f0448187e212021ffc3ed07fd10061f6840088ff0fc423f44b189ca12c2230c4e908c112b627284ac8c7b1b1431e46c38d8a1b0a353c6c50d4d194e362865283a31c140e8466d8e0a19b236fc7050dbd1b9638286e48d6f1c1438046518e0a1942330c7050cc11a0e35b86828c8f1adc32346a18d6e1a82006c70300191b9e38186e681231c8404847198e421c7a371c7210dc51a5639086948deb1cdc37a470b8e8a1d0a37fc7450dfd1b763a286dc8d5b1d1435646938e8a1a4a339c74f0ce51bf63a786fc8de31d3c37846e18e9e1b820bbc71b02ed1c2638d872c8d6b1c6c35a455d8e7e157227bc73d09ed0f5639e83d48dd31cf4374460d8eae1832383c7510c1919de3aa860c8ceb1d4c30646738e9a18322aec7190ab913de38384f68ce31c2c27b46638e1213da0e8c67503a1192633981d08c7b19dc0e846358ce207420bbc66302ed02463248090801b18f400643d58c6a00321c9c3d5072512be27284ae8947139c25144a589ce1292231c4e908c5120e1f8848287370f6c1cd48b5849a22d26a0c3db1a8139b629b8e6c87230f541c84e2787be389a162c3df05890d361ee834c86a30f741a8435387ba0d4a1d0c3db07410e661ed839886970f741a5434f87ba0d3a759c10d05a62f9c09f4eb1826a258a757c10500ae08ba32fc7370cbd3ab60178e929d5704fc5b8cb711d251be638286f88d471cdc3514ea984e60e62753c17d03693a962ce8ea39d263a86367872e9d3f04344014e9d8cb61cba74dc187029d3a6602f84069d2f171c1734e9581c6037c00d4e9387d60fda748cc231a3606545d74df9830a37e2747c3df01b6389a6e0c4991b813a3625084991b8519be362866e9d1705d42e1847b095d0e6e2e3839a8e6b1cdc39a47ff8ffe3a2c3ea83610fa53a2e1bc836711651ffe1bd836506ee1ffa6f0c1070d8d373662a8dcd092e3782401c3eb005e04f45b883f686c70d8c4014e898c5e152c2f94e879a6230a424b8d52930704a4244439d87b60e7245ac03700a601f2348c6b70d210d8e1b1837506be22d21b1c8c706c6260a401c8030fba0d744094e85823e122a741c035028e3a0600b807c84f30b9c00d8279030a0e7a118c05304610b4e0ff82d29cff0a645c44e7d823e12226a0c5c7073934de38886458e06191236dcd371a82117c6a546978db61a5a15dc0cb05750e7e1ed839e9cf70f6c2e3839e9cf305f40dc4e7781420a0273ac1f30172040a164c3df059139ce5cd8ba3051e2eca704c1fd010609c24a1cb3901de2e823f9ce090fe639cc4a08379128539ce1af836712a51fce70487fb0fe60d843fa4e71807e0512737ccad048234b2736c1fd011e09c2367c7030d9d196e381865a9cd700ec10a4b718da2197635b865c96db2db45b8849516bd39a609c819e9ccf03742354e658ab20f6406582b89cc7036c0814e618c4e0f922fdc0b9016617ec02b801a9cbf008c71f4be7820e195234dc1f717cd041e39e869a8203041c0eb81009cbb037407f4e5b98d208e4656448d8252123219dc3d70675396632186c89caf016407384069ca30cfc3a04429813210a26eac74f0d2d36d60ec81e301fd199e3a2866697cf036c08240c798de32bc11c8b3e8187030c00880c697bf02642154b6b9a9210ec69c4b6596ca36fc7288db496cb2d9421e843b17cd2d966ea845517bd2d6e5ad8b6b08762d9272ac1c701e9394e0b884b09ca3110c21d8bd29bdb039c6f64e4f813210b2726c0390236006a1c8c5c302ea0e420dec12905c506ee0dd81d30379392e17e84a1021a04fa724c2391c8f0814722c06b1c8719ec321c73f0c8539062b0857a9c7f07e41868295041138f60c684e29c77063425385cb09c538e60fc86790d8e1c3410383f70b2e1492398c24704091c5e39887169c6f0c3471ac5d90b3d38ce24c810f027d38c618882089c5f04fc33f86598e361962716c1550b4e05ac2dc8e2b8cc21c1439c4e298abe15ea713c5610591053e2e284c08293053c00981489c4b025c05e4e2384a615fe1a2805b046115e62bc86130afd3886050842a9c0338045d24e1f89e2148a08dc11b0232079270dc69b0e7a1c9a342ce1b0d0938061528d2e9bdb158c23542c787be0b1a2fdc1a7035a02cc0f281191bd917e62fc860f0bf537b605f801b034e06b46f64689863a380231fc63f0d111b5e38186d68db71d3c38e46d38e7a1b6a31bc6370da538763698e1b8e7a1c32345c73d0d151aa631f86a88ddb14cc2988ce08c7718ec3764e198a261002387c5250c7318e438746d58c721b52161c3df0585385e39e86849c2b1a74346c7310d19384e28a85248c9f1c843274e1182ba056c00d4e0f82fe1302706c57b09f215f23a0c05f04611aae355874f0e810f9e1e983e69c170c547004e099c12382c1b9835b0ffd382e704898306b2204a704c36d06ae0dac4014e0797360a5c66e4e05971231dc1488c5e9c070eac4c44e01823a0b8a6ffc17b02fe10b26fec49b091e363a6fdc33f070508160fc82049bf318543078277073d37d66fa830305fe31e26fbc6150c1e05f41ce4df598ca0c346874df39a3e15b468e4df18c2a37be02b8ded80b60792584c03902992c1e5848b07003e008c5ba4b0796122c6c0148b0696130084013802d161137ae14c828f173537a6147829518bd) (ReplayFast.packedGroup 6 0x374256896b9d8225da3aaca8903e6040c08280af016a06ac3aa801b03ca056c1c187f319f912b64a9862702ce105c4ad84df12e210644b58d15095a10a42278ba2924f1fec3d2841712e611bc4ad80dd02ce39d478247fb882e11d4238897312b6157c3fd48ad8c4e3b941f447fb8ff618cc2be852d082622b41c489271cfe2ce2720c0350eaa006a42ec75500f9059e4a9885d1dfe059c4b9862f1c820ef41d388f51296152c2e3857909f617ca758c1dd02093906758885c82cf39044a984170c5a11bc4ad81f701ba258c3fd896b02aa0414720885d12a607ac0b38f030cbe1af41f44f0380f63c3277fc97710ba254c1e08eb18ff605244b181351831059e0f5806300f622b43fd8375026a059a720ce410f4a105c23a847112e6256c319855f1d623bfc0614eb18f4a105c720847512e611c44ad855f0c66254c42e8eb1077a23d477fc54b1dd314a42ba4eb18f4a258c42e80a90ff6052409a8b7a9c831e944a9885d12ee0f0472084db1a35390642e895303d61c8c360866d0782131c05481a51d621fea2b8c475082d06e60bf84df0371105e20b857103e62a6468b8e4111ea254c1df83a512ee252c0be85c7073a39ec77480af016a09fc06d810503ca1d54090801a9dd3171c0be839d03e604040da8ed7806a3afe08e814a9c83105c2b880b91d7e04022b8cd171c82105c76b81f70c6213bc26e857101ba041475fc07b1d7d2dae5b58d269daf21745d581950292307a720c85d1c8225da732c2771e21390668b83c112a5375609a819c924f01a43fd471d87ce068422dc66d0d81105e3d28953082e23d468b83bd077e0e9442e8977129605f473d845b012e09fc38e862f0a8e390238ec41711ea254c3d28d17077a21741d2894b02fa0efc4bb8e7b08b6025c4b980c10a82007401d8033007a00e46a48c6f167e349c60f84f90a02351c6a58247040e128436ecee91d25194e6a4829518dd116e47a80ab1755105e3d2841712a6345c38e80bb03ea3b044bb83a91296116c4938f031dae137c073857192e2256c214857088b73b044bb862703ea028c68b86531df6193436e8dd512e618cc27784c70366307c4b185a51a961764250845a9bab14fc300471d92a63b040fa8d1712ee189c1d4894b1dfe249c2d28d4b0bb235242a48d4912e615642b7871d1baa39941348505054d3c563198ede9e2718bc2a58e40882f21744a98d1707820e9c4bb894b082e249c1398e7b03ba06240c282c712e2158c217895b0ae3106469c44178f4a21744a98d17078225dc78980a30c6215c44b9854b0af6157c20b895a9e2721740548baa9e230b7400d4ef782de3bda787c06302d53c3645683750ff505ee0bc817b00353c2e0c081e49def0ed477b4f098c9e1922783c71d0add3c164b988f512a613844bb854f0a820efc68f4f0382fa1cb476b81b7023a3a52780cbaf174a10e45d44eff82fa1cb41398ed7036a0474153803f1d293bf62ad84608573156c15c4ef98a4a3b6e31c867a9daf05f477c465383e2254a220c65308a6110469246539a5610f469d464b8b8a13742fb46018196156432944178f4a03344a9885d015207a407a864b0c9a193c37086670d7e1c8c4bb841712960e9c76d83e71746180406184610a9610fc68f441783d2254c06680a901ea193c35f872312ee192c37084170c0215442ad8ed7124e0ef447a82731da6077473d4edb82de0e9c0d047238782189c1f3457192a618b40f480cb0ab23b6c77d8653077a192c32786510a7223d46ea86bf0e46399415d83e90ae209a411f82a9041a22b277dc0cb01e93be61398ed30c320e7a77bc5c107253bd631984ee9de7189c778c3e70bca1c2c35d4eef84460d440f08e269d8318c47604eed817223d220bc5c7082d3b2e14082c2882f118420b841912e213747654eeb838e3b5a774c6830da13b9e1f28ee58cc205aa771ce1106a13b862e484c49dbf14b42be4edd816e02c400d4edb81963b5a76cc039017d3b5e1f38eb901e93b5606c81049da709cc1634ed180f61a6a767c7250add3b3637e86649d970624261474b8bca19be337874a9d9301ec0804ec78a5a15e20bac17509613b16029822e9cab39540d04ebf92a63afc4564ec382aa05aa760c1f509c213ba07fc1dd01fd12b626384df12e2258c2df847b0bca12b435b87489d7f1fec1c483751a093af609a819e9d7707ac31683e69d7319443604eb781b60b1a34ac3e7053a1a5435f4e5381b6394a38cc7190ae13ad66958449175d3aa604c80c49d17111c5d247258d861c9273fc37512a5198633086c09cc311ec2574e538ac20b1a725c563058d18ee31d86cc9c9316fc2574e31887a322a70cc24118e91a4634886708eaf101c20a4755809e01440f2475383a219da329c0f50ade194c39247518abe11b23a7c01500f91d362af85748e8b157c2be4037806e08523a1c49518351cfe06f82c28e7b04a417245fb807217ea39bc0231c911cb61ed8ea88e43139474543f7804a0fda38fc2951cfd0aee1ec82ba86c71ffc1b1471b87a63982382c4e51ca51c0e1f68e188e0300b471846c5805e392a167c1ff059d0fa61e983e885730f6415c426f83fa09ba138c1fd04e1108e1f7842287fb0fb41fe440387da100a19ec3d7067908860fd8220843f07ec10f420783f2081a101c1f9040508260fc820885ab07fc16a42d183fe)) (q (ReplayFast.packedGroup 6 0x29c411581108b1f1b5c33145378a6e1a44736453587ba0d8a20ec249004a1b4436486470c7201b41b3852488070d9c1bc88fa84570f741ef822d049608440abc7f3150d049e3228ada82232a94538870314ae07e456089f114b6049c0ab83eb006208ac10386790d0219ec31b81070c8a1b3c31c841d07ee128424a89291422149429185af0b62163c27b85530222012c56d8401080601ac237841b019a3c6c23082d18dc61bda088c35514e23d1c1e889e71462294453c83150a6a2acc565860d071a1a9c16a82d102220cf2508cf470a262a42494c58b1e8e24a42898ae11e760ca2494c5250a4616cc561804b080211bc562441d87ba0f7c53289fa84570f741ef8ab6824f29c43818a5713e2296c11581270e261a0c103820300620a147998a77050e2b22115c3dd046a0914123822b070e2802093c12702af1c0c546412794e21c0c4f88f47024e1404573412794e21c0c52b803113e2296c10386810d9e3a4c33c863707d607e41ee83df0a262aec2918929092e28441aa8127008a08ca093c6290802100c2ab846f0b4e049c39c86f90dca128c0e6815708c210740064a1194d629c2494ca710e0627c452d8a571576144c01882070d02191433c8637158214e44948a4914d62ba41918a1094d70f741ef8a6514d52be61ed83dd15e304741734a6b84ce29aa494c62900962b6c0358401080607b4239855705762bc41bc892895e3055409386979c5605a215dcf210d2e0aea571c4b309092b7e2508e9e95833cbc5604abb80622aec1034adb809601b2560ca8707ba1fca52fc5b302cd28c679982a313fe28c421e8ada94b72b041748a0714b6297c7978a5c94bf0bac52f4ac185d22b7c57182f305da3cbc5604ae984a208aa571ca070a022afa56fc2e9140e0bec54245219db6148255dc67b0c723c9a55bc235045929be36e820693e30f6c1ee89f1150a29bc00b82e694eb012c0b2806c94df0f741ef82329413125c36e4a0787b60f741704a05802e08ca4f8c9f11549280e04b828293e3282452b8a8d155210ec54989ff13e214cc53949f188762a4c501858914de28142288455140e3cfc4f84a6f87ba0f7c532c0530465280e01883eb140607fc338868314d608d4532820494d70f741ef822c94073d1c1ee83df0a2608cc0298a0294cb0f6c1ef8285051609f45394a0980c63d1c20a49ff87b60f7c4fcc0a105051c0e5388f4707b60f741ef850b09fa141c281822d046608d40228015002e014c14182e713f21c0c5738b03157e29bc5828a8307da144c0ff80230a660a2c102867909ee16242448af88e070f6c1ee82e707be0a0c3818ab314b62aec53a8abd07da144c0fc80230a660a2c102867909ee160455b47038c3e078c5048703160211b4578842b086a2ba2381c3ed0b0607fc1ed83df0506144c532863709ee27fc3818a8108ba14c42158a7a94cb19e43868523141629ac2b68a649417008c17d820693ff144c1f689fe9413187c0f18adf15c611b4215843515b527fe31b84f70e0614dc299845d08562bb24fcca111416280c50489f513f227fc29983ed0a2607e4145858305f613dc33c82029ea314cc27b4f4f81de2a627a6c6390dd53d2e77c82069e9313a406a81d08ed71dac1b0876c956f122455b4f4787ba0f7c7a2c05f04653d0e00a80be9e831b7410443fd8a260ff279fc4b31c9d3cf633f87090b3524a61ee83df12520d9c3f74f3b87b60f7479cc12905cd001638b85448007000c00282711c2a0b524c0c9b106ce260279bc3db07be3caa79ac90906be23f2799c3db07be09f2798c3a7129938261c685331c113cbe1ee83829e5b215442983a910bd3cae04b827a9e53144c02584029e4f144c2924f258b12045c2404f23823e052a115c3dd07be014c1154f218ab215ba2f2c5c10bc91fee00d8e950ff53c7e3198f1d83ee13ba77ec0d51df93ae62d38155094913060c485c90981068606b80d9003505b675c83e8814b02940b681a082b316ac0ac833c9e3705542d384a29e330b2c2c5832c9e2f090c63a474b876a1d2a788cb391a16091c6324f0d9c22006c16c834e9e130b6c1ce4e4d812e3932783c09701893c161b381530b520cf2093c5a70b6d048e093812303c93c0e007801501893bc631385bf099e3bc277fc3db02fa079277ac4df09dd3bb60be839e9dcb183c70640e78ac6039c2364e7f8512295a734cc6717460a246684e55812e09fa725c17d1a8139060b884cd1cd138963398f069bef07a4328866d1ca91a960ac85ab03a21a9419d4daf9e1203d24bbc0490441258e2b1896292e7185c73e84c085bf047416f49718d4e18324b5ce950591258e07382c892b705f40db49539bda39dc20b46358c6a05aa4a5c18303c91d2e0b785c10e96068231ac65f0c69249e01c8e2491eb19bc2f147fb84ea0b1a3d2c6b70d6112b611182c5058618740f08350882f039c725416782ce12b420b857183ea3bd220bc4ad02ce25cc3fd85710f4a07cc20b895b01ba3b0427789770c2611b44a9840d077e3bb472e45718ae225ca3fdc973095a059c2b887a503e6105c4ad80dd09de184c236840d12c6397405c896b0b96153c29f84d51b5d105e2378416895b059c3fd87a5124e12b44b5895303e60efc1d488f5129602e473a83db02fa04040da80d71c8204741ce8df70c321d56209857c895b1fec3d281670eaa) (q (ReplayFast.packedGroup 6 0x29f60f980d903c929ee24d84a118a5087e28a821e945b044411d8237158d033e0678a2c94f303740f24a7783de05a253ace6b04b2292e2828578948f027c25c842c947f025c1404a3b83ee040a51bc58305a5289e15180c0944b00b47178206943b1bc43994a15860a081a36bc6d70d0128460108a749417091c1034803805e3a4c3638107021a0b4c782880293ff091c50546d98c8e1b624f6c1fd1ea119860b4866107c91cde0248736828b04740a249eb822e0b5222fc45f01a5147628e84f693d314540248241043d27861f8849507ed277608e82e4932f065442b40d3809a145c20040d181a2034c1ea49938e6a16e24bfc041029525ee09e82b99d3a167a06ac0d505711c661f487190d7d214608e8e70859b160c0868e930d8e1b4436681070cba0b32405c311040d1c7626d8475015207a431283c11dd61c72404c5c903120e7a220c4411e0120165f382d48e73048c24440ff83a603fa08ac04d043d02061f8811501020f5233bc17f09890cf64b8833c8c93172c71e45d58a26012c2004587861e28440ca872f0cb638ca2c2c51512ed107e30b861107a3168c2f943cd806208221e5c02900462c4210dc11705e60b5410d8208867300e40a6811380320312067ca23019e0ba41768112819f289c19b80cf0062082433c81071c2e04445128333046e0ce416985891cfa28da19cc111000e088428a84fb14750cde1918f2e859f12cc74242cd8e120ad616a86c5076a167a159c62b07ca29dc2db426f80320302127c583040e0b4c10dc1070cf1086600c828282ef07ac38e409180660312045ca8914ae02240ec81df012228b45118a15036a00c417980cf041219e4340867f0cfa196c38b8177064e0cb40458501147d022e083868b13ba022c21d824e82ef0444428833302273cbc51240cf850a0a1c7998a1c8123295c04480911519022e35a8355021a04441e8838d0a66033c16a82cf04de09c42ea85cf0b0a0cdc15a82b3011619dc39c81d103ce044a067c10d02220f441c6853304de09c416a83cd079e0b3c2a282b50566022c2c285870c5a064c19b87528123291c193832d150a162c04880cf1491002600482d482270e3435a83cb03de189c1f486c10d7207443398113011616fc0bb40cf80620ba4067867b0c7219fc35a86810cb619e4083868b0b160d5408883db07a2043424b849d04360a1c1c682cf1cda0b5419b833909ea13cc137827104320acc04582cd083e13ec32485d50e7204d41e581ef07d21af4360873503a216dc29289ec8e730ba41ed813b07822012324c2e9079e04d4405441f86aa0ba42e583cf088e04d40c989e910110b362808afd15da3cfc57a421b93fe086a10ec43b1525086e24e849714fa29fc2808f3f150210ec53d40cf84120a1414380ce81230ba40188a49149602441048285019f3cdc5394091821a0ba41f5811103f60f441ee83df0cf21a0432d813f032606440cc8739074e25fc4978337059a087410d84f707aa107c06789ff012227843244739820e0d54174811103f60f6c1e883dd07be25ec496898905aa0cdc19c821b078216242c383d51332033c4cb862b0b6e1ce435b81d1095e27ac26e8992949704341aa82e9006204441ed83dd050e0e34104897b13121a0419c865b027e064c5378996948f0f6c53c8a8314960bcc4a3838d148d2a0e01883db0616251c4a783a51e8129e653c8a4b09422afc24e8ab90b4a17bc55e8447156929e653c8a47092e128424e8a83152210ec5584ab3875223ba541c9ff0a022a0a558c9ff15012a464ff8a7d14fe3cfc53d4a4793fe291a53cc2f3071a0f6c1ee893f02220ccc7978a8694ef1b0c39d467185aa1a843384a71820e1aca537c62b0b6e1cec36183e8901304441ed83d1066e07443608805101229ae31583e892833a8c2cf485187b60f7449f8941074e214231fc63f0da129960b287d294a313cc16940898112294452b4a5b87aa1952528ca51151a111c54c42e187b60f7418d82e094a314145544a35853e3cda16fc3db07ba0c6416f4a3182ca200a503c0150181278e0098019017d022657c8a4901122a3479d89e3092e2a724f1c111006208dc1828a6e81132a3457c8a07011112c612e83dd070d02265248a2109620c4404444b187b60f745568a87062e0b82044c0311e7612c41048a9d13c60222258c2851e6e29cc1438a888113160424c810f07e204440fd83d10cf21a0433f86e90cb61c2424084831c6604f42ce859f0b4e05542df84d302e2079c31185b91c5a1ce402486b703a20f5404484b0942312642c08e34940f2be45034a098b661672503ca49151a281c01881110476081c79d8a091539281e1ed83dd05d20b824ffc3db07be280a4f8c5130096148c03584730801279e2b68522925301ac69b852280070e3400147038e1a148a127ca1d13fe28d2115c5130a45044653883dd07be1c0c088822d049e09541158929151a279c018802513e9279e1ee83df045a093c52b89e705d20bfc1768a071561279e1ee83df0466005c022800f045a08d412a82070d0219144fd806b028e279c0d98aa1088a2a624f3cf4f144124a611583dd07be08b41298233002e093c49483db07ba0b9a494c3dd064e1fca371c307040d1a9e01886dd04091a460128e931cb201aa331c3070c1b00c453745af85060a9a115c3dd07be08b41298a868223) (ReplayFast.packedGroup 6 0xcbc6c1c33f065935f65ad8431088e2d9a665c4311995326e64d843b19292d2e6af84a1184d2c9659284a1092e363a592cd83093235f2590c5810b062d2a58fcfb9163e2c8424a8b249f733ee4250849716dd3ee65b1849916b93eae24b8c9e9c3308e47d54cbd9c322d1465e8b269c333ee470c8c5a9f73091c11c8cb49f6f2d141228b269f6b3a1c24c84a11a513ece06e81f70209044e0098112997b091c11d8b2c96ab16042cf4b2f997a2d54594823b165d32f665e8c870482317265ec239048e32f27d8cc8d17fe12646494faf9a920a2c66b4fad831235027c2ccdb1a3a0a1c63a4c6d886231b26cfc61f1eb20cb41978f85070e0b5c1a08d9e9f3f0e9c7cf49879c9e261a675c28919d53eae0248e449f530afc13f4e45804639141034fa7805e12847524f95805a2c7a107cf95041e3b1a7d0cc6f052e2eaa66eccdd1f413e962d1850c9f2b3b447ca4de9886a111c6924cdd9bd233741438c769f4733441488d1e9bd70a346f58cdc9f43334468f828b18cd100e20187e49f3f05bc0bb47e388061f8c3f54f9d83de0de47cd4c4d989a12546214f9b8c5a0fa2107ced1041d3e6669c8d27087235127bbc10d049d15be316856e841f3e542b9855f0c3e083c03d8eb11eca29f4610c5030ead083e7ca854b0ae601ec7bb8f650202083c06281f71ef91d0e3a18c209f2f04740a34f958aca3e4e0fb8f709eef098c133810106fe3dda6eac1e71ba9367e0c581e4933f3d641974887910e11142198d92910f367c2188d9690d3221c1d483c110d1221e44383a7133d361621e8d849def01341104ebd89b23af2355c6ab1ded3e461d683af10e53e3e01980be9f1b025c1544d6184ce0d14131477b83de079c3bd4c319862358417c8c7e9613140c20a47ab93c62c223d4c41304bd17c626e85f08ed71dac3d487b306e61db23d4c36b06da1dd23b5c1670f320de43b4435f86be1dac1bc83670f510d7e3d9877506be1eaa7c5c1d309dd3d0e0078f4293d7160c4f54f899ec60d4a7c3c14103693e1630f8ee582423b927c1c1f701ba040a1a7c34f04a20d4a738ce170b09261e06e84689023012c0118e46900320041b088109303261c4c049938c56264a0aec15d1e1926ce7388950931b005400782271c220182437c9b310de0ed44c64f8187460ee41dd886a9ecb07547b2466182aa19827bfc20d0a193df630f8f7b812a024c0f247e1812a1f827bcc1a701893ac60e98eb09eef3c0c1194f75807203147b9c019028d3d8e0ea8f629ed30de47b446ab8d5617927b8c0dd00f604127b7c6f90d813b2e00a80e31d953db609a88a69ed704cc1dc8e9d83ce3a741f24f69826a07bc1e084d90e363a7635e86c10cbe19b474e4f6786d6059a538ca71079d23b630c86130be92106420883f074e23b2420c3b9074621027b2c1e102093d8e0f081028daf1cc436b8f28833f13640cf4f6182fa3d7e16b839c9ebb01ec1324e9d9d3a05a27adc0231c8a1cc27acc61f1eaf046c0a34f5586d619827a9c3c7108519860f786608d2f04dc2cb86969e6b0c842f9466182660ee433047e78072051a201c4031e691f860d580c48c0b18143f087e702721f222dcc5a70b713d4607481e48b2b165c2ca88d88cdf026c13f45e3826e20d20cfc5e30cde067a7a7c59902cd3d26007801503e603127a3cef504c53d0603183f9082916ae39a870b0b2a16aa790cf2106f20db43f04f218fca0dcc4774f178a5215e2757cec51d5d2c1609a81a28d2f1a5c2db49718032005c07446d992e21b6442d4971826604d44b046d9826e21da302c605160a20fa302c133026a23c22f0c6d900d516ae2f086050b6d05661eb85ab12e20562782c2d706593c0623d84a2930f0de41af89869df70b5c6a0433b82a60cea25ec4c3097a060c2444ef59d3210525f3c04b17ce08aa775c11b02bd0e5630f861d06a60e540f24ee78b520d9c2dc4ee5824a079274fc1890302122a0dfc031040d0016002867c822b145c08a41a583d60f0438d41a3834606fc0d243d18c32184c1e84e9d838a067a72bce991cae0b0a738c81106e626c272cc37b102138f60f78ee69c730264060403784ae00da71ac05f045d382606f8e088d0b14544f486850a45264e0f789929c5f311453d8c588ea716a40a987529c5b110c23047e386c21f8a629c1f70d36314a595c0211655264e1f289930d7938ae29f88f69c13025c1614cc78a2a148a629c10501ba15925f3cd3700d502f600c80bc960b04dc4224903909a0e9c4814b038a7e2272580cab315fb2bf41dd83a312052bf647f83af12152be606d81f302092bd604b80c094b7296c09f4aed873e3bb40c280c4956723dc55988ec95d300cc06048e79132150c4734ae78b06043416a4ae191920f244184a37821a28da565c7330b6d2b2615f827c958f0fac71c421b8b12086a29bc3ef0a6d1a9627386a4958b186477240cf8112033a127c2fb049d0aee2ac82ba942b00b450a4ac387b23d22560c28f1c112a060f88efa82bb0574540473180461cc22c2c2410b090f2e01883ca957f07d477a472383d61c8a0dcc1f503710fde1f583f68e0307e43804abd8546395255cc0dd0ea12ade0e981dd02052ad62898515198d2ac601e8ea8829b046c0a64a93806a052a19dc5a906752a4626f85709507025c04982c680b301640f24a81844e0d4253fc2491e2d)))) (q (q (ReplayFast.packedGroup 6 0x1404283805493a3007452a84470a0e293a4d7c1890b920e7243fcaf7092e2b62412c01d09ca139c4e88825157e21fc26b8135135e13742778a5303a639f40a749af89ce21fc412858b0c12072c0e1860313b213641e089ae91eb0f0426c45758a0213ec2ba46eb8dc62b6405f86d58892290202ac6d500aa2b52373c9e5088e27ba371caf715b2125c2248a550072290226cc4d911ea3af236ac44508962b6233ec4470ada2b5a31dc01d0a02141c31d8aef08622b6231dc435088e2b4a0c1c183003513f60c48ee089e317142fa447f82361f9a04fc09f085911de0088f7287ff399c20343fd8612282200ec01d0a162abc1ff86d514b213f431d86e3086a091c1fe8a0b0e62397c1888285159a2ac40d98a4c87fb18ec2b6843509fa00f427486790d0219f433d86370dd21b9c38b863907fa11dc293852301d613c423f840915b911fe04c8f3f01820a142a28fab0b2611fc56846e388962a8a36ac01d082227f231dc5031555005e00b814689fb140c2858aab089e286c27e830d145113f620889f30046091c10386790c6e0ff42048a3287ff007427e8aa6808b0914371401d951e00740224055888e2bfa022c445154500762248a1707fe2abc50f8a39092a18ec23f801d004a00bc37586d507fa111c21880550a0a295457289ef141a2bbc0d98045147901564ef89f7148a29845318055036628f604c8bdf003604647e24a39942e287c51c850514ce3cfc2188a629473131c22384311f8d287e50d8505088e290250bcaaf089210c4018863b152a28f451c8a2909660c347428f89142e287c2508287079928f6018863b1e7e2a7a1ffca3d155d011627484e7008a01541ff8ae48c77125431d4a3d94da126c24a8447089210c451e4a6d88921114223843114da28f431dce930c7611fa51ecfc709f228f457d8aeb1e7e2bca7e3caff14822bbc79f8af688ff1394273858108fd29b60188aa709f213fc5364fc58066393c23280990972079407e80be9f87026400d446b8126026423543fd89d2139c1fe4a15848a28527dfc6830e613ed62c482d29c8f008c06280bf050a03ac723441d8a2a0124363841d1c2e25da7d5c5d90a8938363198e0c9f1302842164f4f8c66157c27781d708d909be009826e9c4f37bc11940df8ac2389c06f82c49c3b164c7a74c8d8922323264ec4951939381e70e822a81bf037c1404ac38b7e132c2ef43e7877e0f9a35cc14102863a522adc39d0256172424244ab84160cba0b6c223095a0a8413040f783e205b407b43d98c6615f210ac1550b4e18ac1f486bd0cbe1bd439a8a771e3612642db4071807e0852037c55b07b2139435e86c10d721bd456186730956128a000c071000201ba6cfc6c50b060ae22cccd9f1c0e091411f8c5a87c7155c1f145958b2a16626f1c48f0936378a7c1c01b1d2a014c164459982ce235c2cc88e89c070ebc1dd89889b6307c41f349478b32132c6d849059a4e351424e8c1e920324144a388f1074624024a3c3b7074a251a482c9051c06253a62ccc591ba13d667df8d2b1ab212846114d9f9a16367c6324f098c32183c2bb4efd94060aa2767cdf31a2d1a6630c860f0af5035606a8efd0dca1a621f1c62d1d9e0f8a417c3a9105d065e0cb819b18313a8e05089f91e12006a74dc83111920ed445b48858752221273ac4a10799161e01385868ef707b43bd48518632214219dc3670675282e0118a0a8ce307fc3384e07996a08dc63a4d9f847632a25f0c37506ee20725b2cb6517c2111c227843517a12f065e08d9f088e113c5dc4d9f977a11546bd4bc19b1a36042248bc099d73434682844719fd083e2d186190c2617cc10785ef0c263c72107c505041d267e68288fb99fe11245d0420f841e267c1978329023a23ec03b8147034239d24cfc5470b4623ec2828077041e33ac0fb8ec11b3e036c4cf4e0588a611145de4ceb8a0a083c476832f03663dd2641c5b31a95083e641820f11f6328e20985789907151c1074433888a10cc6924c539c0a320c70382891765083e47d820f18a610442098fa497eb328c6758bf497c32f8421b84491b712f865ed843117c1398e63783cd1a4d367e7c18564978f2f1c24a8bce986f12645ea420f91f601cc74d820f0c3a07dc1c38c371b3e0c4c7c44d9f91f63a6c03b840d03ee184c76084ef09ba17bc10783871cc6187c2b280dd08d23d646cf809f065a0d0453c4e87925a24bc1d3884e971f2e442188b8e98b3378c24b8c58986f398c1174c07986e2e2a601cc031f56301a601c4950942300a2d0c02f09423a8c2d047439f6a1d0c7434f7d9efa34727e0c44d08a6349a7dfcfbf1852126c60d4fbf893e12746984f7d98ce08ec6554e9b91f6083c28280fd01f600cc30984ef1d8213741c385ef1eb2367c19683411ef912f625e842b0032122474d4fbd83ee397247dc8fb020115be2b78f9a9c8b2ce4685824119512c560258e4496172c5411f8b0a9e6b223c44d83611115360e44787cf06f2226a641ce050516381a629c6190c263cd2392cd5b168e091c63b456f8e4a15ba61bcc81087a320a36ec49b091e2dba1e6c3cd00621b7261acd83070d23ee62988fb0a960f42619cc33186e125461a48fb98a63ef478b436586ee0d9447d4b2d84862cb27decc531d623d947de85030ae6157c3ab4fbd8c3e3eee53e8f029f730cbc7cb83289b1f) (q (ReplayFast.packedGroup 6 0xc424a894088af115c6974aa78abe3b7a551ccf31a960bec637487b8a7e15ba02ecc29182a0bec5fd405980ba01622e4c0a91bed06260c4887a898306242e484c113060e7254fc0a104fd298e7b082d71c22298a513c0e50035163e04b8a268803163c2004483821e120a04ac0951ef113f65ef84fc93bf11ec4ef47b98f72318a338c10d0b0619c2534c11114d208fc52e4a9b8c3215f2459c6271165203e1e0880e883b08f420e46618c5619821d0c18107412a560f88f9a8aeb056c2ba401d803a2a6a3a9c3d70ea52a4e0188ac6951f0fcc6be466186f219824c9c379132514de1b58f6a89cf091c7ad415989ce05620fec1fd0a6d1a961eb86a494eb091c58a4a6d87463e420bcc1791f0d299e20b8e5694c7185c1a9471b8e36316c632823d164d29867d78c6e8c6b055431a4a5997360a1c5c44a5580d203c2325c6310c9517a600e8ace84371624001821a8b8308e459d40f7819a03da0bac5c1099e10640ba45e78bd217f42f343a185ba0e822dbc5a902a6197c351873502d20cec2db812d1e3109562b1842a846309541184a539caa0e62527c0dd020929360d980991db129160eb81dd036d10ce7cc84331a7610c46954a4196422d3c2c48b6e832f065c7484a3d876a255251cca3907760ee443c4a3992ca0f0442b47198c5a1c623b7c47508de1dba396ced303ba1cb2390cc6f1576349a38dc7210e35097e105825e838b11ec25181c51c9128ce2d483610b6d28a62e38a1f8c6217ca50ec6170be9286e107857a82ef05c426883bd02ed28660f78f9a942f2f5c5f5849517e528361b7837b02cd27f621e8da08c0311d430049d7871a0b5470a8e6c902b05f41cc46ab93ae1aaa1a6c2d7069a0d2c30b881493ef125435345178a2e3bda079c0ab01e527ce2b08e0c93df36ac6d6848f1b31076e0ed81d5036d27960bc8141036d277e2d383791e3628742db49d98e82258a4ebc3c110491aae4128f811e6117b62f685eb0c4112ee1da86aa831712ec0c549d385ae0e22459c3a90bc90d661b58359116527467bd8f50933b0dcc4514885857a3c2c14047cd8db21f3409c87f890df05ec0f981e5020602bc708486790de221443383c1133922161d38884939f273c6488431192d273e22384351911271e4b1842a938b258c71049c1878e26424dec639198d26ee06e80d7085526de0a080be936302cc23b49ad9f1a0aba4d2c29f1ca906460c8810b027d2686308861d0af900261c6800904e1262e2af840692cf0a8c51f42d18b4e05542398557019a118416884a285a7160c17882d291eb37ac739471f8e3e31dc1498bb2896f12dc2164881896e109a093c1270d0121fe31b85d490fb21f417c830b1ac921f661e82f3185d1656174859490f717247af460183d202a43004875874e3aea413c76900f61f42412cf2d1f023e444314823946a022a0bbc0ad02ed20866678ced071a33f20e0c1f3036d03e64c0882881e703cc0e080f890330f5c0a9863c902b076c1ce480f8c4e05c426981768fc7142c20a47b985fa31e23bfca7502011d16056854305391c8611b823916711c6e5968ca88dd712d424246e7964a30ca371cd31176a11246a546d5822e3ed234bc6970daa349c21e8d388dab10dc2248d248d2f2eac5d2867d88622ea231dc63b1c62325231dc4370892322210ac1ef0429033e0678a188c173bac0f246098c122ee45de8431177518263048d7b086e35e2304c4491b09100e3f184028c070ddc72c45df90520dd44d845ab87be18cc2b086208aeb0b641a544e58c320e7226cc11b1525065e0cb8b7903322e8a169c515066608fc292870d1c2e041c110800705a5020e0fe808307a912f6313836d0e361af42d586ba884b043c24c81cf8b02120a0bfc17f03ea137c0db41cb899a39047668720838717fc2fe847b094612bc02ac6ff0de50076274801d00aa139427389ba803b109402a801d157e05fc30784c317be06e200ec42500aa00742e284bc803b015400e858b0c1213a40e581c30c06139c0e7442580aa00742c5860909d2072c0e1860309ce137c26e81cf937a21d44db881511ea26820c3c4dd029d060e0c38182833f00cc7e1405580aa007427589d880ab067c2638055003a162c305860909ca180c27389c109ba271c0e789c30a7e177c3a38735103227142db837913490f462058744839f073c00e419f9e3a01540cf84e70f71067e02a801d09ce11d40e789c280ab007427284e7033e3b0402a887b09ba3c743bf847510fa073e2af857480ab00744ec8055033e3b0400e84e509ce13742f783d112ce04e40a489d080ab067c41281cf00aa1374212405589de075c236840900a9109627284e7135a0de44104055803a140402a41cf833e0074280864b033e007428484fb0a0e14047d288250c1613940e181cf0c06139c4b386971041067e00e84e509ce141c28084fb0e9a067c55f89d3139e14fc31d8ad91c9e1b520cfc01d0a0213ec3a684e7033e220443e853f1555067e4f289df003a140427d874d0a0e2094273819f13ae209c31d86e70cfa04d421284b30dd61b8c4e884ed01ba3d5a0cfc01d0a02141c2d2858b0c12072c0e1860309ce18ec25984b9096e067c7b4813509b227441da831d073a262a0cfc6090396070c30184e7101e208c1e0853f10fe067a4f2c82509ca139c4e989ad1ed220824efc01d13b3) (ReplayFast.packedGroup 6 0x17da092cc670b8232aa06bcdef045d01de03b8235024a04042628561156229f403b81251eca035c262c62f0a8e15ea092c9f3046a01dc0928ec5041e104c1c489f4824b18bc3aa40779c1a158403b81011eca29f411a8ab101af187411a8cc10a5232f203bce0d0abe158430c861d14fa08d4762807300ee3c7c0fb841313ea049406b8388824b01dc03980fb17be049408984e30fc2131206bcf6302060d4c06b82d90035240e481890a962b02bc05a801a95db10d45ac4ab988260f62488cdf519fa2c5460c486b90d6244253ec235070e27cc116852913eb15e4282859892433dbc1f448fd9c6a105241fc3c1107d22be0a0814300352136315862712410ee61dd83b9109922166d28bc508aa3652435c7eb026a212a1b2c447089e2f0a11bc11110d608f411b89f486bb0d94484835d11f921ae0888a01047229723f2c88f11361f3c1bc881286ef0ddc48483750fd50dde1bb837b0fc9204e447889b0f9e225410a88928cfb0014104423198c61414118445f88be3472118cb8f046213e46314231846219f46318c35050a2a6c7588813157a28fc7478af9110a0e7420a87411ca20b5c280886b0b3a2b82435cc671a2233f44578d20902708c45968f651d622a6c6318c350ace03ac7298f85073e117c43581f314fa293c610445f98ce2cec5f980231c6a21f4655423188be19f407e8c63050a2af41188e8e88bf19f4729881308be01cc33e89a1153603ec07e803315da0494208840d15722f7c6674aed850a2bb4435445f9f0a394c33e88130cfa345c2b38cab1efa1454291870d0c6e103455c8d1317be117c68a467d8cfa04025c7c54718c519f64c08c63051a140c2068ab91c4219f25a9cc8516a6091c6d64b8d872e09f242fca5910aa0efc42f485387622152092c0af016a04920c1c3a5077a214a067c0cf011504961ee8e11003607940928352813f060c04f463b8c762e3c5c648df865a3a9c17340ff81fe36d472e8bba919318ac7cf459d8b3a3c423efc8e90fbe232446c88df141b0de410a4813986a0a1455847f5802a101a1b8c0dd080d0da650687f506d20dc440947f58fea059a262c489098922be18381670fea22bc70e86628feb0dec1bb87f4971f18ec5c74bbf9c0a362c2248bbe999f30d41b18387199d349672d8b3c999f3414666cd03199710c467f4c6398c615e2664c02110f933061a8835306260e224e9c35113a60d4a64bc28b052e2e7a648c02319213256708838690fb090443e4c91848e2f9a631c40b18c532266668ccb1989318e55c840f09fe2bbc7108cdc98c3378436a4c41998210ec664487398de345c14a8d4890d731044358863076621ca62fc28f173931565c9829118c11f563e887d506da1f72457c8af0fbe0dcc4744c519a3a2cec1208caa989b333c686828f19f931265d08d0d053233f247ac8f51f4639ca5f9cc671a3a2cec1238bf290d70e941df886a986b30d42828ec698830ef41e483b1132130f6539828f155130d676385031f2601ec2968f46986730641888d20985f3a641314bf398ce347459d8d1300462f9a118c2311ca92b7e1e48ade97df345c68884311a2929661db83c3078a21ca146ce6914b20a4c1468c5e95e70a147998af28e3f1c7c6338ba3052e347a50dc62f14352bce5398e7f144119f657984490cf92fae0398ed4812b00e404a4bbd9ef603120afc01502bd2eee02c8406975318bc107857c9537183c54d46d98db21f3440d4a058a0a099a171ca0505c52e6e24e8a7e970f29fc2508dcc94cf299c20a4b8180762bd25b8c49709422fba5b5cb7d170e12545c04b4f8942127c6e5415f8032057a596c1d903c60412590c09b01d10ae615c813e950705040d042d38b660b4a13dc09714a609ea443c88716423652442c03d0ac22a0c4424967836206ac0f2488581822be406242318ac22a0c0198f8307be259c44281811c220484118839d0c1e15f2592cc3507112b8657083bd077e20f2590c8871b4610e46ce4ac584a23b12494c3b3077e22da43ec0490a2a24a23dccac5073d1de67bd80c08ec7047400d45dd8bae1774690413990fa1ee209bcb21026e1da409c8762826f04d409b877896431dc43ce81330ef92c56182830918f12bfe1828c6e95f73e846a4498198de2eac1498d16900304840af40f99302200407c487d862221f2405c02d10152bde185830d18510bb61768cfd0616305a176c2ff05da33ba579cba51a4e10dc6924aef96d62bae6f48d3f086234ba572c15b02552b7e1de895495bb20242464ad9848e1832240c581090128461248a1095af2b5c3884a3785fa28da362c4a116e21b12555c0190295053601a814c94ff29fc5558c5109363102555c48f0922312253fcc4d18a91ca61888e7482bb0dfc0ae459d94fe3eda0c7c7290b39042e085818f027d207e2c08aaa900f203440f83a9100d2b5e01886cf1d251dd60118f4a8edb1dd41bb876c8e531c3c39443fd8b060ccc51b8e1b07f92b5614f8e6a95a716044f64ad182e61a92015c02b1d251f4e00c828086af1f4c1ab87d4959f10741fb4145806a0512566c2fd15bd086e1c6821a94d30bf46cf4a2d801e281a3a3c4dd1e391ade5168a68838b1d2435b87470dea07121f1c46f07c51d3e008874e958f00cc42e4ab19d5e3d241174aaf8b061764299859f0e4e1a2c08380088903043c24b84809557))) (q (ReplayFast.packedGroup 6 0xf34632850519d5217676e80b100663c3416c85750c3a0c9c762829f1d6d1e960278103092602c407d80fd00e600cc1c383dd192a3b744a587a510ba2bba4c3cf8915dd1e961c38103009e124c0398edd05b21e9242ec429081a261a249c04f00e6124c42e89d30206044c0cf8aee93a71414502485d809e01cc249810301fa0e1c1ee81030066044c5de819f06822bbc3d2c5050a020cb2249c10301f603f401980af09260d4400d817b03ca04841958509064d124e1c383dd10dd0d461ee8363150d014601981a7035a2172027c103006601f402781f51e85013e081803300fa013c029805109260d441b18103006601f402780510e9e2a1c67f81e51a0a10c405f8dff1a050d461ee835103ca184427781ab1e85124e081803300fa0e1c7a18103006601f4027805107ba07944498dff08650dbe3d28102846308c453f849f09250d661b7835892b33be4102445792b22e9422b8d2a92b325642288453176525666ab8455175d22ae63386a71a21040e08183691156040c1c48d0491571044455810306d223ea0c3ce2f030e274a455c103071122967ac84b30e851e8e455846f11491e6e3d1847508de1e6a3d1c7a308e225624ecc30f18f1254e57f8c1e827304e463a47d59a4e31bc6a58729183d0da61b487d512a626761bc8f6692a72674463488d9866319a13fcc1f0622352a09ccc250622357202ec13900b9065e5278a9e8207104408141879c5e29ec24e8de4820720bc282882f0206065c34b4103830e1d3c0818697133e10b413f85af03120d8a13fc74f0d2e10ac20680e6830f1d3c081888d0a9e1a5c4cf842b085a061c13f828d06ed061e0c3895305ae3eb24e3c9c71495223e4d78f88830f27640734103830e040a0cbc9bb1475061e282882e82070e1c081840d0d2e0a9c7108f890142223a081c187070e2234209840d156e20bc34b854f1376083c77d810308da39dc0f9842b051a11dc41785010a9e0f7419683430bda065a0c3c3870e9e061c2068697085610b4447c0e7111d061e0c3882e911712dc310418792161d3c446854f0c621a5c244842d09ba3e2c0c34197832e222c7e08bb08c0712546a1435d86ba3cd22efc5df0fb627d446245df8c06177a52ccd0d1a0a15b46854a4f81ce3882525cf89135e27e251ecd21183228ce2508d10943712243a14a079172230c1d488d890f3230c46c83c1106921b667f8c17092e341a094c1291e7209dc00d486590ca21e41d4886c940b140419749f586f223924e9cdd1093e3722424c2d7073a185c4e9482b9a4e33cc6a586c5183d065e0dd81971092212c28f882a93bf0cb44e0c9830e85242e0098e809213189c07b4775848e1dd21fec30907f922fe17b8aae838b132c0e248418a8238aa0c1c18310810ee652c83b883070edc0c146c5805e1b12085c027021522f63158a328e8b0f243a248b7894229a2459c29f17011d1e3188746916300c4749455b80f201d400d41818302156a0e5c3ad03951a161208684912f305c67f8c650e52343a44acded1c69223644680770e9e2ba420880770e9e2ae42af842b0d2d224e0d881ab158d223e0c485ae911b152465147b386f61eca445c6e3184634ac3948c728f4b00cc503807c86ef0ddc6c1409f813e3a8a2fbc7a50bed22266988c690622306a426cda71b2a128461d407780ee14a42a48578907f11446a2444d889a11145e1449389262e6c6e3482f905e2ecc7458baa905f20bc69384551a9120be22784491a5d1e963d28445089636023f5c8d711860de43ec43c793560f1c43647cf86e626a21b5c36d06d620723d2cd8d1af611446c54677977e19dc2268bb88eff10ec6c345f79b2235fc2238d8a88b717dc22d4361916e22c41b088bc8cef2efc6bf45f79d360f041d388be88b720f441788308347116c0d145c1947a251225eca6d1381117e22f8b1308762c5a22fc455087a2d9a1d7c09d050508c66e68b871b8229fa0bac123091501de294807682a33c843f58f67121101de03b85470af101de4f985290af205d403b807b140901de03b8151156204020a8cec500ef05d47ae80770462223c3e7889b109a08c40ba8077111e0de40f789a10ace03ac65483e91a161af432f815106a20ebc445415182a23c3c7b243af86f207bc0a9816b199205a21c8c50504c105d60ba81f713e63abc12882531d8e3dc42818ef482eb05d42968390874323dc41f88ee827304b409c439187120e442a38a1a872301dc118839106fe227444d86230f9e223c3198893112a164c7b489df10562afc44b439182ea14b41c34175897a05d45d485f7071105d62e084bd02ea0e841c884bd149601dc118889d0b8205d41d0888910560f1c747856701d6117a1d0c07704620dfc44d888f0f9e22744158f69112505d62e084bd116605d41c8c77f04c505d603b8231113a222403b823103e6293c4488e8f02023d942bc8a9b1342041405a8abd17be0d4c0d082cb074204a44468677075e225c0ba87a5072122ce25e85c103e604047b289a1020a02d41a9875585b206822fbca4b04c50ee61dc8f53121517060fb84bd149e041406c838704c615ee2858756897b15ec5d4807b07110eee1dd84bc8af715ec03d806300ee08c444d889d0c461f3c2bc853913420d5444781ef1e3e131c1f486bd0d76197c385816b116605444e9888c8af701ec1c344c58c5e) (q (ReplayFast.packedGroup 6 0x363c0c58a39054d062e10b811104e609d415f82bd0c421fdc0f2811b0315010e1118043070506ee15182bf0375010e280824b0a9a299c1118225054609cc13a82bf00860a142d68453037611361a8844d13b1114e10b811111160142021c2a30446114c19680431306124c276823088a70afc13a82a30b5a39f410b811100a2222c22989319a5234c42488d2a88a7114c4988449142d114e222849b08a62fa2445c4eb11150146028841494d30d44455473f9c421cfa527c263140b281420a47fb804a00bc58d41bb8ff606ea51dcc691a5a091c59e47fb8282050c3fd4493842e044415e822504ea124a51cc0390bf626c405f4a27865a1fbc3a145fb842e04442fd4a05940a38d2072c0e508d128761258e5093530f1c25e89a9046128161bf8f44931f088c131492192423ad46a249219f822e942228baa8c7f18fc2c241b583ba075c0da4825842e0442355cc6f1a8e091c59f42c79d2a0b1a2e0c0110296384408e8352805724842e08c8718ba320459485850c7e00aa2e0c3cb131d12f62e088250d5612f22e0c6ab0b82209246fc17911bd27f60708a26931f081435386791b3232ec7388b5092bb10b4233492197161a9c5e148698c222872394c92110d21ca4603492193fa2f3a3fbc1af035207923bdc1670fee25844ae894f0ef618a44908eb892db1e744b08475131d1ff64aa896d042a1ff23ccc7690f3208543cf401180222aaa4f7c427085606e423b49d389c620241a849ab9b7a376424a8ddc931f1e744a7892512c207c44c749239c220d4a464c9ab1192274a36ec9ef1246091c36e499996da26ac1238998889b1fd422684531b2927d67b78eb893b32d4c64286a71b2d26d66f189b4907b135c26a883c93a7323464949b59b8612446e849ab9942327464749999bca372424a8dde8dbb1b745ae849116c50e8e70189ab074626624d4c809091a3a7c1cc498f8ab215ba498cdd71bb612546dd4017801e005a494c48d10121cf2491cc811193126c2478c9e8c131e14054860890d32dec21e8c388fdf2b7479c4373924624c41b987ee90cf06b43bc481d836206ac4e847d398b23a34627849518890e5e1cb87d305cd20365b58b71186e2f723facbc3178a11145e447918732116a399c5430b3d02f65d18d1701de2cea009c0130179182641a88d711722324461434d9e2e15242948265069915d640e880d06da1fda1a6c0770a5218241bb87f50e661db4055836906c615d478b886715223b0424387df0a020d34494879090cf01dc294860906ee1fd4399876d01560da41b185751e2e151c570850109121e423facf170a0a182403b80c30ae206cc50283688c1314a431988670c1215f42af842b0fea1052433c5290c6601dc2be861f0abe10542038f4303ea219c2b8476d8eda21a24c4c9b10f2a05240d684ee8baf348468f85d71a35252e59f8c6f1a8e2b6469348658142271a3f5c7eb04551e560d98ed88f23252c5e38bc28ecf1e443ca83790ecd1dfe42180a90f211cce399876c869b0d8c1a683688e6702ac432443f9b521b546b14439887210fc228877e887336046c884391b1116d639985b492972f0c5e58b97159e2c3a3f5cfbf0e251ece05d80b31dc510fe6bf843f1af10dee3f58be1101a0dec4d4476d8eda0dd43d9494386522bc419745fb828217ea002c005040903a6074811a92172c0c44c48e7815a02ac3be4895887234fa33bc1b3018516666fa85990cee3482117c46d01cb0394117489398de2cfc1218d0490e3250c682486f8ada149a3bbc0ad01561dda434c7650f160de43c1486783560162432cb0b049208f45cc485d8c1a2c9a410cd2f1a220a645d247b59dca0b9a1acc8951d310d5e1ac83568e9f036c3374677860e319a30bcee505c916666fa8cfc8b13150447343858cee2efc6bd411988b6219c1c2851f023110de2248d9a823304644c783b513690f1e51c83c7129d0d461a8886513560ed44c4438588b6219c28f886886a321941e083a713310bb66018fb0847711bc23a87b4833708ec28a85931e95053631b80d28247364c6ca84371785040e0818bd703322df208cc86910e1040e0cd8195188501ce2b1840680a337b474c404f88261044027836902060d4407d80fd00e601441c28a8719fe046414280b9029a305c0178cfd1dba04240918ee510da341c6768e930b120bd436383cd020e319416a8ad510410466027836902060d4402883851a0a03ec07e8073006639ac632885d19fe00c4543818d02f62c540f281090232048c7728c1710da0bb47554351809e0da402883851a0a33fc0818033150e1d3c05f8893088a3422028c35107ba0cc4027810300a201cc07e80fb017205341c4836919fe305c0178cfd1dba048c772886d1a0e33b474982f518c10146027805106a10dbe68b830b18dd01f64ec8bfa80a3040c019807d00a61d3c708890b050a0f741c4836906963b8c67f82e50c2e3d0c081803300fa014c02888931dda305c6848ad5093a16643538c6486a30d44027836f00e6040c1b48d0501f60f74019886f10bb332c7548d0286a30e24027c85d009e01cc1a8894b06c6040c07e80fb150e046c0198b15028d252e1c3885d86a2040c02780fb01fa01cc01983dd10de3d5a3d2c02f1d55124e772801a86a3040c02780fb01fa01cc1748493050a1e941a88edd024621741b18cff10da) (ReplayFast.packedGroup 6 0x384a12fc5fb0166156412f42c99b7a32644d586a68477027c28282c9017a0b6c11d8599058a33f46878d090bb625d43d384751a090b1628181b3133d0aee2ad8344847714e42cc816706d21dac1a3823b058a11d431482bb0703085c1b9c7a904c10b16162816685b70dcc14282da86e724440b382850ed608ec23a85030fa90d1e1b4816d0fe50b2676080bc84e7103c20882668453159431040bd845202f4281809f050a0da40a48505112d02f6109854d045213e404f8539065e140c73e832f1f7200e47418329050a167415380bd059209cc22d8c7f1ae635dc4fb8d7485930d1c6878ba10fbe164c08c40bd86c61db416b845b017908a604f837302920e04152850b04520b243f9438186e6052404f8285068a10441c082c9112d0e0614287f3112d0dce04f820b09563ee401a834589f2099a17bccfd1a1e0bdc67642db8a06225a164c09f0a721dac1b4816d05920a861508c2906023482150c303061230620b6c4ad02da088c15087a88593059c11d862904aa1804162c37306f21fb212ac85506f21f2a11dc95106f21fe2114c22919fa343c1878c16845333f46878ba1182e33fc25089968433119c2348613068908561208c0881cb37b471a80e483bb077423a8471137d07763e2846f0f6d075e6fc801a837330241888c5a836b00847bb419f8822098a0bcc179004e00b45c84179980200a45bf414590b21f2c10a885482530c5475f412196922d0c2488b4082132cfc6378d330dae351a04fc5030055024e7be88aa805700ac21e812101260424562804f00f201d42b285050c2601ec27781d703ea11a421f809f054d0426015807b0242024c027825102f2158c12a861309de07d44f18440812704842828613005601ec027825100ea01e4049809f054e10fc55f8e4e813f042430c809f10ca02841418e65070504264b18254812700ac027807900ea08d42a681210a0a140430c807b087a0a1434b82a302521594234845317de0774049810913c60e7c3ca818d0faa08a41d183810e7e28946344129809e094403d828512c605e470489e30f2a1f54114823a824727f423641218056013c1288123058a095c153812902420e0c1a083dd0a9a0514280807900ea08d403d843d050a24a40cf817b03ea05fc059895d13a1067e4f183c68247048401583830a9a013c09481450a0201e403a825104ae0a141518e6503720b9400c85af02460b220a2c07900ea095c7058145023a27742ad8e6501660a9a094c54d02421404015804f04ae04a402e825100f610f4142853906aa067c3ea896d0e863d6457184670f35067e1428963058a0b243968e210546048e0da84bd0e52048a094c1210056013c03c825700f610f41c18129033e0a9c3d580b31c220d3c3088988833f013c03a825100f621942338b2107060f740a481f509b104a6015804f04a21fda090c5010056013c1bf825104ae1534371832d0252086451382850056013c11a8257115615341bf8219054e028c045807500f610f409082db0ab6067c05989d308650486173835102421b741a8846702fe393a10cc48b04320b9a094c32d00f201d411a8285058a0b24151848b025206d43a18a688dc700ac027825104ae01ec37187990d2d1fde4b182c51c420a8c34b4799854e1e64050811d0ab51e6643282a68ef7125c638473f983610c460e4275892e349a0bcc0790ab609d40bc42558e7e0952371c9b10ab11b765ef881d0865156603c89b70ab5122e13b82db0ab511962c182fb1e7a080a229c9fd033e11a2226c2db070510fe4f1819e885b1a5c49084dd085901ee03d804e887b103401543f58c623c72015c4f900550f2e3cc879c878f01443a183c687030a143538c6c868f227c46a88350f0a230c2ac847503d215ba1a2c1d709dd0b0e6a58d27103e350a11dc23b0f7a11c44dc42259a2e352c1868c6e837327144fc419b9c4e098a0bcce950585050e6578d4704822cfa08cc83b01521e2a015c501005502ee1ee8380805700ac021c1f717d610541b881048057010c01582a504c615341c48cbd04c60a1408c80b3017605e40a18a63070d05e60fa88ab00a208a44f2414385d21f7c50384d5045234ac6aa8c731ab232cc1fa819a823332f4131828513c6014422d83870fce3c12028c8ab1a42344424a84891a3100ae08c83890a0a0464015854d00860a9c0dd82a7197a014413b838705ae06244e384e3088101464fc80508057153408c80430a0a0e24153827512c63884139822503ea06e40bc848b028632f414288df06621d0c503802a82870c540a1896b0c3a0e1c64a8352844b32f4028c45b00a10466021850504c501465d18d11087a3452021c501008623f402881f71ee23bd2028c0430a9a14e40288119044a0a8c05d80b303ea092c11a821702220a141aa83831bf6089c1a2881502f627440f2841508ca0d1c45583a312d90d1e21982298f2a137c2428742844b046412582a7037706e40c5cf890d2d0466028824b008615341aa81191bf6052402e853913c6286c4b6411986aa37ec0a4805d02ce10541fc877b0ffa38743714051940a010e28085050086105c1538bdf00a1010e021838905d20e1c6c78229067e0cc40c5854d050a0a8c13981bb089a39f446483cb041219e40838119087e1b7441e411988b604644da89988317010c27584ed0d360e1c1c48347068a))))) (q (q (q (ReplayFast.packedGroup 6 0x26e08080b1054a3ac401d8077030a026c0e041859eca117a058c50b1eca3ac4058820b020200ec0c281f314f205fc2148aee830b3aa45774183830606141d682548163040412582351d6202c42fc81c10582142c21742c19d6207042fc80eb053e142c160844081633d94080824b046a02c41dc850b085e259c4dd8aee885f08d4172842e877303ac05c829f09c6142c40484bd1a2230641dc84a11a4102c67b28101007602c4760845f83ee2ef2217c07708be21346f987cd183102c67b28eb1020202c428581f709ba29e42178aee88bf03ac1dc44419eb20ee221fc5db0bba357a21ecd570bb2356221bc5150441066e758819a885b092c735442b9936322a0bcc45f02f110161f98aee842b309410a8b1c8803306468c84971a210f9e3bd8c6885bb33740d0827b05ba3caa1e5cb23048e30121dccb3b19560124688869116750b961dc82e4824b319c68881250c190e8601d80c485cb0b941d0434b9d5e0d2a1e3c30914bd0eb647f83ad108506160c28254843714cc10d43c597ea315464b8bf48787197c37a8ec31e823ae21cbcd2f1abe33e43628c2686cb1e2429f878c86a334c46698cf1054634ba1a7cca7196e32e41518ca48593346c6ac8d5719ee0a8c66c425d84823572101c4451a5d062e1b2818a835f317c5ed419795da2d820c5c437179905e65b08b5908862c420bbcd310c1a31e209ccd470e4234ca00bc1af081a005a074c5ef00a1005e28080510a8e140400b81af04ba0f642af89a10ace095c03c825100c608d41aa80e907060cc42e0815b0e8604e40bb879c82b7260c244815b069d05de4ab8965129e11c448440e9802e06bc16d825d07b2157c30f8a9b134216ac2b3825700f201d4128823506fe03a42b880c3124103a6276817701d2277a0bbc17701d303a40d989ef0d2d05de174832d130620041a8818b02f21e4c238890c827322240bb81390e1a1c4470b86cf0a2e22c4635413982ee331c09c418b83160a3430681970c7505e61648179156a148c38887130d9e1a0c749820319150d4606181b10ef10b9656f885e835f14040288633035d08c642e8b3c835f005c2968aa7082a141461741a9818600e443340df885612fa02cc49b091e354a00bc50100a214042a3804f09f20e2402c8571082a005c02c838705b6030c0d4863309de074c0ea88490a0a0cb44c1823106a22cbc06f87e4835314146c740df8eee1fd202cc387082a0b6c1cb850500b20cb46c782d701be32f4172827d0fca28b41464059870e0f740d781a900b20b921cbc4c7070e105428283c3062a0cfc16b8983197a1d0c1cb43c3865a005e00b82e4876f0b6c2a743af848232c21d5cb0d04822e521d1cd4b059e180a122cd4718de091468243978c1220d216dc50105b50e567608148868f099c130807504650d166378d170616307a1a1c41306990386070875085e70e1c1a642e593160f6216dc54900a10b166a684951ab10b0e20a8e350699075e16e81d681d311dc0748146858305244d442879f7628b210dc28704350aee11f82da85470a3c45f416d82da2bf2149c62707cd09e61bf804e84ef0d9c2db425f87da1002114c2fd0ce1086e179821a8373154c2aa84f68317062c6344123880a048a0c5cd1105262e920a2c40d028906161e181830756218a0b6c3b707560f144c841458816099a049c2c318dd0146028854f01263b0423b85030a9e3b04061842c812701442a78ec1018605b40a280930a0a013c1c3854f047613e41aa8d8f197a204c281818b051905b62818051028a024c1bf85ad0a9e08ec24286311d82084419681b900ea094403c840d030a3ccc7c4816d0452097c30c88ed058209e42768ee484bf0e5c31042299e662e3411441b9837213e47a341b9890a06147c484f91bda293a0c2c0c3051a1d0c3ea879308ea243a0b6c9630cde11a20a2c0930a0a0cba049c09302da0522049c05102da153c049823b030a059c061838906d202f40a28ba0830b024c2828389122105de0dc8cb881271414281823502da01442a78539012605dc0c242558306251442988ee82ef05dc11dc63109ba13c20bbc167018605dc1aa84850186051440641858186215c478879d12c2253c47381e90c5a0ef434a860d178505de242880d02ee1b9a0a2c14501520f2a0bbc16702a202b412a40bd90ae23c44b0894f12be18b40bb409380a2153c318809309de01440b6805d122237ec1c180930a9e13e41a1834107ba08d406185ed09ba08ec24681850e860a3405e418580ba24441c18dfb1cf60b740c2825e81270144488805d0a9e18c427c8dfb02da030c27685f50b8a171c24682e5046200644808281051a024a12fc55b04c508ee1ee81bb072a185a0ddc2c10cdd052e01c826f029505b602881219d82153a05ec9011155026e270854e80a3027c11d82e9017a0a1404d805106c6048428282a3065e0ca428181b30fde319467f8d091bfa0f32090c09b00a20d8c05e823b0a0a0cbc4a181f5058a39e2028c09b04760ba405e8285066205b4282832f0652013c0a085030bf606cc0d382d70e361ecc4b98e8500a221a450384f91192048410187df0cf2135470b8d550b0a32ca0b6c505017a0a9c28181ba813702f40fa823b0956050412f809b04160a9c15d82771285026e10582a706520f7416b816d0b5e0ebc04d84f903ca0d2413042db8b66) (q (ReplayFast.packedGroup 6 0x1c110421b8546302a050c7091c6d003e007850b1725003e2298be508962fc40078ae317d9003e007850717ed003e0078b83005a2f942258bf10402114c29c831107be12642538f89078a1c04340867f0cb61c24719864916a9003e5f2844b17e2114c020850715c62fb40078bb71796086c5cf8a4b1c421024073400f97ee2f942258bf10402114c29c811d17960a542ec846108d202847c4801b001e158c14183571f2d11a629c8bcb17ee176408e8bed055a2f942258bf1028e137c7608913123611ec48b44619c42109c44082ad1012287c26f890288a734f421a8d46887f02fc4d680c2887b04342c1897a88730c3c086858313ad10660d8873887bf0c442c08499084a1bbc37486830e4e1ccc38043b3874a3aba15cc4cd057106a601581a886c318c41b043818c6638a2091c1e90b1d00ce0198452801f003c0914055895e015478d43618b8a17c2153c2af03d20a9a1abc4df098102be0668171083202bc33286e10dfa1184303870486a31ddc11180a90f0107a60fb81e9074a3b440f4cabd03d108165a280ef1a8d053601182050e6e19e4239814c85ef01ec16d42f39c0e1752178c2e907110b260198e3880b7008c120804909ce081433d84751379015e10b81111e86015c02d896684f71dfc05483a70f1d08de3ca89b10ced083610e889c829708340a580c2843b175c21f843c829700e40a5820d0181052e0a5821d041a142418c81b3034e15c4285809904f639f402c888700a20b241a8845111290876106814b035a00ac0d386b9028206cc18c831f0a1200e4282821d1c9a006c16380990c32130c742850b042201641bd8438843b37bc76584e512d5052e106814a842733bc69082f119f90836106821303c7142c152838906d21eac0d985f682af2cc41248cda81770bdc175830319f500ae1798a8d0056295c05d8157149a08dc152821d1551055e0ab802b14ae078c0ec82370292082c0eb423782ae3dd205dc0a305e600ac52b80bb146a0224546823706c20a941ab43618c2a186c2fa854f06af2a245568a85154229cc554849b0545055e0ec8615036613ba015c20102ae044410b83dd070e00ac19bc52b04c500ae0ab83dd070e18540ec84ef02ae12c40d9815705e608dc05d8f7500563dfa0abc20101460bcc04480bb07ba0ca40ab42f385e618540ec83dd082213bc0d984770292142c76c82e9070e0d8c1d98a5c85e70bcc1ee8383063e103c0888217033d0bce2088111042e103c13242378c3e18542be852d0222085c1ee8413081e0bca05dc509046e0e0405d86b702220f74543804f14ae2a944fd87ff06ae14543ba40bb864602ea11bc38107ba1a241ed83df08260cdc11b8a03150e29cc5428a89071a0d821d9c11107ba03ac70c836314010e0619b838102210ce6281801681fb03f407d847f104a0ce21d2c0db03ad05b60b683b312aa23dc1d2894c8767172c58083b3077e2512233c467037611a225ecdc51ba6126462344b5812a0e22256c09504cd089e77287b5044e0d247bd41338266178c416413382663db20c5c18b110912ae1978329007206cc7cb406b848201aa251c4a11d59124618f8148891f11bc3eb4001848e28540b280008487008c1838243040d0006721800085a33c9c11585d51e520b4456d40818df2074404084a28917091c3f5418581de0612236c4b31f11117e12b804e889b095c04a407d911a2bdc03e444180ee103c00b442f95820e3434786b5079d0fd605c810086d715d41fa836b0f9d0fd60b38379129d0ee615e82a8844f006c11382e681e307c407843ad9c9e0aaa1cccc2d087630aa162c383131a0e2202cc93100b20b1219cc261009d00a6014802316190b961838f3d040d0b761f88ad284bf019412f42c185b60aba15cc1711cc104e61228d0512a604e2145c1b308fd05d625a8174850f160c08682b884e307bc2d3837914dd09562ab846f10f507262d385bf08f63c6c37986f50dfe19d40e48e4884a315bc36086510dca38b407a4223908a212c3e48843141a211a0f4cec9009e04020ebc04f020907062998270836b2ddc5c2828b16e9067602f84071f7a0b6a0cdc51b0b35037e128804e816f0bf457340b597122c341238bb0815f07a4054819c813716244854095820214ac05a809b00ee025405b83390a9e06cc1fa4095816a026c01c80b7067202540f980af03663d9457c8105050e29e40d08763023e19bc52980df0af617e403b8cdd160217e476788f3121e24644a3891e816f02d404d80b9029102d605b84f90136066c04d8315063e0aa434d80b91d6202d20cdc19b03e63dd20cdc0391eca04145418bbc816f026c18f819a816b02d450189af1a82138a04dc52b013502d675880b703ee1a6c78e81051406183c06c81a1073a075c226409b8202088c76081c10706088c0f9810515f23ac404d826300ee02e42a780b503820cfc16e805d036a19bc1cc8ab28447088c16081c10136098c7588dfb0706350402e82550369088e04d82c10382098c75883831bf6088c6a0807705ca00ac28642c18382026c1318dfb05810b962818efc858301dc160809f8a9e01dc04f42c18382026c16083ad05ca06d6198823519de2cec60c8d21036a319a1d6c2a904c635844c782271dba060450142c18706070604d819b8d360dfc0fb819a830b15b443e40b19a8e31bc59f8a751a65) (ReplayFast.packedGroup 6 0x330a047c06b01ba05d400685d901a2160c0cd82e9054501ae2858d2c801b142c0ba80d10336003403580b70d3e1b3c251406b81a205d42c180dd03360ba415183b50d8900362828321004e03440ba819b063e061c05b869f00d62d3c25e808f15c6066c001802101a204340ff85051b720fbc0068049009633141ac8db2811f0c7c1908505097a05d40cd8b4f00fe03140d5850506262b8c6dc86eb011e0e7408140c58076028c062406b833605d40688027030e02dc083850501ba000c174806a818b3804062418781ba0344282838b071a040e0fe8ce880d700ec05185830042043432a8727027e167c0c683c9010e33a41cc8e011d51009e06881750b0603740cd8003004204340ff850505d2142c0138103032a061c6e78191079e04fc67486550c6e01ac6d983ed0096144c2ea8a5b09ee11742108e211b7101ae0cd80dd032a000c01082e901a2043409f86570c8605d423483310a0a12c46df8cc501de012403541918a0a009c174819b01a2000c06e81750a160c840c3831f169e12f45718b64830f040c0ca810d09421e92081c583004204345ed84a104361e9474982a303261b1c2e9874b097d009e06e81750bb20c8428580d103360c7c17481030322065414c8027085e110c45b8e8d030e339c2368db6832317642c182a317b1040e06e81750bb2141428580d10b06066c174810303220a8c5ce81af071a14cc00484c10e2a3eac2b68428832317640ca82990b0e009c21788b7093e338c6728ae308863382081c0dd02ea1764190850b01a2066c18f82e90206009c0c888a51f110646285850516c9040e06e81750a1603440cd8003063e0ba41aa810302f312845d241038bb2160c010810d03fe0a1c21e859f08c2040c0b087270e5628bc51581070e2e28dc05b838f076205e45ea846d17a20fbc2988fab09ee15ac0dc85110a2a0cf20bcc6e90b0607fc1f881cf1e4a129c7c48bd10a623eac27b856b037214540ac41758a0a0c846af850b064234c419084471a9503761908d210a0a347c285819b14660344001819b05d23444023c5e90b0600844a084a31f4e17442e686c7008e1b22001c0d108be14140cd832100062dcc5ab80dd166a0e3405b869f0d9e128c2858b6081bb141422f800316ae066c1898321063e0374285835681bb06340ca8087162d000e22f8b3b01a2117c282819b05d2000c0c885830bb20a8c06e850b1622065414c8027085e127c5998b5f08da05e206ec2e90336064406885830bb20a8c001845f02ea06340cc850b01ba2d7a151c02f0942250206ec08716660f1421c8b59096603720bac1910bb2000c068845f03360ba4362850b151a0a8c0ba8b33078a06c61c684c082eb00ec189829f116607f404387e1073a06c43a7817485471764068845f03360ba45af849f095d064622f83211691021e01d829f1e0d000e22f831306420c7c52082b705462dbc0018b1908aa142c5b1400388be0c845078a1303360344086831305d20d541c982d50d421bbc7928003166e11fc2858b6908762d8a001c10d05aa1a74346869f0cb60a3c2998003038204f409f8191010e079c31a439381a2117c190838b071a07f459b42a3863e0c8422f82b701a2066c17485d9004e0a8a15bc50b163d0a8e2ec832108be0c4c52080d103360ba4151859f0e4e1cbc08386cf016e128c1c582b70a162c4215bc45f03fa142c5994027804e065414340d18626034428282b70726142c6b4844b1acd0e4e22884471ad90ade6b78d710a1611146b540d181a20c4c2858cf081a30c4c1908cfb03361284282802f05d2128c36386d10d9a1ba432e870901a233d40a9cae3080903460878b55039e38ec71940478d8a2b340f38107016e05bc51b8583021a07fc250802f07d603441c9853309ee011c229850f0ea5011e023808707a903462d483d702a604340ff802f07d61abc35886ad0d461cd40e8870710063b9c068850f0ad214bc15b855c810705bc2f2874b09761d24041804703a1130653880b6897f041c05b435984960d62258c24b0e810ad625082b4895f22dc1438021167911a62c18eb288a7206439d8ee688532f4c0ca8d9483d707ac53543cf832a009c0868583071a201409f4399854610e46dc42b5821a160c15a42bd8c5e17d20cdc31f03361414613421b8bb6126c23041fd853e28fa0cdc1fd08aa0c7c0cd8b7883fb142c18f8c1a8337142c27f821b00760c8418f8c2908d2176415e831305d2114c1cc81ff0b06066c14f809711663cdc0628077089a063451f838b1c960f3c44e875b123e1acc29e851c8337160c2ec82e9085230fc60686ed071a00240fe87150e4e066c7d5442988763072004c68b020e160c004421b86420c7c61484690626142c23f84af09623cfc10d40dd8852026401d8ea9017e082c06e81f703ad086e189847f095e142c190831f185211a410d87430545086e2858c29181a303c24a821a89633d641518c1108a23032257c31f0626305210dc21b182911fe14f888f147d11a618f8c18857b0c7c15e8c1888c3167c75083f6857b11a4285831f053211845bc8c1b134a00ec27f8c25057a013c58e42bd8562025c52482850a821a142288c0918460af42bf8967018911a6190831f0532118412b8a4916f202544594461863e0f7e60c828f18150f165a8828f16650d5e5918b4d16e61b145b04221849e))) (q (ReplayFast.packedGroup 6 0x350c60f865304ea398a12ec6990989020e5fd8c27052a306200ec01d0105072600e81c8847b0074712422f803a36ba0e8c01d03a108a600e863c844f00743394221984e12746ab4203844235241018d5684430884693844b1a550886223883e80bb017419f8910843731bc6a38d3309162cfa0c7ce931d4a1b24279870e8207153c76080c281ef121424484df13c503ce42088f30a8625d2055c04f03e6086a022c5b30a420112032c065125d0206205840f02060d0a032c22f127605ac3cb81f10c561fc4032889f07d201a435e865f1d8624d2032c16b0f2e01940b5879703e224ec315822f01560fa435e87350dea197c11a87f10ace24d475c85b905e63b0a032c47102d61e5c0f8893b0c5608bc05583e90d821b9432886bd0e6a08d43f883d30ace1d7407985510abe24cc27480cd01ee03d4231806700ca24d42d381550b7202041fd870281e73c54055c93b125e08a411388eb02d624bc49d89390f2e2a5436086bb0ca21a4c0c782210a32147c44f823d01561504079829d0536018c100826904ce0ce4530423d82d61e5c23a8938844f1fc449d8939125e0de40b58797031e147c44f82271d8224f47ce86bd05b607c431484750a7e0eec492820b1b1a09dc1bf892a844f213c11787f1047a24f449c892f02d61e5c54a86c105b624ec12e82271452162c138893484bb05ac3cb893908ea24bc49d85c909a224dc49a836104a3162c138418f927224bc0b58797152a1af439a893b0c52063a11ec92f127205ac38e8796845f24bc49d822986f21fc2079c16b0f2e03cc4754227925e24b474383a91d8224f2110c3bf077a24f4760884e82d705ac49d816b044e01dc11087f106ea24e450c86bd0e6a18b428f818f8b7224d20b5c16b031d08860b58221113d086e08080770a9e0416045810482d73b4411787f1044e24ec1bc8077127218b40f7823501d608a423783e904361af40aa865f0dea29dc0b58eb900420852114c7f1044e24ec1bc82291a0a01ec0fb8beb1f6608f2117c93b046a08ba11ec0950a0e1d5a117c7f1044e0de403b89390c5a07bc1f486bd0e6a16e410d422980f6146411387f103de01dc49c8fb31266155c23787190fe2089c1bc893a844f24bc110c07b0d35086e4688ed1126908562ea804b0bc1084e6808d0d1a0a2ce46858c650ada122a0ffc1b505220a5c5fc41279416008c09340038006089a0fec0030959079600184b483c7000c14540958006025206bc00301ad077e0018ee483b3000c4e841cf8006182a0e0c0031ef506c600187388237000c08d41af800607920cfc1f10aae03341288a9483372d1c0b28c26833311dc76c4193867622f4165858b011d064616d82a8831f07dc1d2418785b63b1a013c235009e009a0bac0030ef1050e19881bc80e308d40274027997a063c2858e6f004e14146ad84470285009e0c78cbd0a1639bc1208505196e061c65e823502ea0854284818f03263914004850500e209042858e6f03222b54013834f18a105d60c78235197a064c72280090a1639bc0c883f70d961c5c120819902ea066c5ca850515aa39ac65b8c51194a0a142ec830f0a66168428f8faa8337063c65e850b1cde090422a8505196d06662848cbc832332f40c88215094214240ba4191997a063c0c98e45001200fc2848175092a3c8c0c84193849208f465a4191875e353a0c7ccbd0a162cf42828b47088e2cfa0c3c455075505d65a4825d1971023e047832c8223039c54f84668207157c073822e81f7141448840ef85fe0bac1808bfc81bb01ec7d940db8f8214fc3de40d1935a3e3c15740bb8176084a067cd470a2634ca04dc0090859023e004832a8117022c07d808f09fe1f8a047c0d906e1022e142874f19b902262048d34805716cc61440038006142c044802b150e000c088821707ba067c1c3402b80562a94044c40f000500ae1aa8111042e14640448a8500560b84045402b8a320224542802b14923cec54e8111047e145455685b30612160424c818e80570d54088821707ba00ac16f826115e60d7415382c08117098429a4089822202241698aac8113141c001c11107b607640ef83dd151a022c0018a87047e03740448a2101362a1401580d10666292453982ef011e033c5568a89071a24fc4bc820b11f230f41de83bf10c225f42f781b6811f013c06e8a21005629240888003150e02245428333011608fc28c821707ba099453289fa80072a347978003011e036c510408f8146023a045caa501ba288401584ff0115037654680db88922a62068c0a30056208a04dc08b0056026c52b80d1060e290a068c1110a2a2a34044809b14ae022c0188207005619e45218a231c2e0ccc11040cf89420ff204dc0cf011f00ac04540878b660924793402783c602e4428400d976603bc6a4400382ea03740cd80030042034417484a10599002e2278ba4801313fc06881750b0603740cd800300420ba4013800d0bb2142c04782a30012026c143818d010e334a004c5d90b060a3c1c68533016e002434e87150e4e1a342a2859b0382146c00582288137026c285819b02ea0ba4068858301ba00342ec82a319a503162ec828f0361026e0cd81750932142c174800301a2160c06e800d0bb2023c1518a8d004e0c4c190831f010e22cc0fe829f00ee11340f9817d1c96294c04d895b01b609044b384190afe) (q (ReplayFast.packedGroup 6 0x1974384802b183e06142c580fb098e047c679882b021a160c17e80e1159a02dc15a82a3008e16c40b081e70039047e1fb86d10c8e1b1c3748e1706aa009428c83eb0596287408f8caf004e350c0fd816d009227a4087842509021a441ea806d019607b456840fb8a32105401f817d1a4e2cfc1fb86c70dd200ac60f81850da2191c70b8355004a351407d82cb143a047c65780271a8605b402489e9084a1204348806d019612a40f686a481f7351460f8d2719e6160c17e80fb0545047e00481bd143a0cc42c28cae805700fc0be84911d82047c0158202823f349c0d98bab0202115400b8d48807f349c0c48c1f007e06846a5849b092a35146a1811f090e137c0a341a1864a063e1ca85a48313349c250818482fb14646828b3f1a4e0a2c012817d030b14246a5417d8b66063c1818d1682f705d476b8c1e82eb0f1c682402d9a4e05d460f82e90c1a31bc0048d0502f6352c18d8cf3021a28c459f804f013e00b4657417b8b66063a0bac2e91a4e3a4c30686cd18de1c2418c832519e6352c2c18009141234120b6c63f07ed057e27d8151825a352c27f8c6f062213e41348d16827331bc69381391a9604b40a88905092e350c2808ae315dd05463068d268273351c6828d27025a16cc2508139081a252a0a0c4091a6503fe24b89051a96350c5718501080900b667982ef021a08d4199802d167e00840b2804902fa1904036402d99e60ccc0868235028231bc016824f1a96141c19982ef1a4e06fc07f86788283096c6a38cf302820b4c6a541418a320d5410b850904c103fe70b8517081a34ca07dc5db1a2d027e03d88b480570ce403b809e800301ec05e8ec101d617bc11d81f709f2140c2a68505090a105407f8f75095603ec1b58167163e1f4c1768001005502f627c80bd00f62c24089c1f700f63ecc5f58406817b0b6c7608151022612242f780c302261f9c07d807b1e06140c0a084f90dce08ec72780bd082a083c1ff4151828217bc02884f900f613b407f8b088283140c03b85ef0bd63a2476080c3133d04760a4811c82672bec7838a60825731dc17d8cf8823b18140a88c1681ef169470e8c2881ab27b406a401f803e0612071c227159503666328cff10da1832051c9cb134e0de440d409580621fea045c02f005a2caa030cd151a2210ec68f405b83fe06d460282891825015e08e831512fd003e227800e807b000c20881008007104401e805b1d8201841db805b1d82015c001840f0a1616741338507043a1f7a030c05b00ae15c202dc50b007a09ca02bc003081e142c2ce8267007a141c13981b3065e244445388a302ce22a450687d0807b140c207803d0a0e142c0fe800303ee102434d8f6503ae015c1b483630eaa0d2a02bc1f703ae022c10940038a0e015c001850306c1000e00181f70a0e0254207805b0766009a02dc003007a141c04a80571f6607dc030869b01b2075c7b2850b00ee0d5420780a30812140c04583b317be068415380b901c60e1c16c818906a6184478e84c701ee30945fd8c0900b62c7207bc45b050e1f7c14886db08de174441c88c51f3e22ea071c7a302da04cc14b40d983ae142c03b840f007a140c04581a1023e0ecc27e802714060aa415340618006141c04a82f10006142c075840f081202c202bc057007a141c001809503ee3d9475881d7038203641c38503090a0ecc0d082d90256248c4578611083e138c78e40578a0e0794001c061007a141c207850b04c6000c28184ed00ae03dc13981b30356038c060801b0552050411983830926023a0a0c33f15c9038e0e08d6102bd02ce4b089510ff228344b440038a1609cc030803d0a0e103c20481f509de142c281860f04c6000c0d38e7d1be2383c7278219016607846b081ce816705d40d783b903b1000e0ed8a45036e3bfc0bd8003011e0b12030c5030a1609cc059803d0a0e10241c3838902822c9404782d905ae07d40e0817500360aa403080e3140505060d381ad035217ec0a081af10920aa474a8a028167142c13981e103aa00f4283840f0a0615fc05981e3071207840ea81df011e0b5c0af8c948167009c64a8097016633740d141df865e023c0ef834105cd0a9e448846f11310a76319874c85373b041db429185220a5c0f3813511b2232c46a825511850a5e24787da852320cc41883e3107103a607483b684e700f406180bf05b626b2106c76f102e11c43b941a38bf208320bece17020e29444bb416d85d216942ca81491851039626d81a30e4503862c182fd1f4d01e603c80e5052102ee6af85b31ab501e6148852905363b041aa829702fa02ec0b6826700f209844d0815d06520d240a280e103ea2a440e08273084e1a5a0b6c2911d8214a414b817d042202ee1aa816d1a4234741e385b31832059c4ee80ba82fb05f414d829106aa14a44d085791dde1ee455e8a9f0a061a5a14dc52906aa1fcc1488e0d0ac208441a342978a5214042bc429186aa0a44027834d0a063c5a148c36906c614a414882971e123d8414d8377053a15dc5648cdc853b184c1ec429b86d20d8c29482971e123d844f98291135a0a0c154429786aa27cc294804f0a060b0a148c5051e2d061e0aa8f008103110404040e580ee061a06bc0e50972035a145cd4704922cfa143c8cb1182233c3eb8a0d119909de65b8b47047231da13ac0231f29004e00987e684d3) (ReplayFast.packedGroup 6 0x11646380770c661e2c022883b00fe226c0008471119e157c16d8ee880ff3b0447481f10a860efc7788abf11c1011602288e909b601dc0c68119118e0f04313878b1b621b0433688d7160a1f72022c0451136231c03b878b010a01fc4678087098e137446b88e1015e04d43ee4087808a226c2a5825c80ff01dc3c58085031a04642a5829d1e262284540864d0cce01fc26384dd11ae23840b88dd50fb902162a580770f1611c41c088ce80ff102c7a74045831a01dc3c588c7050a0ef4053807f11d2030c46b84d70fba2c1433486650cce1bd437e86bb1b6217f42ff808508e2233c46e81550572129447083f9008902161de81f109ae029c58286670d7636c4335864f17c603d426e81c7039a23840e188dc80ff01dc3c581f105261aec38586930d821b7c33680a7101e0ef42a180e509b61d1477985e71bee029440585bd0b760c4423886791f4e1b4c211845880e301ec082810080af01ec1fa404589ba3d3a020c077024100fe4d9899d0ff20db4414402d8ac2157c4b8402b9c2e1c342a08cc6803b3064618830505de31f2000c0011cfa00ac2078d27003a307c25080408057007401f8c1f005a00ac6a584a10812349a015c0010812349c280802a805b007401f809f183e0d146a38c6f03f200b43558b3f1a66012c1f68021000211e454b8a0b0162049c33c86810cf607b409781610c6e191431c83d505a203240468085045d007600e8c1f007f39f4000401d803a13fc00e840f1a4e0dbc27c8c6f10e60f3200ec02d167e00fc0b18161000211e454b8d4700e231bc00e80450cb234cc067805700fe282c05887750cf218dc79485d51e36033437b86fb0c9e08a408580f480ff04b4283827e80af00b420a4045808a33cc0168c6f05f210244a540459306000201fc001005a2cfc010803f0cb2015c637812d00fe09fc09e810d008901fe02b802d025a141c27d83451295015e284850b0002352c6938acd008b260c679403f807e0072020c4fb1a9500763668c6f003a352c28388b11a4d007663786cd0cfe00b459f802110161aac207801c807f1b340168b3f0042142c00ece931a4d00066a1802d167e00fc6a58581003a31bc0118001183e09fc0878499008219e4340867f0dd2196c3848483027e2d54253818d09a6172c2718d448083000460f801d18de00fc6a5802d101603543554001805a2cfc00e8c6f007e024c6a38001044a282a000c03f1a96350c0168b3f0cf21a04367800113c2349a000c1070002350c01f801d012601046a5858107e2015c6798aa30daa27ac02b8cf306aa00b43558d4718de07e42818d491a2e194c2ec838f08ca16c42048109043606e40ac4001807e00740498d471a9631bc0168b3f1a0a00041218d270cf618e40438140808300b43558d471a9631bc59f802303f216041f88a970a2a0124055804100fe04a468282430b66011433c82e50372189470b84f7086e16f429d8335047901fe02485151a9631bc01181f90b020fc46798aa313fe045c33c83d51c2e041c27b807f043e27ac13682b107160a0c66b40ab805a351c6a58c6f167e349c24a822515b1024e016801d18de00fc6a58d43081e349c24a80fb1546024c063860c812700b46a1803f1a96007420780fb01c2388c1298d27092a2a8c07e803918de024c1e685cb050a13e409980ab03510386693849501c231ba07ec40f1a4e00b46378101105e005c07040fb9a8600fc6a5840f1a4e125400e80fb081e13e441740fb881e349c6378d4b005a00e409480e19a0a224c331401d805a142c00e84ff1a8d03562078150813f00b46a380718a16007201fc509007e13ec0008070807f00fc6a18047183e125c038403f805a00fc04f8047183e1424355840f02bd027e01f802d0a12224a01fc03f183e141c02384fb1a4e00b46a3801d000100fe01f84fb025a00b46a38507003a0d1201fcd43021e00b459f8021007e34140b2813d0cae190c5188adb0282349a01fc03f00e3141c693403f805a0fcc3068c6f003a00246a38259114d00b601f802d00e2013c12b8c6f0822349c04f83450c19027e2088d27007e307c25080fe805b10442098d2700020614693803f183e104c6a3802f02ea1284038802c807f01ec2088d27082600fc6a580470a120002023c323031d00fe2098d47007e013c04f8257195e34141698cf3063205ea01fc035081a34cc20980cf1a8e104469383eb009e08d463780011526037c09480170c6e385c6578cf31a92034c08a858308760352000c00107e600fc01a8d05008e038476081b300f2080c2a7812301720642070c04700020fcc01f80fd0331011e00083f3048a351c63780311a0a20bc20680cf18de26042808c8312b100061f9803f048a31bc0008921105e1a5c4c086a70a020e8a000c047048a0fcc01f8d4718de0384000841481c32cfc1f98d05195e10741fb80e103663514101849b0a02352a070c03908ee391a023cb3f0092012c6578d330003099c71a83f3007e011c0008921086600e45ef8123082d00061f9803f04ce38d402382451a0a000408080e11d8201e41db40e19c6a011c0008101175606741a84001846e06cc01c8d171d6207a40008f970f21011e1f98405040620bc34d8a4c807f09146828c1f12a604e2015c40515c6080a00ecd27167e009428c83eb152e105401f83f702fa1b1c36886cd020e)))) (q (q (ReplayFast.packedGroup 6 0x3b044034077806e01da020c057024e08e44e74039808200e408d812482470aa409140bf813202fa097c28500b9029e053805c820733fc2088b38815f099c2ce80ae802b188c2d38187002a071456186f10ad216d2034c50b00d1021673e8084809b08fc02640118022040a009c1d50025031611c814c8057090401540ad861e031200dc0ad00350056311801480a30044028412d813a0172052c01101490246048846b0742099a06ec5630465036605f803b0551031e6c7822c813f052407f809e812311ac048407d818e036403e80dc824f32242238435197d034602080f10fcd001612387311db60012058c9cf0855025623a800080cb030c00b80d0806302540188064807b00f40584081807a0202034c03d00d1049601e843e80df00f40374061807a0182028c03d00a1048e01e8ae8820700f40814121807a0832068c03d01a1036e01e80da823f00f411b411b807a052a00dc03d0035046601e82c8822f00f41b24115807a0772089c03d0ecd043e01e8a2c821b00f4493410b807a1db2084c03d0f35041601e88b2820300f471c40ff807a04da07ec03d15e903ee01e8a4c81ef00f413740f5807a1daa078c03d13c502fe01e80be818700f406140ef807a1dc2076c03d0ee503ae01e879c81d300f43d340e7807a1e7a072c03d0ed1038601e878081bb00f43c340d9807a1e0a06bc03d0ef9035601e87be819f00f43dd40cd807a1eba065c03d0f85032601e87b0818f00f43b240c1807a1f1205ec03d0f4102e62b6800e80f734741248b3a807b01ec01e8113006e105205bc03704cd02c62ef84750ed90136199804d086d02be03b80928157080438f40a385d21692050ce3f014619fc27a80a080ef00442bc405d8a9e004603b80af002e383430e85730ac2140c20a80ab002208d4280850504c20d1c02e832f02b603643a1836a815f005c057840d08123a641a640af8c660f42055c04f0829007600e80ef182e0c2c17a8c7a815334d40698cb6814f02f41c240a3852a176433e408b8796315a002ce1f00090206055803e80e308ac5f3870d08e221fa037c47506bd01a613982ae80cf11d470c406581162ffa030c1dd041a11bc23a83790f59015e5ad8a8f032d012e0c58e4f00c1010e4d389cb10360de400080571392010c40d80650f7a07c44e58a6b0d7a1cd437a865f0d8218ac1e9875f0ec2270c78d81551d723b0c2dc847d0096019c076822b03a21c340b983d480af272c40d84a71386010c03287bd03e229ac35e87350dea197c3158f1b02aa3ae413885b902d210947a6822a8087015c021808c80af015c034404380d207cc021807080d3028c4d3881b138621dc0f38069011a0ef41f086bd0e6a272c315807b00fa16e41fc851901020402034c81b138621dc0f38043050a272c03489cd0e8e272403783a7132a0944514406f9396169c315881b02aa01ec0b583e513261af4037851913720f0c0018fbc80d3206c33089610b4e18ac0aa81e701d6136c0d283c11d3a1af471e8993056604b409886f50d461cd428c858b032621f475c83c3130a122c2858d8f18b90196053806510ee1ef4034837503e23b0445689cc80cb1ef4054837500ca193c35f81eb139501963de81f1015e019403480f1019a26e407383f906ea270c03e89ca815f032c52a40a782aa270a00bc503002d027e2e580f6813b010c16d40938fb623544628045141a236a03ec1ef13ea29aa01bc413013e3ecc27d84ff081e102c04f8093006e00045758529014e14ac4178a4d013212dc0738413055201f47c488a5000213b450f84df01ae027443c8124814f20bc0008aeb149a026408880c1007633740468475014e1e4a055c4750ed5029e4528e4e806f00dc052c04301d1027e27c8001081e2bac5ef882e813b34942238276812713e41014017802e010e28184f900f6010a046c91d122a1fa44838a0d121d014e0468ec100a613543ef4053813a023404988d90fb2230c3c281ef008a0dec54888d50a7e11d4029856f0aa615540f78a6b0d7a1bd432f875911a209c47618eb90b1a097a04ec09d11b21324471409d89aa133c469409380ee1f7c26a88d50fb2230c1bd81ef04aa01ec7d988ca811b023441e883509b62362046c08d09a2135c26388d30fb2171431888d1008a055427788c303a618ac7aa814f114e11e44c185a31e36350415e86fb117223543618874811b20d402287c7106e2834418408796f205e45da40858912260c0c0408180061052020c0410366000c101404180820ce203fc0b719e101e65088d370455014e237819e808302e40204031806209d201bc52d010100b600480368037063413d401589960722009c1e103610046280801105ee0ce400a841307b20142008c01b0022004c19280508027004c19c807e8027006c01680110672140c01a804f049a06440098fb9076e17bc490401b805a004419c8503006a013c029824d0322006c03c8013051901e629689a1080611dc0ae40538022013c19c852d04220982016c3390a0600d416d829b00f2006e0008ccd1c7223ea008c14908260044027803506720e44029808500363b041db802d07b1021600d811b03ea052200ac0150a0a3ea403fc373009d00560278411002e005415f850506e5005600a809d0376186413e8477002207d47b081ce808b000402288e508ea11bc3c580dd119d) (q (ReplayFast.packedGroup 6 0x8c004805100f101ee0118077001201446244077804601dc0048501189201e60828c4c80ef01b42d24023810e00dc011404b963a09246124023801a008c147805f00760a140018101020a334c21d8cd48047012c0068c191a2601dc20880231a2101de68e8b3b00f6150403c404b80be1034025840b00f6001a025c05f001a0a3c206803b050a102c00380fd02ad00be044853900ee208424a802f009502265da82991a41021e036812e80ff003403ec541008501de0438299147901b60228ec1050a01ae061805f801e20ba02cc0531cd501360078ec1025a080c4178aef09be393a025c00f08ad01160228011813a0042022c503008d00860058cea800f001c0298010800f142c006811b00a6011400580010112024c20a805f009600d467f8b3d183600840b285091a6216cc184886f0e221c4c74c865b0c8a1aa4036837d000e0cc409d80dd031a0242022c00b04ca142c026841507f20114085807c809b002c132801f812a024a005c005009a002c2858b3c8017005c006800100b20134002801f004e142c00580530135007e00b800d000215b400480930496007c2858053023632b404685091836331c3428d310e1a0ac40838e5519a609ac052807e803f005c00680010ada024c125850b195a007c5d24059809a01ac002404d802e00d60068023888e0002002c0050002005c006800f0099001600b800d0002111c00b800d001e008c018805900ee00d400b800d000215b41aa82090cf618e42238b3d151628ec002852713ce188c288850f1a22173c2ec80e280ef005c007800d0002111c0118c1b0616344202cc00f002e0034025c0590001009664481271881006e2f784dd1d823e24012801b148e39ec2838509055a060c025401b804a13747c48ec10bde01dc00d831b063a314c0468223001a00042b68037184a3b3c0ca8bb0803701dc01284dd1f123b042f7839b1f1200dc00d4077804a13747c485ef0555009626e8f891d8217bc0618099004900f603b803c810301dc040406180ee0182021c0770085024e03b8092811b01dc046412180ee1b62059c077016503ce03b80f2822f01dc090411580ee045a084c077022903ee03b810881f301dc07c40ed80ee03b206fc07710b5036e03b894881b301dc4cd40d380ee268a068c0771051032e03b80ca819301dc06440c180ee1fe205fc07712d102ee03b80c0816b01dc4ea40ad80ee276a038c077110500a603b896e803723d403b8223011a00340008ecf0ada006c5d8402581b20aaa007c0bb004a103c001800f0a1610242088b89016a00045d38b0d005202e4038400f881e003c00040a9882202a405680bb8a060032056c02500062ec2054c077015208042ce82670126000428180ab8ada0032054c50b000202a4281800d0ada104405740a98a1631d2052c5151c2e0b742c281431a51014e2848052807f01dc01f820b0bbd0226000800d0ada01662238d2c80a7014c285818d054a003414f811b02fe016451e8743091a00042238d3119a6306c0568cf080b301dc0298ec1054a0034021809501b5014e152803b0a1602fc577404d888e31a2023c0a51241008e00b8023082203444174023802e00e4055804700460c340268ba2808f00340128046809b0094006404780ee00341008bb5006e011c05a8bb104ce024c2b680008047008c2078201001a000405c8077055e023201ac2951a21008e101800d004600d45d28025889e0002011c023004a00d607d8aee804b008c0128495005f003422a8b65059e2eb2012c077001a010c2a083cc8047162c0118e7d00b1008e0068451079a0a5468d400d801a357c0178507000234bc2188d3f105e03ec101400d801a2d1c069802318ee162c0068b47005e103469a83ed009e08d40fc80350a32144c01280bb1a1a037c0948cf90256160c2088d2f1526183431b84f7092a126c0548d511aae0b3c20d8d3e804b00345a3804f046a103469a802318ee00946a884111a5e3c9c24a8ad6804b00345a3802f009e08d42068d35004631dc01a8f2305d22aec0924023801a2d1c208802f023620ba006c023004a0032011c50b001b0134001804d18ee008c01b80630e4a356c2048001001a34d410a846f19210136417803700c61c940178039023e099c0298d56805f04cc613808918ee04c4613804d1a5e022463b802f168e2b64110849702a63542044c04d005e00945a3404d8a1600bc63b840f0e4a356c6138b470042013410386790d0219ec00086370c8a18e44f88088809b31dc61383110a0e357a017c04f184e1044697804d005e31dc09a88b1105e101410184970132048c2368d50826b31dc0278235184e1b443418131040d04962088d2e81a7104c6ad404d846a34bc61384131ab604d46af802f04ae09346868cb7081a000469a804d0d0e1b3c0928e92809b1454017804d0a2e33e4198831b037a354424b8e930d8e1b2431b863901a6331c292847306b60d9c413413589461b4436486830c72013c11a880b18ee095c1268d0d057632da099c0371ab504c61858d1e804b0094092cd2f105e046c2848b4a804b34bc0128063024a20bc2028203023600ec0828099184e066c05f84b71a3e34340c68ec103560e7c00485a507ee357c1cb86d1061e1cf432e8e331aa10496697882f080a080c01d8105013202fc25b81ab1a3e0e7c01d8405017e) (ReplayFast.packedGroup 5 0x6c04e80288047031404940218022002a009c0370002004400580131a16008c010803c804700dc008800b0026342c004811b1762001410280f50416042a009c001008a02ac0218013006e002c057811b007e21c4011401584160052010c00b04cd000e00d8003025a017a002c001011a0114005801314b22ec41028112800700dc0168003002200140088415008a05140158020805b0044001841500a600ec08780f7020a01cc163400f801e2f02015c03d000100a608a800c804b0044133401d864e007400a401992220cbc00ac167016600040b3847501ce006c096801b01d214fc07580e509aa387400c801509d602f455f809e80370044012801b1d8200ac000802f0a16000c2838409081e00b401c8029006500e60a48b0708de11d405c80ff1646312c62b808b042900ce0a48121011a30a402d811101f6165c08440299d8205241428a2900660484614803902ce02fc06d80df005203040b785c308f6135c02a40398b2e02d405680d901a201c40f381ca8067052423a80b901fe2c8c6028c4b01162042017c01b004a00040088081006e0082016c50706c100ae021802500363b04325800108ea03ac06780d501ae134431480ef0a6e0332012c01b002e3b0404e80090239006e00d809d0012023476080c30036005c28180a7000211d4089401b9d8201ac760802500d2006a012c02b1f120eb200dc631003617cc0168ec116ca03c4029811f000202c4174808f065e3a5c19f827906fe0094020805700ce024a00dc02d00362bbc7608068805b168c2fc402b8c96140411d4023817603b40658a0d019100662d28e1d1bcd004e00480ab01190046008805f0022104402340118002008c027807500261034031801102060064019811702120de403080d308e2032200cc053003203c404088af064e0b6403780f88023008c029801100ca00e4154841102fe261a011c0130022104408c8de91a5d004e223801100190026142806d00ba008c03f802b0006002466e8285005a004c04b8085050100b60048083001a100414a83e680470134011402b80121c7a011c009050a1c7c0868cdc80130024284850b008a003408d802f00f90026004806d050a017402f400980120a14282800d00ee142c0368023183634c4688830f01e5008e00480590046092c142802d09fe08d4282800d00ee01e40288b1d184a30241ef80490056087c15889a480f30a145a48d5d19723484024802b043e0a3c1588e5519bd014625186c90c721b1c1f5800900b2008c125828509fe08d4282800d00da0414079830f1a3a32ac66885151c2616444f64023850a141401d802301fa3132004c07b00ee))) (q (ReplayFast.packedGroup 3 0xa82006c00106aa00ac00a802480030084000809d00a6003a001c01b0145000663280130402000c000801c800700dc01040018002103c05480010022103c0054001800600dc000801700320034013401780020064006820100220cda006c33f05c50006006801100320c5400b8201062e002401480c70816000401a8d25167a348c0118cac805300640068387067e009a006c2010032005c18b831500520044018823504a60ba44e08009040222ac00483cd040200440068cad046205dc39b8095014100a60108019802600b41008029003100b60088201016d00a60088201003e13ec2ce4027804e007e004801f01c2) (q (ReplayFast.packedGroup 1 0x342c28f800680030004046400d80020dda003c00110d5001601b8021006e004413382350002002400380048007012c60b4001806e004c000800d0006) (ReplayFast.packedGroup 0 0xdc008800b0022001400980090002007c001804d001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21146 : (runProg 6 (evenMask 217) (s21146,get4 s21146 0) p21146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h88 h94 h96 h100 h102 h104 h108 h112 h114
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u100 Z2273 100) 108) 112)
  have u106 := (R u112 (R u108 (R u100 Z2279 100) 108) 112)
  have u124 := (R u112 (R u108 (R u100 Z2285 100) 108) 112)
  have u76 := (R u112 (R u108 (R u100 Z2286 100) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s21146 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4988 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z864,Z5982,Z864,Z864⟩,⟨(R Z1788 u36 36),(R Z7046 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u1 Z199 1),(R Z5182 u107 107),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1074 u81 81) u117 117),Z6342,(R (R Z1074 u81 81) u117 117),(R (R Z1074 u81 81) u117 117)⟩,⟨Z2107,(R Z7238 u94 94),Z2107,Z2107⟩,Z3495⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5356 u106 106),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1300,Z6702,Z1300,Z1300⟩,⟨(R u114 (R u113 Z2572 113) 114),(R (R Z7503 u24 24) u88 88),(R u114 (R u113 Z2572 113) 114),(R u114 (R u113 Z2572 113) 114)⟩,Z3739⟩,⟨⟨(R u79 Z656 79),(R Z5605 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1441 u76 76) u96 96),Z6895,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨(R u49 Z2920 49),Z7650,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4768⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5042 u76 76) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z941,(R (R Z6046 u24 24) u88 88),Z941,Z941⟩,⟨Z1887,(R (R Z7089 u24 24) u88 88),Z1887,Z1887⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u65 Z239 65),(R Z5220 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1109,(R (R Z6386 u24 24) u88 88),Z1109,Z1109⟩,⟨Z2156,Z7289,Z2156,Z2156⟩,Z3561⟩,⟨⟨(R u65 Z446 65),(R Z5417 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1329,Z6742,Z1329,Z1329⟩,⟨(R Z2669 u50 50),(R (R (R Z7521 u24 24) u88 88) u94 94),(R Z2669 u50 50),(R Z2669 u50 50)⟩,Z3830⟩,⟨⟨Z695,(R (R Z5726 u96 96) u107 107),Z695,Z695⟩,⟨Z1499,(R (R Z6947 u24 24) u88 88),Z1499,Z1499⟩,⟨(R Z2991 u50 50),(R Z7711 u94 94),(R Z2991 u50 50),(R Z2991 u50 50)⟩,Z4821⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5076,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z980,Z6095,Z980,Z980⟩,⟨(R u38 Z1933 38),Z7131,(R u38 Z1933 38),(R u38 Z1933 38)⟩,Z3351⟩,⟨⟨(R Z296 u102 102),(R Z5260 u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1171,(R Z6450 u94 94),Z1171,Z1171⟩,⟨(R Z2344 u111 111),(R Z7355 u104 104),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3618⟩,⟨⟨Z491,(R Z5510 u96 96),Z491,Z491⟩,⟨Z1370,(R (R Z6800 u24 24) u88 88),Z1370,Z1370⟩,⟨(R u38 Z2769 38),(R (R Z7545 u24 24) u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3873⟩,⟨⟨(R u15 Z728 15),(R (R Z5838 u106 106) u107 107),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1516,Z6980,Z1516,Z1516⟩,⟨(R u63 Z3128 63),Z7755,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4888 u106 106)⟩⟩,⟨⟨⟨Z139,Z5115,Z139,Z139⟩,⟨(R Z1018 u88 88),Z6199,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2001,Z7199,Z2001,Z2001⟩,Z3437⟩,⟨⟨(R u79 Z341 79),(R Z5305 u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1283 u81 81) u121 121),Z6578,(R (R Z1283 u81 81) u121 121),(R (R Z1283 u81 81) u121 121)⟩,⟨(R u112 Z2390 112),Z7445,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3680⟩,⟨⟨Z567,(R Z5569 u106 106),Z567,Z567⟩,⟨Z1401,Z6846,Z1401,Z1401⟩,⟨(R u127 Z2841 127),(R Z7567 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z4663 u106 106)⟩,⟨⟨(R u79 Z751 79),Z5895,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1627 u24 24),Z7014,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z3199,Z7839,Z3199,Z3199⟩,(R Z4938 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5000 u76 76) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z889 u50 50),Z6018,(R Z889 u50 50),(R Z889 u50 50)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z7054 u24 24) u88 88),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u1 Z207 1),Z5194,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1082,(R (R (R Z6358 u24 24) u88 88) u94 94),Z1082,Z1082⟩,⟨(R (R (R (R Z2133 u97 97) u106 106) u107 107) u121 121),Z7249,(R (R (R (R Z2133 u97 97) u106 106) u107 107) u121 121),(R (R (R (R Z2133 u97 97) u106 106) u107 107) u121 121)⟩,Z3506⟩,⟨⟨Z406,(R (R Z5371 u96 96) u124 124),Z406,Z406⟩,⟨Z1304,Z6714,Z1304,Z1304⟩,⟨(R u114 (R u113 Z2576 113) 114),(R (R Z7508 u24 24) u88 88),(R u114 (R u113 Z2576 113) 114),(R u114 (R u113 Z2576 113) 114)⟩,Z3773⟩,⟨⟨(R u79 Z660 79),(R (R Z5656 u96 96) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R Z6903 u24 24) u88 88),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2932 49),Z7665,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4781⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5054 u76 76) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z960,(R Z6059 u94 94),Z960,Z960⟩,⟨(R (R Z1919 u97 97) u102 102),(R (R Z7094 u24 24) u88 88),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u38 Z262 38),(R Z5229 u107 107),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z6394 u24 24) u88 88),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2302,(R (R Z7308 u24 24) u88 88),Z2302,Z2302⟩,Z3587⟩,⟨⟨(R u65 Z452 65),(R Z5432 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1336 u94 94),(R Z6753 u94 94),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u114 (R u100 Z2685 100) 114),(R (R Z7525 u24 24) u88 88),(R u114 (R u100 Z2685 100) 114),(R u114 (R u100 Z2685 100) 114)⟩,Z3843⟩,⟨⟨Z704,(R (R (R Z5736 u96 96) u106 106) u124 124),Z704,Z704⟩,⟨Z1504,(R (R Z6951 u24 24) u88 88),Z1504,Z1504⟩,⟨(R u63 Z3025 63),(R Z7719 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4827 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5085,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z990,(R (R Z6114 u24 24) u88 88),Z990,Z990⟩,⟨(R u38 Z1937 38),Z7136,(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z3366⟩,⟨⟨(R u15 Z302 15),(R Z5267 u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1180 u88 88),(R Z6494 u94 94),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u38 Z2353 38),(R Z7370 u104 104),(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3633⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5529,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1381,(R (R Z6805 u24 24) u88 88),Z1381,Z1381⟩,⟨(R u114 Z2792 114),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u114 Z2792 114),(R u114 Z2792 114)⟩,Z3878⟩,⟨⟨(R u15 Z733 15),(R Z5844 u106 106),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1520,(R Z6988 u94 94),Z1520,Z1520⟩,⟨(R u127 Z3166 127),Z7763,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4905 u76 76)⟩⟩,⟨⟨⟨Z158,(R Z5136 u124 124),Z158,Z158⟩,⟨Z1023,Z6222,Z1023,Z1023⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z7205 u24 24) u88 88),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,Z3454⟩,⟨⟨Z349,(R Z5312 u124 124),Z349,Z349⟩,⟨Z1288,Z6618,Z1288,Z1288⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7451,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3697⟩,⟨⟨(R Z588 u44 44),(R Z5574 u107 107),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1405,Z6862,Z1405,Z1405⟩,⟨Z2860,Z7593,Z2860,Z2860⟩,(R Z4737 u76 76)⟩,⟨⟨(R u15 Z760 15),(R Z5927 u104 104),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1631 u24 24),(R Z7021 u104 104),(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z3203,(R Z4949 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5009 u76 76) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u114 Z905 114),Z6026,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z7078,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u127 Z3249 127)⟩,⟨⟨Z218,Z5200,Z218,Z218⟩,⟨Z1086,(R (R Z6366 u24 24) u88 88),Z1086,Z1086⟩,⟨Z2142,Z7255,Z2142,Z2142⟩,Z3525⟩,⟨⟨(R u1 Z420 1),(R (R Z5401 u106 106) u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1308,Z6721,Z1308,Z1308⟩,⟨(R u49 Z2596 49),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3799⟩,⟨⟨Z677,(R Z5662 u96 96),Z677,Z677⟩,⟨Z1470,(R Z6910 u104 104),Z1470,Z1470⟩,⟨Z2969,Z7683,Z2969,Z2969⟩,(R Z4788 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5062 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z967 u81 81) u115 115),Z6066,(R (R Z967 u81 81) u115 115),(R (R Z967 u81 81) u115 115)⟩,⟨(R u38 Z1925 38),(R Z7107 u94 94),(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨Z276,Z5235,Z276,Z276⟩,⟨Z1129,(R Z6406 u94 94),Z1129,Z1129⟩,⟨Z2319,(R (R Z7314 u24 24) u88 88),Z2319,Z2319⟩,Z3595⟩,⟨⟨Z470,(R (R Z5462 u96 96) u124 124),Z470,Z470⟩,⟨Z1341,(R (R Z6779 u24 24) u88 88),Z1341,Z1341⟩,⟨(R u49 Z2706 49),(R (R Z7530 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3854⟩,⟨⟨Z712,(R (R Z5750 u96 96) u124 124),Z712,Z712⟩,⟨Z1508,(R (R Z6956 u24 24) u88 88),Z1508,Z1508⟩,⟨Z3082,(R Z7729 u94 94),Z3082,Z3082⟩,(R Z4856 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5102,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1004,Z6134,Z1004,Z1004⟩,⟨(R u38 Z1941 38),Z7162,(R u38 Z1941 38),(R u38 Z1941 38)⟩,Z3397⟩,⟨⟨(R u15 Z315 15),(R (R Z5292 u106 106) u107 107),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1257,(R Z6511 u94 94),Z1257,Z1257⟩,⟨(R u38 Z2357 38),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3641⟩,⟨⟨Z512,(R Z5539 u96 96),Z512,Z512⟩,⟨Z1392,(R Z6829 u94 94),Z1392,Z1392⟩,⟨Z2806,(R (R Z7555 u24 24) u88 88),Z2806,Z2806⟩,Z3882⟩,⟨⟨(R u15 Z741 15),(R (R Z5855 u107 107) u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1553,Z6993,Z1553,Z1553⟩,⟨Z3188,Z7767,Z3188,Z3188⟩,(R Z4923 u76 76)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z5146 u96 96) u124 124),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1048,(R (R Z6238 u24 24) u88 88),Z1048,Z1048⟩,⟨(R u38 Z2034 38),(R (R Z7209 u24 24) u88 88),(R u38 Z2034 38),(R u38 Z2034 38)⟩,Z3463⟩,⟨⟨(R Z374 u24 24),(R Z5333 u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1292,(R Z6642 u104 104),Z1292,Z1292⟩,⟨(R u49 Z2514 49),(R (R Z7491 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3716⟩,⟨⟨(R u15 Z622 15),(R Z5579 u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1409,Z6880,Z1409,Z1409⟩,⟨(R Z2884 u24 24),Z7628,(R Z2884 u24 24),(R Z2884 u24 24)⟩,(R (R Z4744 u76 76) u106 106)⟩,⟨⟨(R u15 Z766 15),Z5954,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7031,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3224,(R (R Z4959 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5036 u76 76) u106 106) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,Z6034,Z922,Z922⟩,⟨(R u38 Z1873 38),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z227 65),Z5205,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1096,(R (R (R Z6374 u24 24) u88 88) u104 104),Z1096,Z1096⟩,⟨Z2146,(R Z7275 u104 104),Z2146,Z2146⟩,Z3542⟩,⟨⟨(R u65 Z434 65),Z5409,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1322,Z6730,Z1322,Z1322⟩,⟨Z2647,(R (R (R Z7516 u24 24) u88 88) u94 94),Z2647,Z2647⟩,Z3820⟩,⟨⟨Z690,(R Z5692 u106 106),Z690,Z690⟩,⟨(R Z1494 u94 94),Z6929,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2984,(R Z7694 u94 94),Z2984,Z2984⟩,(R Z4815 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5070,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z973,Z6079,Z973,Z973⟩,⟨(R u38 Z1929 38),(R Z7120 u94 94),(R u38 Z1929 38),(R u38 Z1929 38)⟩,Z3320⟩,⟨⟨Z287,(R Z5251 u106 106),Z287,Z287⟩,⟨(R Z1153 u24 24),Z6434,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2330,(R (R Z7319 u24 24) u88 88),Z2330,Z2330⟩,Z3614⟩,⟨⟨Z478,(R Z5491 u106 106),Z478,Z478⟩,⟨Z1356,(R (R Z6794 u24 24) u88 88),Z1356,Z1356⟩,⟨Z2753,(R (R (R Z7539 u24 24) u88 88) u104 104),Z2753,Z2753⟩,Z3863⟩,⟨⟨(R Z721 u94 94),(R Z5820 u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1512,Z6972,Z1512,Z1512⟩,⟨(R Z3096 u44 44),Z7746,(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z4883 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5109 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1011,(R (R Z6179 u24 24) u88 88),Z1011,Z1011⟩,⟨(R u38 Z1949 38),Z7171,(R u38 Z1949 38),(R u38 Z1949 38)⟩,Z3417⟩,⟨⟨(R u79 Z331 79),(R Z5297 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1264,Z6563,Z1264,Z1264⟩,⟨Z2367,(R (R Z7407 u24 24) u88 88),Z2367,Z2367⟩,Z3651⟩,⟨⟨(R u15 Z531 15),Z5563,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1397,Z6840,Z1397,Z1397⟩,⟨(R u63 Z2815 63),(R (R Z7563 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4225 u106 106)⟩,⟨⟨(R u79 Z745 79),(R (R Z5862 u107 107) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6998,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z3195,(R Z7820 u104 104),Z3195,Z3195⟩,(R (R Z4930 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z5177 u106 106),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1063,Z6314,Z1063,Z1063⟩,⟨Z2083,(R (R Z7214 u24 24) u88 88),Z2083,Z2083⟩,Z3488⟩,⟨⟨(R Z379 u24 24),Z5340,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1296,Z6670,Z1296,Z1296⟩,⟨(R u114 (R u113 Z2568 113) 114),(R (R Z7499 u24 24) u88 88),(R u114 (R u113 Z2568 113) 114),(R u114 (R u113 Z2568 113) 114)⟩,Z3722⟩,⟨⟨(R u79 Z645 79),(R Z5587 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1413,(R (R Z6887 u24 24) u88 88),Z1413,Z1413⟩,⟨(R (R Z2908 u88 88) u104 104),Z7644,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z4754⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5970,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,Z7038,Z1765,Z1765⟩,(R Z3228 u94 94),(R Z4976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4989 u76 76) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z886 u50 50),Z5994,(R Z886 u50 50),(R Z886 u50 50)⟩,⟨(R Z1789 u36 36),Z7047,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u1 Z200 1),(R Z5190 u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1075 u81 81) u117 117),Z6346,(R (R Z1075 u81 81) u117 117),(R (R Z1075 u81 81) u117 117)⟩,⟨Z2108,(R Z7240 u94 94),Z2108,Z2108⟩,Z3496⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z5362,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1301,Z6706,Z1301,Z1301⟩,⟨(R u114 (R u113 Z2573 113) 114),(R (R Z7504 u24 24) u88 88),(R u114 (R u113 Z2573 113) 114),(R u114 (R u113 Z2573 113) 114)⟩,Z3756⟩,⟨⟨(R u79 Z657 79),(R (R Z5606 u96 96) u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),Z6898,(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2921 49),Z7651,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4773 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5044 u76 76) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z948,Z6050,Z948,Z948⟩,⟨Z1897,(R (R Z7091 u24 24) u88 88),Z1897,Z1897⟩,(R u63 Z3265 63)⟩,⟨⟨Z247,(R Z5224 u96 96),Z247,Z247⟩,⟨Z1112,(R (R Z6387 u24 24) u88 88),Z1112,Z1112⟩,⟨(R Z2212 u44 44),Z7290,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3575⟩,⟨⟨(R u65 Z447 65),(R Z5420 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1330,Z6746,Z1330,Z1330⟩,⟨(R (R Z2670 u36 36) u50 50),(R (R Z7522 u24 24) u88 88),(R (R Z2670 u36 36) u50 50),(R (R Z2670 u36 36) u50 50)⟩,Z3831⟩,⟨⟨Z696,(R Z5729 u96 96),Z696,Z696⟩,⟨Z1501,(R (R (R Z6948 u24 24) u88 88) u94 94),Z1501,Z1501⟩,⟨(R u114 Z3009 114),(R (R Z7714 u94 94) u104 104),(R u114 Z3009 114),(R u114 Z3009 114)⟩,Z4823⟩⟩,⟨⟨⟨Z87,(R Z5077 u96 96),Z87,Z87⟩,⟨Z984,Z6098,Z984,Z984⟩,⟨(R u38 Z1934 38),Z7133,(R u38 Z1934 38),(R u38 Z1934 38)⟩,Z3352⟩,⟨⟨(R Z297 u102 102),(R (R Z5261 u96 96) u106 106),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1176 u88 88),Z6458,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2345 u111 111),Z7356,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3619⟩,⟨⟨Z502,(R Z5519 u124 124),Z502,Z502⟩,⟨Z1371,(R (R Z6802 u24 24) u88 88),Z1371,Z1371⟩,⟨(R u38 Z2773 38),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3874⟩,⟨⟨(R u15 Z730 15),(R (R Z5840 u106 106) u107 107),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1517,(R Z6982 u94 94),Z1517,Z1517⟩,⟨(R u63 Z3140 63),Z7756,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4891 u107 107)⟩⟩,⟨⟨⟨Z141,(R Z5127 u96 96),Z141,Z141⟩,⟨(R Z1019 u88 88),Z6203,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2002,(R (R Z7202 u24 24) u88 88),Z2002,Z2002⟩,Z3446⟩,⟨⟨(R u79 Z343 79),Z5306,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1285 u81 81) u121 121),Z6594,(R (R Z1285 u81 81) u121 121),(R (R Z1285 u81 81) u121 121)⟩,⟨(R (R Z2399 u102 102) u106 106),Z7447,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3684⟩,⟨⟨Z576,(R (R Z5570 u106 106) u124 124),Z576,Z576⟩,⟨Z1402,Z6847,Z1402,Z1402⟩,⟨(R u127 Z2852 127),(R Z7584 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4733 u76 76)⟩,⟨⟨(R u79 Z754 79),(R (R Z5899 u24 24) u88 88),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1628 u24 24),(R Z7018 u104 104),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z3200,Z7841,Z3200,Z3200⟩,(R Z4939 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5001 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z901,Z6022,Z901,Z901⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z7068 u24 24) u88 88),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u1 Z211 1),Z5195,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1083,(R (R Z6361 u24 24) u88 88),Z1083,Z1083⟩,⟨(R (R (R Z2134 u97 97) u106 106) u121 121),(R Z7250 u104 104),(R (R (R Z2134 u97 97) u106 106) u121 121),(R (R (R Z2134 u97 97) u106 106) u121 121)⟩,Z3517⟩,⟨⟨(R u1 Z411 1),(R Z5372 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1305,Z6715,Z1305,Z1305⟩,⟨(R u114 (R u113 Z2577 113) 114),(R (R Z7509 u24 24) u88 88),(R u114 (R u113 Z2577 113) 114),(R u114 (R u113 Z2577 113) 114)⟩,Z3774⟩,⟨⟨Z669,(R (R Z5657 u96 96) u107 107),Z669,Z669⟩,⟨Z1447,(R Z6906 u94 94),Z1447,Z1447⟩,⟨Z2965,(R Z7669 u104 104),Z2965,Z2965⟩,(R Z4782 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5057,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z964 u81 81),Z6061,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u117 117),Z7097,(R (R (R Z1920 u97 97) u102 102) u117 117),(R (R (R Z1920 u97 97) u102 102) u117 117)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u38 Z263 38),Z5232,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z6395 u24 24) u88 88),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2314,(R (R (R Z7309 u24 24) u88 88) u94 94),Z2314,Z2314⟩,Z3589⟩,⟨⟨Z455,(R Z5436 u106 106),Z455,Z455⟩,⟨(R Z1337 u94 94),Z6754,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u114 (R u100 Z2689 100) 114),(R (R Z7527 u24 24) u88 88),(R u114 (R u100 Z2689 100) 114),(R u114 (R u100 Z2689 100) 114)⟩,Z3845⟩,⟨⟨Z706,(R (R Z5737 u96 96) u106 106),Z706,Z706⟩,⟨Z1505,(R (R (R Z6952 u24 24) u88 88) u104 104),Z1505,Z1505⟩,⟨(R u63 Z3037 63),(R Z7720 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4836 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5086 u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z998,Z6118,Z998,Z998⟩,⟨(R u38 Z1938 38),Z7143,(R u38 Z1938 38),(R u38 Z1938 38)⟩,Z3392⟩,⟨⟨(R u15 Z308 15),(R Z5285 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1235,(R Z6498 u94 94),Z1235,Z1235⟩,⟨Z2354,Z7375,Z2354,Z2354⟩,Z3635⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5530 u124 124),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1388,Z6812,Z1388,Z1388⟩,⟨Z2794,(R (R (R Z7551 u24 24) u88 88) u104 104),Z2794,Z2794⟩,Z3879⟩,⟨⟨(R u15 Z734 15),(R (R Z5850 u106 106) u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1521,(R Z6989 u94 94),Z1521,Z1521⟩,⟨Z3177,Z7764,Z3177,Z3177⟩,(R Z4907 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5137,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1025,Z6226,Z1025,Z1025⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z7206 u24 24) u88 88),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,Z3455⟩,⟨⟨Z353,(R Z5320 u106 106),Z353,Z353⟩,⟨Z1289,Z6619,Z1289,Z1289⟩,⟨(R u112 (R u108 Z2492 108) 112),Z7486,(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,Z3699⟩,⟨⟨(R Z590 u44 44),(R (R Z5575 u107 107) u124 124),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1406,(R Z6867 u104 104),Z1406,Z1406⟩,⟨Z2870,Z7595,Z2870,Z2870⟩,(R Z4738 u76 76)⟩,⟨⟨(R u15 Z761 15),Z5939,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7023,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3211,(R (R Z4950 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5010 u76 76) u96 96) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u114 Z908 114),Z6027,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z7080,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z221 65),(R Z5201 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1093,(R (R Z6370 u24 24) u88 88),Z1093,Z1093⟩,⟨Z2143,Z7256,Z2143,Z2143⟩,Z3528⟩,⟨⟨(R u1 Z423 1),(R Z5402 u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1316,Z6723,Z1316,Z1316⟩,⟨(R u49 Z2597 49),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3800⟩,⟨⟨Z683,(R Z5688 u106 106),Z683,Z683⟩,⟨Z1471,Z6914,Z1471,Z1471⟩,⟨Z2977,(R Z7689 u94 94),Z2977,Z2977⟩,(R Z4792 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5065,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z969 u81 81) u115 115),Z6067,(R (R Z969 u81 81) u115 115),(R (R Z969 u81 81) u115 115)⟩,⟨(R u38 Z1926 38),Z7108,(R u38 Z1926 38),(R u38 Z1926 38)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨Z281,(R Z5236 u96 96),Z281,Z281⟩,⟨Z1141,Z6414,Z1141,Z1141⟩,⟨Z2326,(R (R Z7316 u24 24) u88 88),Z2326,Z2326⟩,Z3598⟩,⟨⟨Z471,(R Z5481 u106 106),Z471,Z471⟩,⟨Z1343,Z6783,Z1343,Z1343⟩,⟨(R u49 Z2707 49),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3858⟩,⟨⟨Z715,(R Z5751 u96 96),Z715,Z715⟩,⟨Z1509,(R (R Z6957 u24 24) u88 88),Z1509,Z1509⟩,⟨Z3086,Z7739,Z3086,Z3086⟩,(R (R Z4857 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5103,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1005,Z6155,Z1005,Z1005⟩,⟨(R u38 Z1942 38),Z7167,(R u38 Z1942 38),(R u38 Z1942 38)⟩,Z3399⟩,⟨⟨(R u15 Z318 15),(R Z5293 u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1259,Z6539,Z1259,Z1259⟩,⟨Z2358,(R (R Z7401 u24 24) u88 88),Z2358,Z2358⟩,Z3642⟩,⟨⟨(R u15 Z518 15),(R (R Z5540 u96 96) u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1393,(R Z6835 u94 94),Z1393,Z1393⟩,⟨(R u63 Z2808 63),(R (R Z7556 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3883⟩,⟨⟨(R u79 Z742 79),(R Z5856 u107 107),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6994 u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z3190,Z7768,Z3190,Z3190⟩,(R Z4924 u76 76)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z5147 u96 96),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1051,(R (R Z6294 u24 24) u88 88),Z1051,Z1051⟩,⟨Z2040,(R (R Z7211 u24 24) u88 88),Z2040,Z2040⟩,Z3464⟩,⟨⟨(R Z376 u24 24),Z5337,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1293,Z6663,Z1293,Z1293⟩,⟨(R u49 Z2515 49),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3718⟩,⟨⟨(R u15 Z633 15),(R Z5584 u124 124),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1410,Z6883,Z1410,Z1410⟩,⟨Z2886,(R Z7633 u94 94),Z2886,Z2886⟩,(R Z4748 u76 76)⟩,⟨⟨(R u79 Z786 79),Z5955,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1712,Z7033,Z1712,Z1712⟩,(R Z3225 u94 94),(R Z4966 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5039 u76 76) u106 106),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z934,Z6035,Z934,Z934⟩,⟨(R u38 Z1874 38),(R (R Z7085 u24 24) u88 88),(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z232 65),(R Z5206 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1100 u24 24),(R (R (R Z6375 u24 24) u88 88) u104 104),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2153,(R Z7276 u104 104),Z2153,Z2153⟩,Z3553⟩,⟨⟨(R u65 Z437 65),Z5411,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1323,Z6731,Z1323,Z1323⟩,⟨Z2652,(R (R (R Z7518 u24 24) u88 88) u94 94),Z2652,Z2652⟩,Z3823⟩,⟨⟨Z691,(R Z5705 u124 124),Z691,Z691⟩,⟨(R Z1495 u94 94),(R (R Z6932 u24 24) u88 88),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2987 u50 50),(R Z7695 u94 94),(R Z2987 u50 50),(R Z2987 u50 50)⟩,Z4818⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5071 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z974,Z6090,Z974,Z974⟩,⟨(R u38 Z1930 38),(R (R Z7121 u94 94) u104 104),(R u38 Z1930 38),(R u38 Z1930 38)⟩,Z3324⟩,⟨⟨Z290,Z5255,Z290,Z290⟩,⟨(R Z1154 u24 24),Z6438,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2331,(R Z7343 u94 94),Z2331,Z2331⟩,Z3615⟩,⟨⟨Z480,(R (R Z5492 u106 106) u124 124),Z480,Z480⟩,⟨Z1364,(R (R (R Z6795 u24 24) u88 88) u94 94),Z1364,Z1364⟩,⟨Z2755,(R (R Z7542 u24 24) u88 88),Z2755,Z2755⟩,Z3864⟩,⟨⟨(R Z722 u94 94),(R Z5823 u107 107),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1513,Z6974,Z1513,Z1513⟩,⟨(R u63 Z3125 63),(R Z7750 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4884 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5112,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1012,Z6182,Z1012,Z1012⟩,⟨(R u38 Z1950 38),(R (R Z7174 u24 24) u88 88),(R u38 Z1950 38),(R u38 Z1950 38)⟩,Z3418⟩,⟨⟨(R u79 Z334 79),(R Z5300 u107 107),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1267,Z6570,Z1267,Z1267⟩,⟨(R u38 Z2368 38),(R (R Z7408 u24 24) u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3661⟩,⟨⟨(R u79 Z550 79),(R Z5564 u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1398,(R Z6841 u104 104),Z1398,Z1398⟩,⟨(R u63 Z2826 63),(R (R Z7564 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4311⟩,⟨⟨(R u79 Z747 79),(R Z5866 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6999,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z3196,(R Z7829 u104 104),Z3196,Z3196⟩,(R Z4934 u76 76)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z5178 u107 107),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1070 u81 81),Z6318,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2084,Z7215,Z2084,Z2084⟩,Z3489⟩,⟨⟨Z380,(R Z5341 u96 96),Z380,Z380⟩,⟨Z1297,Z6691,Z1297,Z1297⟩,⟨(R u114 (R u113 Z2569 113) 114),(R (R Z7500 u24 24) u88 88),(R u114 (R u113 Z2569 113) 114),(R u114 (R u113 Z2569 113) 114)⟩,Z3724⟩,⟨⟨(R u79 Z646 79),(R Z5591 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1414,(R Z6890 u94 94),Z1414,Z1414⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7645 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,(R Z4757 u96 96)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5974 u24 24) u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1782,(R (R Z7039 u24 24) u88 88),Z1782,Z1782⟩,(R Z3229 u94 94),(R (R Z4977 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4991 u76 76) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z887 u50 50),Z6006,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u100 Z1798 100),Z7051,(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u1 Z201 1),Z5191,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1076,(R (R Z6350 u24 24) u88 88),Z1076,Z1076⟩,⟨(R (R (R (R Z2130 u97 97) u106 106) u107 107) u121 121),(R Z7244 u94 94),(R (R (R (R Z2130 u97 97) u106 106) u107 107) u121 121),(R (R (R (R Z2130 u97 97) u106 106) u107 107) u121 121)⟩,Z3498⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z5366 u96 96) u106 106),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1302,Z6710,Z1302,Z1302⟩,⟨(R u114 (R u113 Z2574 113) 114),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u114 (R u113 Z2574 113) 114),(R u114 (R u113 Z2574 113) 114)⟩,Z3763⟩,⟨⟨(R u79 Z658 79),(R Z5635 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1444 u76 76) u124 124),Z6899,(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,⟨(R u49 Z2927 49),(R Z7660 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R Z4777 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5045 u76 76) u107 107) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z949,Z6054,Z949,Z949⟩,⟨Z1912,(R (R Z7092 u24 24) u88 88),Z1912,Z1912⟩,(R u63 Z3266 63)⟩,⟨⟨(R u38 Z256 38),Z5227,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1121,(R (R Z6390 u24 24) u88 88),Z1121,Z1121⟩,⟨(R Z2214 u44 44),(R (R Z7293 u24 24) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3578⟩,⟨⟨(R u65 Z449 65),(R Z5424 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1334,Z6747,Z1334,Z1334⟩,⟨(R (R Z2671 u36 36) u50 50),(R (R Z7523 u24 24) u88 88),(R (R Z2671 u36 36) u50 50),(R (R Z2671 u36 36) u50 50)⟩,Z3832⟩,⟨⟨Z697,(R (R (R Z5732 u96 96) u106 106) u107 107),Z697,Z697⟩,⟨Z1502,(R (R Z6949 u24 24) u88 88),Z1502,Z1502⟩,⟨(R (R (R Z3014 u106 106) u121 121) u124 124),(R (R Z7716 u94 94) u104 104),(R (R (R Z3014 u106 106) u121 121) u124 124),(R (R (R Z3014 u106 106) u121 121) u124 124)⟩,(R Z4824 u124 124)⟩⟩,⟨⟨⟨Z88,(R Z5081 u106 106),Z88,Z88⟩,⟨Z985,Z6103,Z985,Z985⟩,⟨(R u38 Z1935 38),Z7134,(R u38 Z1935 38),(R u38 Z1935 38)⟩,Z3357⟩,⟨⟨(R Z298 u102 102),(R Z5265 u96 96),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1177 u88 88),(R Z6466 u104 104),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2347 u111 111),Z7360,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3620⟩,⟨⟨(R Z506 u76 76),(R Z5521 u96 96),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1375,(R (R Z6803 u24 24) u88 88),Z1375,Z1375⟩,⟨(R Z2775 u50 50),(R (R (R Z7548 u24 24) u88 88) u104 104),(R Z2775 u50 50),(R Z2775 u50 50)⟩,Z3875⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5841 u106 106) u107 107) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1518,(R (R Z6985 u94 94) u104 104),Z1518,Z1518⟩,⟨(R u127 Z3153 127),Z7757,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4901 u124 124)⟩⟩,⟨⟨⟨Z146,(R Z5131 u106 106),Z146,Z146⟩,⟨(R Z1021 u88 88),(R Z6206 u104 104),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2016,(R (R Z7203 u24 24) u88 88),Z2016,Z2016⟩,Z3451⟩,⟨⟨(R u79 Z344 79),(R Z5310 u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1286 u81 81) u121 121),Z6595,(R (R Z1286 u81 81) u121 121),(R (R Z1286 u81 81) u121 121)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7449,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3686⟩,⟨⟨Z579,(R Z5571 u106 106),Z579,Z579⟩,⟨Z1403,(R Z6856 u104 104),Z1403,Z1403⟩,⟨(R (R Z2855 u115 115) u117 117),(R Z7587 u94 94),(R (R Z2855 u115 115) u117 117),(R (R Z2855 u115 115) u117 117)⟩,(R Z4734 u76 76)⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5915,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1629,(R Z7019 u104 104),Z1629,Z1629⟩,⟨Z3201,Z7850,Z3201,Z3201⟩,(R (R Z4941 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5005 u76 76) u96 96) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u114 Z903 114),Z6023,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z7072,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u1 Z212 1),Z5196,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1084,(R (R Z6362 u24 24) u88 88),Z1084,Z1084⟩,⟨(R (R (R Z2135 u97 97) u107 107) u121 121),Z7251,(R (R (R Z2135 u97 97) u107 107) u121 121),(R (R (R Z2135 u97 97) u107 107) u121 121)⟩,Z3521⟩,⟨⟨(R u1 Z414 1),(R Z5390 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1306,(R (R Z6717 u24 24) u88 88),Z1306,Z1306⟩,⟨(R u114 Z2593 114),(R (R Z7510 u24 24) u88 88),(R u114 Z2593 114),(R u114 Z2593 114)⟩,Z3793⟩,⟨⟨Z671,(R Z5660 u96 96),Z671,Z671⟩,⟨Z1452,Z6907,Z1452,Z1452⟩,⟨Z2966,(R Z7671 u104 104),Z2966,Z2966⟩,Z4783⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5059,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z965 u81 81) u115 115),Z6062,(R (R Z965 u81 81) u115 115),(R (R Z965 u81 81) u115 115)⟩,⟨(R (R (R Z1922 u97 97) u102 102) u117 117),Z7099,(R (R (R Z1922 u97 97) u102 102) u117 117),(R (R (R Z1922 u97 97) u102 102) u117 117)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u38 Z267 38),(R Z5233 u124 124),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1127 u94 94),(R (R Z6398 u24 24) u88 88),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2316,(R (R Z7310 u24 24) u88 88),Z2316,Z2316⟩,Z3591⟩,⟨⟨Z459,(R Z5447 u106 106),Z459,Z459⟩,⟨(R Z1339 u94 94),(R (R Z6765 u24 24) u88 88),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u100 Z2692 100),(R (R Z7528 u24 24) u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3847⟩,⟨⟨Z708,(R (R Z5738 u96 96) u107 107),Z708,Z708⟩,⟨Z1506,(R (R Z6953 u24 24) u88 88),Z1506,Z1506⟩,⟨(R (R (R (R Z3068 u107 107) u115 115) u121 121) u124 124),(R Z7727 u94 94),(R (R (R (R Z3068 u107 107) u115 115) u121 121) u124 124),(R (R (R (R Z3068 u107 107) u115 115) u121 121) u124 124)⟩,(R Z4851 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5087,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z999,(R Z6127 u94 94),Z999,Z999⟩,⟨(R u38 Z1939 38),Z7159,(R u38 Z1939 38),(R u38 Z1939 38)⟩,Z3393⟩,⟨⟨(R u15 Z309 15),(R Z5286 u107 107),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1248,(R Z6503 u94 94),Z1248,Z1248⟩,⟨Z2355,(R Z7381 u104 104),Z2355,Z2355⟩,Z3637⟩,⟨⟨(R Z510 u106 106),Z5531,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1389,Z6816,Z1389,Z1389⟩,⟨(R u114 Z2797 114),(R (R Z7553 u24 24) u88 88),(R u114 Z2797 114),(R u114 Z2797 114)⟩,Z3880⟩,⟨⟨(R u15 Z735 15),(R Z5851 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1522,(R Z6990 u94 94),Z1522,Z1522⟩,⟨Z3182,Z7765,Z3182,Z3182⟩,(R Z4918 u76 76)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5141 u96 96) u106 106),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1039,Z6227,Z1039,Z1039⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z7207 u24 24) u88 88),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,Z3456⟩,⟨⟨Z360,Z5328,Z360,Z360⟩,⟨Z1290,Z6622,Z1290,Z1290⟩,⟨(R u112 (R u108 Z2493 108) 112),(R (R Z7489 u24 24) u88 88),(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,Z3703⟩,⟨⟨(R u15 Z620 15),(R Z5576 u107 107),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1407,Z6870,Z1407,Z1407⟩,⟨Z2871,(R Z7614 u104 104),Z2871,Z2871⟩,(R (R Z4740 u76 76) u96 96)⟩,⟨⟨(R u15 Z763 15),Z5943,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7024,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3217,(R Z4952 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5030 u76 76) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z911 u81 81),Z6030,(R Z911 u81 81),(R Z911 u81 81)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z7082 u24 24) u88 88),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z225 65),(R Z5202 u107 107),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1094,(R (R Z6371 u24 24) u88 88),Z1094,Z1094⟩,⟨Z2144,(R Z7265 u104 104),Z2144,Z2144⟩,Z3531⟩,⟨⟨(R u1 Z424 1),(R Z5405 u107 107),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1317,Z6728,Z1317,Z1317⟩,⟨(R u49 Z2598 49),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3810⟩,⟨⟨Z688,(R Z5690 u106 106),Z688,Z688⟩,⟨Z1490,(R (R Z6918 u24 24) u88 88),Z1490,Z1490⟩,⟨Z2978,(R (R Z7690 u94 94) u104 104),Z2978,Z2978⟩,(R Z4797 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5066 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z970,Z6070,Z970,Z970⟩,⟨(R u38 Z1927 38),Z7112,(R u38 Z1927 38),(R u38 Z1927 38)⟩,Z3317⟩,⟨⟨Z284,(R Z5245 u124 124),Z284,Z284⟩,⟨Z1142,(R Z6422 u104 104),Z1142,Z1142⟩,⟨Z2327,(R (R Z7317 u24 24) u88 88),Z2327,Z2327⟩,Z3602⟩,⟨⟨Z472,(R (R Z5488 u106 106) u107 107),Z472,Z472⟩,⟨Z1350,Z6791,Z1350,Z1350⟩,⟨(R u49 Z2718 49),(R (R Z7537 u24 24) u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3860⟩,⟨⟨(R Z718 u94 94),(R (R Z5752 u96 96) u124 124),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1510,(R (R Z6958 u24 24) u88 88),Z1510,Z1510⟩,⟨(R Z3092 u44 44),(R Z7741 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4876 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5104 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1006,Z6163,Z1006,Z1006⟩,⟨(R u38 Z1943 38),Z7169,(R u38 Z1943 38),(R u38 Z1943 38)⟩,Z3412⟩,⟨⟨(R u15 Z320 15),(R Z5295 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1260,Z6555,Z1260,Z1260⟩,⟨(R u38 Z2365 38),(R (R Z7403 u24 24) u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3644⟩,⟨⟨(R u15 Z519 15),(R Z5541 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1394,(R Z6836 u94 94),Z1394,Z1394⟩,⟨(R u63 Z2811 63),(R (R Z7561 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3885⟩,⟨⟨(R u79 Z743 79),(R (R Z5860 u107 107) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6995,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z3192,(R Z7801 u104 104),Z3192,Z3192⟩,(R (R Z4926 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z5166 u107 107),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1052,Z6298,Z1052,Z1052⟩,⟨(R u38 Z2046 38),(R (R Z7212 u24 24) u88 88),(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z3465⟩,⟨⟨(R Z377 u24 24),(R Z5338 u124 124),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1294,Z6666,Z1294,Z1294⟩,⟨(R u49 Z2518 49),(R (R Z7495 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3719⟩,⟨⟨(R u15 Z634 15),Z5585,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1411,Z6884,Z1411,Z1411⟩,⟨(R Z2906 u104 104),(R Z7637 u94 94),(R Z2906 u104 104),(R Z2906 u104 104)⟩,(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z5962,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u38 Z1730 38),Z7034,(R u38 Z1730 38),(R u38 Z1730 38)⟩,(R Z3226 u94 94),(R (R Z4968 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z5040 u76 76) u106 106) u124 124),Z35,Z35⟩,⟨Z935,Z6042,Z935,Z935⟩,⟨(R u38 Z1875 38),(R (R Z7087 u24 24) u88 88),(R u38 Z1875 38),(R u38 Z1875 38)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z237 65),Z5207,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1102 u24 24),(R (R Z6378 u24 24) u88 88),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2154,Z7279,Z2154,Z2154⟩,Z3557⟩,⟨⟨(R u65 Z440 65),(R Z5415 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1324,(R (R Z6734 u24 24) u88 88),Z1324,Z1324⟩,⟨Z2654,(R (R (R Z7519 u24 24) u88 88) u94 94),Z2654,Z2654⟩,Z3826⟩,⟨⟨Z693,Z5706,Z693,Z693⟩,⟨(R Z1496 u94 94),Z6936,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2989 u50 50),(R (R Z7705 u94 94) u104 104),(R Z2989 u50 50),(R Z2989 u50 50)⟩,(R Z4819 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5072,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z978,Z6091,Z978,Z978⟩,⟨(R u38 Z1931 38),(R Z7127 u94 94),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3325⟩,⟨⟨Z294,(R Z5256 u124 124),Z294,Z294⟩,⟨Z1167,Z6442,Z1167,Z1167⟩,⟨(R Z2342 u111 111),(R Z7350 u94 94),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3616⟩,⟨⟨Z483,(R Z5493 u106 106),Z483,Z483⟩,⟨Z1366,(R (R Z6796 u24 24) u88 88),Z1366,Z1366⟩,⟨(R u38 Z2756 38),(R (R Z7543 u24 24) u88 88),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3866⟩,⟨⟨(R Z723 u94 94),(R Z5827 u107 107),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1514,(R Z6975 u104 104),Z1514,Z1514⟩,⟨(R u63 Z3126 63),(R Z7751 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4886 u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5113 u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1016,Z6186,Z1016,Z1016⟩,⟨Z1977,(R Z7177 u94 94),Z1977,Z1977⟩,Z3420⟩,⟨⟨(R u79 Z335 79),(R (R Z5301 u107 107) u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1273,Z6571,Z1273,Z1273⟩,⟨(R u112 Z2377 112),(R (R Z7409 u24 24) u88 88),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3672⟩,⟨⟨(R u79 Z555 79),(R (R Z5566 u106 106) u107 107),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1399,Z6842,Z1399,Z1399⟩,⟨Z2829,(R (R Z7565 u24 24) u88 88),Z2829,Z2829⟩,(R Z4341 u106 106)⟩,⟨⟨(R u79 Z748 79),Z5879,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7000,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z3197,(R Z7831 u104 104),Z3197,Z3197⟩,(R (R Z4935 u76 76) u124 124)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5180 u107 107),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1071 u81 81) u117 117),Z6326,(R (R Z1071 u81 81) u117 117),(R (R Z1071 u81 81) u117 117)⟩,⟨Z2096,(R Z7216 u94 94),Z2096,Z2096⟩,Z3491⟩,⟨⟨Z390,(R Z5350 u124 124),Z390,Z390⟩,⟨Z1298,Z6694,Z1298,Z1298⟩,⟨(R u114 (R u113 Z2570 113) 114),(R (R (R Z7501 u24 24) u88 88) u94 94),(R u114 (R u113 Z2570 113) 114),(R u114 (R u113 Z2570 113) 114)⟩,Z3733⟩,⟨⟨(R u79 Z647 79),Z5597,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1418,Z6891,Z1418,Z1418⟩,⟨(R (R Z2910 u88 88) u104 104),Z7646,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,(R Z4761 u106 106)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5975 u24 24) u88 88),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1786 u36 36),Z7040,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u63 Z3232 63),(R Z4978 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4995 u76 76) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z888 u50 50),Z6014,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R (R (R Z1817 u97 97) u107 107) u115 115),Z7052,(R (R (R Z1817 u97 97) u107 107) u115 115),(R (R (R Z1817 u97 97) u107 107) u115 115)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u1 Z206 1),(R Z5192 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1081,(R (R Z6354 u24 24) u88 88),Z1081,Z1081⟩,⟨(R (R (R Z2131 u97 97) u106 106) u107 107),(R Z7245 u94 94),(R (R (R Z2131 u97 97) u106 106) u107 107),(R (R (R Z2131 u97 97) u106 106) u107 107)⟩,Z3505⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z5370 u96 96),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1303,Z6713,Z1303,Z1303⟩,⟨(R u114 (R u113 Z2575 113) 114),(R (R Z7506 u24 24) u88 88),(R u114 (R u113 Z2575 113) 114),(R u114 (R u113 Z2575 113) 114)⟩,Z3765⟩,⟨⟨(R u79 Z659 79),(R Z5650 u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),Z6900,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2930 49),Z7663,(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R Z4778 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5046 u76 76) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z951,(R Z6058 u94 94),Z951,Z951⟩,⟨(R (R (R Z1918 u97 97) u102 102) u117 117),(R (R Z7093 u24 24) u88 88),(R (R (R Z1918 u97 97) u102 102) u117 117),(R (R (R Z1918 u97 97) u102 102) u117 117)⟩,(R u63 Z3268 63)⟩,⟨⟨Z261,(R Z5228 u106 106),Z261,Z261⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z6391 u24 24) u88 88),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2295,(R (R Z7307 u24 24) u88 88),Z2295,Z2295⟩,Z3579⟩,⟨⟨(R u65 Z450 65),(R Z5429 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1335 u94 94),(R (R Z6750 u24 24) u88 88),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R Z2673 u36 36) u50 50),(R (R (R Z7524 u24 24) u88 88) u104 104),(R (R Z2673 u36 36) u50 50),(R (R Z2673 u36 36) u50 50)⟩,Z3842⟩,⟨⟨Z702,(R (R Z5735 u96 96) u106 106),Z702,Z702⟩,⟨Z1503,(R (R Z6950 u24 24) u88 88),Z1503,Z1503⟩,⟨(R u63 Z3024 63),(R (R Z7717 u94 94) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4825⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5082 u107 107),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z986,Z6110,Z986,Z986⟩,⟨(R u38 Z1936 38),Z7135,(R u38 Z1936 38),(R u38 Z1936 38)⟩,Z3359⟩,⟨⟨(R Z299 u102 102),(R (R Z5266 u96 96) u124 124),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1179 u88 88),Z6482,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2348,(R Z7363 u104 104),Z2348,Z2348⟩,Z3632⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5525 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1376,(R (R Z6804 u24 24) u88 88),Z1376,Z1376⟩,⟨(R u114 Z2790 114),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u114 Z2790 114),(R u114 Z2790 114)⟩,Z3876⟩,⟨⟨(R u15 Z732 15),(R (R Z5842 u106 106) u107 107),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1519,(R Z6986 u94 94),Z1519,Z1519⟩,⟨(R u127 Z3154 127),Z7758,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4904 u76 76)⟩⟩,⟨⟨⟨Z152,Z5135,Z152,Z152⟩,⟨(R Z1022 u88 88),Z6211,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R (R Z7204 u24 24) u88 88) u94 94),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,Z3452⟩,⟨⟨(R u79 Z346 79),Z5311,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1287 u81 81) u121 121),Z6598,(R (R Z1287 u81 81) u121 121),(R (R Z1287 u81 81) u121 121)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7450,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3694⟩,⟨⟨Z586,(R Z5572 u107 107),Z586,Z586⟩,⟨Z1404,Z6861,Z1404,Z1404⟩,⟨Z2859,(R Z7590 u104 104),Z2859,Z2859⟩,(R Z4735 u76 76)⟩,⟨⟨(R u15 Z759 15),Z5919,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1630 u24 24),(R Z7020 u104 104),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z3202,Z7851,Z3202,Z3202⟩,(R (R Z4945 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5006 u76 76) u96 96) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z904,Z6025,Z904,Z904⟩,⟨(R u108 (R u100 Z1858 100) 108),Z7076,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u1 Z213 1),(R Z5197 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1085,(R (R Z6363 u24 24) u88 88),Z1085,Z1085⟩,⟨Z2141,Z7253,Z2141,Z2141⟩,Z3522⟩,⟨⟨(R u1 Z415 1),(R Z5400 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1307,(R Z6720 u94 94),Z1307,Z1307⟩,⟨(R u49 Z2595 49),(R (R Z7511 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3794⟩,⟨⟨Z676,(R (R Z5661 u96 96) u124 124),Z676,Z676⟩,⟨Z1454,Z6909,Z1454,Z1454⟩,⟨Z2968,Z7677,Z2968,Z2968⟩,Z4787⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5061,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z966 u81 81) u115 115),Z6063,(R (R Z966 u81 81) u115 115),(R (R Z966 u81 81) u115 115)⟩,⟨(R (R Z1923 u97 97) u117 117),Z7106,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R u127 Z3292 127)⟩,⟨⟨Z275,Z5234,Z275,Z275⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z6399 u24 24) u88 88),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2318,(R (R (R Z7313 u24 24) u88 88) u104 104),Z2318,Z2318⟩,Z3593⟩,⟨⟨Z463,(R (R Z5457 u96 96) u106 106),Z463,Z463⟩,⟨(R Z1340 u94 94),(R Z6768 u94 94),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u49 Z2701 49),(R (R Z7529 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3848⟩,⟨⟨Z710,(R (R (R Z5741 u96 96) u107 107) u124 124),Z710,Z710⟩,⟨Z1507,(R (R Z6955 u24 24) u88 88),Z1507,Z1507⟩,⟨Z3073,(R Z7728 u94 94),Z3073,Z3073⟩,(R (R Z4852 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5095 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1000,Z6131,Z1000,Z1000⟩,⟨(R u38 Z1940 38),Z7160,(R u38 Z1940 38),(R u38 Z1940 38)⟩,Z3395⟩,⟨⟨(R u15 Z314 15),(R Z5290 u124 124),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1256,(R (R Z6507 u94 94) u104 104),Z1256,Z1256⟩,⟨(R u38 Z2356 38),(R (R Z7399 u24 24) u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3639⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5535 u96 96) u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1390,Z6817,Z1390,Z1390⟩,⟨(R (R Z2803 u102 102) u117 117),(R (R Z7554 u24 24) u88 88),(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,Z3881⟩,⟨⟨(R u15 Z737 15),(R Z5854 u107 107),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1525,(R Z6991 u94 94),Z1525,Z1525⟩,⟨Z3186,Z7766,Z3186,Z3186⟩,(R Z4921 u76 76)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z5145 u96 96),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1045,Z6230,Z1045,Z1045⟩,⟨(R u38 Z2033 38),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u38 Z2033 38),(R u38 Z2033 38)⟩,Z3458⟩,⟨⟨Z366,(R Z5329 u96 96),Z366,Z366⟩,⟨Z1291,Z6623,Z1291,Z1291⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,Z3706⟩,⟨⟨(R u15 Z621 15),Z5578,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1408,Z6873,Z1408,Z1408⟩,⟨(R Z2883 u24 24),(R Z7616 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,(R Z4743 u76 76)⟩,⟨⟨(R u15 Z764 15),Z5947,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7026,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3220,(R (R Z4955 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5033 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,Z6031,Z917,Z917⟩,⟨Z1871,(R (R Z7083 u24 24) u88 88),Z1871,Z1871⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z226 65),Z5203,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,(R (R (R Z6373 u24 24) u88 88) u104 104),Z1095,Z1095⟩,⟨Z2145,Z7270,Z2145,Z2145⟩,Z3536⟩,⟨⟨(R u1 Z426 1),(R Z5407 u107 107),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1318,Z6729,Z1318,Z1318⟩,⟨(R u49 Z2610 49),(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3813⟩,⟨⟨Z689,(R (R Z5691 u106 106) u124 124),Z689,Z689⟩,⟨Z1491,(R Z6921 u94 94),Z1491,Z1491⟩,⟨Z2981,(R Z7693 u94 94),Z2981,Z2981⟩,(R Z4806 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5067 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z972,Z6078,Z972,Z972⟩,⟨(R u38 Z1928 38),Z7117,(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z3318⟩,⟨⟨Z285,(R Z5247 u96 96),Z285,Z285⟩,⟨Z1148,Z6426,Z1148,Z1148⟩,⟨Z2329,(R (R Z7318 u24 24) u88 88),Z2329,Z2329⟩,Z3613⟩,⟨⟨Z475,(R Z5489 u106 106),Z475,Z475⟩,⟨Z1355,Z6792,Z1355,Z1355⟩,⟨(R u49 Z2719 49),(R (R Z7538 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3861⟩,⟨⟨(R Z720 u94 94),(R (R Z5817 u106 106) u107 107),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1511,Z6968,Z1511,Z1511⟩,⟨(R Z3094 u44 44),Z7745,(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4881 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5108 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1010,(R (R Z6178 u24 24) u88 88),Z1010,Z1010⟩,⟨(R u38 Z1944 38),Z7170,(R u38 Z1944 38),(R u38 Z1944 38)⟩,Z3413⟩,⟨⟨(R u79 Z328 79),(R (R Z5296 u106 106) u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1262,Z6559,Z1262,Z1262⟩,⟨(R u38 Z2366 38),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3649⟩,⟨⟨(R u15 Z525 15),(R Z5559 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1395,(R Z6837 u94 94),Z1395,Z1395⟩,⟨(R u63 Z2814 63),(R (R Z7562 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3886⟩,⟨⟨(R u79 Z744 79),(R Z5861 u107 107),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6997,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z3194,(R Z7819 u104 104),Z3194,Z3194⟩,(R Z4929 u76 76)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z5175 u106 106),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1057,Z6310,Z1057,Z1057⟩,⟨(R (R Z2055 u36 36) u48 48),(R (R Z7213 u24 24) u88 88),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,Z3467⟩,⟨⟨(R Z378 u24 24),Z5339,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1295,Z6667,Z1295,Z1295⟩,⟨(R (R u49 Z2524 49) u50 50),(R (R Z7497 u24 24) u88 88),(R (R u49 Z2524 49) u50 50),(R (R u49 Z2524 49) u50 50)⟩,Z3721⟩,⟨⟨Z643,(R Z5586 u124 124),Z643,Z643⟩,⟨Z1412,Z6886,Z1412,Z1412⟩,⟨(R Z2907 u88 88),(R Z7642 u94 94),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z4751⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z5963,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R (R Z1736 u36 36) u50 50),Z7035,(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,(R Z3227 u94 94),(R (R Z4972 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5041 u76 76) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z940,Z6043,Z940,Z940⟩,⟨(R u38 Z1881 38),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u38 Z1881 38),(R u38 Z1881 38)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z238 65),(R Z5215 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1108,(R (R Z6379 u24 24) u88 88),Z1108,Z1108⟩,⟨Z2155,Z7282,Z2155,Z2155⟩,Z3560⟩,⟨⟨(R u65 Z441 65),Z5416,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1328,Z6738,Z1328,Z1328⟩,⟨Z2665,(R (R (R Z7520 u24 24) u88 88) u94 94),Z2665,Z2665⟩,Z3829⟩,⟨⟨Z694,(R Z5707 u124 124),Z694,Z694⟩,⟨(R Z1497 u94 94),Z6943,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2990 u50 50),(R Z7708 u94 94),(R Z2990 u50 50),(R Z2990 u50 50)⟩,(R Z4820 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5074,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z979,Z6094,Z979,Z979⟩,⟨(R u38 Z1932 38),Z7129,(R u38 Z1932 38),(R u38 Z1932 38)⟩,Z3328⟩,⟨⟨(R Z295 u102 102),Z5257,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1168,Z6446,Z1168,Z1168⟩,⟨(R Z2343 u111 111),Z7354,(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3617⟩,⟨⟨Z484,Z5509,Z484,Z484⟩,⟨Z1369,(R (R (R Z6799 u24 24) u88 88) u104 104),Z1369,Z1369⟩,⟨(R u38 Z2767 38),(R (R Z7544 u24 24) u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3868⟩,⟨⟨(R u15 Z726 15),(R Z5835 u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1515,Z6978,Z1515,Z1515⟩,⟨(R u63 Z3127 63),(R Z7752 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4887 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5114,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1017 u88 88),(R Z6190 u94 94),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1978,(R (R Z7188 u24 24) u88 88),Z1978,Z1978⟩,Z3434⟩,⟨⟨(R u79 Z340 79),(R Z5302 u107 107),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1282 u81 81),(R Z6574 u104 104),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u112 Z2378 112),(R (R Z7410 u24 24) u88 88),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3677⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z5567 u106 106),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1400,Z6844,Z1400,Z1400⟩,⟨(R u127 Z2840 127),(R (R Z7566 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z4661 u106 106)⟩,⟨⟨(R u79 Z749 79),Z5887,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7009 u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z3198,Z7837,Z3198,Z3198⟩,(R Z4936 u76 76)⟩⟩,⟨⟨⟨Z194,(R (R Z5181 u107 107) u124 124),Z194,Z194⟩,⟨(R (R Z1072 u81 81) u117 117),Z6334,(R (R Z1072 u81 81) u117 117),(R (R Z1072 u81 81) u117 117)⟩,⟨Z2104,(R Z7227 u94 94),Z2104,Z2104⟩,Z3493⟩,⟨⟨(R Z401 u104 104),(R Z5352 u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1299,Z6695,Z1299,Z1299⟩,⟨(R u114 (R u113 Z2571 113) 114),(R (R Z7502 u24 24) u88 88),(R u114 (R u113 Z2571 113) 114),(R u114 (R u113 Z2571 113) 114)⟩,Z3735⟩,⟨⟨(R u79 Z648 79),(R (R Z5601 u96 96) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1422,(R Z6894 u104 104),Z1422,Z1422⟩,⟨(R (R Z2911 u88 88) u104 104),Z7648,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,(R Z4762 u107 107)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5978,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1787 u36 36),Z7043,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u63 Z3233 63),(R (R Z4980 u76 76) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21146 ok21146)
