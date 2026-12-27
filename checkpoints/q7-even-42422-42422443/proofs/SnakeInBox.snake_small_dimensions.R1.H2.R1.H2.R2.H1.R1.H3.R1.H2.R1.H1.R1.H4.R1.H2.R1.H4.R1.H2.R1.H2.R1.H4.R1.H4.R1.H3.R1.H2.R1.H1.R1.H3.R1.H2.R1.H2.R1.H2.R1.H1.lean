import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s37025 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162407) (lf 115460666966066) (lf 90117)) (node (lf 2214797329) (lf 1008913530592428078) (lf 7674755370644922777670) (lf 2214797329)) (node (lf 98531217821735768226848834) (lf 8043708243428550230044) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892515) (lf 8265123242996786741326) (lf 1892515) (lf 1892515))) (node (node (lf 42334217805837) (lf 3342673) (lf 6272640659568023879692) (lf 42334217805837)) (node (lf 10920940896786378440740) (lf 119857706909772) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8781650092016033906830) (lf 6715398563727063498796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250155) (lf 1044912086343999500) (lf 16846250155) (lf 16846250155))) (node (node (lf 7748434236364146507923) (lf 734170311808974864) (lf 7748515297854340235284) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 8264916043329066860560) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443416773) (lf 138550143057966) (lf 16443416773) (lf 16443416773)) (node (lf 16712130803) (lf 115455096930352) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111123) (lf 927831143905607708) (lf 7231925411090868355114) (lf 14698111123)) (node (lf 94905178124558541550600218) (lf 9297942723055982067736) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605901) (lf 136354475212896) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056887) (lf 91269397528596) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1597579) (lf 3211569) (lf 127555966140476) (lf 1597579)) (node (lf 352291) (lf 14228676692) (lf 9003002014245277368400) (lf 352291)) (node (lf 1663051) (lf 9297933724652820332584) (lf 1663051) (lf 1663051)) (node (lf 16443580645) (lf 9932890132) (lf 16443580645) (lf 16443580645))) (node (node (lf 774704907278172292) (lf 3391835) (lf 909804095509233676) (lf 774704907278172292)) (node (lf 90068884478223274941366282) (lf 1117009266760155220) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448465) (lf 119858310889516) (lf 14027448465) (lf 14027448465)) (node (lf 16040943823) (lf 990873288258060308) (lf 16040943823) (lf 16040943823))) (node (node (lf 117108525670533) (lf 89619861930000) (lf 6936741473815424745508) (lf 117108525670533)) (node (lf 11289920815357025861650) (lf 136349106503696) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16577650839) (lf 12214403126) (lf 16577650839) (lf 16577650839)) (node (lf 13872528070710259417144) (lf 1004411581708681284) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 85837127663780156267462668) (lf 837761900606865448) (lf 990899676335603760) (lf 85837127663780156267462668)) (node (lf 68723570860061) (lf 981868287690899480) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218715) (lf 119852807848008) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067577) (lf 11006246948) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 115462277578826) (lf 13221798021)) (node (lf 1026913085091496068) (lf 927848737836482614) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8634058124478159274122) (lf 819747495990444072) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15638257863) (lf 13556768842) (lf 15638257863) (lf 15638257863))) (node (node (lf 1187857) (lf 3309923) (lf 7453376395475658784780) (lf 1187857)) (node (lf 33538393350187) (lf 684626313029550096) (lf 33538393350187) (lf 33538393350187)) (node (lf 133605361377491) (lf 927836086473424940) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 909817291058266148) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429659287) (lf 878294296514854936) (lf 8117414159328276348964) (lf 14429659287)) (node (lf 101717107957911) (lf 8265069165716397735952) (lf 101717107957911) (lf 101717107957911)) (node (lf 1117015867253227672) (lf 136351925076026) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8389615675) (lf 1044943972181205062) (lf 8389615675) (lf 8389615675))) (node (node (lf 6936696433977169445004) (lf 819749701120606252) (lf 7748569357542543196210) (lf 6936696433977169445004)) (node (lf 1540280) (lf 6715389547731715719196) (lf 1540280) (lf 1540280)) (node (lf 794719) (lf 1008926169741606984) (lf 794719) (lf 794719)) (node (lf 3440913) (lf 103365233573926) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9597722763) (lf 3195211) (lf 7231790286609372577804) (lf 9597722763)) (node (lf 6715398561535624495238) (lf 13086851144) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644900102929465358) (lf 1008898681950797864) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 108807751456828358694338600) (lf 1004393985764278284) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 114359947894924) (lf 3506553) (lf 6936714443421567451156) (lf 114359947894924)) (node (lf 103915460010125) (lf 756683907067609104) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132995510293) (lf 9150548925446248644652) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641320661) (lf 990883183862710310) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 101715631349909) (lf 1008913529116033048) (lf 9003056033251550101540) (lf 101715631349909)) (node (lf 12416639145) (lf 756688305114120216) (lf 12416639145) (lf 12416639145)) (node (lf 120410684874907) (lf 16912449612) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227619420) (lf 90169349013516) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 86441664369572614215221262) (lf 1008913530458210348) (lf 7674737355146901635140) (lf 86441664369572614215221262)) (node (lf 97926681079912863791333380) (lf 117658213859356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101206689) (lf 1008923970718318668) (lf 15101206689) (lf 15101206689)) (node (lf 3440925) (lf 120957688315946) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424553) (lf 103366441533496) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 12483584058) (lf 9003056051943247773766) (lf 10805813393)) (node (lf 118211393151111) (lf 9298140883638609985564) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990851) (lf 8043744303011894837332) (lf 1990851) (lf 1990851))) (node (node (lf 81000834017453136196747268) (lf 3277139) (lf 765688905688498188) (lf 81000834017453136196747268)) (node (lf 128105521160359) (lf 138549404860492) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535523155985) (lf 7600842279266732589100) (lf 44535523155985) (lf 44535523155985)) (node (lf 2072805) (lf 81370236190740) (lf 2072805) (lf 2072805))) (node (node (lf 46731190542357) (lf 878294295977984016) (lf 7674755343157132083220) (lf 46731190542357)) (node (lf 130853629116558) (lf 783705504831881232) (lf 130853629116558) (lf 130853629116558)) (node (lf 134705007206549) (lf 9297978763947629002798) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880279) (lf 909824987639660594) (lf 16577880279) (lf 16577880279))) (node (node (lf 8043618171440365453450) (lf 981874339434151964) (lf 9003001993354556440618) (lf 8043618171440365453450)) (node (lf 138001394393259) (lf 10201169944) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057749) (lf 1008906378532159542) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007727) (lf 101165002326036) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1089541) (lf 3309875) (lf 114362363281476) (lf 1089541)) (node (lf 1400995) (lf 15033172003) (lf 9003056064037875679324) (lf 1400995)) (node (lf 58829979639883) (lf 8264925063722461151272) (lf 58829979639883) (lf 58829979639883)) (node (lf 1876165) (lf 14966636582) (lf 1876165) (lf 1876165))) (node (node (lf 5301739535) (lf 3277149) (lf 1098955282677366796) (lf 5301739535)) (node (lf 129204361732267) (lf 1008923977362178134) (lf 129204361732267) (lf 129204361732267)) (node (lf 50033618231379) (lf 819749695013699628) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040714415) (lf 1098959680724262932) (lf 16040714415) (lf 16040714415))) (node (node (lf 954846693886673028) (lf 927831143100301328) (lf 9002776810074652622884) (lf 954846693886673028)) (node (lf 837769598262853778) (lf 927820693310603280) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101255893) (lf 117659958689846) (lf 15101255893) (lf 15101255893)) (node (lf 16712130793) (lf 1004417079266902084) (lf 16712130793) (lf 16712130793))) (node (node (lf 121506572230805) (lf 927848736896958504) (lf 945866977925742640) (lf 121506572230805)) (node (lf 16980091067) (lf 8043708241229526974488) (lf 16980091067) (lf 16980091067)) (node (lf 139103053766813) (lf 954876376337989704) (lf 139103053766813) (lf 139103053766813)) (node (lf 3187075) (lf 107763145932836) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3260741) (lf 115462680232016) (lf 4765048839)) (node (lf 56628003282983) (lf 1008913531129298998) (lf 56628003282983) (lf 56628003282983)) (node (lf 51132458688581) (lf 837761894499958824) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577781959) (lf 14093639762) (lf 16577781959) (lf 16577781959))) (node (node (lf 10035244966473436872716) (lf 3342697) (lf 7748542315054057996300) (lf 10035244966473436872716)) (node (lf 33538124898317) (lf 6198808649475800924176) (lf 33538124898317) (lf 33538124898317)) (node (lf 8043744303020015894674) (lf 1008900880974053420) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315731) (lf 990882084351082532) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429642887) (lf 10939990040) (lf 8560172045895129923620) (lf 14429642887)) (node (lf 135801968418983) (lf 8043744265628499492880) (lf 135801968418983) (lf 135801968418983)) (node (lf 1794139) (lf 14227767368) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 1004418179181199434) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117414155484147122316) (lf 94568939323436) (lf 7453367414664683094076) (lf 8117414155484147122316)) (node (lf 565315) (lf 8043555121041219354652) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 954876376337989708) (lf 1843423) (lf 1843423)) (node (lf 3277077) (lf 114360350015526) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11476787339) (lf 3391821) (lf 9002677717688710758412) (lf 11476787339)) (node (lf 8486322024707295297670) (lf 116561319460936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912858300559) (lf 8265069178910537269288) (lf 114912858300559) (lf 114912858300559)) (node (lf 15638241449) (lf 801717705861644300) (lf 15638241449) (lf 15638241449))) (node (node (lf 5570207763) (lf 3391869) (lf 9002749779680795328532) (lf 5570207763)) (node (lf 846771849111306380) (lf 8264898028930557345808) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14832804051) (lf 9298167914032467279916) (lf 14832804051) (lf 14832804051)) (node (lf 139104664461525) (lf 882798991828877354) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 828750302635278484) (lf 774708756574732316) (lf 7453367402570055188518) (lf 828750302635278484)) (node (lf 136901614297257) (lf 8043537104443686584344) (lf 136901614297257) (lf 136901614297257)) (node (lf 8191345281055680184474) (lf 123159127523406) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599029) (lf 97865930522636) (lf 16980599029) (lf 16980599029))) (node (node (lf 1826977) (lf 11677319203) (lf 7748542345840383574084) (lf 1826977)) (node (lf 116561454579844) (lf 138548935098396) (lf 116561454579844) (lf 116561454579844)) (node (lf 942181) (lf 1117012562409111628) (lf 942181) (lf 942181)) (node (lf 3359007) (lf 12348489776) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 114361557975096) (lf 1335429)) (node (lf 1319065) (lf 589891) (lf 8117513259410799607882) (lf 1319065)) (node (lf 1035945575395639430) (lf 6715389554328785485864) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876069) (lf 8265123247394833252438) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049483) (lf 3539285) (lf 7305676342096147333132) (lf 95118293049483)) (node (lf 127554691580068) (lf 981897981551394894) (lf 127554691580068) (lf 127554691580068)) (node (lf 53331750395977) (lf 9297942734051098345516) (lf 53331750395977) (lf 53331750395977)) (node (lf 138554170441900) (lf 882786897200971796) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 10182981046450943836164) (lf 9663963152) (lf 8117513229723985657876) (lf 10182981046450943836164)) (node (lf 26941055115281) (lf 102264245534736) (lf 26941055115281) (lf 26941055115281)) (node (lf 47834326425623) (lf 1008901980485648430) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 882808887433527356) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537050976269) (lf 1134996726765027356) (lf 882808885621522480) (lf 33537050976269)) (node (lf 138001260044443) (lf 119856968712216) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725987057693) (lf 1135007169977614390) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138689183988937637950) (lf 111060607123476) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2483200005) (lf 3506487) (lf 134153572876356) (lf 2483200005)) (node (lf 10773096719422698307588) (lf 16643981347) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 99740291233317385788735498) (lf 11274911784) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15369543845) (lf 11946156082) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745239183) (lf 3408225) (lf 8117396131735627300876) (lf 11745239183)) (node (lf 129205167055019) (lf 1135026963804553306) (lf 129205167055019) (lf 129205167055019)) (node (lf 102157552558725185994768402) (lf 8264961094718503436332) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1908945) (lf 90164181729316) (lf 1908945) (lf 1908945))) (node (node (lf 1677910035) (lf 963877532305375248) (lf 891802890870849572) (lf 1677910035)) (node (lf 8929061901273685835922) (lf 1134986279256653840) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101255833) (lf 138550679928886) (lf 15101255833) (lf 15101255833)) (node (lf 136905641238713) (lf 1004423676336767044) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 103914654638229) (lf 1008898686447255592) (lf 1044949469739221040) (lf 103914654638229)) (node (lf 16980091053) (lf 756690504137375772) (lf 16980091053) (lf 16980091053)) (node (lf 139103053717661) (lf 963886874261880904) (lf 139103053717661) (lf 139103053717661)) (node (lf 3293443) (lf 115459727441956) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 120960372670546) (lf 13355901063)) (node (lf 88859811084653856798556166) (lf 927848738104918074) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 963862685005971496) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 14967079004) (lf 1908841) (lf 1908841))) (node (node (lf 10035389090458612408334) (lf 3277173) (lf 7748569336651822268428) (lf 10035389090458612408334)) (node (lf 33538124849165) (lf 702640711539064848) (lf 33538124849165) (lf 33538124849165)) (node (lf 1744981) (lf 7896134299634698403884) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 91265840840742) (lf 2007157) (lf 2007157))) (node (node (lf 10330428900450345598996) (lf 107212584845336) (lf 8117477209723059650596) (lf 10330428900450345598996)) (node (lf 1107986675685277846) (lf 8265123208911926280208) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 104576584825608357357895706) (lf 16643981384) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 1099000918181838922) (lf 16846315739) (lf 16846315739))) (node (node (lf 270351) (lf 927848737165393964) (lf 7674755365147364638780) (lf 270351)) (node (lf 1614019) (lf 783712101901647900) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 1117005965339246668) (lf 1843297) (lf 1843297)) (node (lf 3408153) (lf 134151559610406) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13624500363) (lf 3408207) (lf 6936714439023520940044) (lf 13624500363)) (node (lf 57727112241189) (lf 123158389325896) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532717255) (lf 9150539916047970631720) (lf 131405532717255) (lf 131405532717255)) (node (lf 7181262891) (lf 891789698409218060) (lf 7181262891) (lf 7181262891))) (node (node (lf 10403094675) (lf 3539325) (lf 846758097833033748) (lf 10403094675)) (node (lf 61026184060967) (lf 94567664025616) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510330785989) (lf 11677532206) (lf 121510330785989) (lf 121510330785989)) (node (lf 1117027414004498644) (lf 990885382885965866) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3959660571) (lf 10469269532) (lf 8560226090190170095654) (lf 3959660571)) (node (lf 136901614182553) (lf 6420241640352802766872) (lf 136901614182553) (lf 136901614182553)) (node (lf 1810525) (lf 136353669906516) (lf 1810525) (lf 1810525)) (node (lf 16980598973) (lf 108861046964236) (lf 16980598973) (lf 16980598973))) (node (node (lf 1237135) (lf 878301994572759086) (lf 7748569367438147846212) (lf 1237135)) (node (lf 1630279) (lf 1008892084880998428) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 1135043453861691468) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 13556596784) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3359023) (lf 107764756545596) (lf 1335431)) (node (lf 1843361) (lf 13825761358) (lf 9003056054142271029322) (lf 1843361)) (node (lf 57729796874311) (lf 7822194198753371848744) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 9298167939321234718810) (lf 7852564549) (lf 7852564549))) (node (node (lf 6346382602072256233604) (lf 3473751) (lf 828739301008605196) (lf 6346382602072256233604)) (node (lf 1400875) (lf 1135020368882270286) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502292552) (lf 11543347244) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1958123) (lf 1004413777510744084) (lf 1958123) (lf 1958123))) (node (node (lf 117108525670547) (lf 819744752043212816) (lf 7674593222366639472676) (lf 117108525670547)) (node (lf 1369121227708629008) (lf 116557896908816) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 16577650899) (lf 8265069182209072152622) (lf 16577650899) (lf 16577650899)) (node (lf 66528306077753) (lf 945859282216828988) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85835946946058649289785356) (lf 878297596123529256) (lf 1098981670956531760) (lf 85835946946058649289785356)) (node (lf 1126003273486385306) (lf 819738699897421848) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 68725718491165) (lf 8265105217603160948794) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023663) (lf 127553281785876) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11074117765) (lf 3440955) (lf 120959567364166) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 16912769148) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1053962173398212802) (lf 119858042454056) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449927719) (lf 13154115652) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745222791) (lf 3514795) (lf 7748515293456293724172) (lf 11745222791)) (node (lf 8633913990596238000266) (lf 5756068777307456864272) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 133605092925651) (lf 94563100852268) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679219) (lf 882795693293994020) (lf 7852679219) (lf 7852679219))) (node (node (lf 5838921751) (lf 1116982327450206224) (lf 1044925280483147812) (lf 5838921751)) (node (lf 93696104730989123407855654) (lf 981863889644388368) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711852185) (lf 116560715481146) (lf 16711852185) (lf 16711852185)) (node (lf 2056315) (lf 1004413780866187334) (lf 2056315) (lf 2056315))) (node (node (lf 103914386137229) (lf 783720904101576748) (lf 1098999263142838320) (lf 103914386137229)) (node (lf 516151) (lf 8264898035527627112476) (lf 516151) (lf 516151)) (node (lf 1135030266232520860) (lf 981902372551442504) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3293453) (lf 93469628776486) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2885787659) (lf 3457353) (lf 134155183489116) (lf 2885787659)) (node (lf 100616656707719) (lf 1008913531397734458) (lf 100616656707719) (lf 100616656707719)) (node (lf 12249052440094493458444) (lf 1134999473396187176) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 57731139051561) (lf 16376389748) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 87970662170764) (lf 3375481) (lf 9002956940865608237068) (lf 87970662170764)) (node (lf 11611234469) (lf 6420223621556246741008) (lf 11611234469) (lf 11611234469)) (node (lf 64327135158341) (lf 9298086849239174463532) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250681444) (lf 1004410480183771174) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1261038684137005076) (lf 954852741401444376) (lf 8560226089090658467876) (lf 1261038684137005076)) (node (lf 31339772715033) (lf 702645109585575960) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003542139083) (lf 14362001484) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 1099000918718709842) (lf 16846119099) (lf 16846119099))) (node (node (lf 778267) (lf 963877534184423468) (lf 8117504244514963456060) (lf 778267)) (node (lf 1613893) (lf 10469572636) (lf 1613893) (lf 1613893)) (node (lf 106390194929471084095471648) (lf 1008922871206674508) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3522841) (lf 103365502009386) (lf 3522841) (lf 3522841)))) (node (node (node (lf 42333143932939) (lf 3178833) (lf 7674584201973245181964) (lf 42333143932939)) (node (lf 31339370061861) (lf 116553870311459) (lf 31339370061861) (lf 31339370061861)) (node (lf 8781650092566125297862) (lf 9298122875837170237480) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1925291) (lf 936825694683004940) (lf 1925291) (lf 1925291))) (node (node (lf 14161207443) (lf 3473791) (lf 990873288056373268) (lf 14161207443)) (node (lf 91277957943849737030778894) (lf 774698305845559312) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704470319253) (lf 117659421818926) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147495) (lf 122608700391472) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537361547) (lf 837759151358033948) (lf 891806189405732906) (lf 10537361547)) (node (lf 67623924949035) (lf 7600833261072361553944) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555816989) (lf 138552827412566) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664395965) (lf 120955675049996) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1318945) (lf 927848737299611694) (lf 8117513256112264724548) (lf 1318945)) (node (lf 56630687948871) (lf 981870486714155036) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876131) (lf 8043744299713359953998) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 15570108464) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 120958225186866) (lf 155653)) (node (lf 6509830169) (lf 1135014320159031342) (lf 8117504250012521594950) (lf 6509830169)) (node (lf 98531217821732469624815622) (lf 8265096193911231774748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 9150566958536455831630) (lf 1990891) (lf 1990891))) (node (node (lf 80999653353768227677749252) (lf 3162451) (lf 747674507178983436) (lf 80999653353768227677749252)) (node (lf 10920940896786848227364) (lf 119859854393420) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1712209) (lf 6862972516317008347180) (lf 1712209) (lf 1712209)) (node (lf 15772246187) (lf 738671709124853780) (lf 15772246187) (lf 15772246187))) (node (node (lf 1220629) (lf 878285499884830736) (lf 8117450179329202356244) (lf 1220629)) (node (lf 96218677297294) (lf 9150359758868735950864) (lf 96218677297294) (lf 96218677297294)) (node (lf 14295802005) (lf 6863008546213539004462) (lf 14295802005) (lf 14295802005)) (node (lf 16712130791) (lf 120952655151152) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627467) (lf 927848736091652124) (lf 7674728333653995716650) (lf 12550627467)) (node (lf 103916399648939) (lf 100065759117336) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398229021) (lf 138553498501216) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056879) (lf 93468420816916) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1335443) (lf 3244337) (lf 134153036005436) (lf 1335443)) (node (lf 417827) (lf 14362632278) (lf 9003056057440805912656) (lf 417827)) (node (lf 50033081294923) (lf 95668786282536) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638241477) (lf 14966489108) (lf 15638241477) (lf 15638241477))) (node (node (lf 774704907479523460) (lf 3490139) (lf 936825693676109836) (lf 774704907479523460)) (node (lf 90068884532266470469812234) (lf 1135023667417153620) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15101206673) (lf 123156845821996) (lf 15101206673) (lf 15101206673)) (node (lf 16040943791) (lf 1004423673115541524) (lf 16040943791) (lf 16040943791))) (node (node (lf 702645114753925252) (lf 107212047974416) (lf 7231889378995314442276) (lf 702645114753925252)) (node (lf 133603213631667) (lf 138548129792016) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164807) (lf 12214435894) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710125199416) (lf 909834883244310596) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 85837127663781805736230924) (lf 92369916067880) (lf 1044942872669356080) (lf 85837127663781805736230924)) (node (lf 68723570745373) (lf 1008889885857775640) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709890977949) (lf 123151745384520) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067553) (lf 97867541135396) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 882795696851353733) (lf 3178821) (lf 120959835799626) (lf 882795696851353733)) (node (lf 1026915284114751620) (lf 954863187500105782) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 819747496258879528) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257831) (lf 14966931530) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854093) (lf 3342691) (lf 8117459182130410602508) (lf 26939175854093)) (node (lf 26941055131661) (lf 684626313297985552) (lf 26941055131661) (lf 26941055131661)) (node (lf 133605092909203) (lf 954857684640301100) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662515) (lf 1004413778584485924) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159251) (lf 774708756306296856) (lf 7453367401470543560740) (lf 12282159251)) (node (lf 135802102669491) (lf 7896161305839299887120) (lf 135802102669491) (lf 135802102669491)) (node (lf 136353804877976) (lf 138550948364346) (lf 136353804877976) (lf 136353804877976)) (node (lf 8255332411) (lf 936859779543466058) (lf 8255332411) (lf 8255332411))) (node (node (lf 8117288054694580748428) (lf 878301994438541356) (lf 7674728341350577111096) (lf 8117288054694580748428)) (node (lf 12617973920) (lf 774704902646890524) (lf 12617973920) (lf 12617973920)) (node (lf 778331) (lf 1117012562409111624) (lf 778331) (lf 778331)) (node (lf 3457297) (lf 107763280150566) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10403029131) (lf 3244363) (lf 7453151215494289850380) (lf 10403029131)) (node (lf 8486322024707362447522) (lf 113260637044808) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100949364644900102929432590) (lf 1116985074618302504) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712016103) (lf 765688908842614796) (lf 16712016103) (lf 16712016103))) (node (node (lf 1204243) (lf 3187075) (lf 7453223277486374420500) (lf 1204243)) (node (lf 12684992677) (lf 756683907336044560) (lf 12684992677) (lf 12684992677)) (node (lf 64327672045589) (lf 9298122878036193493036) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664576213) (lf 1004423674323501094) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10805780629) (lf 1135014318682636312) (lf 765703199339659302) (lf 10805780629)) (node (lf 12416639129) (lf 756688305382555672) (lf 12416639129) (lf 12416639129)) (node (lf 138003407855771) (lf 116562057658446) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658288700) (lf 91268860657676) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319067) (lf 1116987276527599660) (lf 8117459212916736180292) (lf 1319067)) (node (lf 97926681115941660810297348) (lf 119857237147676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976714698912) (lf 1117010363385823308) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3473693) (lf 127554758180906) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1106053) (lf 3457321) (lf 107764488110136) (lf 1106053)) (node (lf 1319069) (lf 13087752250) (lf 7748569370736682729546) (lf 1319069)) (node (lf 1035945575865442498) (lf 9298167905236374257692) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990819) (lf 8265105231896812109908) (lf 1990819) (lf 1990819))) (node (node (lf 81000834017453136398098436) (lf 3293523) (lf 6789167508031340363788) (lf 81000834017453136398098436)) (node (lf 128105521160357) (lf 138551552344140) (lf 128105521160357) (lf 128105521160357)) (node (lf 53331750412361) (lf 7822203208151649861676) (lf 53331750412361) (lf 53331750412361)) (node (lf 1876141) (lf 122605479002132) (lf 1876141) (lf 1876141))) (node (node (lf 10182728842672787832836) (lf 774708755769425936) (lf 7748542319452104507412) (lf 10182728842672787832836)) (node (lf 26941189365801) (lf 7600842263873569800208) (lf 26941189365801) (lf 26941189365801)) (node (lf 134704470204565) (lf 95662612480046) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 1099000916571226162) (lf 16577880247) (lf 16577880247))) (node (node (lf 1286173) (lf 981891931620196380) (lf 846774590507466800) (lf 1286173)) (node (lf 138001394393243) (lf 113259898847256) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555767837) (lf 1116992771199664182) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007711) (lf 103364025614356) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1409392645) (lf 3326259) (lf 115461874925636) (lf 1409392645)) (node (lf 1466531) (lf 15033720928) (lf 1466531) (lf 1466531)) (node (lf 99739700883462732043010058) (lf 100066832859176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1876133) (lf 14966669354) (lf 1876133) (lf 1876133))) (node (node (lf 5301985295) (lf 3342685) (lf 7231925394598193938444) (lf 5301985295)) (node (lf 102815948431499) (lf 1135024766928781398) (lf 102815948431499) (lf 102815948431499)) (node (lf 63228026216531) (lf 819749695282135084) (lf 63228026216531) (lf 63228026216531)) (node (lf 1958121) (lf 1099000914557960212) (lf 1958121) (lf 1958121))) (node (node (lf 954848892909928580) (lf 927848735286345744) (lf 801730896981262372) (lf 954848892909928580)) (node (lf 1089973376620322978) (lf 954842291477479440) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16711868629) (lf 119858981978166) (lf 16711868629) (lf 16711868629)) (node (lf 136905775456441) (lf 945863680263340100) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 103914386186381) (lf 954870334661230632) (lf 990902974870536240) (lf 103914386186381)) (node (lf 103916399599773) (lf 6346436651858344083484) (lf 103916399599773) (lf 103916399599773)) (node (lf 139103322218709) (lf 963883575726948424) (lf 139103322218709) (lf 139103322218709)) (node (lf 3195139) (lf 108862657576996) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 120960238452816) (lf 11208351879)) (node (lf 56627600613383) (lf 1135014320695902262) (lf 56627600613383) (lf 56627600613383)) (node (lf 42336231399437) (lf 837761894768394280) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 14966997074) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389081661512728588) (lf 3285391) (lf 8117477196528920117260) (lf 10035389081661512728588)) (node (lf 33538393350181) (lf 6346382602065745772560) (lf 33538393350181) (lf 33538393350181)) (node (lf 8929188018558074372242) (lf 1116987273641558060) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315699) (lf 1004423674189283364) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429905047) (lf 13087473688) (lf 9002893903664964468772) (lf 14429905047)) (node (lf 135801968320663) (lf 8265105194513416765456) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398278219) (lf 14362001480) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 990902975072010314) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117414157133615890572) (lf 107213927022636) (lf 7674728343549600366652) (lf 8117414157133615890572)) (node (lf 581699) (lf 8264916049926136627228) (lf 581699) (lf 581699)) (node (lf 1827035) (lf 963883575726948428) (lf 1827035) (lf 1827035)) (node (lf 3293461) (lf 115459861659686) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13624270987) (lf 3490125) (lf 6125057699778824273932) (lf 13624270987)) (node (lf 1384489) (lf 117660831105096) (lf 1384489) (lf 1384489)) (node (lf 131405666967751) (lf 9298086847040151207976) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712016041) (lf 1004403881369075724) (lf 16712016041) (lf 16712016041))) (node (node (lf 3422773267) (lf 3416479) (lf 9002758786880050085908) (lf 3422773267)) (node (lf 1433647) (lf 9150341744470226436112) (lf 1433647) (lf 1433647)) (node (lf 14295916741) (lf 9298276000423524368428) (lf 14295916741) (lf 14295916741)) (node (lf 9298276040563618513108) (lf 1004410480452206634) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1269787) (lf 878296495806578716) (lf 7674728331454972461094) (lf 1269787)) (node (lf 12416524441) (lf 8264898033328603856920) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029675162) (lf 136353267253326) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245789) (lf 101164465455116) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269911) (lf 11678277678) (lf 8117477227315245695044) (lf 1269911)) (node (lf 125357547602052) (lf 85767007830044) (lf 125357547602052) (lf 125357547602052)) (node (lf 942183) (lf 1135026961187029068) (lf 942183) (lf 942183)) (node (lf 3408159) (lf 12616958000) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 115461069619256) (lf 1597573)) (node (lf 15100813465) (lf 1597512) (lf 9002956974950468698186) (lf 15100813465)) (node (lf 8486466157489704943750) (lf 774711499716657192) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852597349) (lf 9150566962934502342742) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321394720901) (lf 3359063) (lf 7674611223571009454092) (lf 86321394720901)) (node (lf 1044936279962468516) (lf 1008919577168183374) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535388905489) (lf 100067101294636) (lf 44535388905489) (lf 44535388905489)) (node (lf 1957999) (lf 1004410478975811604) (lf 1957999) (lf 1957999))) (node (node (lf 10182981046451145187332) (lf 10939924496) (lf 9002956945263654748180) (lf 10182981046451145187332)) (node (lf 1369121227842879528) (lf 9664266256) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12618104422856248672278) (lf 1116988373153153070) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9150697582724241866934) (lf 1004410481660166204) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51129237020685) (lf 1135014318951071772) (lf 909830483788398640) (lf 51129237020685)) (node (lf 846779546229620890) (lf 123155503644696) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 68725718556749) (lf 102259682246714) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056439) (lf 114359142055956) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630683653) (lf 3522871) (lf 111063962566726) (lf 4630683653)) (node (lf 10773348923201055662114) (lf 16644333688) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 129207314800843) (lf 113260972589096) (lf 129207314800843) (lf 129207314800843)) (node (lf 1892455) (lf 12348809272) (lf 1892455) (lf 1892455))) (node (node (lf 13892722831) (lf 3440993) (lf 7305793435686459179020) (lf 13892722831)) (node (lf 6862972516324592599178) (lf 1135026965952036954) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102158438002440724053245970) (lf 9150404810258172526636) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 15973810384) (lf 122606552743972) (lf 15973810384) (lf 15973810384))) (node (node (lf 1677910023) (lf 981891930814890000) (lf 909817289648767012) (lf 1677910023)) (node (lf 1499191) (lf 927820693310636048) (lf 1499191) (lf 1499191)) (node (lf 16711868569) (lf 12482838586) (lf 16711868569) (lf 16711868569)) (node (lf 16712114361) (lf 1044942872669577284) (lf 16712114361) (lf 16712114361))) (node (node (lf 121506840682645) (lf 1008913530189774888) (lf 1098992666072973360) (lf 121506840682645)) (node (lf 16980091037) (lf 756690504405811228) (lf 16980091037) (lf 16980091037)) (node (lf 1135030266232520916) (lf 981901273039798344) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3326211) (lf 120957285662756) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 127557442535506) (lf 13356032135)) (node (lf 100617059377319) (lf 963877535123947578) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132727140365) (lf 981877083783888936) (lf 51132727140365) (lf 51132727140365)) (node (lf 66527500755017) (lf 15570108511) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10035389090458612408332) (lf 3309941) (lf 8117504218126684389388) (lf 10035389090458612408332)) (node (lf 11068316686594672508940) (lf 7822122127965194256400) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 51132995625029) (lf 8043708252224643252268) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867123) (lf 122606686961702) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1261025489527685140) (lf 89620398833688) (lf 8560199067492894195748) (lf 1261025489527685140)) (node (lf 1107986675685179542) (lf 9150566924451595370512) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 121510733439179) (lf 16912449608) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 990907373118521426) (lf 16846315707) (lf 16846315707))) (node (node (lf 778273) (lf 954857689941966892) (lf 7748542341442337062972) (lf 778273)) (node (lf 1630403) (lf 783712102170083356) (lf 1630403) (lf 1630403)) (node (lf 12987084341976450695248) (lf 1135020364117164108) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3424537) (lf 11408900138) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7453250302387237781643) (lf 3440975) (lf 7231862344203410636812) (lf 7453250302387237781643)) (node (lf 31339370061863) (lf 138551552344136) (lf 31339370061863) (lf 31339370061863)) (node (lf 113813078204559) (lf 9298113868637915480104) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958123) (lf 1004411577950584844) (lf 1958123) (lf 1958123))) (node (node (lf 12013707411) (lf 3359103) (lf 882786895388868628) (lf 12013707411)) (node (lf 25841409253391) (lf 6715389541134645952528) (lf 25841409253391) (lf 25841409253391)) (node (lf 134705007206611) (lf 11677564974) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135041812513980628) (lf 1004423674591936554) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6107144219) (lf 10940022812) (lf 9002947947960004640806) (lf 6107144219)) (node (lf 1116994424628641944) (lf 94568200896536) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 53332555817045) (lf 138552693194836) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067049149) (lf 111060070252556) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1826967) (lf 878304193596047406) (lf 8117504248913009967172) (lf 1826967)) (node (lf 47834058006599) (lf 1134992876326420508) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925349) (lf 7896161339924160348238) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 13959299120) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3408175) (lf 108864268189756) (lf 1597575)) (node (lf 1335331) (lf 13826023502) (lf 8117513262709334491216) (lf 1335331)) (node (lf 57729796874309) (lf 7895981175048344272936) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 9396019212) (lf 7852564517) (lf 7852564517))) (node (node (lf 702640716170477700) (lf 3490135) (lf 846753699786522636) (lf 702640716170477700)) (node (lf 32438747504683) (lf 981901280086278228) (lf 32438747504683) (lf 32438747504683)) (node (lf 12396644407632502259728) (lf 113261241024556) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1958119) (lf 936830092729516052) (lf 1958119) (lf 1958119))) (node (node (lf 86321931657349) (lf 878301992559493136) (lf 9002758795676143108132) (lf 86321931657349)) (node (lf 1466419) (lf 117657408552976) (lf 1466419) (lf 1466419)) (node (lf 14430134423) (lf 9150512897748741242926) (lf 14430134423) (lf 14430134423)) (node (lf 13872528070710259515496) (lf 990895278490615868) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 85837127537679366701088780) (lf 11275624488) (lf 909834881834975280) (lf 85837127537679366701088780)) (node (lf 1126002723126591642) (lf 963853888912949272) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 105181121531399715726983244) (lf 113254932774984) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2023647) (lf 134150351650836) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 127556637229126) (lf 13221601413)) (node (lf 774711505958748292) (lf 16913031292) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 981897982089117834) (lf 123156577386536) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 6912794663) (lf 14966882372) (lf 6912794663) (lf 6912794663))) (node (node (lf 13892706439) (lf 3539297) (lf 8117450174931155845132) (lf 13892706439)) (node (lf 8633913991695749628042) (lf 6198790635077291409424) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 118211795902611) (lf 954857684640268332) (lf 118211795902611) (lf 118211795902611)) (node (lf 7718199347) (lf 1004410480049553444) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268893331) (lf 1134996725959720976) (lf 1098968476816900132) (lf 10268893331)) (node (lf 93696104730989123407855638) (lf 1008885487811264528) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711950489) (lf 117660227125306) (lf 16711950489) (lf 16711950489)) (node (lf 8389615731) (lf 945864779774967878) (lf 8389615731) (lf 8389615731))) (node (node (lf 121506572181645) (lf 878297596391964716) (lf 7231970451485188653106) (lf 121506572181645)) (node (lf 516143) (lf 9297915703657241051164) (lf 516143) (lf 516143)) (node (lf 1135028616763703452) (lf 1008923970718318664) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3326221) (lf 11140464678) (lf 3326221) (lf 3326221)))) (node (node (node (lf 5033271307) (lf 3490121) (lf 134155988795496) (lf 5033271307)) (node (lf 127005875314855) (lf 1135009371618508858) (lf 127005875314855) (lf 127005875314855)) (node (lf 12249052440094493409292) (lf 927833887450169384) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 66527500509225) (lf 666609717040283660) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 114358941237388) (lf 3408249) (lf 8560280119092047478796) (lf 114358941237388)) (node (lf 103915460059277) (lf 92368640737296) (lf 103915460059277) (lf 103915460059277)) (node (lf 46734814781461) (lf 8265096202707324796972) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724918087124272316500) (lf 1004413778718703654) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 101715094462613) (lf 963859940656201752) (lf 9002947946860493013028) (lf 101715094462613)) (node (lf 66524279136297) (lf 702645109854011416) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733373595) (lf 14630469708) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298289549712696230074) (lf 1044956066809110620) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 188431) (lf 981879287706239020) (lf 9002956967253887303740) (lf 188431)) (node (lf 46734412161093) (lf 10469605404) (lf 46734412161093) (lf 46734412161093)) (node (lf 12987084341976450596896) (lf 1117009263874179148) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3326235) (lf 107763548586026) (lf 3326235) (lf 3326235)))) (node (node (node (lf 24740957921293) (lf 3211601) (lf 8117306059743079727116) (lf 24740957921293)) (node (lf 57727649128485) (lf 116559171977292) (lf 57727649128485) (lf 57727649128485)) (node (lf 8191291231262545068174) (lf 8265123222106065813544) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943819) (lf 1004417075508805644) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013756563) (lf 3506559) (lf 1098959680723877908) (lf 12013756563)) (node (lf 96218744414351) (lf 7600833256674315042832) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832804037) (lf 119858445107246) (lf 14832804037) (lf 14832804037)) (node (lf 8121147479) (lf 108858027065392) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550643867) (lf 878304192388087836) (lf 936842186350526506) (lf 12550643867)) (node (lf 67623924949019) (lf 8264916047727113371672) (lf 67623924949019) (lf 67623924949019)) (node (lf 51133398294605) (lf 123159932829786) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980353213) (lf 127552744914956) (lf 16980353213) (lf 16980353213))) (node (node (lf 2214830105) (lf 963877534318641198) (lf 8560280149878373056580) (lf 2214830105)) (node (lf 47834057990151) (lf 1008892084881031196) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925351) (lf 8265105228598277226574) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 16375513136) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155655) (lf 3309863) (lf 127555295051826) (lf 155655)) (node (lf 6509830161) (lf 12215148598) (lf 9002947965552190685254) (lf 6509830161)) (node (lf 98531217821735768159698950) (lf 9298113862040845713436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925315) (lf 9298140911126400680014) (lf 1925315) (lf 1925315))) (node (node (lf 81000834017446539126980612) (lf 3195219) (lf 7231871351402665394188) (lf 81000834017446539126980612)) (node (lf 101716168335525) (lf 123156241842252) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535523156041) (lf 783720897994670124) (lf 44535523156041) (lf 44535523156041)) (node (lf 2072811) (lf 1004392886789505044) (lf 2072811) (lf 2072811))) (node (node (lf 15944596496403) (lf 734172510832263184) (lf 9002893894868871446548) (lf 15944596496403)) (node (lf 130853629149350) (lf 9297933711458680799248) (lf 130853629149350) (lf 130853629149350)) (node (lf 16443416725) (lf 819750794525327406) (lf 16443416725) (lf 16443416725)) (node (lf 16712130775) (lf 122610311200816) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111115) (lf 954870333855924252) (lf 8117477213021594533930) (lf 14698111115)) (node (lf 138001394393267) (lf 102264782405656) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718605853) (lf 138555109113976) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056863) (lf 9932505108) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1597587) (lf 3162419) (lf 108864805060676) (lf 1597587)) (node (lf 1351843) (lf 14362894422) (lf 9003002015344788996178) (lf 1351843)) (node (lf 58829174317131) (lf 783718698971414568) (lf 58829174317131) (lf 58829174317131)) (node (lf 15638241445) (lf 11006631972) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 3539291) (lf 990868890009862156) (lf 1171471)) (node (lf 102816082665643) (lf 981902379597906006) (lf 102816082665643) (lf 102816082665643)) (node (lf 123159329751184) (lf 136350985551916) (lf 123159329751184) (lf 123159329751184)) (node (lf 16040911055) (lf 1044916484390510612) (lf 16040911055) (lf 16040911055))) (node (node (lf 7822122132367603810436) (lf 89619861962768) (lf 7305676355290286866468) (lf 7822122132367603810436)) (node (lf 133602945163411) (lf 819734301850910736) (lf 133602945163411) (lf 133602945163411)) (node (lf 118211661586583) (lf 113261912113206) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130805) (lf 1004413780731969604) (lf 16712130805) (lf 16712130805))) (node (node (lf 86322065875085) (lf 107213658587176) (lf 1098986069003108400) (lf 86322065875085)) (node (lf 12685107373) (lf 1134990677303197720) (lf 12685107373) (lf 12685107373)) (node (lf 139103053766869) (lf 136347495530568) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034785) (lf 101166076067876) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1105927) (lf 3195205) (lf 127556905664586) (lf 1105927)) (node (lf 1368103) (lf 963877534855512118) (lf 1368103) (lf 1368103)) (node (lf 51132727140427) (lf 8264961092519480180776) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040911047) (lf 13959422032) (lf 16040911047) (lf 16040911047))) (node (node (lf 26940249612301) (lf 3178857) (lf 9002902897670079692812) (lf 26940249612301)) (node (lf 33538124898341) (lf 7895891089861657165840) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605361344659) (lf 963864884029259820) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880275) (lf 945846088077295652) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642899) (lf 878296495538143256) (lf 7674728330355460833316) (lf 14429642899)) (node (lf 101717107859607) (lf 8043735258429244735504) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354475983000) (lf 622664) (lf 136354475983000) (lf 136354475983000)) (node (lf 8255266875) (lf 1004417079669555274) (lf 8255266875) (lf 8255266875))) (node (node (lf 8117414157133615939732) (lf 837764099630121004) (lf 8117450199120411656248) (lf 8117414157133615939732)) (node (lf 1540256) (lf 774704902915325980) (lf 1540256) (lf 1540256)) (node (lf 778327) (lf 1135026961187029064) (lf 778327) (lf 778327)) (node (lf 3522833) (lf 108862791794726) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11476770955) (lf 3260747) (lf 7674512144379207122956) (lf 11476770955)) (node (lf 8486285992611741450374) (lf 113262784528456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912858300615) (lf 1134999473396219944) (lf 114912858300615) (lf 114912858300615)) (node (lf 15638257833) (lf 76972189679628) (lf 15638257833) (lf 15638257833))) (node (node (lf 1543675923) (lf 3219847) (lf 7674584206371291693076) (lf 1543675923)) (node (lf 11611185293) (lf 7600815242275805528080) (lf 11611185293) (lf 11611185293)) (node (lf 64327135043605) (lf 8265123224305089069100) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028053) (lf 1044957720237375526) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12416393365) (lf 756694358065217564) (lf 6936741474914936373286) (lf 12416393365)) (node (lf 16711622839) (lf 7600815246673852039192) (lf 16711622839) (lf 16711622839)) (node (lf 138003407790235) (lf 117661569302606) (lf 138003407790235) (lf 138003407790235)) (node (lf 14020102025499227422780) (lf 93467883945996) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1319063) (lf 1135001675037114412) (lf 9002902928456405270596) (lf 1319063)) (node (lf 97926681115943859833552900) (lf 123155772080156) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 1135024762163740748) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 134151828045866) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 108863999754296) (lf 1138821)) (node (lf 15100813469) (lf 589859) (lf 8117504252211544850506) (lf 15100813469)) (node (lf 963883583311200390) (lf 6420241649148895789096) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1597603) (lf 8265123246295321624660) (lf 1597603) (lf 1597603))) (node (node (lf 86321394720907) (lf 3342675) (lf 6936741460621285212172) (lf 86321394720907)) (node (lf 101166412513444) (lf 954876383787122766) (lf 101166412513444) (lf 101166412513444)) (node (lf 44535523123217) (lf 7895990184446622285868) (lf 44535523123217) (lf 44535523123217)) (node (lf 2072749) (lf 1004400583371014164) (lf 2072749) (lf 2072749))) (node (node (lf 10182981046451145187346) (lf 878296495001272336) (lf 9002920916466635718676) (lf 10182981046451145187346)) (node (lf 26941189365777) (lf 8264925050528321617936) (lf 26941189365777) (lf 26941189365777)) (node (lf 9003002017000365523092) (lf 927837185985019950) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781975) (lf 1004413779926663224) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944730714125) (lf 1008895937198424092) (lf 882803388063301680) (lf 15944730714125)) (node (lf 138001260109995) (lf 116558433779736) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057741) (lf 954863182198439990) (lf 68725987057741) (lf 68725987057741)) (node (lf 974959) (lf 107762072190996) (lf 974959) (lf 974959)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 120959433146436) (lf 2483134469)) (node (lf 24741763391493) (lf 15033172035) (lf 24741763391493) (lf 24741763391493)) (node (lf 99740291179273090748661770) (lf 102265856147496) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443547845) (lf 778288) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731956875) (lf 3318163) (lf 7231952416195958210572) (lf 9731956875)) (node (lf 129205167038635) (lf 1008926174237950042) (lf 129205167038635) (lf 129205167038635)) (node (lf 50033618214931) (lf 7600878308063751618604) (lf 50033618214931) (lf 50033618214931)) (node (lf 1958097) (lf 1004393987374891044) (lf 1958097) (lf 1958097))) (node (node (lf 954848893111279748) (lf 954852740864573456) (lf 846766893926055972) (lf 954848893111279748)) (node (lf 1089971177395601554) (lf 1008885487811231760) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14430150809) (lf 123157516910646) (lf 14430150809) (lf 14430150809)) (node (lf 16712130745) (lf 1004418178778546244) (lf 16712130745) (lf 16712130745))) (node (node (lf 121508719730843) (lf 963877533915988008) (lf 1098989367538040880) (lf 121508719730843)) (node (lf 139100906021021) (lf 6420223628153316507676) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709890928797) (lf 1008919572671742024) (lf 123709890928797) (lf 123709890928797)) (node (lf 3219847) (lf 111061680865316) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 127557308317776) (lf 13355835527)) (node (lf 56628540203047) (lf 107214866546746) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458688525) (lf 92364077596712) (lf 51132458688525) (lf 51132458688525)) (node (lf 15503777959) (lf 14764703807) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389090457605750796) (lf 3482023) (lf 8560199054298754662412) (lf 10035389090457605750796)) (node (lf 26941055082509) (lf 6420169578360718196752) (lf 26941055082509) (lf 26941055082509)) (node (lf 8929206032956583854226) (lf 1135001672419475500) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16309182643) (lf 1044925280483532836) (lf 16309182643) (lf 16309182643))) (node (node (lf 7896026202252887867526) (lf 878301993096364056) (lf 7674737337554715590692) (lf 7896026202252887867526)) (node (lf 828762948696850582) (lf 9150548910053085855760) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 67626072694859) (lf 14630469704) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599003) (lf 1004423676739420234) (lf 16980599003) (lf 16980599003))) (node (node (lf 270363) (lf 107213927055404) (lf 8117450201319434911804) (lf 270363)) (node (lf 614467) (lf 9297933718055750565916) (lf 614467) (lf 614467)) (node (lf 1827031) (lf 981897974504865868) (lf 1827031) (lf 1827031)) (node (lf 3326229) (lf 120957419880486) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11476885643) (lf 3539277) (lf 738667307924226060) (lf 11476885643)) (node (lf 26940786663461) (lf 119859854393416) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912858267791) (lf 8043735271623384268840) (lf 114912858267791) (lf 114912858267791)) (node (lf 1117020816129425576) (lf 846753702135431180) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5570453523) (lf 3441021) (lf 765693303735009300) (lf 5570453523)) (node (lf 26941189349415) (lf 9297915697060171284496) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443416787) (lf 100067235512366) (lf 16443416787) (lf 16443416787)) (node (lf 1135043461982863588) (lf 909820589593149482) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1946378259) (lf 783715955829489692) (lf 8117450189224807006246) (lf 1946378259)) (node (lf 16711622825) (lf 9150341748868272947224) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029609626) (lf 138552290541646) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245757) (lf 103363488743436) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1269903) (lf 11677491246) (lf 8560199085085080240196) (lf 1269903)) (node (lf 1026937276495052932) (lf 954848888547246108) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 942187) (lf 1117015860944044108) (lf 942187) (lf 942187)) (node (lf 3440927) (lf 13153894448) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3440941) (lf 120958627840056) (lf 1138823)) (node (lf 1319057) (lf 1335372) (lf 8560280153176907939914) (lf 1319057)) (node (lf 44535120453701) (lf 774711499985092648) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258181) (lf 9298140915524447191126) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743109) (lf 3408215) (lf 9002776796880513089548) (lf 95117487743109)) (node (lf 127555698237606) (lf 1008919579315667022) (lf 127555698237606) (lf 127555698237606)) (node (lf 53331750395921) (lf 102266124582956) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449927727) (lf 891794096455729172) (lf 7449927727) (lf 7449927727))) (node (node (lf 86321931657363) (lf 9664225296) (lf 9003001981259928535060) (lf 86321931657363)) (node (lf 11215841098488869093392) (lf 9664299024) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104422856248573974) (lf 1008901980485681198) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2039929) (lf 909830485197799484) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569877) (lf 774711505823563816) (lf 936852081955274800) (lf 51131384569877)) (node (lf 1126003273486450858) (lf 136349643374616) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 51132995575837) (lf 954865381221662778) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056431) (lf 115458653700116) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 114362497499206) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 16643981379) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410416439435) (lf 116559507521576) (lf 120410416439435) (lf 120410416439435)) (node (lf 7047274567) (lf 14966784056) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222795) (lf 3473761) (lf 7453367388276404027404) (lf 11745222795)) (node (lf 8633913991695816810658) (lf 1135030262339436640) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102158438020455122562727954) (lf 9297978762848117375020) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990771) (lf 1004400584444756004) (lf 1990771) (lf 1990771))) (node (node (lf 3691192343) (lf 1008895936393117712) (lf 936838887815643172) (lf 3691192343)) (node (lf 31339772796967) (lf 954842291477512208) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711950549) (lf 12482871354) (lf 16711950549) (lf 16711950549)) (node (lf 16712016057) (lf 1099000917779185732) (lf 16712016057) (lf 16712016057))) (node (node (lf 103914654638221) (lf 1134999476013858856) (lf 990907372917112880) (lf 103914654638221)) (node (lf 1135011022429847708) (lf 7822176177757792567324) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1008927827197329564) (lf 1008922871206674504) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3350935) (lf 127554355527716) (lf 3350935) (lf 3350935)))) (node (node (node (lf 891803995751956615) (lf 3342663) (lf 134154512400466) (lf 891803995751956615)) (node (lf 96218610196615) (lf 981891933633462330) (lf 96218610196615) (lf 96218610196615)) (node (lf 51132458639373) (lf 1008898681950765096) (lf 51132458639373) (lf 51132458639373)) (node (lf 66527500754985) (lf 15571083368) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 114908697059469) (lf 3342709) (lf 9002947933666353479692) (lf 114908697059469)) (node (lf 11068316684945203691532) (lf 7895909104260166680592) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 64327672045651) (lf 8265069181109560524844) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867109) (lf 1004400584578973734) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10330428900450345598996) (lf 107212584878104) (lf 9002920925262728740900) (lf 10330428900450345598996)) (node (lf 1107986125593821334) (lf 6346382606463792283672) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 138003542139091) (lf 13825065036) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 1004423677276291154) (lf 16846250203) (lf 16846250203))) (node (node (lf 221207) (lf 954870334929666092) (lf 8117477222917199183932) (lf 221207)) (node (lf 1663171) (lf 100066027552796) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600452128) (lf 963886874261880908) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3473689) (lf 97867943788586) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1155085) (lf 3457359) (lf 7305649320498383061004) (lf 1155085)) (node (lf 57727649128487) (lf 113260637044812) (lf 57727649128487) (lf 57727649128487)) (node (lf 131405532717199) (lf 8043744278822639026216) (lf 131405532717199) (lf 131405532717199)) (node (lf 2056427) (lf 909804096918732812) (lf 2056427) (lf 2056427))) (node (node (lf 14161191059) (lf 3383707) (lf 936830091722620948) (lf 14161191059)) (node (lf 91277957943850287122169870) (lf 6862963493724590800912) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510330785941) (lf 113261375242286) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135043461982748884) (lf 122607894986800) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 6107389979) (lf 10469531676) (lf 846770192460939306) (lf 6107389979)) (node (lf 1531963) (lf 774702703623634968) (lf 1531963) (lf 1531963)) (node (lf 53332555817037) (lf 123159664394326) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980549853) (lf 114358605185036) (lf 16980549853) (lf 16980549853))) (node (node (lf 1826959) (lf 107214061240366) (lf 8560226106682844512324) (lf 1826959)) (node (lf 56630151028807) (lf 954848888547278876) (lf 56630151028807) (lf 56630151028807)) (node (lf 1990885) (lf 8043735292514105196622) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 14093533232) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204363) (lf 3506479) (lf 114361826410556) (lf 1204363)) (node (lf 303139) (lf 14227767331) (lf 9002956978249003581520) (lf 303139)) (node (lf 1477237857751474246) (lf 8264916056523206393896) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 6778560549) (lf 14966423564) (lf 6778560549) (lf 6778560549))) (node (node (lf 774698310208405636) (lf 3539287) (lf 882782497342357516) (lf 774698310208405636)) (node (lf 58827026571307) (lf 1008922875703066708) (lf 58827026571307) (lf 58827026571307)) (node (lf 15101206735) (lf 116559775957036) (lf 15101206735) (lf 15101206735)) (node (lf 1958095) (lf 945837291984273428) (lf 1958095) (lf 1958095))) (node (node (lf 117108525703317) (lf 837759150552727568) (lf 765702099828031524) (lf 117108525703317)) (node (lf 11289920815357227327522) (lf 119856431841296) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 16577650887) (lf 9298276001523035996206) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710259515448) (lf 1004423675799896124) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85837127663781805736280084) (lf 13087604776) (lf 936856480001851440) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 927825091357147160) (lf 1548349) (lf 1548349)) (node (lf 105180088500219139439820828) (lf 116553870311496) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1958111) (lf 91270471270436) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11074183301) (lf 3522875) (lf 134153707094086) (lf 11074183301)) (node (lf 1026915284316102818) (lf 107214598111286) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1053955576127045770) (lf 136350717116456) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040927463) (lf 13288333382) (lf 16040927463) (lf 16040927463))) (node (node (lf 13892968591) (lf 3162467) (lf 8560172032700990390284) (lf 13892968591)) (node (lf 1417261) (lf 6346364587667236257808) (lf 1417261) (lf 1417261)) (node (lf 133605361361107) (lf 1116987273641525292) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577896691) (lf 891802892548751396) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893319) (lf 1135014318145765392) (lf 7453331372673524531236) (lf 10268893319)) (node (lf 93696104730989123407757334) (lf 1134986279256686608) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136354475983060) (lf 119859250413626) (lf 136354475983060) (lf 136354475983060)) (node (lf 8389615723) (lf 990900776048754758) (lf 8389615723) (lf 8389615723))) (node (node (lf 121508719730837) (lf 11544059948) (lf 7674728338052042227762) (lf 121508719730837)) (node (lf 12685090977) (lf 6420241642551826022428) (lf 12685090977) (lf 12685090977)) (node (lf 1135030266232471708) (lf 1117010363385823304) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3375377) (lf 97867675353126) (lf 3375377) (lf 3375377)))) (node (node (node (lf 5033385995) (lf 3539273) (lf 6051198665889813790732) (lf 5033385995)) (node (lf 100617059360903) (lf 1135014320964337722) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 954855485617045544) (lf 1695823) (lf 1695823)) (node (lf 13282196222757368004648) (lf 738667311078342668) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 936836693155233932) (lf 3424633) (lf 9003001976861882023948) (lf 936836693155233932)) (node (lf 12684992683) (lf 6715371526736136437776) (lf 12684992683) (lf 12684992683)) (node (lf 64327135158293) (lf 9298113870836938735660) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936101522781798484) (lf 1004417077253636134) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10268893333) (lf 963877532842246168) (lf 8117513238520078680100) (lf 10268893333)) (node (lf 66524279136281) (lf 6346436649659320827928) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139035) (lf 15033172044) (lf 138003542139035) (lf 138003542139035)) (node (lf 2072701) (lf 1099000919389798492) (lf 2072701) (lf 2072701))) (node (node (lf 778263) (lf 981891932693938220) (lf 9003002003250161090620) (lf 778263)) (node (lf 42336097181701) (lf 113260167282716) (lf 42336097181701) (lf 42336097181701)) (node (lf 15101305041) (lf 1135023662652096588) (lf 15101305041) (lf 15101305041)) (node (lf 3375389) (lf 108863060230186) (lf 3375389) (lf 3375389)))) (node (node (node (lf 42333143965709) (lf 3244369) (lf 8560027917512914272268) (lf 42333143965709)) (node (lf 57728185999397) (lf 116561319460940) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092566125297806) (lf 9298167911833444024360) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943787) (lf 945832893937762316) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161240211) (lf 3539327) (lf 7453367392674450538516) (lf 14161240211)) (node (lf 131403384971431) (lf 7822194185559232315408) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443482325) (lf 123156980039726) (lf 16443482325) (lf 16443482325)) (node (lf 8121147447) (lf 111057050353712) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698127515) (lf 107212853280796) (lf 1044928579018031146) (lf 14698127515)) (node (lf 94902964506261946789871642) (lf 9150359763266782461976) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718605909) (lf 136354072559706) (lf 68725718605909) (lf 68725718605909)) (node (lf 1139548161054572732) (lf 134149814779916) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 2214830097) (lf 981891932828155950) (lf 9003002007648207601732) (lf 2214830097)) (node (lf 56630151012359) (lf 1134992876326453276) (lf 56630151012359) (lf 56630151012359)) (node (lf 1990887) (lf 9150548944137946316878) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 107764085456946) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155659) (lf 3326247) (lf 134152364916786) (lf 155659)) (node (lf 10805813401) (lf 13087719478) (lf 8117513257211776352326) (lf 10805813401)) (node (lf 127008023109831) (lf 8265105201110486532124) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925283) (lf 9298167932724164952142) (lf 1925283) (lf 1925283))) (node (node (lf 81000834017453136398098442) (lf 3227987) (lf 7674593209172499939340) (lf 81000834017453136398098442)) (node (lf 128104447402149) (lf 123158389325900) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750412365) (lf 783720898263105580) (lf 53331750412365) (lf 53331750412365)) (node (lf 1925293) (lf 1004396185324437524) (lf 1925293) (lf 1925293))) (node (node (lf 15944596496389) (lf 756694357259911184) (lf 7674737328758622568468) (lf 15944596496389)) (node (lf 130853629149326) (lf 95667175669776) (lf 130853629149326) (lf 130853629149326)) (node (lf 134705007206597) (lf 819750794793762862) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130743) (lf 127550328922160) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698373275) (lf 963877533110681628) (lf 9002947950159027896362) (lf 14698373275)) (node (lf 103916399583387) (lf 10201137176) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555767885) (lf 963870381587365942) (lf 53332555767885) (lf 53332555767885)) (node (lf 1007735) (lf 97866467393556) (lf 1007735) (lf 1007735)))) (node (node (node (lf 7158066364012550996100) (lf 3277107) (lf 111063828348996) (lf 7158066364012550996100)) (node (lf 1368227) (lf 14631329882) (lf 9003056058540317540434) (lf 1368227)) (node (lf 58829979623499) (lf 783718699239850024) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007269) (lf 14966620196) (lf 2007269) (lf 2007269))) (node (node (lf 3154255887) (lf 3178845) (lf 1044912086343614476) (lf 3154255887)) (node (lf 96218878664843) (lf 1008923975214694486) (lf 96218878664843) (lf 96218878664843)) (node (lf 1728595) (lf 138550008840236) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 1098959680724000788) (lf 16040911023) (lf 16040911023))) (node (node (lf 954848893111279762) (lf 107212048007184) (lf 7674611236765148987428) (lf 954848893111279762)) (node (lf 133603213598867) (lf 79169938063376) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798001593970114710) (lf 116560447045686) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554745) (lf 936856481008582724) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 103914386186389) (lf 107213658619944) (lf 936859778536783920) (lf 103914386186389)) (node (lf 12685107357) (lf 7896134288639582126104) (lf 12685107357) (lf 12685107357)) (node (lf 121510733455517) (lf 138546787221576) (lf 121510733455517) (lf 121510733455517)) (node (lf 3162371) (lf 103365099356196) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764852231) (lf 3227973) (lf 134153975529546) (lf 4764852231)) (node (lf 30239724216359) (lf 981891933365026870) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921869) (lf 9297978760649094119464) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911015) (lf 14966980688) (lf 16040911015) (lf 16040911015))) (node (node (lf 44533509398541) (lf 3211625) (lf 7674755338759085572108) (lf 44533509398541)) (node (lf 24741897609229) (lf 8264825971336519286800) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929206034056162730178) (lf 981879282807177260) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880243) (lf 1004418176631062564) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159239) (lf 878297595049787416) (lf 8117450188125295378468) (lf 12282159239)) (node (lf 135802102669479) (lf 8265096187314162008080) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354475966616) (lf 13825065032) (lf 136354475966616) (lf 136354475966616)) (node (lf 8255135803) (lf 945866978798223434) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117414157133615939724) (lf 878304193461829676) (lf 8117504242315940200504) (lf 8117414157133615939724)) (node (lf 1507488) (lf 7600833263271384809500) (lf 1507488) (lf 1507488)) (node (lf 778319) (lf 1135030259721961544) (lf 778319) (lf 778319)) (node (lf 3178773) (lf 111061815083046) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13624254603) (lf 3342667) (lf 7748299120674179547148) (lf 13624254603)) (node (lf 8486322021408760414342) (lf 116559171977288) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405666967755) (lf 8043708250025619996712) (lf 131405666967755) (lf 131405666967755)) (node (lf 16712016101) (lf 122604942131212) (lf 16712016101) (lf 16712016101))) (node (node (lf 3422724115) (lf 3375485) (lf 8560027921910960783380) (lf 3422724115)) (node (lf 12684992653) (lf 8043537100045640073232) (lf 12684992653) (lf 12684992653)) (node (lf 12544308438262509879316) (lf 9298140892434703007788) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 136905641205973) (lf 1099000915765919782) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12416458905) (lf 878294296783290396) (lf 936839987327270950) (lf 12416458905)) (node (lf 101717107875993) (lf 7822176175558769311768) (lf 101717107875993) (lf 101717107875993)) (node (lf 9224371956933029675210) (lf 119860592590926) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025498824769596) (lf 9395634188) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1319055) (lf 1135014320024813612) (lf 7674755369545411149892) (lf 1319055)) (node (lf 125358554259650) (lf 136349911810076) (lf 125358554259650) (lf 125358554259650)) (node (lf 876645) (lf 1008926169741606988) (lf 876645) (lf 876645)) (node (lf 3522845) (lf 11945787440) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 111063023042616) (lf 1204357)) (node (lf 10805780625) (lf 1335368) (lf 9002947967751213940810) (lf 10805780625)) (node (lf 1035941177349128326) (lf 94569274638376) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8929278100447367282850) (lf 9298167936022699835476) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95117487743115) (lf 3391829) (lf 7231889365801174908940) (lf 95117487743115)) (node (lf 1044936279962468516) (lf 963883583041880142) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 53331750412305) (lf 9150368781461153497132) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980418733) (lf 1004406080929234964) (lf 16980418733) (lf 16980418733))) (node (node (lf 10182981044251920580612) (lf 878297594512916496) (lf 9002947938064399990804) (lf 10182981044251920580612)) (node (lf 26941189333009) (lf 100065222246416) (lf 26941189333009) (lf 26941189333009)) (node (lf 1761367) (lf 963865983540854830) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 1004418177973239864) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888187405) (lf 1008913529384468508) (lf 936846584397054000) (lf 18143888187405)) (node (lf 138001260109979) (lf 117657945423896) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555702301) (lf 1008906378532192310) (lf 53332555702301) (lf 53332555702301)) (node (lf 974943) (lf 108861583835156) (lf 974943) (lf 974943)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 127556503011396) (lf 4630618117)) (node (lf 55528357437477) (lf 15033983072) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291233316286277107722) (lf 11274879016) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16443547813) (lf 1826864) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731956871) (lf 3375457) (lf 7674674273965792755724) (lf 9731956871)) (node (lf 102816082649227) (lf 1008926176385433690) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020456222141603906) (lf 7896026213243641315372) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040927441) (lf 1004396186398179364) (lf 16040927441) (lf 16040927441))) (node (node (lf 1237015) (lf 954870333050617872) (lf 882795691481890852) (lf 1237015)) (node (lf 1089973376418857106) (lf 1116971880478736400) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16711950551) (lf 136351656640566) (lf 16711950551) (lf 16711950551)) (node (lf 16712114409) (lf 990899676537126980) (lf 16712114409) (lf 16712114409))) (node (node (lf 88521223348365) (lf 981891932425502760) (lf 990906273405468720) (lf 88521223348365)) (node (lf 12684992669) (lf 92369446043676) (lf 12684992669) (lf 12684992669)) (node (lf 139103322218653) (lf 1135020364117164104) (lf 139103322218653) (lf 139103322218653)) (node (lf 3285391) (lf 114360215797796) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 134154378182736) (lf 11208417415)) (node (lf 88859811120685952419553314) (lf 927843788759089210) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 51132727140421) (lf 927833887450136616) (lf 51132727140421) (lf 51132727140421)) (node (lf 9076870068535266164902) (lf 14764728412) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 82209907429036952849072140) (lf 3178869) (lf 9002920912068589207564) (lf 82209907429036952849072140)) (node (lf 33538393350157) (lf 85771570872336) (lf 33538393350157) (lf 33538393350157)) (node (lf 8929206034056095482002) (lf 7822347323339725979692) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 1099000915631702052) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1253401) (lf 878304192119652376) (lf 7674755351953225105444) (lf 1253401)) (node (lf 1107986675685277862) (lf 9298122862643030704144) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 104576584825608357357961242) (lf 15033172040) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 1044946171204460618) (lf 16980598971) (lf 16980598971))) (node (node (lf 270359) (lf 927836092177694764) (lf 9002893916859104002108) (lf 270359)) (node (lf 680003) (lf 95667980976156) (lf 680003) (lf 680003)) (node (lf 1827023) (lf 1008919572671742028) (lf 1827023) (lf 1827023)) (node (lf 3375385) (lf 127554489745446) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13624369291) (lf 3359055) (lf 6789140486433576091660) (lf 13624369291)) (node (lf 31338833174565) (lf 123156241842248) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405666967695) (lf 8265096200508301541416) (lf 131405666967695) (lf 131405666967695)) (node (lf 1925227) (lf 882782499154460684) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 3506557) (lf 9002776801278559600660) (lf 10134659219)) (node (lf 61026184060971) (lf 6420241635954756255760) (lf 61026184060971) (lf 61026184060971)) (node (lf 14295916693) (lf 102266258800686) (lf 14295916693) (lf 14295916693)) (node (lf 1135043461982863572) (lf 1004413778987139114) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1946378251) (lf 878297595318222876) (lf 7674755353052736733222) (lf 1946378251)) (node (lf 16711622809) (lf 9297915701458217795608) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956382669815962) (lf 123159530176596) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599005) (lf 107761535320076) (lf 16980599005) (lf 16980599005))) (node (node (lf 1826971) (lf 13087653934) (lf 9002920942854914785348) (lf 1826971)) (node (lf 1026937276495052932) (lf 963856087936204828) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 106994141370981130044981282) (lf 1135030259721961548) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 13288128560) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204359) (lf 3506477) (lf 127555697705016) (lf 1204359)) (node (lf 15100813457) (lf 1597516) (lf 9003002010946742485066) (lf 15100813457)) (node (lf 57729259987013) (lf 7600833269868454576168) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 9298167937122211463254) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293082253) (lf 3424599) (lf 801717702841729036) (lf 95118293082253)) (node (lf 127555698237604) (lf 1135020366734786638) (lf 127555698237604) (lf 127555698237604)) (node (lf 53331750363153) (lf 11543314476) (lf 53331750363153) (lf 53331750363153)) (node (lf 7449731119) (lf 909808494965243924) (lf 7449731119) (lf 7449731119))) (node (node (lf 117108257235091) (lf 13087408144) (lf 6272640672762163413028) (lf 117108257235091)) (node (lf 1369121227842846736) (lf 113259361976336) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14430134471) (lf 1116988373153185838) (lf 14430134471) (lf 14430134471)) (node (lf 70926621122665) (lf 936852082962071612) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 51131384569869) (lf 878296496611885096) (lf 990895278289027120) (lf 51131384569869)) (node (lf 1126003273486450842) (lf 138548666662936) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68725718556701) (lf 1008908577555447866) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056415) (lf 120956211920916) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 115462009143366) (lf 10000375941)) (node (lf 10773348921001831055364) (lf 16644595832) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129206509461643) (lf 117659019165736) (lf 129206509461643) (lf 129206509461643)) (node (lf 7047274535) (lf 14966816828) (lf 7047274535) (lf 7047274535))) (node (node (lf 13892706443) (lf 3490145) (lf 7674728317161321299980) (lf 13892706443)) (node (lf 8633859947400709554314) (lf 1135030264486920288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410953392339) (lf 8264979109117012951084) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679251) (lf 1004406082002976804) (lf 7852679251) (lf 7852679251))) (node (node (lf 5838675991) (lf 1008913528579162128) (lf 990882084149395492) (lf 5838675991)) (node (lf 65424633258007) (lf 963849490866470928) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101239449) (lf 113262180548666) (lf 15101239449) (lf 15101239449)) (node (lf 1121531563521933496) (lf 909835982755938374) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121508719763613) (lf 1135014319756378152) (lf 1098993765584617520) (lf 121508719763613)) (node (lf 516155) (lf 8043537106642709839900) (lf 516155) (lf 516155)) (node (lf 9298167940976811344028) (lf 1135023662652096584) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3195149) (lf 134151425392676) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1138699) (lf 3424585) (lf 127558113624156) (lf 1138699)) (node (lf 127005338443943) (lf 1008908582051905594) (lf 127005338443943) (lf 127005338443943)) (node (lf 100344237589254090412032012) (lf 1116985074618269736) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 57731273269289) (lf 16375513183) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 114909770817677) (lf 3252619) (lf 8117513225325939146764) (lf 114909770817677)) (node (lf 103915460059301) (lf 6346436645261274316816) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132995624981) (lf 9150512896649229615148) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867093) (lf 1004403883113906214) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1261038684137005078) (lf 927848735823216664) (lf 8117504231320823922724) (lf 1261038684137005078)) (node (lf 1515577) (lf 85772107743256) (lf 1515577) (lf 1515577)) (node (lf 121510733439131) (lf 14227767372) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250171) (lf 1044950569250971730) (lf 16846250171) (lf 16846250171))) (node (node (lf 221199) (lf 963864889196724268) (lf 9002920938456868274236) (lf 221199)) (node (lf 1728707) (lf 102265050841116) (lf 1728707) (lf 1728707)) (node (lf 12987084341976450695200) (lf 981901273039798348) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490073) (lf 101166478721066) (lf 3490073) (lf 3490073)))) (node (node (node (lf 24740957888523) (lf 3490127) (lf 7453223273088327909388) (lf 24740957888523)) (node (lf 57728185999399) (lf 113262784528460) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405532684431) (lf 8265105207707556298792) (lf 131405532684431) (lf 131405532684431)) (node (lf 1925323) (lf 1004413776973873164) (lf 1925323) (lf 1925323))) (node (node (lf 12013723795) (lf 3408255) (lf 945837291111579668) (lf 12013723795)) (node (lf 91277957943850287122137102) (lf 774698305577123856) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704470319301) (lf 116559910174766) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023543) (lf 107758515421232) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957988797898440714) (lf 13087506460) (lf 882798990016774186) (lf 85232590957988797898440714)) (node (lf 33539064487979) (lf 774702703892070424) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057755) (lf 136353804124246) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980549821) (lf 115458116829196) (lf 16980549821) (lf 16980549821))) (node (node (lf 999887088542466190) (lf 107214061273134) (lf 9002947964452679057476) (lf 999887088542466190)) (node (lf 56630687899719) (lf 963856087936237596) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876163) (lf 8265096221399022469198) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 14764703792) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335435) (lf 3178801) (lf 120958896275516) (lf 1335435)) (node (lf 319523) (lf 14227767363) (lf 8560280156475442823248) (lf 319523)) (node (lf 1477237857751474244) (lf 9150359772062875484200) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 1908965) (lf 9932627988) (lf 1908965) (lf 1908965))) (node (node (lf 774704907479523466) (lf 3359067) (lf 891789696731316236) (lf 774704907479523466)) (node (lf 90067113590792198824411146) (lf 1008922877850550356) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123709085573265) (lf 117659287601196) (lf 123709085573265) (lf 123709085573265)) (node (lf 1958063) (lf 1004418175557320724) (lf 1958063) (lf 1958063))) (node (node (lf 117108257235077) (lf 878304191582781456) (lf 6789167521225479897124) (lf 117108257235077)) (node (lf 11289920813158002606098) (lf 123154966773776) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14430036119) (lf 102266795671606) (lf 14430036119) (lf 14430036119)) (node (lf 13872496543863466164280) (lf 891820484734795844) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 85837127663781805736280076) (lf 878301994170105896) (lf 945863679390810160) (lf 85837127663781805736280076)) (node (lf 33539064438813) (lf 963853888912982040) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890978005) (lf 117653516157000) (lf 123709890978005) (lf 123709890978005)) (node (lf 137455464202462) (lf 93469494558756) (lf 137455464202462) (lf 137455464202462)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 114362765934666) (lf 13221666949)) (node (lf 8412490009117514285188) (lf 107214598144054) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1053962173196812426) (lf 138549740404776) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577798375) (lf 14966898758) (lf 16577798375) (lf 16577798375))) (node (node (lf 7600842263877932630150) (lf 3260771) (lf 9002893890470824935436) (lf 7600842263877932630150)) (node (lf 26941055131685) (lf 83572547584016) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410819158163) (lf 1135001672419442732) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846332147) (lf 1004411579561197604) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282175639) (lf 756688304778575896) (lf 7674692301558441803812) (lf 12282175639)) (node (lf 101717107957927) (lf 7896134284241535614992) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159665344664) (lf 123157785346106) (lf 123159665344664) (lf 123159665344664)) (node (lf 8389615707) (lf 1004423676470984774) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719730829) (lf 13087637548) (lf 7748515314347014651954) (lf 121508719730829)) (node (lf 12617973920) (lf 94568469331996) (lf 12617973920) (lf 12617973920)) (node (lf 1826911) (lf 1135024762163740744) (lf 1826911) (lf 1826911)) (node (lf 3408145) (lf 101166210285606) (lf 3408145) (lf 3408145)))) (node (node (node (lf 5033517067) (lf 3162443) (lf 666609713886167052) (lf 5033517067)) (node (lf 127005875364007) (lf 10939367496) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523139655) (lf 963862685006004264) (lf 44535523139655) (lf 44535523139655)) (node (lf 13282128667113555558440) (lf 1004392886252634124) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114359947894926) (lf 3449251) (lf 738671705970737172) (lf 114359947894926)) (node (lf 11611234445) (lf 6862945479326081286160) (lf 11611234445) (lf 11611234445)) (node (lf 64327672045637) (lf 8265105209906579554348) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028083) (lf 1004418176765280294) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12416393367) (lf 981891931351760920) (lf 9003001990056021557284) (lf 12416393367)) (node (lf 66524279021593) (lf 92369177608216) (lf 66524279021593) (lf 66524279021593)) (node (lf 138003407855819) (lf 16643981388) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329235005) (lf 81373255860236) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 778255) (lf 1008900885470511148) (lf 7453376426261984362564) (lf 778255)) (node (lf 97926681115943860034904130) (lf 116558702215196) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101304993) (lf 981902372551442508) (lf 15101304993) (lf 15101304993)) (node (lf 3391773) (lf 114360618450986) (lf 3391773) (lf 3391773)))) (node (node (node (lf 42334217707533) (lf 3293521) (lf 9002749775282748817420) (lf 42334217707533)) (node (lf 57728186064937) (lf 117660831105100) (lf 57728186064937) (lf 57728186064937)) (node (lf 8781650092566125265038) (lf 95669054717996) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846250187) (lf 990868890211549196) (lf 16846250187) (lf 16846250187))) (node (node (lf 14161436819) (lf 1335363) (lf 7674728321559367811092) (lf 14161436819)) (node (lf 131403384971407) (lf 7895981161854204739600) (lf 131403384971407) (lf 131403384971407)) (node (lf 14832803989) (lf 136351119769646) (lf 14832803989) (lf 14832803989)) (node (lf 7986667575) (lf 122609103093808) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627475) (lf 107212853313564) (lf 1098971775351783466) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 95667712540696) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294557) (lf 138553095848026) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056891) (lf 90169885884436) (lf 1056891) (lf 1056891))) (node (node (lf 6509830173) (lf 1008901984982138926) (lf 9003056050843736145988) (lf 6509830173)) (node (lf 56630687883271) (lf 7896134290838605381660) (lf 56630687883271) (lf 56630687883271)) (node (lf 1892547) (lf 9298122896727891165262) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 108863597101106) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p37025 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc7c96b8110a713037c02582648fbf17042eb88b111d61f7c1db81712502067c052807501b14e1e67f80b103ed4e162c68d5ea70705549c0c8b30fa7237c3e9537f84c2099c3238306a6fb16646af537b861e33fc9bcc69f060d1fae3f581e0a6ef00cc1f1537582224bac1f153738bfa1bb2404c8df10114dc6418889b9172226a417c8df105d4dbe02581f6a6db083c06f536b84c2098c00585f104814da636d83e31096234a9b3c0e726714d9627f8126a6c708441e253618f96234a9afc6850d12183a937c18524dd0c063cf830103ed4d76029864d08254d6e05c80b5004d0f8e1e483e28147004c2fb80a2a6b317fc00d8264a6af04fc1a85197a1f2465c0c890a489970f5c2655355816249ca9a7c185015a07da44ac7a50b8a4d3c254889f114223d447588af112a175c0e78512a6a7187c33653518f4a162c9a081ff117606743f3c8410fcd4d3e0ba87470952153a9a6c74f0729176e2e085daa69717342e4853ca693190c33653478d361a643075345827e0d329a1c8b311bb237c46e53418b8207fc2c585d6a67f40847bd81911f314cf699e933f032a065c7af533f9f2e06447bc533d9f163db40c9901ea5d318c4974533ba22a47f426d9224a6730f24019810f25d60f8a265c6cd09953aae7558f5909b63cd299bd1a521f6136c8db44cb81fe132a99ad2ab2642183a999c3d50d06183a998c03905ca028a997c5ff0036099a996c1e303d605a2408c83f10214cae7e08f8103223d8a994c1e903e605a2993c0f509994c962e685c90a814c8e2e585cd098d4c8632586470f3d0c7e111831ea63f081c0b4531d87ae03d4265531b8e9e0e5a98cc3d709954c5e1e98641081d431686290cf08be435298ad1e523de117c8fb5313844e190c13153118e9e0e62987c68300e20ae2986c209012e0372985c20b077d090e112862f04854c2630a866097d70c14351c6a70d46183a151c22100b20a8a593cb2717d601ec65c5307844a0a141a88268a60b114c228844723d54c0e7f480c71ed54c0635f86c307354bfe110805f0545212e456884aa5fb18c40208240a5f718bc376527d81d200c426e928324fa043a3e5c8ad0f954be601c823a9113186c10e88891106232c47187fb119e08dc97bc35f0db54bd601c8242a5e7189c3bb86eca5e31de4977c4fd0ddd4bb61e4845503264a2c95092eb909a1f3641f87cca5d3010405152e7a0a2416426c902ca5cb4b9427184d720a94b9682884dd20b14b8e2fd85fd0eb54b862f985f50eb548ee326923a88fb172424f80b308f94b7e10c83c2a5bb08641e252db87660f12917c2150789024604b8091245e012c01352d9901a1fd296bc8250f8d4b56960879ea5a70f4c2e785cd08254b46395879ea59f017c150482591c62092966c225007a0902965c0ff099d0cee1dc833aa593189405152c78072028a40cc8f510314b1645892c391d61f7a960c74b0e92183a95fc579198d4af610a823f8162037a051c225047d027e04f800d014509961138264a577019c21e523b844e48ea95cc365078d4ade0eb80ce81c3085407052b582e6154292fc5cf017a497a959c067087d4ac63a884bd0ad5036e05880da916f22e445b52af8e8e05d41bf52ad8eae4aae34c879ea553172c3ac879e87d700fc1f552a784320f1a952c6cd01fe0cb2951c0b10397085406c41c98392078c0e552a189ca039c088529f8c2e08da201c63b0092100a94ec74f0f3d4a6e44988f50f9d4a663d48842a52f09ec15f8234a52b17dc2f8840ea52706f42dd5291835607da3d7c7af11a21b72947c71102960d4242fc85f11c6210a946c85f11c61fd2945c619006613941f252898d561e7a943c6cb0eb20cba942c4dd01d20442941c61b04714a060ff81e10bae1fa447a88aea4ff044493ec7fb0f93232c3e4527b826e1bec0ab92798e421f5e3eb88b911c149de2828126a4eb079c0f283090f320d4a939c69f061149c61dc81350dfa0cf4390882d11ea2362937c74d0ad504b6312823c824f04b40078126a4db019404c526b8e521e7a932c3d524c949a63218289068a013c1335267a4ce05840915267a4c207dc0ad8122a4cb1a0c038843ca4c71d5c1ca526181e203bc0fb525f8d5211f292ec5cf0d521202917c1a5035e02440fb80ef044e026c01381a5035e48ba919c22b2465201e2e7847c8f6b1ed44034853915a214a427c8e310bd1ea63d4884e87db0f441f6480d91c6203292dc14103ed231e3d788888f5b1eb446348278f5e209a428c7ad10a149661e8850307d1495e1e8863107d5200e472880287db18b41f6450b87a2188c1f543ed8a160fb292ac80311ca203a929c16502454946281924f87a20fb2400c8e3100149361e883eaa497089412152498406170424a85d9248f034c922c8b50f8723343e14149828a05240134143828e050c01352438b9602cc0578027097e15ac2b4867f087904ee09e813b004d49063a6817d0ad548fe03f8458a47b187c359523b80a6099a91cc3a7246f082c1e25235906a23d447346f581e60cb2153c2a7060d1bbe37a85f50ddd48ce07986c3065947760bc817d087d476e113801b0bfe09a211ac21d0469473e1eb83d507a2473c8eb91db23ba11242a58a82968312442498485168148c6025922f809e07da1f7c03b07dd48b601b812aa45748ac7bf802d1ebd48ae01580311ec1) (ReplayFast.packedGroup 6 0x1bbc6b88fed1ff613947c2480b85c24f04590865989460382170c2e125f10a0e7d083631a5e0d5c0b285311aee14dc09c86ff1efe30f43778d711f6e4a0c2728fa90a262274419833d04ea3ed4083c62307cd03961de835717ce36141b9937d1aa230f45ca8be703f636141ce82831b021e8c9ce88b3115e22c43e98857113e4b0c468815702b204bc0ea813701ca04cc0838109033e35dc6b88711277e149c1f8865885074eec97e8d51187a2e545f381fb278a4eac0938d71021243e40ac90f30bba1f5487a880b08360a0a9d5cb9527563fda9e3c7c30fc54f165ca81fb073a4f0459084a30bc64eac6b8810902b21f4496181a300ea03829d5c1fb073a14a42cf8d771afa357c09b817302ae1f44961819f01024eaa9e0cc3d06224eaa9ddcd51172a2f9c0fd8d85073a4eec6c087a30b224e7445988af11621f4c44f92c302ae056409781d5026e039409981070212067c6bb8d710e224efc9e08526a787231c42453c187e22e542c881fb0f464e7445888d11166215c61e839d0cb3196439d87648cb328d45188d5f0b221e8c2488079083a1e9c32c88cf0db61d9a9dfc4a7096e35f439f854ea7772f9c6c2937d172a2f9c6c293bb024e35c40848f7ea7772e540fd85291aee04dc0ab87cf113e4eea9dec44b22894eee7d985dd09f6167c7d78fa91afa357c39f844311994ee609b8d76a76f234446053b5a73a4ece3b293b191a222c29d7c8d10ec94eb625d832ea7570b8c65247ef90961fba9d4c8110fe14e9e3128240a74b22f445753a38f6622ba9d0c07b01a54e7e10583c6a48f081424a807f248e176295acfb3037e4ad47b0538584220f1a9bfc1e1117d4dee34e847ea69f18649b45335919617ba983c3c703ce0854590937b06220b7465252ed81520342967c69d0d654ad603f8d5ea5574e146c052a1a25e186489d529f8b224e7294bc4d921e54a0e7bf84dd1f6d4a0624a8d5ea4fb1a7c182527186160c4467f93551641490e07f86cd065d23f647688fb8fa6055a3efc1ff0fbd23e61139334812300dc04848f7815a490a47ad30704c923ce2e0928091d7089c9bf48958df622522ebc7a50bad23a61ae927091cb172c9a7474b8e964aaa471c21d24f9237e01992ec91af19c496748cd8b864ad245cc031250522b610e929e914700cc95048418c2e4a5a118c21d04610bd61dd82f4854308841504431879a10c22ecc5c10bb110061e58400867b0ee419e424f843e093a128c21f04a10bde1dd82f6885b0f34216433987720ce217cc3bb05f108de10e823684670874119429f84420a7a11cc21d04710c861118320863b088c18e43e187920f821efc3c907bd0f961e483e489670f3c259440587961012257c3cf095d12c61e784b08aa3170c2a844618b8e11823f4c8410fd120f6420883c9067210441947d990821f623e2c8410f89078645c81e08fcb22e43f2486b917221aa43bc8b910ed216e45c88a2907f22e442d4177907e05da004c83f00111ffe41f87fe8f7720fc3dd482b907e20aa3d8c8ad0f6121fe456887e8f7322b43dc488b915a222a43ac8cd10e92166466885890172334405489791be225a42bc8df10ad234647588e8914323ac450488f91d6223a434c8eb10d120de4758836902723ac40948bd91ea22f23d9c8f50f65227e47a889e912723d4449486f91ea21ba41ac8f5106920b647a882c9197232c46848a9919622a243ec8d710f9218e46b88629047235c411487b91ca21ea410c8e510411fce47187f28f4f238c3d3488391c6220a3c8c8f90f21230e47e8790918323dc3c848bf91f61e4245ec8f30f2117be45f85ee8fe722f42f747f1918617ba3f7c8c10bdd07863f881e08fdb1fbc0f047e98fe607823edc7ed03c11ece3f481e082ef1f6c0bb40098f6600223d8c7b100111eae3d580088f4f1e9c004437d876e0df21bfc3b706fd0e061db83808a9f170c2a745138b8a144a28ac5c50a29118e2e3846288570f34215442f879a10ba25ac3cf09694e762e085d68ba717042e945d58b821752937c5cb24dd0fbe1e883eea66708a4999532787ae4c9a97ac22525e94be611292f8a5ff19c497f52cb8d9a4b2a959c3d525654a2e1e4928aa50f08ac94352af876e4aba096c22502594aee1ea92ba88070f2c20143eb87a20faa958c5cb25614e6e01d924ca4a3188c92852418b52490292cc03f24b1090611282408477089411d423d844a08f2240c5cf09010ace11482b2856f08a415b42b584520ad22b3c5cb0acd0fa61e883e887cf0f441f3444187aa110221dc3d5087510e61ea84388deb08ac37a447b8b9e11ea23cc5cf08f111fe2e7847e898f0f5c2634267844e099a131c22704c509a61138268857308a415c432984560ca2196c22b0659133e1eb84ce89930f5c2644261844e0982208c3d30821149e2e68526866308ac198432b84560caa197c22b065d0aee11482ba88270f4c209440f87a6103a205c3d3081510361e9840c887b0f5421e443f87aa10fa266c3d7099915be2e5856e8ad7172c2b545698b9615a22b6c5cb0ad947761ea91dc8bc717242f1535d87a64d729ccc62b26614c8e1eb9322a61f08a4987532f8c1a4cba9cbc62f25994bf611292fca5b7082c96d52a584564a929cac03b0a1549a6113926887db00fc1f6539380fa357a9c8c6210dd94e3e1858cff271b1a7c359538b81ce)) (q (ReplayFast.packedGroup 6 0x118a409c85d1b0236141ce848324e2204c5908205256a2f9c1d393b99a821d049becd5f256f1e8c2c68856a56b21746c082050f460e742c885d9116222d496187c3256a01ec9e552b5a56e067a409c48310ba36043d1839d0942357c6a88d6b0b1a204c5f383af074e32946a087410eca23bc47388b7106a17640e6838105320a6c9be481390ba36042c680e50f4630f41ce8a35146207fc2ec88af1162227443792c3102621a44688ca5045e02040cf82d30eca116c22c876703ae19c43c4873b07b6118c36d83f5266949c6241885d1b0236143d18c3d24e22c841028311194a0ebc5f38591278149c624180e510ba36046c287a3073a08541e38d5f0b1a49c41d783a7194a350415f87410eca23bc47388b7106a17640e68380a4e321746c08d850b1a30f4072826d04f21e8c1ce8be703fe176445988b1113a20bc96188d1194a0ed404092710616067c67f876503aa05cc34f87871afa4aa419e83471a5d217642e93d70762329495a938f1fe54ad642e83b317ce0ea46a08171076e0ec465293d7187a0e74251849d1abe2c846b58081256a07f42e380a901a61ef43df87b32586067c2ca8d710a6e14a49dc8b94a47f190c132485d9b0a4f3c9eb82190bc621741d785ad1abe32946b8938f1aa20f6c91f53df919a42da91fd19d119b18a41f3485d9b0a357c5f393cf0432178c2b893d7073a217459081fd00fa23346a8923f01a523365f3885d164201f49e793d701ca30f41368311061e329467f869f247a1acc1739349210d21765f393cf27ae3fcc6a88219078e0d5c9e785e327ae039461e839d04da09ec9c78ca5074a35040b88741119a2e540fd885c919b0d8c95e8fc92626413242ec571119a35c41ed8109083e06743f3885c919b15c42cf85291afa35dc09b81570f9e1f443ea889f25862164466819f0896107a9e7cc3d27ae357c2518b211aa212746b580a9279e2f9c10683af194a01fc18880cd0f821f4c1e383570bba3fdc2c98d710a6e14a45ca8d7727bb08049edc13702ad4f3e1ce859903fa01f4065923f8f7e4b0c434819f02d605cc0b88d7d1a821d649e7923f08b610841ed856d0b3e35c29ecc20d0b5e178a9ebd3d71abd4e3e61e927106164e3c9a48cff0d3e48f29ebc4831aa2124c2428b211ad64a0e34e80b30d6648f4941847ea7ab05f42b653d38c9a10429e8c1730b0a1cfc2a853cf874a32929e6c207023a070a9e5c89d19494f260c387590ad94f16084819ca78322742ec53bf87662f9a141c38105320c1a072c0e507660a0a9ddc0b1060d4eae962819ea6fb33fc983c0b126f10a0e5f382831b02354498382831b022f9c9be80e4a7431884336539382e2067a9bec1ff26fa4eac2ea537d83fe0e7445892c307620ea46528d4102e2067c0408d5ea60f163c6af52f9a3421144852445780ce028219bc19f258a1762141cbe7066e0a0c29b937c8507084c0728c3d073a4be459081fd256a4c1c2f18d510a6e120c6b882830f7e4b0c4348d5f00fa0f6c0cf845702d605cc2108d7d270f1d342b6530783fa16846af8d7d00fa05cc0cf87e30f86354424980d2a5f3084c97c877b01c90cde5f380e5066e4c1c5908c3d256a3e8417093931ecd4df66b885951abd4ad618892b4a60f15c4955c21725f10cde5f38b9525562c8461e80e5066e3fdc9e08fb2866f2e545f385ab024e35c40848336a557085c072839d22c64aac97cc4a30bc54ad61d88ca4a55707ec2d585a11ae235f4084817302b20674948d2c30fa1458e1ab83c6866f2c845f38d5f00fa0ec4652809f0622417a072c3371b0a4aac19b857101ca08342f18c3d09462c841d78ca506223e8489bc62b0479153e0ae81f6866f36142a78d810f4603941d38d410e8235441ce83371642125c1028857a766176219bc33701ca081c1e38363074e0ebc42b83af194a081c61e8a37146606ac04981bf011a04ec97c8ecb226e0c2c9c348579a5e35046528c3d2546036467f80af015a0c2c14d824704c20acc8b1454f81ca0ebc65283371aa230f442b9291040e153a42bc31106162c8467f87df89464af219bc0e50416361419b8d810f462e54101939d11622344072839d074e215a19bc0e5075e32946a88c3d078e0dcc19b87df25232c8495a8ff725fa16b47f68d7107b6357a3efc0e50a9f128c2f181bf01c10cde1d78ca50b920c44938830b16420d1467f84a301624a4406d42f782e61cfc254854e8507120c3ef40e5850603949c2428397ce36149be8d51187a2e545f381fb01ca361498382831b021e8c9ce88b50f860f1c0f382151642125c7d093a101a2329405480a705ae35ac67f82d58d520c1a141d2a701cb2f9c6c280e5050616442cb8d810a6e35c2141c0e506c634bc1de8be71aa2361461e82831b021e8c0ff82d505c20cdc9ce88af116a20643e182f71642125c3efd39301a50bde95180d919fe029405982471ad61a5c17b433785c207fc6c287a30b820d8c69783b9077a30f41ce93c116424e7495180d9115e33fc0598835061635ac6528697074a35040b887410fbe0dfc19b88bc85ab2f9c1418d8103fe36143d18c3d073a4e74458889d102632947d0831106162c8467f80b125461a7c183807505320b529d5c4911abd4a0e320866ca1eb17c42fd8690913b22c4468839d074a215e6a0880b8e821d92141c0e505064bf440581650a6e) (q (ReplayFast.packedGroup 6 0x50563dd884c96431eb44224813848a194414a40db81b6204c9178b20a82708342f1541180e20adaa07d3b1273950360f680de9467014428f86490821204e4098a3282b307fc08481592681502e317823ca81318ac92554078212066aa02c0a9019d35c69f383e2854b0a941e281e303ce35c2a01c1e70789500644993ff915e176a519ca3301b648ba9fec6250cd94f3e2ee8ff6845b05c4116537d812e4a8a116c3a10459228609a815690db05f40e347c58f8a21b23f6c7c30fd921c64508870a62305ec9884159a7020562852d0a5213a11248504a339466036c91b52498e121e7a6c0c4231ad71a5c2304d5f8ea60e5c363c6c70f3d0bd634b82f49a8300f49254d2f8cc233fe3d687f6994b329422a844d233532968d0844b235530f63ab839897cf1e9c5cac7f5047128ce51980db25b928ce6978c3d1abe2f9c6c0858f164201f40fe80db078a0f040f381e904222e541b98d6b19fe1a7c939825f068e1e7c5198311194a4df46a094011b0b07f49fd8a3787424f3a519ca37146649243d18d850e924d7a6b5c30f01a61f0c45a85d49a5f36046af8be70b1e2c840fe80db146e28cc6be83c507822e540f381e906ae0d8469781351ad64ffc67f869f24e6091412b93fd1b0a1a24960879f0dee0cf441888b70ba94ffe6be8b9501b60f041b08357061a32949ff94018d1a36129ffcd2f27fb04d43d192809ad735f45ca80db07820d84697813506ae0f140f381e31abe2f9c2c78b2100fa4ff405480a71ad633fc34e83071ece0b7c04f53fd877217040fe80db019e1f043de87c3105e1ecc45a817127f617646a08d850f024c6c18d833aa7f716443d185d89ae34df43ca83988f1305c4116c741070103962b792a5072d036e0728d710412036c2418d5f0f1206fc9fd8d5f045a036a9fdc5e31b014f7e33c82b481b74f7c0728d710412036c1ce83b3074e35f46c28d41172a1d046af93fb037e178c9dc8d80a7f735c49ef80e0a1270b34849525b8b9a496a9efcd711abe128c6c080db01ca0e741d983a71afa36146a08b9527971d049dcc203256d35c6590881316424ee4072820d075e32949e585e325e206fc0de85ad1abe35c403f90d520ca13949ef53cb81b635f45ca92a706c234bc09a820101ca0ebc65283571abe01fc9e553b996424ee46c0485990b222d29fcc11b022a009a9fbc4fb0a794fd614d8380a7730814072839d07660e9c9dc8d84a7e7225c28a5281840a05b62ed938102ad0396072928102da36049f8c21709464fc21fec03b07d105b61fe80e517ce07fc0b68ca5073a0ea46a081711abe163c04093eca7c3163c0408336a5032c8494088139026357a940c0e5250236045f3816d194a2c8403d80db04324f849f8c77b0bc54f866be92a7172a0d5c1b093e1026a34ba9f7c7d30f814a06590928101ca2c845f3816d194a01ec0fe839d1abe163c1d48d4102e24fb60cf92c3116217529f5c23727cf1ffc4264d51a48a176a51ac8190f7928c60f88168913b1d1c21185508fc702ac231416d876203966c28be701b60e743f18d81113a32941da8d7d172a4f9c5908215078e0d5c1b08d2f026a35440b68d5f090e03920b6cca50b221e8c0ff839d146a28c42ec88b1258621a44688d5f0102116c0d18767006618640b653e98eb215ba6a8cbe71b0a36042c887a303fe120c6a885d91abe33fc45992b7016220bc3c39273048a0cf29f3c5910f464a0403d81ff073a176445888b525861f0c0cf81d7019535f6108836b078d22766c287e31b0222745f34d778d16183a047c095011e009a6a8c483094235446b58be71b0a36042c881ff0f461764457886f1abe1a5c055846108c6108421183f31afa35dc3ac818727cb15bc2b684b70b7922762c887a303fe22749ce53e3827214529e7c7410b221e8c9d953c1841e03623f1c7e317ce036c6af93c1194a0ed40408219254e0d5c1b58361172a34bc09a93cf1642027c9f090a3061a33fc34f923d0d661a4414482b106094f860fd93cba79623ee47d87c0a79f128c06f81ed016202b405793cf0d321a6c355869104d218ac14853d7a0f2424c15f90a2a79f48f434886030eae19e4070839b0142003c19653c197ce36146af859927810c9e01b809a82ff1d4c0bf832707354f0606d839d254e0e941ab836b06c235045ca8d2f02e207ec09a93c1164201f40cf88fb0fc14f2e24e8d6b0152032a9e0c4a3277f0b9c070538f81624df61528306a56b4b0c3f552718eca21763f388f08fc7357c3f18b211027124c6a847e3842e357c2418d51090a03960728d6a8f13120c06e80b31ad612146a840e58166037a06dc0db1abe4efc42e8d810b1e07fc9eb80db01ca0e741d883a9194a35040408171033e1f743f192c3106a1f0c45885d90efe0e0414c82bf053633fc34f8307014a02c40678b2087fb357c116c4911aa105be09f835281b7361440993d702de0ebc42e8d8101b632946af858d271e46ba06dc3a71a821d041d7820b10ba360461e839d037e036c590820526f9036e6a08ca501b6037467f80ad06160a6c159917a82df28c451a839d10ba36046c293d717ce07fc3d185910bb2039444e8ca5187a08bc1168d5f02db1e8c0ff85910bb222c44688869258622bc4378081256e116c0cf81a308b21d9c3c4873d0e7e1cec0eb816d02de139436d88cf109e1fcc3d3843107fa) (ReplayFast.packedGroup 6 0x1adc268802900162224259850f07fe1044aa05559808219dc33786b71f5a556444388630f8e542602d844d2a1155662688041096a152c3e35557843a088433c8f9eaaab3eb4aa8c42f0f8d550627d9038a75f13ec7f047c789f63eca151d541208e01047db803f1f3603a446684d10c5200a4007800d094e19dc21f85490f8e203444184b52a3a17b42f486b5200e387c8119551275e3f941518375065d1f1e466803f1f3603a401487c709a255540885541807e3e6c46684d100525504217c05b01d2064c226854b02221f1c4278883085e17b425a55558326550627d9058a75f0af41638fe50cf2553a70fc2d12a81230608884b511061f1a433c4111f1d1be63388059058e10bc43388110f761ffc1508085061e08d234ac6710d6e186c10e8e1f1c420f3c11c87f50ff620343f986f911960a842a5854d0db61a5436e46f9879e213c44187f3086212bc22e83f90a1e104c7c746958d2a1e8437c93af1181552625385712a91554e1688238aaa319e416e954d293e0ae2aa7c383057155363bd9544aa971d342b355498ace152c2268dd6aa8f152c6eb55458cf20b7434855438e1a183aaa0c19124fe08e2a9fc677087954f62fd8264aa771a0c21f553999fe08d20b3c16702be07daa9bc5b302fa16f2a9ac17d0add54ce2a387050a7d200e19f82668f57200c3d55531829e14faa97c33f065951ce3889472aa5b17cc2f88465081e005421e552b806a08e2a94c02d1edd549e15581830725548607683212a4208e2a92c01d0141548e00e809caa4320943fa551f8e664bc2a8ec0ed0d7612d2a8dcdad117d546631386f2aa2f19dc34855158e661bc2a89c7330ddd20ae41587f0aa2313fca0f550f802a0272a86c00f003a026aa85c77b0d2154262a5842eaa0f18d432f5505846e4f9c1f0550385d219e415d550184d253fe005924aa9fb21d444c54fb826e51b43ebc7d702a953e633b92baa9ef189c3ba86eaa6cf13949b354f3806a53cc11b54f58a0a1bca094c00b002e04a2a79c7f70f5a4c226b8cd71046d53c619583290bfa53be00b8268a9db016404254eb8d0601c415d442d8ce210b2a74c00f249d539e2fd843c9a5f226c28a48ad8c2e34bc45647af8f5e1feaa72c37f25fd36b62e380ab03c101e63fa87fd0f4e1f2c03c8110965b222c3fe4b2996522d046d684891659538e326805304d1538633b92b2a9bf005404d54dd9ae208e2200c6350801536e2a992b2a9b318b41f354d78d6a12d21f7c62d07dd535627d83e88db31fec46586d887df141c1f75251807e4942a69c4a101bd53460208631249d4bde35c80e729a20c7c41488250f96233c97b810ea9a30d641ad810f26c21b6aa67c62b05ca4bd2a66c5dd0b7952f6a5e8236a9971884378522d837648b2a64c19302214c2620b86352611531e28b931ca98b190420854c381ea04a2a60cb93172215dc5cb54bf847252f636d94bb91961feaa5cc5f5001e0902a5bc6b90db552d63609326a96718bc12054b189424deaa57c3b70e8222f2a56cbd91aa60e8469954aba7ce08d2261c5fd081e130aa54c229044e0c12261c4c30a4d1b1e36586c6a94f177425242a7804e4d6c15354a580fa07f40cf54a3860e0c2415482570c1d35ae0558d6aa9431bec09b8514a887081405494430bb51e0e0548899112621d445784630f0652421dfc211077d527e0c387590ad54ec63d193b0a93b02b40578026a93705c43a0837ea93308642f154978e1e0d52a4ac1fd115e22d43d987c3031a032aa49c3af07895016102848f2809524610284970bb5523e37f81390679523610a948b86da0f1aa44c591033d521e09b86fb0a2520e64178838a90b166493854838ffe1fc2938c3a124e152062bb8de8a8ff3fa480b827b1f4951f62ed9477106720cc45d547b80720a5aa3cc1ff02e615e49d5d3ab273951a61ae9468a8ef0d7409a86fd067951d62bb8591179151ce0a58526a8e31cfc42b546f8406055aa36c6fb0e3951ae09a8137195d51a609a946281f303f407c81f6a8cf1d0495b5465896e1512604c58d0b1e15d46044c058b1a163c2c38c04a8c71e940b6c20302d9518600580150141517e1b092a6a8bb05ec0fb545b8ea61d5c91e860ea2eb1aa405e847ea25b44b484d82c722e950c609c9430a8b30194a2bc679056d515615b806900ca0372988c3ad26212ca6243849509222ca2a29c17b26355146188807b20d9513e03e81fd092a4fec92280cea74702e412e8308822f045c08f80269aa31fb406747e1840a354406847db8b8204dc9d185da833305c41db81fd0fc20664061815182a21f6a3f0c7e102a31f4c0a85445a88a0604194544d85be0e62a25c6270dd950ce3549432a88b4a94a22832aa8931a0415c54478e7e1d92a22c6cb0ad5510e230944190ea22d2a1fc58904064ec2a1ec0f306514ec69ce93b10ec550ee41988c29a3702a40538d1a90af1e8c42b54398612095412e8372a86f4d6c184543587ae0f542b45433817a0c22a18c6ff067550be92f930f05a950b600b8122a85750840ab53f3826a055c0b8942090e74fcc439542983da201aa13c361078d509642e819ea84720dc40d527182e21d04938819ea523054494881a2a8431f4c3ed541f82ca049aa0ec85d0ec5506e01b8098a8330edc41a87b306fe04bc18d8350a82f07b42b642a5874a0a9216ac0bd05a9)))) (q (q (ReplayFast.packedGroup 6 0x7a417183c490c7185c01682388bcf141474c959110863a8c03a81e903de070cac98777057a189c26883b509da3a7c2f38e8d07063a1c1618e8a8bcf152c15e951d110e218ca8485e72b1e492c0148041214a3a4aac8d5912b273a3c1678e8aab230af403a81e903de070c74c958b1d45563e74282cd1d1556362a5951cab171ddc441884f09a20ed42768e9f0a965424a8e86711d1a0e0c74352d38c664b4c79f55898d8603cc19755878c4e56163bb9544aa571874a9548678b92172c3ba85b887df0fbc2e481e903de172c1f68866ab071de42d950338d6e40cc942558180765352abfc5c90b9e3e267c484a4aafb0364252557b8b92173429f5579a6861c82abbc5cb250a1b74aa8c18b2aa155d627f9324aae70d7c93d557189de216aab7c5f3057155b60b28737269555ae27585cb0b9a132499185f529d155a699495678e664d2aab2c6292735558e6ae8bdb0af2356a47ec5c90b9623f2aaac77509fa5552ab0c7750b92172c28485b2aabf112c1f245518b9207a40f785cb0b6a15440e0555d8c5213ec1f3555b87ca4f9ca9555598b9a172c2e7843b08720074aabc603099d55562e485cb0b6555463ae85b8a4af010492b554f8b96173c21d8439001a17cc927554191ba1c82a72c789299e070aa60c5c90b9653029e9c5c90b9a1c542a253af8b9a172c40053618b9a172c2e7840b081a17ec00a8440a5af00d4a5583e4a14b11541f25033a6c21b7280ac1e9078d0bd605582f4a00717342e58ddf0aee37927c8c03d04853e260fa81e90c524e6c06c4f87a686174a7c1c40d081639ce00585f1249939363018690972b18ac9664b2183d20f1247ec7750b65216e2e685cb10b52226360932290cf07042da485b81ea1322400c3d725951f1e17191368f6339cc9ae8e608f130b8c34ac62b1a8118e62e585cf0baf19dc21c45518b92172c3bd85b2885f33346648577198d0ffe3d1876687f31d640c3839887ef0b9c04f42f3994a4292151c21106de0f1a14fc227044a0a3a0c7c05327a502162e085890dae175c9a1871c80f34b5c19040779642197a004c8cd0546002403b8041007e3dfc07486b709a200a400680851f5a10fc2a484b5111a1f3403c4085808200fc7bf84d10052554203cd28503261f1a03bc2a30d6e23342688029043a186c03b80791c3e021418d818f058e22e43fa87fd0ff6203444187cb119612d494286dd0db606340c987a10e7e1d9447788e710b620d4a728550831f00a403b82a30c36233426880791c3e087435b83cf053e22e447187f50ffa1fec44187cb119612d425992850dba1b6c2e18137031e06340c987a10e7e1bec3b288ed11de225c42d85150aa2016c3d8804703c213ec726429f810a00a403b82a3119a134403c80090d6e18a401d803f001a0af41fb829f0f964a149d782b9070613ec99e429f8c36234c14f4085805201dc151861b119a134403c80090d6e18a400682f3057a0b1c04283f7857a186c35b819302221a443e5875d11a61b72042c4d1010a4ebc15c837506422094467829e85e700a430d84d11c3e087435b88b911c61fd43fe87fb1002209444187cb119612d425992850dba1b6c2e18137031e06340c9873f0f421bec0428321063e0edc1ae927b02ae1f3c416883511261ecc45e948f0f121454179863904e2092e0248250810b13ec801407980ee0a8c30d80090d6e2334268803f0052003403c82cd1f0901e611c87f5110612d42a4843f1f22152c03c40778546186c004803f0052003407680e91f0e092c5ca800905462334006803f01d203b47c3824b0c361adc268802904721fec46586dd00ee1d7c03c407789a21adc30d8029001a00fc07480ed1f0e092c11c87fb11961b6c3fe87b9000e01dc7c487191f3213ec7cb86b11f0a3e4c22980c7010901de006800f007e18a435b80e901da3e1c406861b0052092c11c87fb11963e2c1fb84d10dba1d740038077007e3e2c26886b70c3600a411c87fb11961b743ae8e230c52003400585fd2a8a3e0c34a8f91087a1a7436343f789a2186c14fc6dd0eba1a42125c2bd05a20b1c7c5954f1f0501de15e9545065e0cb47c18f8506ea0cfc14f82ed1f01002615188cd008200fc014866f0cee00240748f7f1f2201dc3fa884f2a1201e627d8f9680ef186c03b4009919a0a8c33b86b709a2010401f8029001600247bf8f91043a186c02d80790fea01da03cc5fb0cde0f3c44187f30f4e12cc28783ff10cd01de11c82c70cf23e0a004c8cd0cee134402080292aaa0a8c30d88cd0012088c33786b709a200a41e780791172238c3fa87fd0ff6209444187f30f96232c18f84b3250a1b7436d835d00ee063c3d0863524f501e616382cd0cf23f4a004c4d1008200a4aab95590c36387c03c87ff001222e416386791fb101e6aac861b0082555c33b85fb0cde1adc26886290052002c1e7888d11aa1fc425986db0a1e1c5420880770c6a0ffc1fc83f700f222e411b82c704d619b433c8fe280f31fd403c87a71b36016c35084790d62411203bc00b0bf6143c208867709a200a4819842f2a81002601495590c36134470f80412aae19bc35b83cf0f9a1ffc942810f117208dc0c78193058e01dc0048133049617bc46588c70dba1b6c25a873f0f420d7c47e8764849709ac2fd86290016092c44490150cf23f544018fb8a02b4054aa68fd69113) (ReplayFast.packedGroup 6 0x1944ab58ed90c2a109c20b956b1db217342e583d725963b5426485c90bde13b477386b926723a7c9b445efaad63b642e685c90a7a222499187151dce1ad49b444c98b9a172c07480e71dbe200476a4427806600d47498eac87df0cfc0fa8e2881c71344071888907de109c79684d711f9109e268888909b6392a071c3ef1c762f240188617043a0fbc268810307f60f2c37a85c90b9a172c2e784e5082e3aac77383d7259613249918f0b01c6007400b85fd0d6a180c2208f51084e0c7c199826704d63acca7944279052209c42585ef084e0f825e4c3ef0ca23bcc5e48eb51d7613947674eb589a2040c2e685cb1d6a3c342728eab1df23b9a786c4d10b9a172c76c8f2d1df30a1426494b926453ad626881031d692f2677984d117913bce1f784d109b6135c26e8f3511fb23f47984ec78c5e54521f7c62909a217342e58ef31d8e392c26e83ef1cb13bce77984d10206179c77c8f5d09ba3d5277cc4e309ae3d62779c4d10b9a172c763d4e909913ad62e485cd0f364ca439b85409d671c5429e4eaf8e2a4c9274fc715029e1512714c38311d52e460dc941a8caf185c13d8ef319fe08da32ac1950ebe40ca2f5c5e50bd6195c9b483e30caa4faa32bc5e50bd6194c32b94bc919352ec11b485b8f2e17242e594c117262e443be857903722d5a3d8c031021d1bd631b863507f515462e685cf08150fee2e685cf1c7e4d74714424f838e39542e685cf049e18dc31a87b11caa093c31b8e2301e600dc1fd885b0f2e07bc1cc943d067e38a21fdce550c6e0fec714424f9c4603cc0e3879d03ea093c19f86f5287a17f40b2855107060c1c134800b024606e470e45519c460cfca1e81c70f2e07bc1cc8e1d07f70cfc37a860305be1542127ce2302ca395412786171e1a0fec15e84ad0cbe23243ff823287f7388c74f83ed07f603cc3cb81ef006e048c0dd81b907321df419788118c0617d434843fb838e516470e43cf806a35c2127ce23275e0fb474981c71caa397c7678ec70c261adc12783fb079e19e42a8c06505720e0c59043fb8b9a173c2a843cf8b9653847618eaf0ce2088430993af1d8e1adc1e7803701e61fc440883fb10b706e492943fb9d5e172ca708ec30f2e07bc75b8399287a0cfc7568eb304420b0417688d6849f172ca708ec3275e3b1c1e7879703de0b9c16f8eb307323abca1e82210ce20ccc19f8ead0c6e09d417687f10f6a093a1f6ce231d26071c72a879703de172c42d83fb1d8e397ca7083ed2ac23b0c75d8ecb0c2a112426983df1086220cac68eb52b121b0c9198ef91e1e3cfc173944c9e7f1e5c0f481ef28b20e6495c92f29e27019415b4f0fa4660cfc786c79d03ea0c2277cce230d8607a41e186270eee53d2775c7331e913b4e13d8e2e895b09ec1388ed287f7388c72a8f3f07f61c5430b862707da12b477c827b0cc223243ff823305960afc78995851dd50fee79f87151c46071c72a85cb1c3a53841fd827b04fa558478285cb29c21ccc42d85cb1e1e3c3428287bb89a61124aa343fb806a185c11b87fd0fee212c3d683e10cc21eecab0844907f53d260b28f489e7f3cfc7114f498a0a4c9279fc5c90b9a141429e485b89f2216a790c3ed1c453c7619f832a884f172c2e78427084a359a779c61704f6197a75fc5cb0b9e019c2204ea3837617242e584ff0b693a7e0e38e1c9d330cb41cd4e93838e533c70e4e8b89da2222279c4f31111230e3f388c2838f18e40e38e8b1c453a3e1ce83c49d1b0b444314e8b89fe55842554e8781e6048a742c02d0c2e0b3413d8234998f03b41904a7987ca505404448878c2e08d23f6c67905711be627a885a8aa318dc31a8ead26ba3afa283d41507c113de3f680d0885313ec2a843ef8b92172c283958307dd071e0e38e22879317342e78f82838f071c1e4850309550f2672881c71caa55c471d83c90c2a00bc22a84f70df23d247a884d30d6e0f9442187bb0fe608741108ec308523bba3ddc5cd0b9e18dc31a8edb26ba3ce237cce550c2a1be422a802f09a6542442f83e48df355c472544f7aae213dc72545ed8f9e055a27bc1c71cb217b47288e3b09a611540178e550c2a0f9442488cb0db61c649e981651c6912b62e685cf0c6e18d476c935d1e4112ae3cd956d2af510a631582d91a810fee2e685cf0c6e18d4771935d1e7d071e27b85e707da1eec37c8f31089600bc72a861511123d5402d83cd0b9a172c2e781c71baa375c6e48a7907ca12ac256842910861e9c3f9804507f64b4a0e3c44b11123d544438cc70da201d42e5868d1ab617242e681e903de15342548de11bca1e8c3b088ef116e4d045fb83af038d331e2e685cb198e12a46624887857a3e4476582c705a23bccac38f1c8df31eec3cb86f9110e2f264448e4a910f134caa446f9889a222403a87970b9207a40f785cb1e5a152caa48de70b12162c6f586f917f11eee44480751e923d34792845509a617240f481ef0b96375c6ec85770af237745fa86f98eee071a2f3d5692af513de03a8e5503d207bc26885051d463a640e1844d00b6179c37c84f71d26185401790a5108621343dd87ff0112065c747958b05ba0b8c7438e8b10823a1237ccea300ea07a40f781c3089a172c74f854b1792221c74286170df23a3c0cb8bf88df300b416e8e870df23a2a5e4c5c90b962f24672819728ea3a3c3bb8ce6910f)) (q (ReplayFast.packedGroup 6 0xd7464953eba4c2048a9d7c5b1013d4e960f880d8a6ef08541e353758e8e4e929b5c1b90246007404c5369837e027a9aec0f9099d4c96abc85daa64713f42a3408b8116176a984c6fd0e41022e45986fd2a81021e0458001010d4bee0588302a5a7082406f52cb83c607b406c52818d72039c190408980ee0f82003c111000e022293fc20901b10c7e073831ea4a7236438e5241802a0ada919c06d056d0246113809091ef07b447b52098d765482153d4a9054d429635194a2a06b1e54a2d47db84061f6a819c0b92871195626b86548bd700d42f54e1f805a387a042c7a1010940962bb94708f0712343c14f91891e510a7aec1ff29113d663d1943e914308044504f55892e4a02483c995120d39ae07d8e6a92bb07fc4ae48f58c3a23d242dc57910b53d4601882369e9b00bcaaf44c98c2a13227a4c02f214936b61dd8dac9b0302ac6c0489d82ea227217bc57f05ed3cfe112936a9e6b1e944744ef98c3a3be275bc1471d6d3cc601a95289e5b0e84a4d4f2189de531a787c1ff27f5235e11088d69173087445c4f0d85be5162785c4f929693c1605994b09dcb172c920424f849e3b9277cc03507c12656187830d1329241e483830b12153bd60088013268d3bcea3f827904fe3ed2775cc5b091e3182773c553087d3b8e0de812a9dbf18f431f879e9dbb082ca494ecf8b4e3b3a19dc6fd06753b6e146862505293b662d194129daf019403083069dab1764a2084629d9f12dc765c17d0ad53b0e1ac946e9d7f1e643ca86cf268d130e028840c828b005c0a284c29d7719142074b41809a07da599cb4116662cec2468dce9667125c2458b329d6f09641a94eb5841202bc0fb4e9f9d6a3a7c8148419205d3ad674f90249d67105c20d914c9d5f3abc20b841524453abe904841b24093ab607383ec9d572bc464d848f19453a7e74f904d082e40d274fc41b082a40ea745d32104ce04f49b74e6b83de399e363832e9cc3173c05981f69cbf089c1e9864d258125762bc939c92b7256c4ae860e9c531acc1488d718d3609a2638c3b1245d2f26350860e974b178c0f181e70ada1e5440348fd80de156c21f48f5806a556a444c0650571219e10b84a301b90a0e0b581ed0505216e0b98826905307fc0ce482783fe067a2f7c2850f8d0c7e35c831e8bcf1e941019401290d132620b937687f715dc5d243ef8d861bb21f6c03124fe08da071c0e31c761404149cf210206179a071c3fb0ca2185420b82930bde0fbc26483ed04fa209c75b8e5f038e00ac0c880e301d24dd2413c3fb082e1854328882687db13242f7829307f6105c30a865107da209e74980e3006603a41f1884d0f9a38dc42d8e1c87db13242f7829307f6105c32883ed07f6105c30a80e3006603a41f1884d0f9a1ffc11b8eb710b6397a264c2930992209c1fd84170c2a194470e8e27038e00ac4144827899217bc14983fb082e185437a86511d26038c01980e907c6213442287cd0f5a198470e871525e2532472844c987de09fc71743ef849e209c1358e350e662c849788eeb1c4600cc1fd84170c2a038c1f1884d0f9a17bc074829307de389c13d8e6729923c121f7c3ef0f3a07d40f9879b0c5e132411e800b05ae0ec418392fb0bfa23d21f7c6c3067e0cb4195801707dd209e14983fb082e18543288827006a219c73581c701c60f8c42687ff1d0a3bd2433c827006a0fec20b86151dd6388c414c0e31ae1209e14983fb082e185432888291cbe3a4c071803307c621143d6882690b70644088482987f6105c37a86150ca2071c01580e300ee0f8a413c6f50cbd0a4e14985ef9d16392a149c3fb082e19441f683fb082e533c14985ef2aaa3b2a2f7c5cb29c220a47614293a99e3b4c01983fb082e185407183e3108a1eb442687ff0f9a210c44186f50cc21c542e594e101d2044411b818b1d86219c76582930a96535c97944c98c5e0a1412044278f4a51e2149cecb032a3ada127c3fb0ca213240e38e231cc255c476f824f0526109c76c841707d9109e32884c9038e398412784d107f90a4e77384d909aa3b64ac08ee2849f19442648e23038e39847498ead2ae23b7c30b821d07f60f2c37a85ef1dce0a4c35b814f104e216c76c8417084e4da41f18715108655d444187f31dc619bc75f8edb049e563476a485b8a060ff2413c5ef0526053c77386510992388c7498ead0c2e0fec3cd87371dae4c9413e87190a0653cc76c45ef8ca213247118e931d5a185c1fd8eeb1dae09f42f78ed9082e109c6b845ef8ca213247118505038e0ff473042938ca2132471181c71cc23a4c756861707f61e6c77385ef0e6e3b5c13e871929e63b64281829318e117be0b28b8d02ca13fc42d8ee289930fec07184c9104e3b6430a8417267217bc773888901c60fec4138ed9082e1944213861507c621143d681f30f36053c99287150e664c2476b835306b2349a2f7c88901c60fec4138ed9082e1944213861507c6212446585ef1dbe132435b93390db6053c757488981c60fec4138ed9082e1944213861507c62124465884d0f9a17bc76f88891dc613f477386b70b9255da444c3fb104e3b6420b85ef1dbe2224414c5cb0a9611246d04827aafe17bc76f882709f63b8c1fd8edd1052222631c8eda9053172c2e7845f0a9611146e6482781c60fec2e7957f1dba1064aa78edb08be36a22f7c0e307f6) (q (ReplayFast.packedGroup 6 0x189c3d085e701821a7434f85f1245e4ddc10a87d5073a0d5c2f193890ae22264911876711da2374391911b182e30542428c1291331ab43ea85e7042a17c434f93890bc64ddc1ab862b0f42030434e86930dae226494885ad0a52446464b865b16e62f142428bc719a207ec93d4bc5997233046628bc503f656c288cd11922e14a4634e8cbb2522330c2428cce91332d7460b8c151826306424288992abd446e13d911aa523488c922c6d71939022e0ff808a96f7326c2458c9696f3305c2458c1296eb12dca3947d58d5a18a4315861f0bce1a7434f85f1245e4ddc10a839d06ae1f549c4924516ba2de45bd8b75090e196c8b8d15904da45c2922c5e70d5a1a7430f862b0c5248bc1ce937706ae1f543d08ca3181e326c64b858d0406121c32d88570f0e4c923eacc151982332465c8b770cb61f54245915911ea47d2911c6ad0c56187c3138611244621d48ad8319006a55b288cc27b04ea44627acce9f28ea0a4268ec7a10dae5652683d5b1287921d631386290d5a47da3eac203010a1b5c3c38f588f2316a49ea45e78d3a1f542f38b15162e1214589462f962a2c5c2438b1e8bcf574431780db1a0e0eec3ea95d10d3a1e5434985e728be4b741ce8b15162e2c3c2e386fd1a3a48e496d8b1116461d043d088bd0f22239c43a880b1ad636042b8842103462c7268ec7d52ba2179c9538abf28be2c3c09a8b1506ae34745678b13252207ec96e839d248a042458c869d162e14a4ad88b1a8bcf1f542f3923724724b6c1ce8b1116462c5455f93cb163d179e68e8d070faa574455f862f0d3a1e5458a85e725231a2459145e78f422c5c58f8acf040616347878081074649c445795092a922c444378187021235ac58c84210ade129c25b85e71635491604081fb0b324a423ebc7d70e3934763ea8af09a3705c43a094188c5f19a43174d1786c251a45874d098dfa52ba683c7d50d3e2c1a681c69d09491f563ea830d0d3a1a7c6818cf5091233ca681c7d5061a1a7c5bf8d0304021f5418695d10d3a1a7c67a8cfd19e602a4a2f92a700fe032c676835727de22825e9c07f00f62f4a681c2010faa0c34ae886690d3a1a7c31386892876340c68b8d1b1a3a01fc2c680cb0f4649149ce4d0384020c3434e869f2b6e577445787a50b821a7c349923724724b6c105839d078e0d8468186fd19de52bc6804d039a063424a338d06ab6f1e945e78cf500f656daaeec7a50bb52f0e03e8bc28fab1a743ea8c9b09123262aeac48d092633023eac7d516e5494ea5792528fab575405395d10d3a1a4c10095df1936328c2e3945f254e324c1ab836d01b61bf445087cf0faa1f0c06595dd177e48e496d8c95194e1e84a5755e38f9e2282aefd5d5014e5744aef820b078e522c1b095e1ab22036aaefc669177e18bc06d87a52b06577603e8c988c5f50ec1b6862f052d576e00e95d9802e02faaebd3830ba9575634f8c7eaba72c241858ae0aba3573434f9186ab9f052c1aa55cd8d3e5722ae5c61f0c561ab48265187a30e0c441858b06a30f2b6c1868c22a23709d488d4eeb8ba212547755173a30e0bb48b943ffa81e0ffa5b8cabd061e2dc2ae4caf1181e0c3c63f4bbd95960c3c5de5223a44609ec8ad55c7960a0c3c64855c58ef65262ae1cbbf02123272ae0c3650e6d44a689482c320fd56fe101820115d14b16962939cab7b2f540848d26a23f328cacf8c92a1170d8414b506fa23e41bc15f908aa23f0b34161911ea90f0b0c839543b8f320db439b4805900a092a9b8c3b90dfe50eca474d4b9a963484a43937128ed56ee37d8d28ab731f0c065487390e6118aadbc0a92b0556d63c0941491330fccad195b11132074443a8462ab673acc8ac55b1826e568c94dd29b02ad56be21190caab5b0f6c2ca90baab573abc8fb4eb39d664512ad1c1372b454136826827b1f5d56a609a833aab4f0c6c19d539383fe0e7c9c955a58f4a567aad1c3f30df61452ad0c2bf059a3d9246dc8d111b5567e101947cab3b0f6c2ca810922054cd699a86dcab3716842b65599806a0f92930d2610299565e37e835d0e4156562c98766ab2733742c68cc2ab2351a46495465a8ca151aac7c14b06a55636798958b846a56263fc88230625561e96d86eea88713fca215585806a08daac1c2050bb655fe92280ca849718ec1255579865a0e5aabbc7cf0f0255c6416833caadb20843fb8234a88f05cca129446834752f42b641a1834207340d1556991de511aaafc5291835556e0ea819caaab01f460a554f905e0ceaaa4c5911e1e4b140d1554789ca23d2aa0c40f01720c0aa94d4d700a61aa475d55218a1e1512a8ec5470a8a13a4293551581b62afc1ae8b0eaa13036c58f8b1d084e2b3aa7ad01704ea3efaa79c2731f39526e031949aa9d3061c1cd54d780a60992a64cf9d04ea3ed2a3cc04f28f149e637e92791141530681e905b082e40c2a5ec18702fa0ed2a5dc0510a3e10429bfc6fd026a4dfaa5cd26903ed52d63d294b18406176a407c821101d528e0dc809ea93706ac04c536b806e4daaa49c6fd19254956005947090a749541284805900a214c201548985da3032a3cc34504cd51d6029840ea8e3018c0d580a0a8b713aca39485990b2176aa2cc387057151363d29324a88706f4093543f83fe4c92a1ec52915fd50e69c185daa82b0fcc28a540187520cba9fdc0db16e6) (ReplayFast.packedGroup 6 0x122c37e841f175e48e461694af186222bc43ac58d0ba5107e24587a50d2616440ff80851daa30d41f9852d186d022e34f869d0116107c1ee82110be235f41e3836304c617cc41f95c9192e328c63f8c9b19264aac25182470b4232645e384391942108c8b7483f9afa303a20fc3dd0546036c1ee808b083e14dc651441f8d3e0f746be82a304220f1c1b1808b06ae1a74377841f192e328c6538c0f248a0c3c34f85f107ba35f410883c706c6098c34e85f3107e091c7e8483f95e632ac65684a3090a51548b9441f981a321c6448c8b19023244642865b07b61e84242930911c220fc20f408b87ba35f410883c706c60d5c151869d10ea4b6c06d85d111321e9464b8c0f19262efc32d808a90eb0f7415180db0d3a174444c83dd04220f1c1b183571afa1e9464b8c99194e303c649865b0b1a3e1c98448738f4a50fa42ec5870b1233323c3cbbd1755179e57e830f18310fd6ae38c2087bb21743c383dd0bce1a7c30f862b0d121ab45c0830b16de0fd49bb485d8f0e2dca3f9c069056d1e1e344869f0bce4ddc3c384a30c3e18ac1fa869d07ba1fcc686887510e60c2c635848510b921ce34e8cd9287a308242ec3dd2b962d9c61047878fe6179c9bb8357042a0f7434e869f0be617c434986ad0f0e52341b293890c4e18ac31486891a1a31e4ae58c2118fa311c42e8d15026a33ac639852b10e533ae101858709ca575a3c3c68907ba1a743c38ce31b8e381c2428dee99c7338c248848b1ba5338e6d384871b5d1e1e1ee8d830d3a0f743f985e71aa6151c6758787245d31e663c830b18fa121c6354c7999d2121c66c487390ea21cc1858c7918d651d4623487399b251ac65a8ce3015621ca686cc6506163332438c89d10e236023c3c545073a1e5410187871d9e35846bf85750baa22bc4378d811ad91e1e1018d6117d2163c04085d5115e22c443792c310b6067c6b68d7f02d61e1c6b54ceb8f2a1a4c3cc8ccd19d633a466c87a50406176c45988af112e21bcad18d810fc635ac6718ce707e2108425b8cbf8ade2db60f5852696cf0c2c61f4875997e0c2c62c48299a2234342438d0a8fe70f7434f86891a011d9e09a8ec28ca74b0c41443dd8ece21d43f9830b07ba19a45af43dd8ca6179c25187f310ea4aac2b887670d3a17c4349922f26ee0e745b385350a52167c20583dd06c22db2a33c13928cd2db65c38b8b17122e3c5c1848516cb02ac49fc13910e50f76185869d127e2d945b18b6116da2da41ee87a12ad12d9e2f387670fe60c2c43a8b67291a2d7a5b3c5e70ca621d43b387f326ee128c3158627042e1a7434f85f30be20fd4185938916ca2d8c5b38b6116da1b5c2428d148fe721d43f9485da28a0afc1669509230506763b1885d0339542678990b6a87b1214ae548758bce194c3b3869d0d264ddc43a948d06ca14bca1e830b185e30cc9488c2b186e51d6055813510e5519e2428872a87b1a7434f8c231c52572a43ac6ab0bce4ddc32984a30d3e18ac1fa8874a833355c2428d6290eb21d43b3869d0d3e38a41859291985e30c42428c329c5333c467a848519e527b636b8c3490eb179c32984a30c564ddc34f887507eb0d841fa48758bce194c25186290c564ddc955922f2a3e085c3b3869d0d3e17cc2f893892b9627b468a887501b534568ad9173059a3c4c86a48758dae30bc61a852908163a7a435c69f1845194e35686530cd2179c9bb869f06c218ac1fa47f38d3e2dfa329c65325210fd60708e2913d2002c00a820901410f76242869310ee21ac3f18d6b07ea10941ee473b848a0a3a1eec6110fe621d436983dc8ca71ab43b385e70ca6523439d8d15061630ea68ac69d0d3e34646148d152b961214688473b8cce18a4a46869d0d261e8c101873b061630cc61880ab090e163476a83f127973a7c617473b8d3a1a7c6118cf319ea121cae546538bce4ddc10a86ad0ece1a7c329873b06164f2c61d473b8d3e33f2329c5e726ee085435687670d3e194ca0c93cb0b1a0c2c10187a3245e0e7434e86110d2630cc05584871daa4adc2ec83f107961cec39e88b110d230bc1fa83dd0d561fce31586292b650f7610e82cd0fe6116c3fa83dd046d503ea07880aa8331d9c18585e7042a4ddc34f8c31279719a41b0862b13d3037c0578e288ca7179c9bb8357245e0e74060869d0d3e18444f48cf5090e4f2c135865319e14f2e34f869d19ea121c4f6c69f2b96308a4f4c69f19e51e1e25b84210add194e10187a30bb622cc46e8317103e33cc95b87870e761cf406d89e913da1c8432987f2a5231d9c34f922396be0c2c5bf487387e61bfc4394f5989d215ba5bac54516ea151a689cc570616344a660cc2f061633c23b3c5e70ece488c66084a3291a19a4314862b0d3a17c47ac8cbc99831a7466095cb181d488e3b385e7244617c434f85e70d5a08549c487670d3a036c333862b113244646075223a91a036a8f2cf13056e01a406c5171826a331288dc27b1d6709b47e74eafa8e20362662c7a302d92f167d9827b20ad21d63138eaf10e91f5627585268ecf1d9c334826b0bce030434e87d509462f14660cc97178f32642428c9a978b18a4315831910421fdc34e86110be2488c9228c97046614a48ac840b1d651f5634e88990fa9106675791ff0832479244ccb7b19451f563b385e726ee0d84651959116e51d9e30f86ad0c56))))) (q (q (q (ReplayFast.packedGroup 6 0xcee335869b0d3a1a64349948d29163434a1d81f906761b84295894510ea274c4f0899513b2204c09b851486770db41e0839d053e522c10581e503c650ec686948d0a7e24fc44b833b13a524fe3cc86df0d820ed429393012482103a19dc94510ea2654307833b12d51f6604282a3127e5734045922f0d321f6465149d993c2122c4cac9cb1392183a49fcb732b9a4ddc0458085047a1a7c34d893f04c60d5c34e8735181e17444ca8899223126562418c7f192604d4123816d2aee51ba49fc3650109226e3bb86f2902727644eb93468ca7122c1f9893f0bb50cee2c581090402125c2ea8d6b11620754329408590260cec042852d19c21a7466b869f191e08441e38d7d06ae0d8c60f8cb3048e1bfc09c948f1062226ca0a8cbc927f51043f1489181c24e6c74f488f8156122c49f4813810a0cec29b869f067635f410883c706c61a6c131869d011608f404286930a5a19b4205888f112226544098c1d181a305c5bc8b64932b306c646865b048e3f3a448ccad182232bc1f9865b2075223e6548c851826091c7e7827b1f39204e32d8eb31f691e1e3ba869088331064ad54085810a1a6404592dd0f0e1f66a8592aa8f0f1a7c19d8d7d2b910de626086ce8673081424785da810b036c19d8211078e021496d9245247232741e2839d06c60d5c34e869f0d260ce465385890f0d0ce666a8cb119d232dc2e386fd0f42494a042c33b193a35f410883c70d3e0f1434e8693177e0d8c1ab8ca318fe326c6078c930b821e949a081ff077602ac12386fd116622bc042882f103222f4957833905f20de464a433b96e6036c19d869901161f4696d86908f0f1e8463f8c9b192a324c1dd85c70e821bf49db87628677204c19d83f509cf16ac356949887eb1a64045869086772efc40992dd06764fc440992a707ea0d8496e833b2b860ea434e839d06ae326c6498c9515e2171c09a819887eb204c19d869f25ba4fc4ae4433b9026086434d869d0d324b7434f808b024e570c3779245076a0cec1ba80c10946515487783f504d60c6440f880d25fe443495d80e087eb4e2411e8c8b291243aa19dc81325ba0ed492286ef2b86049c95383570d3e022c1fa836106762b2c5e68bc104021e1a19dcea71d521a643ca879903f61f644488b051922337465a80a7026a05543e787d1105a1ecc447833b02d605cc18d839b19ce1b3c15b80710ada129c2b884e6912307ec3d085e719251f6634d869913ce2dec3c3c7a10bcf04d437e87d687eb204c96e83b5248a1bbcae1839d254e0d5c34f87950f320dcc3c385e707ea07ec3d0859729f62ef44ca83230d9e129c27388910fce1f649c049958d361a6434f808b10ea26549a3543f8b4a4ac25dec3d707a651cc4ec48f98f2a1e743cc934711f208a41158bbca7f70c8c9a3534386a20d3c0a38264a4670c8c1ca9233072d447e0c182b690272dcc40980daa1d307c406f48139026328a645d0e904da43aa643c14b09720d54a6b94729027204c34e88989027204cac84b7b938627049a3481390261a745bd4bbda87e0d52409c81326ee1e9410183570d3e022c34995dd115e21bc34c869d0d36326c63f8c87177a1f8c6458c9e93cf27944f3860e99170fc45c09472978f080caee9343178d204e06d8ca316e62bc464583c1078e07940f181f90116204c88f93fa902757341e083c703f21a740f281e30116447c755881326865772957c3a9194d447e34d869d0d320e743cc8351063631aca3687a50f2a1a4c64d8eab192a3e44aee8421115e15bc41a92af19412f1e3d28bc690271e947558c931026447aa36c323190d322e34f8b732b920d5c3d2836119262bc409a8f55192d26e60f183c4932b26544dc419d8b2e06722f3c5e7191551ae08483db2b3a177487f543f83d60e6aa1ec1090fad49169228ca6a84f00dc09153ff844e08ac1a74f138cfa3c4a38fd3430e3d4e0e0fd939d116622c43e992c32703556c0aa5291a95e1d041d088e791ce1d8a93ad49d03ed45ce20794729f0f0d849bb4bc98d4a2f22765c32306a13b0e6be85468f07176c28988b28f030804ad8451581520fcc3c184630a2a21bc3c093fe9c0f1e8436b871c9b5f0d5c9534d6b8b1604242ea8d2fa702054a68ac01300420282686c219291533ae25e8eca8a27237428986d128d9321e4df89bd0c1d31e625e86ce98d708ac1eb86cd0c1d311e19486ce98330d84a13825324e92f1eacf881390264c224a2c943128a183a4f0c9cf13a2183a4e9c9df13c2183a44bc9d313aa183a289c6ff02721e543cc8897105e144a5dec13702d92eae101810927064d025c0c4b90a8d2dbe09b94628e47570c5b945138a2650c4253831b0d9d1c7e39187810e3d2d9e3bc86ee90eb2434485860e90d7002c134441f8f4621d21eec17d0385022e34483dd0546036c20f808b07ba08441e3836306ae1a7434f8b67061633d46768d0119fa33c437e87a10cb614c4984886b19f12d9e20f808b0d3e17c41ee8d7d04220f1c1b1826305461a742f991871876308c61f92ab094614dc977945513da4a448b9486b91c20fcc09c8d2e883f0f7415180db0b82022c1ee8211078e0d8c1ab869d0d3e1a4c3d2841f061633c467a8ced1a02196c24586fd26124c9446c81ff295e2f3c91c8cee883f1e942e083dd04220f1c1b183571afa1a74349886b185e30cc61f8c2b0156) (ReplayFast.packedGroup 6 0x2c00680be803300644f487d890532ba42458ae48f0701342074329801e0ca20cdc19b061a574a00cc01901161a6495586910ef648ba28ac67d056d04162c78c5c8033022c4f4869b0cda1a7c08280850a2a48bc689869b0d3a022c4488019081514563c1869b0d3e4ddc1b18263245e0e74045823d0d321a7410780850f2a479400c889115961ab406f80e103da145403a87d1076a28a43bd8427257620a42b6911918a5006634d869d041e0f4c207800b002a00640578eaf12211e0e34e869b08161a7c9bb836304c648bc1ce8357011608f434c820f010a1e544488a1f145a2b2c35680df01c207b403a87d11452109c3c188298d2220a495d877b061615b46294783a2321e0c4d189a50c1d2b2e62a830b1a211e0e3d281ff0f0528b6620830b1a0928a65d8830b17a1224604586ad1121287e628830b1a1d27a66be8104922b1bec948437d89162c2a0d2c1a50141041604281050d3e488c1be8f870d3e085404587950f3a1e6494486ad122a27a250ec1e32819145634c869b0d3a1e543cc81ed03e202bc28a839a943300dc050801d0249245697a80e092231a743ce8799268e05240a2927491f313f42748ebe87eb0d744f3410581b60df4917810525561dec1fa48e18b5e4aaa45fc5ab25550df61be8085117e0c3455f48bf8d3e0df45bf481391a21faa273d23510150df6273837d01b5139e27380da8e8b4a3c921852689cf4b6c34f80850116041434e84e7024e0f9c3a2830d1c522f3c67b8cf128d633ca3a2cacf162a2c6458b881316250df608292a706ae1a7c042869306fa0c34566869d16462c5c58787a10b8e02ac37e83811632279c7038acf11b248e4a578b1087032c4c34e8b170d2614a458a946716350df608292a706ae1a7c0428693159a1a741be923919de2c1c6808ced19ea1e8437e85c7295e578a1bec69f020a4a9c0428acd06ae093634e8b071a0233b467a8bcf13ce33dc2948cf10f0233e20cdcb0906223092082c0850d2604141dd830b07ea1d7496d869d06fa4ddc9178357073a0ea40cd8be51ad228b45148c3b1a7e07ec2e380ab1f0e0a6c0b88d2d026a36b43d9883b0f9e0e040aa877f021209320cdc3f506fa48bc1d4937706ae1a7496d8085020a0c2c04587a50e8a3e1c0cd8bd517ba2de45ec419b8d261a74470829b0f4a080c2e0875d07761e543cc819b02e222fc47c86fd0e86244450c8a1b1ace4d1c2d2944516f5244609a82030b820eec05587b30f9e51ba47cc69d0f2a1a4c3cc8d211a4a281c5028653268e34a43718aca917f349c50e8a1f117e358a470c7a51a6e347c5bc8d328e8b1e941018c2d175e30c4040858f258a4e4a1bec085020a0c3458f869d07ea4b6c3ae8085020a0c3434f86930b82080c3d2837d0e8a0ea45679515033623823a2d2db010a0c3456783c106ae0df43d282030b821a743ae8085061a1a4c0cd874511c3244448a8b1716222c3c14d8171117f04d41264745878a078c34e869907761e541cc931b162e2c3c15b8071254a02ac09a856f062e2c721bec69d25b60214186830b01161a4c3cc8745159a0f1c1e081e5073a0d441a98b17159e2c4418d824501560a6c0b882f928460df23a2c6990f2a0ea41e0923306c2242447c47438b824dd44ae424d8dfa0eec0558dad103a238445f82f926121c743a18745049a184c99a4b7b8dc631e25bcc13502db122c0b64b058b1a15dc6ad496d890e4ada43ac20b0769144e34c8690862f15e40b988f2820b1a7c67e810525b61a7c5e7869d0d3e041418b8cf519da33cc2439468862f1e941018085062e48bc1ce83a90d3a33d4677817119e6121c9f043378b1e0cda18bc69b0d3a1a643d2808b0f321f641b08eb7078e0f040f283a906a231ac5838cf519de123c05483b702e245cc3ed8cf8820b1a7c67e869f0a26041404585471a02080c34d869d0d3208541e2839d0f2a27ac4f78cf5179e183c43a8cf319f6121c81241058a2608541e293770d3e25b40c5839d06ae030434f808b076a0dcc1358317103e209467e837503f61e9468089eb13de33b42c89347026a4e749c186b511660414190954e92db08541e2937706ae3e1c67e8d0103f602140cd8cf70f4a1a6c0c5808b0f3216444f589ef273a25b49a388b30fa6321c9ed8cf88a271a7c289835706ba0f041e3820b03ca022c676879927fe0d444b6c9ef27f60ed2289c69f12da144c67e8d01160e1e942e0869d0d262f3c91c8ced0dfa33d46778339295e22ba289c96d010a022c28948058b224b147ae451399fa461c1358b071a021e9434e81fb0d26164467689eb13de33d49ce8135268e123c05488b31eaa144cacf88051da925b6582808512da082c1e38acd86c2461a4b6c08501161e644b7896d159a4d1c1b083c70782079476583b4960b062c042808b0f32461c1b083c707824ffc0f283b506a20e0c1918ef5268e492c010809920dd2b36566831117591f668c3808483371e940cd41d58cfa50420cdc2030b161f64084934117560b3c45881d52586066a4f3c7a113cd2b2e0a284b9188d279e0fd81090dae179a4ecc109186926565c08526927f04d4ad3489785fa0e6a413c1ff0bb222cc458882f25860cf40ea88268fb32eac0ea87d890eb169c67547d982124d4219dc7a30b2223ca042c085054602143ec869f01160cea409c48528d5145675d8c6b0a4d)) (q (ReplayFast.packedGroup 6 0x3e9c1388fc0907719c4a4148319fda3fcc20a8fee905b51cc2a2481f9fe63fe420d8fec90332c2450e80df1cc21e0a406cff91fde105c7f647f18a8e14f40a085268fab3f6c7f1841b1fbd0bf617e85148d9b00cc272934e81ff1b3407f47458536423a39ec5470faa15122f3c35d0bcd194e008801f0141176688884d922051306853871921511186230854089774a5c87b446198a216d222cd34d223e4c6a201c403089e11148e44403a3aa110c8e643818a8e12ec2a2437f88b221a44584337897a16f217cc4fb29a109362c685d880bb35f402e40e5840a03920f0c6d70b124ec202ec0191dba01720ccc4c10a85017602e868d0031039603e833680bb039402e819928be4b741ce8019074a2dfc5ab869d07762e5c06d86930f422e2c5c48b83170a171c2cc86fd0e8205c446194a481cb03940ccc05d0032517c96e92a7074a0d5c0f0819901b6093434e86930f422f745ea85c7114233b43e7424d97d206665e6869d003201740f080db05f21e8410092a706ae4b741d2839d28be1a743569499049a15c41dd80a706fe100c0cc8d1f1a4601f493841998b8e04d44f381990701100e2e387a104021a4c084838102e21d049bf8d212b7a1e042948d28870334cc69c87810a5234ea1bfcd371a4a20b4af142f9a54e0d5c96e83a528be08046808d6d1a8634c41dd80a70b8e4fca0f0cbcd0d3a0174a2f80db254e0d5c58b8b0f160e32b4055838082ef108c86340eb84520894174405d80ba2e4c02e869d01d605dc6b484891ab905de02e8be500ba03ac34e8d191b06036c10080190d261e640bb835706ba0f041e38d6919fa34b41ce83a503ca171c1dd81e082ef01740758d830d3a346406d8201003235a42e387a10d261e6467e83bb02ee0d841e083c7073a0e940f281e19a7e0d440b887410636490c1bf883b10ee0784231813707e251cc6ba417799fa0eec2e387950d2634b409a8859074a0f140f1839706364a94ad4883110ee07842308173084215bc6bd40eb80ba2f3458f405d8d3a006402e80e5172e03ac24a848f173903ae34e8b571e1e22cc41785910f4608143ca86930f322e2c51b80a91daa2e141f883a507820f141ab836103c607945c1839706364a94a188527171d03965e68abe80bb1a7417c80db0806341400c869d01ca080caee88af10de1e942e08693179e2f741dd80a71f22118c1f880eb17aa0d7402e40eb8d261e641b083c1078e0e940f28bd706a252bc92186fb28e62f8202ec97512e2080caee88b311ba20bc45787a50b822f5467686fd026a567cad4930906ea22f438e87b30c6e1ae4075873f0e7a1b5402e81770fe1039610195dd115e21bc41a87a500321a743ca86930f3203941ab835d07820f1c1d281e303ca33841dd80a719f63e44231842107e2194c3a283508ca728dc68f40e584065774457886f106a1e9400c87950d261e6432980a91f22118c21083f128d203941b083c1078e0e940f181e519c20d441dd87458636490c79694730ade34ec5bd87da81cb1a4c3d28f9108421e546918a370846347c69583a5030e0392329c8b3105e1a743ca8a371a6e0e941e083c506c2078c692893f072d100e17c869d0ca6100c5f44653892a123c6e9440381b60be400c82032bba22bc43787a50d3a1a4c3cc8a291ada34041f880a90776100c1ab835d07820f1c69883a503ca350c1a8817124861f6ca398d788807080c6b0807d19b90be65e680db16462b3c1358019057a0c6440f87a9101a080c2e0869d179a1e646b388af05f20d5ca8a83c1160e2c5c1ce83a50156346c58842f98d3a2c1c58b82f9090e2c5217cc0ab04061e946b388af10de20642c885c1057a1a4c3cc8cb708c2194c5b7840328fa0be458792ff06c20e8468d465387e21e9410186930f32345c32983c1078e2f1c58d83a503ca1d145874d8789fe151a6b5c5972789359e3d0929e905b20b441a947705da08b2273c4e70459358e2d193d49a3302a40538d189a7b07941e24d138bba3e5a3e2c48901961f1422d4d118f4249c2687c297068a0a42684d1f70bba47f2682c495091e355267dca371a6d33b65ea8d0917ad33ae10295dc99c32f3c6c28cee99bb1e942ed9463116a076cadc476191a21d825d5c79d17564dbc1344cc7aafe176265fc5a70a8d32f6a86942681ff03fc2664cb78f463b52658c205196132d62d69412867322dc19c4cb3840a1bf4658c7a5092e4c92657c1e30bc532b65878acf1632279c5914ca98f4a125c7aa81db2b0506863f281a09923004400f809a991f0f1c0f283529917002ca6f4c878ace062263cc6b9198d2b2e5658acd959a29942488a7698a31e543cc8cbe988f20843fb82329883105ca834c1b889211548664c1785ce4b72606c591281d21665f28cfd1b0635a46968d3f03f60eec0b887410dfa171ca8d441d90b210725e8c0f502492f3600c922f05ce2f0635680e0882719142094bad815e0152125c2ed04952eae0278d709703354c6a785771a992dee0b981711a792de62c793ec963b19142054b0b83ca4e924cac7990a4e26541eb8bc8864b04dc09a8d86811f08ac3078325011d2c260f290e895cb1b5c8fe4acd8916121c5304acb950e2a542428a70945b16642c28de6945334043f18d6c943f19ec21e49e980c601840fb48919dd6224457240198d3e0062488d2db013d22462438ae28fb3) (q (ReplayFast.packedGroup 6 0x186cad0958c884b172446681270a8647349af8a17144225dc4a5946b1425088e34f91190d66127496e92a70432172411183a907621dec3b88685055e1e7c8be864b068e4b4a111c69f22321acc24e8fe5254e4b742f784a3237e203c1758425057a0a9476e82e705ba088c1b785372522218c06d865b0fdd218e6188adb187e30b45d780db00fa1f162cc81fd1a21088e2e4869f254e109415292dd22320b7418288630d66127418380b9107602941738edd057a3f942f784a3237e203c1758223185e30c456d8c3316be30fc5d787ef00fa08042cc8f71082e1f12111c0b910760bac11187ee90c71b1c78e483b8c9a103a3f7cfb5208a3dec7f1861b005a235c96c82388447184c111821d04f63fbc7f88fe71ece3f4c1e586350d7220ec43142238c263e8c7d68fab1f3e088c35c83cd0c6a2e72212c69f22321acc24e92a725ba17bc25191bf101e0d5c10c85c921ea4c041b183652746103c99b83470f3e109497f46d39f6a3ea420b8faa884b1a7c35986750d2218a4308849d1fca128c06d933b192e354c6a28a111626351c506903b0da60c447fc8fed1f423fc42f5803507c610943f7533b901a196c817869f0d6612747f285c90bba0abc962905709be4cd682b8fb51fc6411481782bf089223d297fc69f0d6612742518357185e4bfc5af8c350a524cd299bc69f24e60c1446180b5258a30bc3cf871116be4cd606d8adb18661e0461b53018d3e43d495392dd0432172491992d3060a551496285f50f3e1cb41b985310e254bfe9148c3ea5a7099ca3c80b903ee0c1c1c387eca58b0e24a24517d8d3e49cc8be8304a55f17ec2f9866ca5431b1c195529f9ec200247d8529784ce0d1c3cf52919aa648a46a452758c3652fa937ca3b24522882929c6b129314916a5c9272a46b47946b05233802a02d41339272a4531b5c06d51e5a3ca036c6ac86d70a52355a913c2db013d488e03f8ace9b8b37141f98e04a43316642c08be2a41335fc6b0858317d1479606d8b891a8a35543c08b14a3ab1b24362879ea39b1c243cf86c90a4d457626f84d922b946fe2e4869f0d7a4b74953873325e543ee1739368a08f18a49264fe5aa7e499405a830689e313c446647bba19e437485f87bb21b1203e88c92a725ba43ec17591bf101e416c1668e8504f65622157c69f002a007405a830724e6499403682af03ee057c1a2814d0a3614842b4879f0ee24b84aa2480f8b924a9c96e90fb22321a7c359849d094617748df82eb0432203c00a801d016a3b5c183927321ba499403690cf03ee057c1a2814d0a52146c46690d90ad21eec85f480fa08e54fc7f2880ea08f0b9c7be4fe5874e0fdc7be480fa0b61fb413d8fe5208e017c33882bf0542203c18951bf9f6e17be34f85ef0c5649cc18286792a8a0ea416c917d816a0ae2423cef91043211c24c47b790421eda8b0d3170c821e0c0299272a23f0a2c096511b8c86099a561c1fb03fa2b0a423c87d108d43ee96e92a70d3e172487d8305060e012c0f681f122363fec3bb91610d7a1bb4686911f04cd1af635f86bd0f3d458610c85c906ca0d1c37686bf0601447e2fe86ed0a6a1bca87dd0fb2237189c7fd50fb8d3e4464359849d24ca19e496e82dd09465534aa283a925b6444487d8777057242a429491ad2372003400a840d089a49344068b26a2334b74953869f0c3e1ac4a4c8735222e5534182511785124d2287dd2dd0ef64b6c88892a725ba1ddc854941f119a46e487d8193234a338422a8bf4a2234b741d887df013d43e60fe83a300f6067a87bc11902424d6a877c7030e02183a875d35f0e021b7c39b50e9842e0f1a863c1f108fd42be24e92cea14f08040ab4435886a1202840c3b3245d41be25080b325a51d2e3a5879f0e9a4aca835c69d094202cc91e9517100d1316262856ea0771b5c6a9500188162c747e0c6490f3d3e460c783090d522c720bcc11b022a4d6c0fb817927f1268e40689a28a974864914854b244d3d7609f8168939327244e580269deb17f43c14ce199c246848dc84e521f13bae2be86d726753b56208804d100d3b2e0fe83a300f6511a75bc67f08713ace33386632581044e33286692581038e0718e54821b044c001810c9d5f0f1c754c1e724e53a9e07480e7237d38a60c9819721e136b685382c722f922562b9889493cf06ec4f34d798e9a566a6b6c35d2b511f8e34b87e2828b1c240a247918e9a1e426a1c7112b1d34fe32694d69a770eb4a294d378c8e54a2698c46b1d7534be10b85e29a5b080c6974d2b88aa113c8574d25889e11148cd4d1f8cf610e268dc449218d346630e80352a09345e26e90b89a0b41e4221907699f741ac164911692e300d4a6e44bb92e212ec99b4ced88a611548ce4ce199c243ec26f90f299c3138c27091a499bb02c406c4cb78c8e098a5cec6712752235a461cb9d1185307e6088c1d16ba51a460f4cad9ee2105c7bd442d80be10b25ebc2d1058a42025e8c37724112f36937953e978f137c269905484e33d8c1388f7a973b446ca644b938c3245825c7d52b27ce3be25c2c64704c92dee950861b0c3a46925b7c6b70d724002514ca291f1a3e5426c8f9a945328a427284db20a928a681884dd2055279e01b84f517a1230e7fc88c31f4125d67fc827d1f4125c699b84dd09ca467a49fc00f2a49230e1388fba90ef1adc36e4859a042) (ReplayFast.packedGroup 6 0xdc0dd809b0182126a24cc2e5057a12644b88ec889330b9433b82bd29b625c4762442b8c26171c2e084d9237e44a40148035006622147648e8310f606ec2a7809a87bf395c0008e410cee10ac01a802f07be0b9470d43df8c26171c2e08e5d093221ec42283df10fe1364a6d8ec48857395c30985c70b822082000c6130b8e170422188210886171c2e185c1000210ac6d18860899700bc7d6885f07c1075672b8613019216fc2418fe508a2113c22181d50c923d2c36286030cea19cc33c874b10f23c5442084cb1e8e13442728e970f3e146498e48798b8e17042a790fa8e97184c43c887b0f52220c42284010e9644a41f180331df11d2e27284d91df1132e30988411e8e222c3a583e3108613a43d484cb0802145c79b488b873a3bb4784926306ee13a46ca4841a37e1d2e01a80331d82350474b46c58c2616fc348875d0ef63c5436286b50e9647544458f468e971a7c7868efd20de3bb2362c5c70d8a1a7c34e869b1e1a278477e82c11dd91b1632886b28c93184c2df83d50cee538495d86910d3a3c640088029007200dc8df874b1b3e1b14a6d91d51d92183c32488408d8b17142e08f531d3a16842d284e51c1507562df8e751cfe19dc348875d0ef61dbc7368e6917a21b143cf869f03aa3994731906f85820212362c6b50d8a39f4445c4d922521b7444588d29cd316fc2e285c10d361e7c324870d1cd211fc035843f1dce16842d28e7d09b2382a734c5c70b8a170421c85a11bf52f461ea93330c1e398c00f822504563b9c72e8e691cfa00d41628bd09fcb395c2e385c10932184c2e385c310f221ec3d4884f108a10041f0928b07be00a4000802f09b210ac77c8e411c363c6622b8067257641bc04e4ef98c0619dc7a38f371e423a5a338c5c70b86017c33884309d7b1a7423e4d9f8d221a743a6879f0e12550a6cdc0c9083638e447dd24d27360f9c70d887d801221f2064c6290191220628b8f4090fb13ac724449b8b8e170413d82cb093621f411948479d0a3bda064c0c91c7117ae26a84e30bd63caa32bc0371b3517ae7908e908193395c94f80c9223217d42f98611090618ac4238451089e110c7648f4b1cfe00d495d91bf1ea621047908ea109ca17ac32b8f02908300d479e917508023c3442a8ef10ffe210478148478c564464308887f10861ea4200884690ff3be41ef84df1d91211e315911910fe211c75e487f8c224464315887f108e4574762912927860f7a43fc5170b8a367a064c0c90c563892347c62b1cb9032694f8e5722324b4c064423785ce3c54a6d8f188193032434782bd108e110c3088035237e17d42f985c70b8254ac4b887f50ffa134427287a910fe10049189235037616f42ef82370a9f030424d4237806e16fc04d950d00c2018c2a781248193211c2218611006a46fc2f982371102027c0c581bb246a00d42e381d303ba077c2e084e507c617ac42688450cae1f343ff887b24323f9424d88fb019122063088035237e17d42f98e7d1cea3b9c2a9801d09d2133211bc611006a46fc2fa85c70b82030424d8879110221ec3d487ff108a10041f184e52462184401a91bf0be608dc13d8efd29b63c02969d11908a2211a7d6c5c70b863eb294fc61f1ca548d674b94db1d3948c673e8e5b1e4239c290cc4e502190c7635c831ca41313d499351e589b244a28dfc4d907c64f0c894c5c30b8a1adc25751198c3e444671c841b1ca543de45c93651d2142561078e609fdf018403388068803171c2e28400904320841f04fe584fa3d427d6c05b08553e8e0c9859c9ee3170c2e280e90961368e43d84989b3706e422b487d90fa1fe2423c5c70b82211a5cec2d928ad18c6020863124952ca61108b9c891f18bc5948da3091e366a78ec5a1293135de383879e867b1bdc3cc833d048a0c226a5c6871aed28361009572907701c4a9d4813894202c4939880f80a620ea3f7c6670cc6183a3d7c69d0bc6079c23f408b811648f22f7d129059a0afc84a4425801e548a157d23104d1088e10c85c905d61a7c95392dd29520d5c8df880f22321acc24e84a30bde3f94111826b1afa0d841b69033084a1ebc76e923921ea103c14885dd048a0abc3f6830703da204c3f792910a52283487b8bdd8c0a17dc3484a0da522143425388d781b6352c5c34813aaca49640e147ef8fde2034369809d0c3600a491a958b057e3f6c1ed8fdb266a105c7ee47af8d3e446435985dd0f034b7434f91190d66128c1fb8425254e088c6be836d20660d84135849d1fca17bc8df880f073a0d5ca5482eb01b6235c91a8f1d076a1a1c34582dd060a0c1c12b883b014a07b43f783d107ce13ac30784d10a5215a435a87af141a1e847bc881300fa2f745ab878117c1204e5678b1716222c3c55f81fb0b8e0edc0b8880b026a204a78ed235054a4f245068f79178728445788081159d284603e807f177d2836904921923c9235e5c38d531a8a2c4c5ec82010f42166403e944724e235349e48d3290c701fc5e144258d3e4464359849d1fca4b741d483b10b920864953877b055e1fb418381ed1af207c41118d7d06da40cc342917d10761dc43cf864b25b64444344875d06c209ac2f784a3090646fc40794a905d6109426885290e261ad48ea87af192e35145898d4717b2353403f85832b5d1ebe3f79259249a48ac94f861b0f5e08da3f7c80d0da6)))) (q (q (ReplayFast.packedGroup 6 0x32429483e708e214bc01180011cae171c2e1848307b63ccc7918447088a39bc79786ab10fe16ec0dd8e9109ba3cac28b8479093521fe29483e70a6216fc76c88790d2228643aa8e910f3e137428c8f2a90f30af417282df1d723ba4338928d21ed211672b852f0f6b14a494846578a3a1e7a2f5cc5108f111c629480230192171c2e185bf090617ac6d48db314ce29a434e84790a3a101c23845eb8a52355c29480232832032424184930d3a14a42e185bf08f211f41e9851d080e2d1449684718f3e07563a887550c1d010634e88068047120c0119499004600042e080411eb60754799844f1ab901063da84710046032472b85bf108a113c2298041272a53842f580672a7e538433b83d50b7e170479584d52252220c4678657153a367c17382e51e2208e475c46579e5613548948883119e1434a678eb904723c4417386568473186c26a875f10ed01061ea85bf1cde493433b88cd001a00440148041087e10f426884eb1cba367c73e861b057a44a45968238908b008c72745eb8a32157c944454f9de23b841768f0288e321fc2e085c51116382c42285c31c2210cc5538de100460f540648e570b7e14f46dd854f07ce43bc1ed84711e5e21e42f5488b908a170c2e085c510fe38442198aa71bc2008c1ea80010192120c6dd854f09262d2c445860f0c823d6c22784531e664e6c740488b943a4ac243fc02310f7120ca4c48798ea21e7a430c483108f084c2f14845804611ce2e385c51b9636ac2e285c10b8e37ec24992ab167d092e7ad84df09c63ccc752803f249d008e01185c70b861714125854f08e6377c6fc8db909263c145a4454f8b8e17142e08de11bf636ec2498f05169511ce01180c90b8e17142cf83e708e6153c6f98dab07b638e22a7c0230496154c2cf80c907ce153c72b85590b4211cc34e85bf0b8a120c23f80b30f3e1ca43a58841092636fc36b8dbc90832d3c36b8b4c8e9736c42498b428a9f000472b85c51eae3d0479984d9082a36c2239c5c51ab1092e01185c30b8a17041258de10a9e377a125c0230b8e17142e0824b0ab2153c6fd8473000217042e28dbb09262d2c2df84831ca64a249b687290a89153e2ad8559004616fc2ef854f08e611c43a594bb03ed1d2e2df8fc08a9f16fc800424b8046170c2e28db909262d2433b85c50b86171c6fc84730b823844959886680470f5400080c90b8616fc2e084830cee008c125874b087210fc006801f00d6493479988210d3a11fc2a785df1b82379c2498b5104124a243b785b88e97008c362c6770e95092e01186770d8a092c3a5c06f087d1b162e080230bbe170c6bd46498f3211c4293424b8496146c33b85bf03ee01ac773424b804619dc72b85c30b7e092c27f92b30872192426c8dd708a236cc20a854f1ce119262e185bf1cfa153c2288f3b082a36822a7c51f08e607da125ce57004619dc12544578b8e170c2e08e010a5237d2125c5c30b824acc21f806b04963a7473e84e508a2379c2948dd68497186426c9129118e21241258451005e0f92125c6190b7e396c01981f7237e147c20a8e70804719dc00085530ab2156c125854f08ae14a42ef85a10a62168c72983d5019216fc0118e570c320f5406485bf0c921144362884109ca00cc1f184930d3a1e7c29088211cc224b2362c84311061b148f28e9c8d8b21343ff8843110613948948e7d0d220af417288b91d8919261ea80c91cae16fc32484e52516367453d8843082a208444191291e7611c43cf46498b7e3a7426c8a7b0d89115e2a780c90cee092c2ac83d50b7e170422b84ff0b4e1d2c3248841150a1b1641086c4908316fc2288e5b251214744108f05192119261258e570a9e192430c8559006646fc20a8e3d0a3a21023a5c0011ca519262a7824b0ab2154c33b800101923d5c1ea88410b8214744108f3b082a29ba22bce570192000433b824b0ab2154c32484e509b23a747ab83d50b7e170422b8e7d08a22a144224457837600dc2de868d08ad19262a78e570192000433b824b0aa60f542df85c11bb22a7422886491d023d5c8948d9f111a0af417287ff2a563b32324c3d50cee156406485c1153a20842df92888a9f395c06480010cee092c2ac83d50b7e10f495d854f003e11444228e8080471a743cf88210022008c092424b8496134406483e71c71092e2ad85590cee0f5400080c90b8e16fc2e0824b0c9213ec799874b1526211641092888e9703241ea8677000215642ad824b0c9213ec79985c10e9629bc41088418b7e1b123a5c24b0e961ed2410c63f0e12183a3dac5c11ab91d2e24985590ab6092c32484fb00023ccc33b83d501921a742df85c11dbe1e7c384851d0c1e3c1449a46498b8e16fc2e08df70c921c14362c69d0f3d19262e08dd90b8e37dc2a38db50282124c84a8b46849715642a986770002032472b85bf0a5214c429783e71e663cac76f91290cda223413587b51e660f542df878525123bdc38487110a3a183c9998a431e3e2a844ac8ee9049623a22a7c5c70b82373c29485a10a5e37246e986d71ba1126e70186d71c09123e599848e8933211c75c442b91521672000c1d500010f7e33a86770acd08de33b860e83ab032447d40019b3638e472b861303aa000472083df08a2113c70d82e500ce10ac24c84e50c26000472082e500ce10ac33b8e4f29b608dc91a8ec51e02) (q (ReplayFast.packedGroup 6 0x27861d883c492e313440938ce092b318ac14b44bf830212fc2b448c18c36554a0e8c2090389034e0748e1f0bd22302066c0cd03a2034a4aac3b9026a1fa24a9c4a50d6524b618680a7019d039624a80e491d30ec41e0426f84de3fa2263c555098d236625d8d48919f27b461f48c9a1ea19b2422c8451aad21fe8d290a908a246ca07fc0ff28e521ee4aa8953004d21e643c93bd229d21e622384512285214e33b843e908349840fb47d78c0e17e434847ab8f26149a043c41b08a2021a283c6151725021e28380868f4f1274a0942518f5609423c7c01d001a048a3bcc72f27411d2e34b8b64839f1e9432d835b048e4c2499288d9039e55c2373ce2920be065484d46e197ea37742c88dd88443088402c87a68d7f17342e7854e8d4f186c464887687ff1e8c1ff44b581d2137435b84b48caf088c25242a190a60a82324cd3f017a203a2f5c59103fe4ec22dfc0a71aa112de0f283c688ef1b9c370860e88e71a9c3cf4457a68e1aca011c1ff2755000624185c50f0a07740e981d90b86171c3c5878f00021b44011847708e637e422b85310a5e2ea470184b7180250f41ab94990fae4b7c3bc8e04896f171c23980230b8611dc2e28df90a5e14a40008483096d153e320840a896f4f64377447388e6120ca4c847688e711dc01180010b8e17142cf94d908e614bc39791111b5511ce23b85a10b3e29a20c2c18508e5126e6be866c88ef008c1254475a84a1d8a238c6270dd508de446847e804700044b882370e9611dc01180010b82120c238847509fa2a744968bc910fe10cc307870d1542279a23ac3d707aa0f4c2f54471846e11dc01180010b86170427e8e0c846f170c2e084771af61d2c24182370936145c42042378e9611dc11b81ed08ea2a843c985190ad508de219874b08ee00042e0848313ce12dc35f874d046e08a411385f9150a11c455a930713fe1a44986898d0b32153a11bc237000112de2df80010e96192424189e708ee008c2e08237096e2a72324c6c10ad607ac4ac44b78e9616fc24184b70ad607ac32486568e9721e423bc00110f613f423b80230b8a120c3a58b430166085c06f474b8b8a008c23b8dd501821d2a23bc87b000213f443d80010bbe14bc5b383c4804711dc2418023119e1c5426888e90bc6084c2a148e994f61dd400047d7821229bc3eb839d06ae4b7a1cbc1870eb20e5a467c02310f111de011847710f12186a0e94a488ef008c26880010b7e120c46784770a86218434e92cf0d7a18842d086ea919f008c2e185c51c2611de2418a810001008e2e189e101662a9c23b88cf0a5e008c6e148cf8b8617045a888cf1b8111de2e085c3154e11dc6e08aa713c211dc2e185c111d111de268800129b211dc5538a431c72105471e447793c2079c24185e30e2a134400085bf08ee1af4a7b4aa793c2079c268800109062a9c29785e30b421bba553c9e10d3a2a8428c869d13c22a8438287930b7e000435e81ed09a253dc2b54aa1816607c42df84830f3e2a841e9840700021704238862703a92a86293855f08f127864f08a7b0e9a16fc241869d0caf195c23f4a7b8906000453d8a818e5e4b3a53dc69d09a200042df86270d7a1baa537c597283a35aa534c6ef0001290e2e18d4c93c3000426894d90b8627846a64a198c421baa4f3c6a5080e11fa4f0c4d113c2279c0008a192996394a50cc41b1c71279e2e185c10a5e35ea4f0c00112e316fc34e86bc92b3192435e423787aa189c11b492d8c4e0002239c181004d03261ae9278804737a42498b528003120c01180010b8e170c2e080c91c023704239880711d302cc5a888cf8926379a23dc47908f61e64446c1f10a4d222e0f6856e91031d342b744738d3a11ca43cc5c50b8235d2420c47908f61e54a0b449b8ace15a43ca942888fb061c9f444738002092e2e085c71ad1032600085c70b8235a424180c90046000412585c10d3a201c23c80b307a621fc238ca6f126a124c542424b8b8a170400084830046171c6fd8dbb0496201c0598b4b09263782125c5c50b82171c34e8dfa8003008c2e385c50002092c29a84711be6126c6ea44718432092c29d80010046171c2e28471173e2e6c5d384931d7a2b12238c4830bc6008c00084711db211cc2e385c517ee2fbc5ff84931d7a2b52239c0c9049614d423883e71cae120c76c853b0002008c2e281091ab24d944458e9088e300040118470849700040118e570b8e171412584710b42167c239847d1be6126e75e874a88fb11f472b86d7093511f62e385c51bfa36f434e849308fa2d3224dce570b8e17146df8dff09261a7423e884088e7378c6f286d71ba911c62e185c51b72377c2e285c30b8e37e42498ebd1691092e00085c30b8a092c6dc8ddf09264aac5a4424b8046120c5d28473000311c429885290046032424183e709364f6443c80010d56092c2d08caf1af1092e2e385c30b7e2a0c6e68a8108f2147420392d4800314c423880c90a520f9c24d848327b221e40008e570b86092c79985a109b236847ab8415110121e601180011cae222c79986ab10f1222e22784d908a2110c2728f4b1cea3a5c4f38f4690f3008c0008e570b7e3ccc7918447088a39bc797876f10f23b7c3cf86531a2a1c249af449b88e214bc72b849b108b21149148df090ff11e44038517080e07b40ea856e908b1b5c6b0449b908a) (ReplayFast.packedGroup 6 0x28827f2cecd003617fc7088d7d04ce4bec795d22f1e3f0b6c95148f191e208b2766cd15254523c691783a90042181463888f09a7716845bc483d907a08b24adc609004a253e1968d3a907b4df40108605107a0e9c478c2b9260d20f610483c4845b08b478f89768ee70d1c13342838416522a116c283122e1dcc5ee82a5045a20f45038609004a0cbc35483d307ae51cc60c88e703fa286c5058a25133a036c2e380a9076e05c409b835f285520f61168bdd054a245c3548a3b141604d41dc81fd0ae205c41d08a1b0b8e02a43d987dd294a285a116c9170d5208b40548a1a845b2f7448b8571045a252c7088a06845b1aa441e82a5045a05c4505483d8b8217142e38a9512ae14c4547422d854a08b44a582a3141628ec47880db0fd31e84766422d87720ccc15281fd0c12006c2fb86050bfe0f4c1eb883d0fd204bc09c8f2b04ce3f94837894f12b608b429382990f320c12837c01b066617fc13382a30bee004c12085ff0cda216a7f2c5f70bfe004c4db89630546090433688c29e5735f44a54a4d87aa0f5c0b9817113ba11f44e34a4987aa0f5c526847d14d91dce141868d0ee5216e461899c8ee7062c3b94803a78e216a3b9c0210c0a1dcc1e383c103ce0ea415c93788ee7182401280210c0a1dcc60c832d1df20ae49bc877b28051dce010860507aa0f5c40183c507521dcc15c8f2b11164de2401c69f03ce07a440192730f3e0d1c997496183fa2a5452c8961153e171c05483b702e2292495a940694930f4c1eb8135026e2924a398aa89f2b0ec496e4a8d88462a327abc91b28e624c2141c9171e3e0a0a7a3cedd0d213cee10583b307853c7e76e92db17b90a0e010801301360a0a4d7c9af0af226ca778ca071436252c05489549d5326e4a1a4803804218143ca874f05720c1a141cef1142e0a0c5bc801b0bfe1a3478f8f2b07523be41e083c510063aa2795c0250036008430285ff22fa0ae40c4826726f2079c0fa81f1078e0d1c1804f1f8d1a0084302874f0ee20ae478483c496f30f541eb954a850717dc3028691054a1a7c1118b79073a0a0c4bb4b798d3e0a94304801b0c0a17fc1e283c103c6079c0f4943524e61d6c94b428383fa1aa478c828314ba29648128b7914aa05aca1a4f19892a122454a42838d520a0c54a8a99106b1d046d8428382e201f40fe83d516f22adc2cc819f0e82432c3ee8423106a2abc141943496f301f40fe8b789de33bc460c86a90c1200942fb80210c0a1a441968ef9057245f49bc81e7078e0a2432b938c9423285c4bb8a2f144e036c50884269e13079c9bc4ef18d1a3c2416e8609004a17dc1e8801307ae088c6be93790246079ca4586ed0a1a49bc82c8ef114753c2696e80250c1217dc1e8801307aa0f5c1e283c103c6079c0f4836d286a499c376850d24de473c3dd9059032e3bc45f44ef9875226e498d4ef192ee16445174eed87a20f4c1ea90c1216a1ac420b90cc833f01f40cf4ee18b463a42766c3a110151aa635483d307aa02f42404ec589ba440a760c3d307aa1a742404e6987a20f5c25491f907b62a1a4bec69d08f1135e3c987f08427288401283d100263a0c10989870a62049476084d7205a136c7cb44d789ae134c7c6421392fa4aac01083d100260f4c1ea8e690426178c24e897f0136260c1ed83f32166478c22691de9cd325f4012801307aa0f5c0928ec10952262c2b3874d132625fc2c98e689d830f441eb8f9520a213848154ebd8e5e532a748c17d28693a0e10683c49cd30f6c7344e6d8b2615ec5594e6987a240b2730d405146a0bd2470c02100262384346809c9cbb02f492e4e5b86ca0f02473c3650e0e0d440f292b885ef1cfc17b87a10dae227c47348338406359c4198d6c9c5348eca194e1f9aa20f12709c649060d38461088363078d0f7610383dc9c0b165c5fd4e038f3e157c6fa4e018ede1e7a6ffc3a109cd37f610a92b89bf31194a9f4df5a3aa13326f4d4bd07164b8a6f1cde30d65379623687d89bc719049a94dd589a2151a6e8c37326ed370e3b890f49b7f0d8c9a241cf8dfa073a011c1710b1e0e7c04080229b7b47dc88784db243936e625186b2883b196c20e40dd8166128406e4db18b2207fc42b4da38aaa1d6a5c9c26d172531ce2c6858718e5367e2af850c9b370e341c282e89b2b19cc33a879e9af304d41ae946e9ad716246324b6796ce0f125ffc61d17fd35a63398679277532bea198a1f195d3546962879e8dff1bfc09b929b27c532be9328304886f02dc21b4c01875e4c2a5ffc03529560f8a5fbd43324c92fbe3828bd18e220dca5d4c3b126c52d2e33c8b4a974f031ca764ba585ba515a5c9c27520f92d9e0f3830896cb12246344b53816602b421e4089805e185431b808896a300643594b4f8d3e0172043c615018e021a5a6c7990d652d2e3f682b500d20c2221bc437100d0f3e30e83ce969304dc94d94a088271a742094b4581620c225a1c0b30d3a12844034b3f8cf20b7c4444b338e22573a596c7570735218e4318af6887710fc21d953c95ab19fc2ac843e958b11944074aa78cce43ba21dc83b05aa10ea550c5591d6d156e2ad81a90b692a06133931300960c1a53dd52d08ca4934005800d29ce103a128c2ed04a129a61b583be833f05c41d0819e88131a74204847e9487137c7a445538aa63c2a4ffc5cd2491279e2fe85f50cd9))) (q (ReplayFast.packedGroup 6 0x36c0518aaf09ae1a344ee44d795061e94011898b210224cc0e7c721045a27f2051c0db09ae1e9434680a32102285c4df802312ed028e26b80db02ee1e9411685b1112a00843468013013a1d143de80a30c1a073a3dec1770c1217dc1e983d7246e35f42da83c50de207943be87ab0a811d161ce83b31422245a0e7c0250036008400989cd137624345de8997092a270c0e789c88c1b4d6401083750c0a0aec1e983d70c1a27dc53f89a7053651cc3a28a3e8c1b4d6401083750c0a0aec3de89f1121e266437e860d13e91ef614d872112123d5c3a2c24722ca2f5c67d4721892a0814675807f116a1f0c49645b18d1a29f44ea802325b6261226bc177150e2a7c2bd83750c1217dc01086050bfe0f5411682bb1402135c4788a95084621c43de893718e242044e985b50536461226bc22d140200841ba860505762a1c2bd86090bee0f442ff801307aa120c4388a9516863b0449b81e714e227841ed89d3013a01fc3a24487890e3b3224dc3d307ae1bec37e91ce88f7135c1ea83d70ade54dc2b3445d8a6204921e1c4d921a90efe1e883d50af6108c1ed91ea83a340b481c841720ad05de06d81771c2211720bbc177078628bc22e852d14d607441ea8497091624c45a18a8e83a305dc22e852d148a29ac1e18a2f07a20f4c24d8e9f03a21aa44fd81cf1afa26b20e8c3c3094a11742968177151e0efc1e18a2f0f4a083c5128aa514fe15d42e988af10de227c6c0889d13f6294c058869f271e074468a80d888bb0efc0bb83c3145e0f4c1eb845d28e611ec4a584830f4a51a4390891b094a3b042d88a3f014a560c03f89e113851c86512848328d2291ca5a88af10de0f545a18a41147e360411689f08c1b196c1ad8cb088f70efc1e9845d07aa0f5c23d9473078628bc3d28a251596183432888e1296a22cc46e872091c31e94012801b0042004c4af895710f615d42e988af10de36048df4721ab2e291c5208a3f084640fa306c3c307a611741ea83d708f62b2ca398a2f07a23a7c4a89469147916c630685f707a60f540f281e7132a1202288c203287111762a283c382ee0efc51283d107aa16ac2948aa514d622fc41e8931151e123453f8423208640fc813858308aa261c4708eec83a316c41d681d082ef1c8429b8a2f078605dc22e84970922249a22ec7a502ee1444a4888b50f8611741028a1700fe24b487b45118786245a22ec3c308ba272c486445d877e1c8422e877b26c511763d2817707860efc3908537144a008400989cb13ba273422e857513a21aa476089bb014a07b41dd809d07a60f5c9e6896b00fa293447990d70a22430a4e5c68d077d05de1e18721077e35e44918ceb116a1f0c1028a2514da14dc010801307aa29845d489cb013a01fc49689f50d5212940bb8a649af3248c24a8a6087870f0c3908537145d0f0e3d28721041e1bec1df8a25045a31c41e18a3725b6289c4bb8a0b13de43043a143c38c12009430283a908b20f0c1b1832c94970f4c1ea915c8e431c844a5495d8f4a257251bc3b7077627ca512c5a516f11c86a9083bf14261c846d7883d14351c8645f891683a30084009874f02f61df4282868d0392074404e43bf877e28ea213c3d307ae1bec52543bf81b635e487b8a130a6e28bc7f287a1077e109c4bb8f19142e124420f88b311ba1c8432d836b1339109e7f287a10b2207fc9ce88b311ba1c8432d8d7d13390efe2968a250b8a14dc51791e51fca1e8488183d507ae0d5c78c89770b2207fc9ce88af117a430448b8a37142e282c03e847d077e109c5134f198a5a28942e28a1323ca440c1e983d5040e047478c8a27142e124420f88af10de22f46c08693143628c42404d79a3ca036c7f287a117ba18242fb86ed07a60f5c4a5822d13de48046bc835d105a281a900c94b220600941e8801307ae14a451285c5026e3b7409189770a1a07ec41e859f1436289c0b991de9af3252c06d8a2f1af215128f2c3d507ae1d048f24d798b823f943d0910307a60f541eb9473140e284c09a8f55122e35e486088bd295e479639f8a0b08fa289a860c3d30d2e3c1450d4d798f9e35e27f2c3d307ae1bec37e90c0959b28bc4bb8acd1fc9478e1af80da893717dc2ff849a88bb0f4c1ea845d08460fcc25292009e33169c74847bd890623c478c40cb8f7a032a6d7c2011b5e56c27abc3d307ae3d5a525c6fd149527c61e983d713e251cc4fd51df8d2e546a8e7caa528e6291a3b0c761116146fe1168946a3673a641da515d81661202894c7410e7e295288cc26d1f891f8e1f987e2a2230f4c782893700fa2a1a887c61d1e99440e1dd90f7845a27ba866c1ef0f3d4306503947314492f9e30e9584869f1c1c1a743bf873a0efa10ec21d005a016c5f350958c3a4b5a18bc7a3062d3b8e01280131dc520163d18804a0df0c3c11689f4955726b41f989a89497292ca398aaa959b120c4788acc9fcb28ec1ce81fb07aa0f5c7f2847d204a289a7f2ca0b0f460e740fd85d5116223444054f1f87720eec4f84ecd8aea21c2440c3d507ae2202478c3d307aa25f241ec3d307aa1a7424e8478845b08b441e88f1042a0f147668215003617fc7f2948b2572099c78f92fa9fcb036c1ce86090bee1bb400980251fca048c76682a507a20f5c4bb8a3b1416252c3a087a102e207ec837850d254601d42b89270a0df07ec51d926f14de) (q (ReplayFast.packedGroup 6 0x1a34a7b842313160efc4ee449b8b5e135a23dc83d0b5e260c0ba81770c121a34a7b89d1077f02042ee83c2875b29542118a5084274aac0e7817502ee009401083d10026084c04d86fb075a1ddc095842709b23b121d6c74f0c1a1df2109c3ad1d05073e0ba80a302ee15c42bd859505ee084c5bc8a55075a262a052c17502ee0294067c5710b7e2de417b40a582ea028c1ea83d7014a152423e8a59019e073c178c3db1491073e1eb80a31dca036c3d285d3116221a434683d707aa11f44bd89c70102116a067c3d7014a05dc1e9847a814b05d405180db02ee18242fb83d1039e02945578a49077e0f6c37585b315ca2aca052c1cf0d5205d40518177004218140528a5914e20f6c06782f10b6a4c4434682b685e329c41e98f0500420f4400983d71cd22aa4a39895b131e026c88895ac819f05d406d81770c1217dc1e886eb0b662b9455b40a58b86073c76081ed014a0f4c78286a902ea028c06d81770c12006c2fb80210c0a17fc00983d70f4a174c45788b50f860efc37585b30fe214f437b879328e609a478f8bdd05e201d404d849b14ba44a448f82bb13e61b5c45e8205019e0bbc8c4449b8c1200941d5957885e3170c35483d107aa1bec2a688bd05e6109c36b84d914060bc48b64427a3fa112c86e43bf9d8207b41e986a902ee182401280210c0a0f5c1df874f0d1a0adc1cd869306590efe1e98f050d52028c06d891f13e61c8434689c6839f1d0c50d871d014605dc30485f7084629541df871b039e1d3c1d48426839f036c24d87a50ba622cc46e817502ee18242fb83d70dd62acc36b8e07244a0d5c9bb81ce8e37028c52a81770c12009438d85b4839f036c49981cf13ba028c52a817502ee18242fb802107a2004c3a3898b013601f485d868d09b21bac82c4747840e0eac1e24743955e108c54a471d82ee151a38dc94f0b6511d622591f687870f441eb83c285ef11d42c982f713251bee1e883d507ae48448fc844b21ad1a4ea39853c8c1b05dc30485f70de116fe2c3857b155d11868fd90bd089a47b2213c6f10ef9068620c85bc8147028c0d08977083317dc3028f46877f0f4c1eb947302ee14f217bc5711d2239b20f0c5c723bd06860c586090bee05dc05186eb01b600941e8801307ae11d420c85bb077e1d041d081a1150629f40f08eeb05ee04942988a7e83430efc1d087410146062c0bb84190b7611d430485f70dd6036c010801303422a6c21384610b7e1bec04d45bf87aa432c41e8a8c88c301f4955892e884f0efc1d080db0f4205dc54f81ff181906863d083d107aa0f5c36b9217244a47f43b1844b09b6068447743bf8146062c0bb84190b7611d41db80db07a60f542138a8b15661d1c1df8ab70f4a25743a188af0d26227c44e8a991496120423081e71d1d0efe0bb8aa3031600941e88013077e04944b1959d14e50efe0bb8aa3156614c41df8a72883310643a0860c88eb11d42cc8595154511d6545859714f910662df83d507ae10643c9856f0ace078c2b8871b08e910662df8419286a11d42b882170e373a3c30686fb81b61e84051817721d249bc1ab876311da23747f2871c8c1b028c51d4475831618242fb817701461bac06d802107a2004c1e983d5013611d441e860d125e24f449586d70bba431498a844b08a2483a306c83d0bba01f42b881710c1217dc0bb80a30dd6036c2ef8e8f294a1f94477860d0fd22a8a306c3d507a20f4c1eb8d1d1532122486290d109b242da23ac57102e218242fb817701461bac06d8025003600841e8801307a60f5c5458a7d124e1e841d086d70ec607f44768a6f08ea067446e887b020614c425d8a7f0bba031c37d91f7240a298420b871a883316fc05183d307ae078c0f585270832178c2fb86050d221ac43de818b0f023aa46be82e30c19106601080130316216c04d83d307ae07ac29385bf0b9618242fb817701461bac1e885710aba1e7c34985dd0fce4a24937841910fe2d3c491906f1349216e0f685bf014617dc3028691182e219a3f3c0a301b605dc5458a7d14fe1e8436b85c5122918369ac885a8b7f028c0bb83d307ae11ea230c1710146036c0bb81e108c22a7c55b89370b2a1e8436b886088c305c43d281ff01ca303449e41e181b605dc5438a8b14fa07fc0f040a381460f5c77284d708c2028c965888088c3028c1eb8ee512ee285c2df817707ae028c772817516f215c444081ed02d634ec1ba80db07a60f542308541090251cc30685c10f4a07fc9a088bb1de2245a306c93700fa25822dfc0a31a76036c2df87a5145d16fe0518d3b145e008c5d489be8b6327bc5038247133905d60bb8a208147028c51385b102ea16fc306817714fa15fc1e983d714c21f9c2988a7f09520fcc2ee92068fcf29f40c5802500360084009887b024a0424689460d82ea183405147bd82ee150a3a2c13506ba5084450460d92fe0ecc74145bf82ea028c41e8a7682eb00841ba80250c1a062c0c48a270b0616c424181750b86028c2e483b7003620f42518223043202fc4f081f7025e16fc44e8871114a243c4dd87e7073e52922dfc92b13f227440fe807d061a16fa306ca2702ee18342bd8a208c1b16c42418a27014608b496d896f10e220f44c143bf87a20f5c1ed83bf23f212a441e8a8e8b63028ca4c80a30ef64b721e1d0b70786434226bc02100260284638809a8147) (ReplayFast.packedGroup 6 0x3ae07592db08f626f4115822901d64d342bd8653093517fe3288a0c8bef17fc2c885f68bff26242bb898c8bef161455645b180023c5a2bfc22b044e16c2075d22f147248dc0758973137a0e8c2bf45d386da0f022dfc20b10d916c61b2834e8b5f08ac1138dbe81d73b74075457f857a007c00892370132126a2bdc9bd14120e7c4b9454d844a089c46144f783ce0f1a1bdd4b5116620bc45d88af0b820ee437e8d6d12aa28241bd88bc89af463c1bb917a896f089c114927c84e309c47b044a98452089c93e89ea89370894114849b095241c4161912089530afc166908c89370894114912c89171d343be447b844a08a49178c9105d111d66b688391e59118e4dc8392851f061c147445d841a16b40e1442787e621bc44984630f1a5052211c517031d1066019861925ed02ce05994d287af1c943cf43d58d5a1af21e9c61d0c2a44e21e8c7350d650f0e1e18d252356110c8d043c3a34e46bc224919c86df004c3a987570fdd0cd65b790070d764152178c6e7232d0a3e11582290eb20e6a121c1ff0b1e125403e8cc681d73244075422d8ade15a43a685bc81a7064406940cf82961c44a8e40a3a032105c81040258c320f8a00dc36f1e75004e00980a306da08b405180130cd6009400d85ff04d20a52010c36d0cd60a3a009ca130036033c01285ff04ce008400980a28043090c01083d107a6402c80684170d62405a121c02101460f441e98e9f0e6a402c19a900c819f006c01285ff04ce267c0678909134a090c241848d11e226a2121c9a50042028c1788941026a429c10087d31166090c4d9852f107a26b455586fe848700842e88cc50baa26dc2b892db16f226bc4b340cfa6aa26641e98f051352028c1e889a5019e128c74f87350485033e4d283c3128204d41e98f05135202ac34b85c70772008405189b328de080c245888f198a1f3c3e989ad136e1ecc459852b210205ac2ea89ab1102033a1e1c3d31e0a26a434b80a30a6614ec4d6888f13650efe34b888e802717dc00987350482230a1d6c36f26ed0096051836500490cee16d92c4848700841e983d5201a403c22f901082eb403420b9016804b028c383801302ea00943358242804b0f041d2802482eb028c1168174866b10548084175a6b212dc0ba42438e6e090c14b42f78d622032010c0a3054608b417b93590042251c4a080a3066a00841ab83c71f760794123817512990bde051833505ee0f441e9866b10190cd60108357014618242fb86050bfe08b49bb82a30782240c4a3830f061a25044a2866b074a0a5401291da85ef00844a882f18546028a109c66b0e6d0086010835726ed073e01a927482ef01ec14d9088814b09bc7dd4021804208b49ac801306ae028c2fb83c703ca05d42d882411f3a3eec13c899c804308b401080a5004b028c3048025065e239a010c91713de08040528a07026a006c2ff8269004a182419880210c0a0aec51b835702ee073c98583af14160a6c4df41cf814e0d5c0e78a0b12ee4a9c4748171145e0cec51d41cf8042004c04c81cf12f6271c03d8f63066a3da20e7c0a3004a006c01083d100260f4c14d89c912d605c40e78fc51f86105c3358fce839f029c1e883d305da0cd47ff8ffd1c62105427b41779faa0cd47dc40a586ae02941e041758e0e0d4a052c3d707aa11f41ab80a502ea05da0d0c7a3273905de4bb91631476289c10c8585159905d61d3930a819f033c2b9858b1315033e4c7857f155d02961d483c08147285c05183d507ae029424188f1019e152423e8a51090a2922067c0cf02ee05d405286090bee1bac17b81a1039e10642dd41cf890600841e8801307aa4c141df92ab2826110c04d90ba819f029424188f1019e2b2a095c45105e1033e06780a502ea05dc30483d507ae073c095845104264324a7b82f189b2433a109c49b019d04ae1ea83d1039e0f5c8f480a509064f64067817502ee1824012801329ee47bc26e812b21f9073e052848327b234ec06788f102ea05dc304802507a2004c1e983d70886111c24d90b3217253dc22f90bf15221374254906108ba2a3a067c0cf014a120c01083d100260f5498281a127b24aac04d90cb088642ea0d0c0a5090623c456540cf82ea15c42c3857b039e2de455740a582ea05dc10980cf042602940ba81770c1217dc17886eb03420efa178c0a502ea05dc30480250bee0f441ea83d70de20efc17891e923de137487e922d1dc61a3485a91c9078626fa178c68d02ea02942fb860902ee1bc41df82f107b60eb21e1c3d107aa0b3c8cd42f1857a0f541eb83c32426139488582f121921dec8d482cf23a50f0e15e83d509b2136c88682f1219e1dec8d682cf23ad0efe1e883d507ae47ac90884d9242d0eb6012801b0042004c4e442f183763452109c0a502ea05dc30485f7039e0bc4378821285e30f441ea83d705e217748f584d924210bc61e883d507ae479c26c920a84270f5490785dd242d02960ba80a301b605dc30485f700420f4400983d507ae02940e782130a9211f469d8ee10dd6297436b83bf0136128c17891f6842702940e7883d02ea036c0bb86090bee084c37583ad0dae0efc2fb80210c0a004c34882e707864aac741809a87870f441eb85bb0bba06ec6de43bf87a2109c2ee847507850eb655984231531084e05180a5107a0eb40ba81770c12084c2d7849b08f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x154400d85c90b9a14f41bdc37b063915e6a408df086f715c40f481ef023a07141d9837a8aa315442c485731bd515466ee85771bad144609b851087f70fec5d044b389362ff42bb8bf8893715e42c88dea86f70bd42e485cb06eb02646b0431d85ea17242e5956285eb0c742e785cb05ea10e4721431d889211342228e3b0b92173cab28f891cf500860108d8285eb1e7417a8375088a11342248f29063a39ea1bac67705ea3d142298e77089e3c943ce831da72a1aca17ac6770bf6180c303886f05ea154479c831d0b9a172c2e7858d0aea371470a43398016543a18ec6b10bf6181c301886f114a19dc17a86791dde3bfc18e8e550be617242e5939b1e4a105c6e085811b8d0c762b885c903d207bc2e58e77038e0b0c0818193038630245e542f5889a38742f9939b089238ea16dc7030e02229214ec3e907ce002c94a40cb8402032a124c5591b3d091e34584570cca2292117c5a11a5d086e3d18f54839b0b6c0da926c833f03a426d84b281332c146ae85811af500865168be4803f181c2fc801f0d22007c51c8913004208ac112822701322814599857f0b5e288c06d89490f4217fc4614099922603ac1d78973074a282400f8a3901321f740cf8a14813303ac1d28a090042089c2548913061e091c76883af12e605c40fe80a704d60eec3d9813512920a8c3f3401f803e03ac1d98972803f240c01084a912260c3c47f818b01d608ac112801f0436089c1148011013226f4a28807b02ee1ddc11790892106425c854829d048e092435c882b06390086489802101d6007c114801105ea07344de8a3907520ecc3028973013201ec84441cd8042073217ac4a9061a26f40e6c68d147100864cd84a905ea244c18689bd0952244c186828f0eba07340758973074a00845048483093a0ce451542f585ea244a010c1cd044a089c34e80211afa1acc328828d01b625241b087a10192281217aca1505ea124c50742f59fe60bd43ae87d685eb0734489849d0952029c0758a2b142a513c1d78972851f03ac1d789bc839b073414782f514ea124c53142f58912123452f419f83fa16640cf428f9252073449284851241073617a81cd01d60e9450441cd92260bd40e688f901d612a41ba89df14ae263403d828f075207f44968aad156a1efc0b985f7258643e21bac1cd12260bd4075839d040a0dd44bc828f07522624812899086eb0814254837506f60c3403d892d0f8622d4787849b149e1814730449b81d60a3c1d48ab086f7271414789da86eb26f410280eb073a12a403d880312590bd60e688f912e628ac48982f50d1a0ce66c28a3885eb073447c8225003e08a4008809905ea1e0419c890b120e20e219cc4a9077608ac1128227014e0c344b489cf13be07f40b885c7004235f44f189430f4a52d43ed849a85eb0ce40e688f901d60e742548905125224d448581ff02e20a6c17a881d103622dc41b93f50efe176a19cc1cd11f212a419c8a9313be263414d81fd00f60bd451a892c8673007c0e6801101320dd4254833912e618144de807b1cc10ce62548229130205dc4e741cd91f203ac254837b075e0e9c1d981cd1276279452d8a97156a0a6c730807f1511073607583a7075e0dec47c81cd145603ac1d383af14120814075839d0e820ce495b8a74867312a419c881d0af60bd219cc7a306710736075839d095224a449a890b123a1e8c3a0829b05ea207440d88b7106e4fd40e685da86f723e407584a9044a089c10583af074e0ecc3c08d7d078e00841b089bd061a24a449d8935120224e448c80ab0d2e1e8c101837a92070ec407548f991f2240cae280ea9207240c483c225044e1ac4148490381d6240c1d887809207266c112822711861ac47f948f991f2240c51c47e78fce1532481c91312e6324450a859900fa3dd42ee8f7891f303ac1d780eb07661f5a44dc627113501460288b4091ef161476548f380e21a0c15b48f18176009a477d46101b1069633b86290c824934005800d082210fc41081d52511018e03181a491db1e6439b40cb815204dc21380ca91c31a0430746458c8a3f0220ec7a504061072009c013286d23760098aa688ef004c23b41d580260752410c01310410616009818488af004c22b41138026044a460c0131d6522f600990ea9177004c8774179802605e23f7c0130fdd22960098d4a811f004c047489d80262f2244ac01311f1223e0098ebe854f004c15348818026527243fc0132149045e00981168d47004c351487b802640d2437c01326bd21b6009934690cf004c5f5409180260242430c01325a9216e00992c08287004c0a1413b802604ea41ec01311ed05260098148804f004c013460f8026183a41cc839057e424a41cd127058641e2402c0310d7249d23f4c7950d651f9e2fc86010cd91aee0ff86ba8fcb07fc402426f84da09ba265c44b09951aa625c86a8898f1b242634409817610223dec02d11811ebe30c8a428a0f1874283478d8a025362262c49d0f5d06060c084c48f03241c254433b80ca0cea21bc6a1086d1d8e0008e9a8eaf00047934747800239123a1c0011cf11c760008f428e37004c17584a926b51bee1dc937e8dcf081466346bb8f463032354c5fd22e51a4e2e293708c8f07ec6b3460d8c8e2eaa304c0a51f4118162548a090af70a6c4de449b93ae22ec5998955138111ee84482c520d9) (ReplayFast.packedGroup 6 0x224e01d809c91170d0c3ce42cba45e0b2a43bc5f10bfa115a41cc51f08190b2e41c82cb10ee0b3c7b0487785963e9a430c6b101c121061348290859748bc41c82cd05963db241cc2bd106f48dc04f482b867e538a40dc6ab103520a61278268903b093c307481b81d6199430f82930c1d200e3b8831c900344d485182d123291f9e0ea8566800f00ac3e587b9000d1f760c4819e8fb7186c7a840f781ee067a3dfd13122f20b1c84f479fa7ae01d441c9135058e45ea3cec2f9065911062b2867f08811e6e2b190cc87230e4415c479783aa15b23c0c74d03111dfe8c395c88ecb0dbc0e34755a4864f2440047019982325a37fc829091a125c63446f98892113c26f920e8deb42748ce844723351b36ab280e08c3b206441844e783ce28c2219c20f0162067a1e5c4330eaa222c24043218a5a033a110cffb04f6416a10fc61d2b310636027804b033d011e20a84510c3200bc35c83cb01ce1394945821f0d8e210c42481fb269e063441288cb063e0c8436e81350e821e843b284e711a2088402387ea8d8f139445192eb00491afe69b8e131a7d17662ec86bf2226137c88046bf89a6135488245d98bb24452322c215245e4ddc05893550c8a067ca3c86bd8be217ec12786978ee21a42322d307245e18e61c3806d0fd9181e1a383450b5e1816036819e8bff1c1cae045eb8e820e842f541c1841605ec1d381c080a3239c1e482f911c1006e00d80508bf3006c32241a5803606921eac01b07a90f5e00d83d68bef006c95045db80364faa2e7c01b1b29173600d8e028b97006c6fa45c9803638022d7c01b1aa115ee00d8e1e8af3006c4204577803649aa0b3c01b02cd11ce00d84728ae7006c8e645518036399a0bcc01b02f113ce00d92448993006c4f444b380364752255c01b0d7910a600d9000855f006c15743c9803635da1bdc01b1d150dc600d8eb4863b006c76f430180364a7217cc01b0d8d0bd600d945c81f3006c07c42938036357a128c01b0601093e00d93208123006c04841f780364b420fac01b10c107ce00d928883d3006c95641c780361e7a0cfc01b03ed05a61ab8ef312e9043e821902708aa3dca071c01b23aa4d7203bcc4f189a309462a8c49090e314a02fc01b00a2103a022cc090965006e02f8045003638ec03b8e1d01c60f3c268837a81c7011417a810e80ef011408782f5003638ec03b805f008a34641e7844b033e5564721401b81c6006c72885c90b9a4fda071c71502d217242e680e30a7d05a602f801b1ca2134427e84fb09d2094472c86b71c95038e38a805f008a043c1ab801b1ca24ca429c86f91c96038c39792511cb238ec0cf86b7049d038e38a805f008a043c1ab879b1caa1cdc07186f5052622b401a8e3a80bf043c1ab801b1ca217242e6816909fa017c29e93290e5e040c0e3837b1c3905a60878357003639442e485cd0f3605a41e484fb2ad61fc429f873724a24ca20b4c01b1ca207d42e481e90b9e05a427f84ab0d7e38fc18e837b2af905a671d80451cb2186c0878357003639440f985c90b9a07a40b48e230a7e15141b884e90e2a392c35b86db11aa1ffc5f382f584f238ba03bc077020615ca0b6c7750e5e4bba03bc10f06ae01da022c0451c4d043e0228e27021e006c72882f5020605b42148e3a82db0bd40878e1d06e205b442687ff2a560b3471742f5821e387471a801b1ca2388c0e381650e6a55d20b6d10f0c72390a087c045003639442e485cb2b02389c71d861d006a0be4711837106f613f42748e591c9603a408787fd0ff61f2c465816d0221043e00d8e5105f2388c1bd84e91c9603a427e8e590d6e560471d8371008a389c01a861d1c6a2f9ca9584c90dba234c3e5810f029e3b4c17a8e548993006c72880451c4e17242e5875d0b7206fc2648e3686f7006c72895811c760be47118371008a389c2e485cb0b6a062c0df8e3706f61ff4a9584c9859638ba1bdc5c90b9a1f2ca98810c86e3006c72884e509b639642798e4a85f3006c7518e5084a301147138e3b049f00d4264416daaa221da071c0451caa05b4071421f8c324d9a022c0452029067e72c8e4b09b238ea03bc1e903e605a402fc5c90b9a154429f40458036394402284fd2ace01162bb80450b92173429f83712695011672c821f0aee0a2c72a8285049e09ac7498e2f00661bd426883d903ea1e741848357003639442e685cf09d2392c074807706f638fc2069361008a00547218b9d00be38aa03bc6b701d2185401983e300ee4ce43668843109a220c3e6819f250a07ec5a4421f85f238ea02fc3cd043e017c12845778f8e2c82264ce3b269e396217cc01b05f2394203bc6f500ee13222b9c01b1ca255847114551803613f4728451189fa16ca256c00b28590fee005826487cb555c220437b882e38ea18ece47082a38ea17ac5c90b9a1cd42a241ef8c2a00cc1f241c597ce18749f3959882db09142568e2682ab16242b98ce680370bd42e48d5d063a006c1ab901480370dec00d82f50ae207a40f785cb0b9e071480183fb040615e40b685771ba6338c6d3815507e6040c0e1807501962cf49bb83650dfe36420b6c1c50b960bd400d83fb200604dc2e78dcd1bd636843d1816c82ab374c101813702aa1f3c4498ce31b4e56d428841c5803615c43cb81e903de0ecc3be81c50a0a55ea1bdd3d30037172c17a837b063a)) (q (ReplayFast.packedGroup 6 0x144c3568827077a0d844bd81c721ea17cc2fa862b0e260a444db89c729c626a400a804b297a18e421f85ef09024a4429484a4935b1a1434481c71296093c4d4886f04d212cc00a80172a7e321a4c9c297078e0a544e0862b03c6082caa289930769269e1708b190bb34b942ec497ba1ea19d4348862b05220abc1c594bd25c125de947818e90ef25ec15f82cd211d1c06259931885c30b8410480b3104e0b041ce82bd10ee038458592cb178249fc2518371015a2e944e487010c6218ac4d38977132e08f492586911236003c33a899f073635f46a989519a9e34cc6a28d4712a22e1a4cfc9ad0f391c0616082e110ee209c380927e90ef0b8410480b3104e0b041ce82bd011a533c04981ab037e4aac43b899f01aa55944ce83a725b643d43eb814300be04ec46189af16c2313c62a8c4d18b22544624499f85c20af496d851290ef0b0417081ab0126209ca67808d04120af41488297044e21dc06a899d0286343c4d990f490ef089c413887712e70d8415742e1933e209c16082e1042a03643e38701815a2e944b942e1933e209c16082bd05c2085405989cf0ee25184ab2894f0e01273e10a80b3104e0b044cf82e1057a518487a9565081e1c064d787008a271acc04585129393253c6e1840e933f267c07084a325960af4160882717822724112862b249600340078ba526ee52346be83610f3a27343b881c7126a21bc3868544939b0ed487a89cb92de0e6a4e4c99f25960af416088270522085484582af21ea1dc44d4499f857a518441382c1299e0a4414b89c70ee2267c41449c7852243d48458268937b34044de874119dd008e3d2802285670acc15a800d0be6492a4e2c295049e27024e1c36d1241270614b82950c5654024c9c3c703ca264c0e38349073526fe00d8410937b33f46798b7f277234024ddc00b293606324dcc18d04c126de413829129c61b4c166898c93671dc4a3889a8933f0b0415e899e935f209c36982bf1e1a248a4d6c34906860a524cfc771133d26ae3c9838506a926a612782ae934f1dec4bb49a5a9de0cb24cfc34706d200640e3499983ce26624cec0d701aa067a4ccc7f30bf60aba413c82705aa1a7c9838952932f248c161898c92e725cc16682c31f3d12a634f82eb09521a143448771132b252c0e349938f260e141a84991860a0c1c0258982931f012c133498d995a3dba4c5c01b081926261d4823b047a0034ab7497f877a181a274c5bd0b7213a423e492d931a071a489c23b047a002c4894827925a0b0415e8679104e1dc41d487ed002a25fa4c3c93f284d209e15e82c10c7224b487a869f0d6619144c383b5104e0e24708821106f650cc32b49878d3e18e410583a7078e1fb45a59479130d209e15e892d0d3e1acc32284830cf21a44315822305820ed41c481c70dee2624188898b07922c8c18882bd013e0b041ce8b15163e2afc5678b0f0b1a1e8c04083591726209a4c5c92d13162636388854493170dcc7794989857a24b4322822305820e7461f8adb18762ebc61887a301ca075c1214987816a067a4c2c69f05d612a445d81c692ff0bac254869f0d1225fc8be4983849e099a4c0c1ff03fa2ba24bfc1c7049e252c13349538446254a497c3b50b721d649f2892e92f7521c8914979a0ea0b0c892492d8d3e24b43598223260e0b54252497783ce07b4a724975818e25ce7b082bf1ec925be33a896d8ea6183a4b3c9ff0e1a183a4b0c59117b523de3d088f6925b0b0415e89610c56259c1d4892d249525aea99850d0a3215124b3c62b2a89258615e82c10d3e18e414882fb052e0ef40cf86b304ae25841d3930f167e4a8c4b3865692c30af434f82c10c720a4417d8297077a067c1b682231afa258449881c692d31a7c17584a90d12228a4b3d4bb24b90fd65608ad1165e2cac59283f51661258e2a185e10a42067a4b0c77107120ed24afc4b30a190de60ea837892bb13b4763495b89b6139486c4957896603e498c4955a0c241a426c906692a31d04101896c929f17e4207494d9f323e3420b8f8e92971c3c385860e92931db40e3494783aa06142b649458cfe071a4a1cd2d296125061c08100927b1c9c0e3493b8ee2245249ccb4b060924de33c860e926b27fc2a24933803a05322bcc19f0a8615e40a680f90a1924c62908544925f071c1cd82f90e2524b600687ec92570c1c31c816692331dc40e349158e5a071a167c62b1ad21a42165c62b0d210b0616582c1057a44da160c91905960af4315924b001a2e74495891512320b2c15e862b249600345ce892b05820b3c7b2491987820b2c15e862b2496003c142869f24fa49cc33c8b4b03da1a4448c83009257533c1654433827610ca494c51d0e25249e28b840a924b350c2a249239fb63f7420b8fe28e931a443a4860e924322ec39b491f810201fc568491d82ba058c0cf40a38146406a48dc5cf0b921a4248cc88b2635245e037953e922b3f641618f6c922717c413347738c961dca487c2f90692173c307490d8b7216f40ea8f5891a708b42da44038806234c8e54143833e050c157490ba45e20da484c7930e6d241e7d78fa908363ed2482c85b13fd1e1e31387869207189c40e86909203081c92d48d38806234a47fc18f0c9a397c4ff886e91f303cc3ce481d8d120f543b4881c91c318a434848d3a3b211248e848ad84f64082451c8bb03e9) (q (ReplayFast.packedGroup 6 0x8540564021808a008215cc6650d561ac430f801f0c1e123c33b88068337066c17082bd1afa0a8c395419b83360ae416082bd05c21cd437642b983360ae41e381e726f227420e6c2f90fdd066e15c819b05c21ac430f82c1057a0df488f83610f3e25d40e694990ef6547c2f78e4d05820b8435894990ef65574332866b0572066c355861f057a246c38985290a3a0b3494841cd83360ae417086b10f3e19ac355861f06e20b0415e85450702180c0e643818cca1aac358861f003e183c31786770b9e147423c437d85c2199433582b903361aac358861f06e2007c95383c703ca079c9bc854507020a1c3cf897506fa183c41082f90ae60d44a71438185c219ac9538545078e078c9cf86650d56187c1b8801f05820af41468381039a183a1c0c7890cd61994355861f0d0a19dc92b890d07010df633b88070c5d0ae6170861f05820af415c84a90c720ef4279806906fa1fb215cc4a90cf20b84355861f06e2007c1e381e503ce49cc321860f05f20ae4185c94b06a10ae625483c704220b8415e82c106e2007c0f392730c86079430f86790c1e0c2c1be82b886170b84939864304461aac1b8801f057a19ac18585730a8912a615e82c105c2187c9ef837d87525512188c94b26ad0c2e35586b10c3e458405e942f12663e4215fc61f0d21073634b89fe83370b84355861f06e20b0415e819b1dae224c5c887d113ae073415f82111c220f1c49580b9223624e41d383f6857f1ac492f916113ae43eca4c830b0d56187c00f831113aa4de493e83c703da07c405c879722361dcc254896f03e6173c15f875a861718fc321830a862319e419d860f13fe257c2a0430b936a11ca15fc95f0ae615020cdc2bd05c20b041b889db0c42187c3e886b121f65264786801f03360afc3208874857f0b8435586b106e20afc23c86ff06220c2c1be8b0c90eb1aac30f93530e6a1ca41e381f50eca21d24edcd7d26d6275e35890fb293219ac6be85472aca1994355861f003e257c30785cf25e625aa4ddc1d513fd26d619d927c839b07341e392b9136a26ec88d49d584160fda3e8c6770fa20fda4e9c1f124d20c224e8c371230d27160369458802716bc0068015003a446c00942b9857245f43219232937b4b8ca328526839b079c00f86670cc61a7c9bc927300a20734005911a936f2f442a249b583ee0cec18249b389c640b24d7c94b06a92686296871312bf12ac4af49978a46071a1c0c3b5070225ac4b640c98f4203224c9c1650519145628a85ae90ef01b415c413b827626720bfc60f02fe2202395c6ed05810cde19b85b886e34ddc15e82e10582187c35583710e5621dc0fb496f92de25b41a1839a86e30b841b882c1130f0af43764965934226d44d886bb12c9200e9a494968ddb187c957866d10061a42310c625258d0dc6310837106d64dda1b8c2c106e206e415e898686e30dc4310c86105c10dc66be83708703188425586ec86e30af4a46801905c20b04332866913264b6c04681bf0356024c9ca92ab0d621f5c3488b090c060dc41c0499385c219a415e948d00324ddc1448b4506c20b044cb84a325562874786877b1325265e16082bd291a00644cb83b52aca269e3bb877b0ee21eea4cbc2e126ee19a415e948d00320a245a2836105820ea43588f0d143a264e49f86530f3a27324bcc06709010afe7d782bf1fbd018e01b80628703151c013886f07020fd4286496d838e07a44b642b192de07cc410871104d20ac4983493392de27fa43bc5cf0d2d0b361668877082a1e7a056d4570c7202b40cf47b58f6a071a494c443219521ae3ac94e8904f173c3ad42cd92f20afc16690908f7725ac0e346f38c4e0f5437943f58956512a186c01512650b86186882705c2461a186c2e1003e209c16082bd07ea1ddc3b886890d0a270c00c81c712961eec18689c48f77495c92682910a27002c414430d85820ef4170801f07ea1a143448771057a1ddc4e18019038e0ea441382b525b6027c289924b00161ed44cb8b13061a33c23dac5f908221c24437451385c2007c1fa86850d120b043b882bd0eee270c00c81c712964b6c1d4877b1afa209c14894e3049e26b443784c512690fd641382c1057a144c35687b506da0af416088270a261ab43da83f507aa512a3dad0f513250fd615e90f5104e0d841fa92570c524934435829087eb0af428986ad0582209c1de836112f6071c87a82e107ea1ed4aa286910c0619dc3898929135e12746b185291366533c3c4924b132e003c94884cd294e269c3dd830d00fe342a4d9c82705820a444d481ab136e4a442f749af85820e9c1b083bd057a144c356848321ea35f41708827073a129424081ed055e0a44a678997137a0c345894929857a43d428986ad0582209c1de836112f6071c3da86910c0624a23dac2c107ea0e9c15e85130d5a209c1de836112f6071c87a8d7d0be617d431582b50e260a444d481ab034e06b44db85ef0f6a25aa1fac2bd058226bcaa28513136635f41b086ad104e0ef44bd81c70d2219dc87a860307ea1c4a4e7c00b1383492c14843f5893a0af416083b505c2027c41385290a3a1464a53899708fa4a441fa87bb061a2f4a4d9c2bd21ea144c35682c1104e0ef41b0897b038e26bc34886030e2635f417084a50d2219dc28e95330a3212041e580bb0b72271c6a0850c935f0af416082e1013e) (ReplayFast.packedGroup 6 0x1a7c37f8217045e22fc9c488190a8603fc1aa46ff84d61914011808513464a0c44c4645934609ac91783fb8dda1aca050c02301421a6c04283fb0946085c07086ff0c3a325a1fdc0a10d5a028434e8023010a2262167c57d19b5028613580a11346204a050c9b512ea09ac87a82cf02d251fc1a390f5042a19140508264859f0b3c1fd823a936b230c1359136934f0e142a849a39bfa25d2050c0af002a002c408818d01b202843e7c17d0f9d261e376922e913322647f9497584d637449bb873512e709ac917864512e61af635e826292e748bc4b7c26b0f8e230a4a8c5550b65209e3a681c68f9f43340bd8826884f04dc0ab84270f9d24ee804902104fa3e9a49ac94b0c9d24ce127826290bb130c42e492b966634fca3941e98bf6180c38981e8916f17e44df485d9a7e525c205467f89d6223a2e6c1c70b9a12cc124867e8afb2174ac940658afa3392011c2bd00ca44dc0114879a3e64c1485d4023804648ba43ac8a326a51f5e1c693de8fa315d42c78bb68adb163445b4331871e03ec1984487849253820c0c0272a7e06021d6c30d033d050e2dc85350b7501de838913f08a64502031c87910ea41ca011c023057a1f5c1d9865300c5008e011821525724ddc3e8806500ee1a14344877b0ee20ea449d898525561a743568cb701be28744618b530ada121a03bc2bd20d6008c9bb821525720eb43e88065033643d44088077076a24ac25186ad0c8a098c46181430a56102c617880d0c520b3448a41438286233409385bd19c230d2495c215271a1acc3f480df01c2287434c87f3127e3a6203bc2bd102243d48358023042a4ae43e88065033601dc251864504c6230c3c1892b0a560efe1df8c2e9257233446f47838f06017c0d580d880ef48e410a87d100ca066c9c686b30fd2037c22b938901c2287434c8b530c52230c0df856d103e4aac03b48d98f464ed20a1c627028511165a684570c4e1cda0a1c2cd127903562298445089e42d2031c0e10ee2008c5e083c90d121a144c287d100ca066c25081c70e061c1445d82630816004446190471345008e0a187d100ca066c15e80230fae20449bb836300c61acc95e8457196e18a4461808d903e30ba031c2bd0046050c835937706c643d43eb87d100ca066c356864504c6018c2e781c711c224ac06a808d076a0e2c0b340639022512c87a87d70e260504496892b011a2674a308063081e1464296880d11b124ae9e08783125524b629688cc9257230c46fc80d185d008e0a1820f01660ecc1d4937706c61dec95587710d121a143e8806503360af432288df2736035ca3088c3139220346268c5518ae31240118bb091bf083c9e092cb16a60dec2b688c3090d12166228c2918ee31a4242874a820b04145d98587176904162c58104919331ec2c18bb88fbf05a4a3f41438286128c36682bd0286128c10b87df25561dec87a87d100ca066c40f88de82870af40a18629059a2324ab28bc11259050e10a87d100ca066c15e86450286207c359869b11bf4e244618c2e82870af40328645042a02cc46493770fa2066c356814311860d1c1a28d3f038e203446f8d44828702cc032819b057a24ac87a8c2f101a103c02f800b028524ae3b8892c91bf0af416685f1101e099400580152a7e237ca38899c91bf066ca8e82f28dd712ac37548c980ca374245bc5991771121e6188c2d186630ec61184871871224e386864e90eb21e468248399a56471c22890b0905f42a440bd13b058e45fa40acc6316c6310ca348c608fa31f44355861f057a0b342bb48138c3e2322400cff7088a3fc23e8c065130d1e5e0cd909d225e0b1c8bb4789a0221cae805841b202d1bfe01d94d52555033e0678544808f237c023467f8cfe1d6a34bc681056918be34081c68c5b18b492643bf986e30ac6118c3b077e30ca310c01504c117be00d8839033d04ee1318e7304c102360468093035604ea2a0c63f0e2512a612d82e088f73b9c25d406580ca48ba219c19b226a0b148bd438183362002164c19b070210cc16882c9223910ce0cd847a8703066c89642e18d0a1a2442d8994859b1dc433a8690828751c49654065a91a35f403240d7905249544d4406585c2533c032930707020a5c14880d7143a1fa412782d281af0e04148822705c2019498382bd0946035406b86ad059a43d40a19461138d0e0617095650d6228749bb866900ca0af41c086910c0619d42e7836125e60cf40df81b9282625aa1c0c2e12aca1ac4332819b0ef60854059861d29f20df61e18d4486e3052c3888b33133a0c047354143811a06ac0498142867b24fc8d942e19afa01941ce819b057a03849658bc10d62128425182e10f1218ac92b89a70d2219d42e785450a3a20349258d53001e267c1cd895085c3038425186b117824b2c0329307057a0a4414b82cd21ea0b4e10a8972859b089c3b8824f05810ac61348dc3105104be37a845108864282056c2f31a8901961ce819b057a0a6431c80ad00ea3c3419d82d301624d541298815102e20bc45b80650512059c1ab956503364af434f87df0162120c4ce8813038e04bc406833d17323624a5a8d8a80cb02b478680b100ca0af431c822905624db421986b128f50ac615e80ad05620a5c31592f4856302b478693550fbe095412b8b3f045219a41588544815b0af495180ac858324d443740ad9616)))) (q (q (ReplayFast.packedGroup 6 0x45a42239084812f1a2c009801f114a21b432740959ac234d46ae86bb17b5023e06b815f1805011609786f5234e112c8514013802631c402292ab0946085c00980e11b721fa434e869b0d321a2c3668bc101be2874584828f1032025c04a82df015e03640758e9f08ae03040a185bb0a6e225418d808f01b9038602282d325b901162428013030208fc0098687008a2c2c104868b01c22f0434684a110c20dc4951922f1dba072c1d2839d015e08b42a68964845b252c1aa880f045a0992185c30b044e0d32089c0d5241a434c22591f281ab035408944a9900619b2242cdfd008911d600a8264839b08ac35581cc8413004c0c08209047f38440224209a6ee21849178013008a1a2c115868712960dc419f83a524860ebc3e3839d0d1a03849658bc11186072c24181c705f22d4c39c875b0ad215c461f8c3b041208fa1b8cf8700890c562a286a90a8d06fe41c81bf08a642b2159c15f1816164c6014045808a4dda0c1c01d03063a62116c54501261e4c4de420fa9ea3fa20dfc839238901160098c710089057e2ca85991c1d011600981810cb2011206ec0db1aa62e1c6908d3308ea2f62022d22f037e004c171836b037e038435892cb041e337406e804513720acc46183150a6614b4496815e837f48bc07084a1161606fc00986b117820b8c1488227101e0db411641bf837e48ba19ec44d021d06fe1b98735037e4b2c022801305c608544dc88c318750c56630848518a906fe0df801285a7004c17388608583075436742b3844e230c4d84045802631c4022922e853f12cc3f34105a9c60a42022c01305ce218407084a11616041402285d100262f041718291044e203c1b5822d8d161a1c2a28573012622943c9852728ca0e9497141bf85ba4c1a082c36d008b004c638922f00260b9c4308044816701b415d4045820a011491782e7002501161b88045041e02cc0df852d19ba4b2c4dc85d111860efa0dfc8cd037d035e2e88c0501ad06fe2e881bf008a004c0c0815f82ca057c1078013278208b4171922e845b004c66e92cb13721a1c5a98bc10a7a02cc0218881028a2294386864f038e145c0808edd045a366c971428fa77e004a0dfc2a3008b0dcc0228735020b089411388c3133503e607c85ca808b004c0228f2b260d035e06b86e0808b011491740d78b12162c5fe404580261a1c34588bb037e1ab435880d709060e7417387c72596071c39c81cb042a2d4c4dc88c3051e15c402281050ad220f427784eb00850a3e1478209187d0a3e6b0823f91b236c41018b5a84131e8c9d9841e837f004c070818185ce48ba089c879260a24a206bcedd0025030647281808027004c9bb40b18a8a020e344890510dd008e3358023053e020c14a402380461aca041c6890d0a207449040238d3623b445e877701d5006687a82628027006400984a1245e085401187710752020c9838b3f2545020e1d492db044e1ab43bd89ac8047008c64b80830dfe006414482852116085491790f512f60b4c06b92ca8143089c254409392ce071a041c2eb00321bfc14482850026128440780a1004603046b488e10d2220343698611188e0c52009c019042a020c00982850512422c11f8a1d0c1a1aca041ca1d0319004e10a922f0032089c0418773260e1a7c058938d0c0e004a041d389247e1fa4127401980320284011883e80330d5c04186ff012648bc9f8922f25b619ac32880230032120c3578ca302261bdc48c41138226080ca2680da82272df44398b548033085433280e125b619ac01186cd0ca6044c64b861d00320b02049c6ff06c2020c37f866b0cd21994011922f042a024c25192ab01c228749ca81bf192e187400c8653127e1e74aa289cc8127020c37f866b0ca20d5c01180930906328c5b980db0406524ca26409381061bfc33582150cd2199440c8b09175a024c0118c97245e0ed450e80e1042a1b34329861d10f600642a289ff2a8a0cf2049cb09042a03842648a1d245e008c91c81b901260a3c3668c97004e18744a080190bed020e40980830dfe0a4410484a3056648bc3b892570d5a1a543bb877b0f750ace1b686fe8413533c0704083a6aa0d5c05080231132120c25188ef0522020c91782150046128c24180a106ae23bc1b692570d5a204487a862b299e1a54348954525e625ec0e392cb0cee24bc4b540839132008c050835726aa120c25084a311de0a449179239192e0acc104818b24ae028401180c121ea18aca6787832496263440689230052016404187b7063123be5ae8c11184245c460e4899842a226245fc3a10d7522660708899299e0a4244cc0230d661a6c04280e10142008c60995650c39204e1b086ff8142008c607464596e65784651417f814a3e9206cc17f04560e6a050c0a101b209ac4c340a1814238444b943718f8e48ba137c69f196d0296052826f04f23efa11dc8c10aed03fe1c2832a81b30a8c050c26b0142036434f80ff170a02bc9178215076623ba07fc0ff01b21abc05084a3134625d413588c30a8a08ec11e8b33245e003c2fa9400845f063413240d981b2089c050897505c2093c3b8922e81b303fc25189a3014225d406c83710a89036607f84a30942268c050897504d608bc4f3922f042a0ea406c80af0a8a151c98b8b33275a51ca117c0a104d6230c344823c81ff02844d1897504d62c2432287990d36) (q (ReplayFast.packedGroup 6 0x784127445b90d2116a1e5c1fd07951e066b08bdb074234d212ec7930f32024a0bcd14121c2064c838411d823a4c7a09fc25d027e05e498f439184c6093c3a7826304c226e41278015002e1e02036c06d0721256e0ea856e919f233c06d495598c235ac62e493f92aa256c68b90be925f07b445b491f8a32071a46ccae312ea125c6304765960201f45e542ad81ae38146f7429385260ab43b248738a0a532a431d43322c1017e236805e81ff4e1407f40278036067c02f80b7004d218628e8904907b124c03e8f7482df252c0b747b783da11fa302c0690c091d9614988608ec33ea420a8faa8e1b1324a0d455181e615421b7c36f164d153e28e883c879701f4688417582ea402a1b7c91f10c50d6e2a78411002a02ec429880681ff4a9c07f432989fa24fa07fc35b01fe0ca41e381e724e60a54009877e86530ca41adc0ff0d1a0a541e083a51dba0b8c3ef86a8865303fc14a91370fbe0f1c1058c0f0026027c0bf8f66851f04d410d423d900e1c3405d841083431e8c3b081a083eb0e3446c417f90e62ecc03d8ae281ff05fc1e583c102fe1cbc333866b00260f1c0f3820b24e624bc35580ff033608f40fa877f0d1a1aa20fac66b0026007c1b783a50f6d03fe355817f0cd624bc1e3820b07821cbc33386630026007c394857703ea1d9407f835b0d5108f6052823d259a4e9c1d28329051d0d6e05292cd06b524be0bf83c703ce49cc1e0866b00261ac47f4877f05ce21e44c3428f851e24ba1adc35b125d249633d92b2851f09cc7c08fbd051e3f421adcffb1fce0a3c7c2428d9f423f4c1638f668407105481e417f86b605fc1e0820305c60a321adc17f06b60a54101481580c225e21adc35b0cca3b6c1468013003e0f0475783c7273e078c355924b001a003c5d285451a86020c3ce89cb07691cae7b182ed1ec90d6e0bf82038a8a350c1ad417f802605fc14a820f1346080c49287890e5612942a28d4313363dac8059017102a105c4c48465201924960bf8295041e30ba101c013124a25ea0bfc0130ca21ac44cc887904063fa42a28d4302fe49f47eb89b1135a2b745758abb15d22b641768f34936321e4135898682ff004c16c817f051a2b6a4d6c9450519080e358899910f2194400989ad0a8a350c7f4819b16062af45808af304061bf4a26849115f126b6358899910f2004c57b89a383363fa24ccc99913370b9c1e0499993361aac35880131fd2066c2a28d4312f60a3401c809d1fde26624cdc26b273205fa4ccceab20212626805844b201d261e346801307823b741d282e302fe22265748ac915da22fc56f463980e218e2317c62f111125ee60f8c13183a125c56b497589261244574497398c231945d988bf189525a6035819e8747303c1d18c3e92cf12ac3b485f9030125960fe8ac6912308140ff8ab881832244060487f90fe30521d1c3a3175d251617183c080ab07b402a46e98dc61ba430749418992026a49fc4ab14310ab6156860e925f3fb41398fc284f309e47d7492980161042482ced50a9d22464488b6515d120e600b883891df4ccc149930e91cb3d9c0048ff481032394040807f15a523965fa807b16692366340875a917b093c11740f781ee0cb244cca33090122562088f912481220600984a490ff332c1af8b768c1311fc05d923e814b18240bf80a529e521e6981901086a7252c1a94873810201fc564486f989a219e570849518a9218661e860e907f190c540483d838e17e43894839802a06240c6481da6864c4a40cc18d247d204e61791e3170d200e5af8ca915b51f7660791e316e51eee00784ce8f6f0f245b98c0f06b2324a393c0f7065d06fe0df883923851c3644e847888e713f42de41138e4e104206ac0d502261c3423946cd8d9a16ea3c1c44308a2256c8314727a5c617e2386c4551a351bfe0db81ad033d1bde0c2856e8deb06d40d5819e86bb17c49b9435b81b60d6c06d8c2b06ba2d7a367c19b181d1b360ea81c68d8f43c48c8919905a6462a354cc2d0d5230ea1adc35f06b503ee1d781c881f31e6c07c40f781f603da35dc67b087d1abe1de83a50fb919ee33d89448d5330fc45f8bae8d43483c22590d488e742dc22691e684a311cca3c82508cd30f244c141f583ea246407543cb8e0e0f2a1adc35b170500b601a802c8cb3163c5f9465383ce120231cccaf0b1518761cb8ef9247216e2308d52b005a08c2306ce2922e902be0579087089645ba303cad5038d172e16a930f1cb900b6016803120c1162e41d839729d5001e0c880068a9b177406744bd897a1f9a299c919059114b644e847e89470b4c89544a1867e0be404b449b8f26025a242c19b05e511de30b827b01c1106620c8477228e113483944778892112c83d4419a0ee450c22a9150879b1c9c2e7847687970d946474371810a1aca065c48d019505e61038178869b066c92340d589060352198c68512d10c661d8898886270bec4cc42d380661b1a161c58f09350a3e2728418810f00bc043423f896e21fa116c4b710cd08760cd8318842f066c18940ff8d9603fa104c6a107950786365833083970b7431c41818d121a14009801f0c1d057e32581c682870f3410e412b888604aa097c3bb03c103860cd958a810f066c04340df85862e9a069c03101a503761e68b2881b3437c87682c720bd02160cd80848183224463040afa2d6) (ReplayFast.packedGroup 6 0x71a184c2850d3e18ac1848690937b538c4de8268941b3aac50649a98a0e203425147ab9cba12040f681e703e21eac4d44a6386de3d9a352c6a5010518864ed8621087d298635281d494bf41440048f7894bb0d1c13143df87be0082155c2ab072e214a52dc18d0ee5217669f885c856f1a0415b474b8e96351252cc1c7068e20a24d2cb570b322e5a3a5cd231aaa35643a58cf28beb17c42fa89a494af024c2a2429d853a14a47c1433b8f2a0cec9dd4a558b1e26fa529c5dd19c11d56294840c864b143428b875485434b742a341f585f207d40e3404985da01241504139864a2e6c09c8b9894a320346a24a4f917617224fbc7332b0d15f64fb8fc8859f15f41674a4d8bf21042525c9e11fd929261d286a892f71b5c61f446192f6306c2304a4788ce286a522c481143701bc50d90cc947f28fc6134a158e5a120448a806f1429290e9148ca694831dac8664a3f98b6310c3a58c5e887b01bc21e4a1b8aca10fa50ac5650d75258612e85268ac302e44ed43e587ca286c50a43e59ac225846ae42c78da6248c163898c81fb03f41f242d1992e326c64f8c930e9631fa051c6d3131a0b4405143e580de15841f24a1597d2163c6c149bf99ca28546644965937e259251ed2cb254626e24b2cbe51af6160c6ae445b88b622c2448c8912b7e2daa37bc1fb12c901562b780550ded28ee4b68550899f169c0e440e381c6576c2674a39813e4da491b4a37a5520d0c1cb45639266158c4dc4a359fda3ea41368fc293c327848174a33a0ae09d47e643d387a644bc30b91a2946336b489c49358d121a1449a82e0945f1b849704a2d8c5653fa515ca2b16ed21c664d8c9918fe32844388c94931f2bcc581898f157915f62be859319d1128e251912f21e63ab48c644a3879e128c89d4a2b999632acad28cc8931f5694580491f8aaa247a209c4df09a646da1aad379131e0c120a3c79916660d540a38412944f104c35948bf994e328c5df88bf192902ae05380ab15f5153e33a854f0b9d289633b9265087254fc3ac81828dd7189c37544a3879e128c86f410f821e2872434c1e3121902ee05d84808133026443443118b8217142e38dfa82df0c440b74a239fe609e613c901094430c3c67943758a025342048c091197902661ba80990aea35fa50ecbc51fed057e1318cb725c6057a1d6c7a1025d02ce15d80b300d20eb250dc58d0b322f9219bc1c70c9e0752048c11901210b062dc83370581285e8258a171fed0c46115831093f7096c1154893a36a13648dc458984f63dfa2c3c5871ade360c2c98d5c8b0f161c6ab85891ac1161e2c3858d1ae521ce035852c81b3066c06c47618ec23eba161c2c313f51b2639788728d4b1a94449467d8cea1b22189c1ed06250bfe33e82fe888301bc2204937845224da4b1c013003d21d63558874921f258ca9940478002011a481c22712050ae600982b8845708ac4874177833605da4d3c795134d286650c912e80e707ac0f8807286130c2449c81ed263528668c882d1213916466538bbf0b22328a50bc0c71ef128562c18bca92d301f457e45a1879e41b2219c433232909c604f8c0f15e232641388bbe873f2ebc607839f1859122e2d0848a91e701ec64c471b97ee23ca17fc2ff0fe51b16362896910a50d9e1b38f5c8e1717f438593428d471c6c351830689af135c8ca4997831a099a2cbc597011d261e4c392e689eb13d44cb4891ab7e22424fdca2d13f5284e7ba8009209124be0f3892e853f17f414f432b86560d0c2e749bfaac615d42c78be2934748ec72e89be913b23c444e8806905b13bc41645079346141c8a5861322912846478847e941f18e41744a0da33a425489a4185830a256a505d4e105d11b6636c8232941303ac0494a078a3e1512502c22d29c5280e37e95ba9403105c7ff485d966621723a9c2f31861118e0ca8f84845b0b5411640b99f2202e405e840c865b118c1cc8753065908b6116880f0be255024fec0c71edd27ee6f785831c3127e658f8b23159e22fc58849f784da3eba19ec9e921fd043e087833d08923dba110c2211f6d27d612289ee906b2ebc61d8c3f106a30b24f9c2751fa127c613d8fb293df353c5c380db2b4a34824f5c0451a8927a6832844b221104161b0810493cb17742ec49e38bba0bca4cbc4b3132d278613d8fa893bf426c8c8844b232527766a98d450b322f6226ad19f234a13548d049db85aa20ec72e49d785220da4a7140bb817609a2181c33f29e108b616a880f045a3bd418149d5a0da2ffc84e49d193a24be48d749d199da427422790a2939b3e147f68fe705a63fea4e4d04d1fe5130e035953e871f0fe4a93843e809b102c42e8429098610342fe804d071d271e5f0807d16350d061a08343071e43340cf49bf9a7e098465b804b090123c605b88f0812b1e0404a49bd809611fa4dac89d112526c6191934c919311fc05b88528fa31f4446449ad979a175a449c407112504ae2288443025509c603e8270836706cc0d4819e8d931dbc3648da2932f48242aa8997131101ce0398148825704ac864438f833e0e3c39349a38a0e186c30b91fe93332db42b4498989664c722cbc9890b2e165463249899776164c5d94987978e40ac26a903092f747ec86d844b242925e690d922109b247ca434c0991b051b860be856883130de40c4408f811e1b820f0c2631372))) (q (ReplayFast.packedGroup 6 0xae450887b51021035692986650c3e1aac3588013003e045c06a8749050e234408c860310221ba4090843f053e123c4b0880712fa0974497429f9022004c04f86ab0d62412c103879f05f23be43f64207977e26fc52a92be8243187c33281190c06045c4688811050e494c33586ab0d62004c00f829f287e12f428081ed08fe06944af41198026035408b801f0c3e19943a492530cd61ac40c082b9209600841ef8d7d28c9035608b92530cd6199430f86ab0d62004c00f874901aa14f4041809313fe0ae433b904b27aa026206ac2870026007c30f8665022e494c35883130c1e24dc33b820724a20554090811901aa2274247879f1931081e33283130302187c009801f022e1d24929866b081207cc1b382070a810d9e9298013003e187c33281170e920c4c20481f3030219ac35583670a834e444b5436786ce2682290c52112620d9c2a042b983e6004c00f86650c3e183c33b86b10572123c0f681e709aa25f2204c013003e187c33287490c1e19dc9ea818124a6559420482b903da079c0e14409a4a61ac404c904a8627045c96d8810822f3b7446886b10026007c12386ab022e5594193895e822f0a1c3588013003e091c34386ab0d1a494c33586650c3e0c4c4af8501004210fc410904b120a123c20481168a0313bc0ea84bd0ad620dc0f6825d08fe15140c7899286271a1c30f86ab0d62004c00f84eb249a002c28087930626208425e87b70ad5208634386b10d561a340098021087e412c23c848e8a03187c92684eb0a021aac3468013003e20dc0108a5e822f1ac4355868d0026007c30f860f24a2045c2a2882112da20dc21f80d5012926766be854492c31aac48c477d92320ed2374c013003e1ba43be48d1a4a619ac76148b18cca187c35586b10026007c343824705260a1c049857303aa215c403931722c20054645950290af20ec505483783aa433495843df8cca187c009801f0c1e06041ef422ba51e08ac6a14721942e27e225ec5fd2562245c25e461d8a0a05944fb8126829305244b0415582aa187441b4155a94605521e7d37911d626741344155a616027a092c4ff024904ae68c812b079d01960aa806519d11c3e0178a7881ef0be407b40e581b6328c0728c9e8ba327645d7441f80262b6c03f807d181e3b745d7438786c60e1c29b8c3a870f4d8c618801315b6124c61f87a10ba2107c45888d1070e308c3908c0f1dba29221c3cc310b1a004c56d82050ba24d8c1ce82110d3e1acc440885710160b54a198739185a0e1c1bd430d861a1812381c7030e1e0dca477c793049e29723c3d00904fe4082339c77509fa1e1c40890f50ce653dc3f0c6270e920f5a2b0c6850d12004c00f86ad0fc2097405c82d52866158453285cb04ae061c1d488ee937b2cac6ce84951b6923260c7917513790d6e1ad85d79192175a143d257050d1df63a4877d0d211d2633a874893570a6c7e948dd8c3e004c00f81f3063a2374336499d8cca0a5a4a0c7df0c8602920aec01302c605744a0414b8296281223bc2eb08ed254e39a83c0917f1cd49a9470d802643ea184c3091739017e0da805f0de918769b581b902c2056c3864313812629320fbc9f320b50066161808500320c4c1b981f70cea0afa1aacc85061e2bda189c01905461bb49b14019858644dc461801926c60d5418981cb02cd0d561619137118600649b1808521ea0d5435e401985860d5c009819b0032088c14742fb8bf619e41aa428f9926325c6538ca315e20a3c5b94019858644dc00c88c28587004c3bf8085226e066c11193a312a6267446182fb0ee60cfc4bf9237177e22fc954861d05862f124cec679010a0d944b1861f13a6265488b893913562d9a4a9c08527460b5418287730b9e0afc042801312a5250e0e5899092531afc4c6471f8e3e52d245bc30b04ce03fa449cb35092e3762143c28b050d1f969a480fe87d30f9c1f485f11251135628e88b68827338425143b98b8a170c6ef424389aa104c449421b852e30ba077c0ef1339075e96282ff038d03963d28b730e2a04dc64b801315e217442e08b73092e52444a18f550c8a0d5c3ee8c19273e31fc5df83bb014e5252061c01315e2328c64b8497040a35f45b98a7d292222d43e18a7f194e030c068821b03ae0d5c1e0939f073a2efc0728c988187004c5788ca3092e35f45b98a7d292229fc65385c10486191464985d305060ee409a839d177e250ca4a81d701861f92121ca7d00262bc41b08c19273e31fc1218bbe94ff328c53e8d7d00262bc496d8a3d177e191460c8c7f0487029c1218c9894fb1e943d180db147a329a44cc1f1113125a64b48cc285e30b241788bbe908312b442043419a8a01fc58940f7868203da375c7750dd528d651a857d082a1d8488c883090b7279c9c8457d8afa3fca3b6c3c90eda23023f0c1c70602216c12b917c84371e8c10d81db0fc129de1af8cc491830f2446085fe947b0db401147e3a9fa1f8a213c0a9084d0cee19d8a3c94eb13bca6142b7856e071a36dc4ef283d1b6693b85052b0d1ade30d86d88c7713940e242338c3608cc3fd88cb0db652dc35b91c0809318ec0244a73a34a425489d4a7180262b6a537c0131a0529b6269821e94d711e423f81f10d890a1e14380fe94cb02e472e499f8bba2202184c2d9226e0b64315924b001e0a1433c917d0d3e0a2c184838d133e) (q (ReplayFast.packedGroup 6 0x13fc0138d7d0a85009e009801f0cca19ac02480070d5612cc384808309fe1bac30f801d004e010c96e402789fe361c2db87f10282045408d81630352009a021c049000e1dec0de951109fe4a9c2de401d8e120de2003c0550d56010c00e8049050e0be4009801f0d62187c332955d000e011c3358d7d25ba0f042a28357222e0d840418a0f051d015600e80490cd6199430f86ab0026007c6be92dd016200b2021c013003e187c3328049003a06043078677005b48dc96e886907890076009801f0d621aac30f8665009255741438007008e15c4335954d0ef60074123860f0e92246c33b802d00ae2cb41da939f0416445c1b084d500860c143898c9708f201cc28c805515e2124c43840578092187c00e8013003e19943078057036e070419583c680af19ac024861f2a9a1dec355801d0d62004c00f82470cca183c3a48677005a246c48685df09aa11e41da92a728be088c44580f703065762016c1ad076a13a40c385bb0a52517c0f4401d8cd61aac024877b0652187caa680570026007c35886652aba0a1c00380470c0612cc17c801d03c607ac47e81ad005a03243c9894b04d6018c30887f9104619ac3288013003e0f1c88b804300aa16ec2dc8537042e031c10e40c9803a1aac358861f0cca19ac024877b06520be430188fd035a553402b8013003e55741438007008e0b04366853704d6018c30887f9104619ac328826b254e517c10b821d222e031e0638b57107a2e1a016c1ed100e004c00f8905262e1c240a2801512da062200ec0490ef61aac17c84b30cd60ca430f954d00ae004c00f86b10cca55741438007008e007401680c9297604040218027036e177c48640c9803e15cc0218072805b1994482847904d6018c30887f910461994009801f12b619ac328802d121a35f4953945f042e087488b80c716ae2e1c5c5807d091a3dd2063c0c700fa1caa063c0db17d203245ea402d805a053c2a1845d0a8900b60c58063018e16b401686110ffa1f2c06a80df0f06506409540df81be418422390fc81bf3a9c08540d581aa43fc8fb88e323e10356350921913d1031e03185b3091e134430887fd0f96043419e401d8c3e007202bc0070092557433586650c3e1aac3588013003e011433b88fd0c1e015c00ec77b003a0d6c6be80658a86167c2a2401d85f212ac259870913fe0de475b8ad5046e003400e80b72976009c37f85df0581015e3558013003e199430f80070092557435880450cee183c14382f911fa011c40d8057107626ec08c405785d2325c5788c950926135a023c2bd03361d2402286770c1e1a4404982f90ef60464164400780920a1caae861f008e001c0cd87972a9a2862003c04700920a1caae85710c3e1aac358865104d6004c02b84b309560be40328b15000e4514063912e800f12ac17c8b1504d615c425980650c2200b43fa87fd0ff6209446580d5018e43fc8fb91f109ba001a06ac4ab096609ac25d8a73000f0be425986b524ea186c36e800721fe43cc0638b14800f1ee43e585711d4e001c3d880d5237a46ec8c6954d01be460206ac7a125020c7c40588db2b2d0196855906120e642fc85c893f01da201401882310c36238c35383ed0fea053c3d08ac3104a49c463c404780920a1c1358013003e011c06a806480af012414386b10026007c12380570239035615e819b0ce6417c836863b21510196032804700920a1caae86ab04d6015c25984ab127e42547b04065808e0124143866b0c3e1ac403280d520f2419408b954725e24352023c049050e19ac30f86ab0d62011c03280d5022e1dec194904f1f5e551c7c9411d8c3e019464c411785d2326206ac6b10c3e012414380650ae219ac33286ab126e553425582f901b6351464c868d1ac21e8406a8d59022e046423c8d5507e648148a69547220d046631c858b24ca094c4644117920a063c31c40d58d1a35840098299003e1c244b68d351bfe3b745ed40658f3e55341c0404780920a1caae86650c3e1aac358826b0026007c03282bd03361d2448d8673008e183c49b867701b2205c9458843109a213c3ff87db22664474216845f10c244c2023c19b057a180c25982f9102227fc25d877b008e0b24497889480cb0124143955d0d56004c02b84b309562c5406384bb11ea3e8202bc0490cca187c35586b10026007c123860f12362be465c86772baa08f428e897c808f0714758906d2262437c89d912b082a0b4c0c880468093035400e8015001a494c33586650c3e1aac3588013003e0a1c92680490d0e0a9c02b8065091e3fbc05b8a11100e01c4174806f297600740068013003e009c1de80fe80cb004c00f86ab0cca19ac92980d5002a0124343801d001a0a9c02b86b1048e1a3430f924d050e412c25582f900ca257c2c340658026007c4c985450e120de476e802080af187c88b826902de08ac2a2404981aa003430f924d050e007400a805724a619ac33286ab0d6209ac009801f022e412c08c860f126e06043518677086e251c98b80210092173c08e80650f3e10cc03081b50372148437a406580ca283208ec19b085d012601086770cde187c13583c303360b3c2e7812123c2460c024916b222e09a4115834b023a1512090c449207d04663558013003e199440892530cd6020c4ce41178026007c30f86650e920354006801d002a494c35586b1091e) (ReplayFast.packedGroup 6 0x25a45df41c585fe0ada0e0c6c11e4106fe2ee84fd0f1a06fc29e818f0e6603fa0dfc99f08da11ac05d85dd09fa145c28f851d080e06fc46981c126461bfc1eb80eb0ed616cc313895a838313f42ee80bb0a2e267c235851d037e234c2368900837f2904a9b41bb8bba13f429e899f0d3a0f5a0dbc643103906d6313886d07ad06a63469136831316c478d80bb1e29061e35c938a81cf06540c890dc80f3064401580e70d720ddc03c811083072b842448c4e81ab03547c9418188f633820bfc28b27f905761a289b8819303247d741258fc6568a077c0370376057409280f101de54320aec1bb006e05720bbc61518810076305801c82df1e6444541638f32226205bc0b70869053e0ff86f6828b0d0c2504105820a0a5a0a0c9d7052d045e075829281f3078c07c40518452014208ac0f31bc5043e931838e803b17f400e408d985e33c41878b12802f4d8c9c28d7d002e0a8c95788dd0ee20594358808d1bc6187c9a49353021e1f1c0098141074a3b74173811725c628d4aae811482834d8c6be801705461bb208ccd5316262f6464b88f71a99005e00b810f9afa30bc151808d02821ac408783f51afa4d8c06d8119181e066c9c28d7d187e0a8c06d8ffb070e27b208cc3a51dba04620a0c08d270a4d8c6be83570546384400986b30ca2279c95788dd25e605940a28c2f028252642988537098e28a461a41458ca255744238c2f0283036c56d8c2b196630ea046cd7d1c221aac34f86ad0d3a005c04688cd125a037c1df408d9afa1aac00b810f26c602341d28c2f1dba1a74356839d1d3e2c74298813d1069023635686990d5602143488629011904f634e81218026123a087c68d26c60ea43b88685021e4f7c6be92db1c2208441c8801307ee1f1c00b8120825705fc5df955515ad04861388adb185a2ebc0bb8c22802f4d8c6be87c7002d043e6be93631c22084434f899122fa27141bd40179afa4d8c7088211118609bc00b877125b60e444a1837a802f38446be88c304de1acc241936324764e14108812104c2098c4dc88ef1266002c00a8017009604f42fd85fd0f9e37a435782e70f3615742b29047148a2664087874a824338446be88c304de1acc91d938526c6004c17d811d11c2006440681212472027c53141219c2235f4461923b04de1acc9b1811d0446172c440411d80260b7416a86568233004c6188adb187e30b45d7841f0f89045e06d8bd91a8a2c4c6998d5313ba0f2a08ac3dd002648f4423866d0c7e4aa41f28720821b10fc43984388217147405c405584ba0152080c6790452187c34680070d5621d446e86430e9e24e434b40f3800e1aca076c641000e22fa06fc4fb293103567cc841b1f1903260188f9280f72c4c03d8bd8818f230c1488c12818750cc3269174817711944cf40b18c8622fa050c0350c2e066c13d888719fe3102044c46529f1020e628953509021e4c44640738d62412a031c0630b3216345f840638cb2371a02bc7971462105c3df4049a1ea204434889370cee281416a80ba808f298404940238046495c344800705221a3402380490d5a028414b924d001a002c1f580270026015c2b0865680af1a34009945714b20ac4164874d03922efc64c8ca115e2160c03e8f788093495c1488297249a002c009801f0d66115c9c686e31ae20cfc33f40478046495c344800705220a5c926800d00161a3427887750ef61dbc2d5824f03020124359938d008e0bf44d88d7080931a3400986ad094a158452c40478026007c359938d0606223a011c0230ef60f0401185a50b561dbc01386890d0a1a340038013003e0db46be80470d5a295a023c6b316a21a7468f881f13d5008e6be92db000e09ac34680270046011c35980130092129402b8013003e1a9202bc00704d61a340138023008e004c02486890d0a015c4b3801f1386151202bc68d000e09ac0138023008e004c02486890d0a007c02b805591761512024c00704d61a340138023008e1acc24186890026007c24e8049033614a402a893504460b4202bc6890d0a1a34180877d0c9e1ba202ac9cf08190126003826b0d1a009c01180470d66127434480492a7e0bcc148924b001635143aa880c809300344e0404780261ab434e8085103e27440239499091d011e8ce90a3236202248b34023804e1a3400380230d5a021440f89d11a89008e0118285004e1a2434280070026007c05080470302228c041895f02ca4b6c2a282231081011e3468285049e192c12b87710e9e4f7c29992dd0185008e01186ad0d0a1a240238013003e35f41e092a70ee2295a011c6850d12011c346800716a2207c01140478026007c45d86e50425008e01380490d121a340038013003e008c22b8b510dc627446d28047098101260038789037e1a340098cb903364264023d2db06dd010e0e482f0804f004c3468910800f004c0248007004e010c34693ae8087001c024801321f6199430f86ab0d62007c02186871dba322c02381e303ca079c2ef890d11624aec208847e808f004c87d83c48087012400380131471009e0038049002643ec3358d7d0541001e024800709fe0a1c335861f0d561ac4009801f004e0be4079824712361e7438883491326150a013c049000e13fc332861f0d62004c00f8027048e183c49b81810cee010c01681bd0769010e931886b2525009e3358049000e))))) (q (q (q (ReplayFast.packedGroup 6 0x42bc6bd42719c4a09f4729417b882e1002037ce2d0b82066c0bd8ca300de1d1c0bd88812aca025435886ad00ea074c3c285c50b820b9c34586870d1a09c41fc82871b32385ca428edd180d0a1e009801f0126097402381d50c9a09fe40a8013078a3b740f281e72a1a0c9c29385cd090109c62e185c11af505ee0cd8c170e8e1274a7c80131cae171c2e185c5013e334c66887910a5214bc66c8ccf0dae335a037ce2d03363c3459f82df0026171c2e18271013e05ec24e94f900de334a0bdc17b010a066c2e385c30b8a170466a8cdf19ca02f4480875925523b3c382890e84e30b7c04286791e1a4e3491e81010d2101be3ac8d6280d737e4232806b00de09c44404247a8e61eaa0a9c24727de054a13bc8cd13c909d61ab939e82af080445988b50fa61f0c0ab81db048d09ce5a780f283ef07dc5fa418d831a260a138c5e10bdd099e83f819322bd097e30292c484a736a459584891b39091e10080d0846354e432e42258e62216a058c2890161083e1e89348812b0144118405d8fc21cda028c05d054a01441d783b10129081e0f382dd26f1025602e8223012901460288a6917124b7402885d300ba306434f80f316ce120c1228d231aba569406d41d78d3e03ca038c56109490146618805d03ae0f041e381e726f20b7402e81d7078e079c03883c10026082c9bc9227002e014438a819b15f221fc358887880e301740eb83c703ce49cc122937907820e7400b80710d3e014438a84b703361acc3ef820f0cf2120c315831921ea28ac3a4899483af005c038805d0d3e014438a84b703ae1acc01c8373068e0cfc12f81c705c20b0c1fa82a51dba2294345811d0f021d441608021203d075e0cd8207193102d634f927316ce02d40eb420780e2014438a805d0d161ac4103911710c645d2103c69f0026123c440938d247a4d2418282d90af901c6111805c80a3081c0cd8051199a094c632405181b60a8c112807100ba066c34f86670cc6088c123805104ce094c6184267982a2ddc6648cab06b245c2028c69f25720144784425381b6089402e869f00e2199c3318223048e081c25b82a51dba1e04129865705aa50cc1548051247626140ea89da84a71a7c80e83d105c6288a123c483091e0b54028860c844b036c03882138e6a4dda103c0db00e20174097c4b70d3e08ea038c0db025e004c618823100ba1a7c35980391dba0a9408e86570f020f0472d89a305aa22b403883091f4d04be02e84b7033604bc34686850d12305466588bb1236088c96d8827040e44dc50e420f8fbe0b5c3c3412f8d3e01760cd8c990d1a358400b80130336083c1098b15193233cc5c48d5d1dba080468692dd28be2f6c02e80db074a348c07987a11a6a1bf409a849d0e8205c40978d54841f083c109c013162a2884618420f841e084c2e980da8427083c4b1819b01b60a0c1b68c9917b60b6c1d282131a6a1b442f5420f8026066c38a805d01e6120c1078b1519323b741d28bdb1b0a34d2107c71500ba03cc241801700260f0491b8361162a2f6c6798b891a46029c1dd8d85106604d469a831b062e0e5c6ad41f7971204246ab41a984021d12033c0671fe6004c5958d9d137a23342448fed1b521144221844f0d3a42bc7b38ff11fee03cc33b94e10ab22372033c1a91b3a23347f681f71fee11542248f671fe2019c6fc84c529f107de2ee81a99b3a06a46db8db50b1a3fdc2de80131b6a1e8c6ce858d16560d3476e8cba835307dc0d48f6700263674595807d25b62fb20fbd2db279e2fb46ce81f71ece01f40098b2a83ef0ff47f684491fe2019c00983f7064e118c7f541a99b3a06a41fe8fed14ce36d40098a6f03ee1d3410784490b1e3fc45f686770d121a347728093084a1c02107cff70b521a3404f41f79b6a36746d985751fee4b6c2da41a99fe60ff46ce8fed089e110c7fb8ff10e1a1dd4a70848b002626f2043ca4b208a112c7bd4059844e093c4ca81c704ce098c45d8017206500e613588c30f8e230c01c824704fe083c13a82530c2a07dc0d4807503360894135862b172a44dc16c824126561a1c7dc800d010e01647e4870f0d5a112c22a8fc7146637e44298ad5066e265445d8257802e0dca123c1a900ea00e4461826b1f9e25bc5ca913705b24cfc93e8fe305da3b745e741f784a600e446182571f9e09cc10782471f32139426d81f700f2414a123c26b007a4e5c0fb84d9048e414a12bc2530072230c135827f04ea083c12b8f81007a4e5c0fb84d9048e3f2a12bc4e509b607dc03c8fca84a700e4461826b04a609d497e8fc284a7230c13592fd205d06a601c88c304d606a413a93991ec506a6461826b27323dea03cc6c112b900e6461826b1f763fe413b820f25fa3fb403c8ffb272e3e1401c84d109b63fd43608ec680733fe4461826b1f7609dc10780791ff652cc01c8f6728160af400693971f0a4bf47f6861503521f1c16c8feb1fa6064402c870f08a2112c22a8ff31fe23fdc3568ad5127a0fd203ccff91186094c7c2825700723d9c007800d04d63eec13b820f25fa3fb42728615226e1f1c15e82d91fd63f4c0c8807900b23f9c387816f08a2112c22a8ff31fe23fdc356860684af09ac461862b0481094e1358b951185091e0b28a74847b1a748ba86088463066c64c4229a46e008210bc07d0b1e116c2ea4211826e50849ee41ff8102) (ReplayFast.packedGroup 6 0x62400087471c360a2c2e185c101763d2c74b819309c21674454884903de0bfa05dc08303121d1c70d8fad10ca22a405d86b10516386c14f861500023d6c1538ea481770004710828b09c2393c041c1bb0055016e26d8f708057016c01580250eea11ca02dc02b0516386c2e0808300b60a645fd40839c36004c14585c105322cea02dce1b00fa02540418e1b00fa016a041c1931e05016e04a80011d1100ae000802b039200942e185c10c4e1ddc02d8691059a19dc9ea82b880b7000407d802b804a1dd428880250c4e092c3a3828b0b4e0b3c1ea869d02da258c143804680031d1c0b08881056e058405d80010312009414587752a6e16f41508747059e06f4075862701fa256c20380828003016c150816101761d1c0158001270e29bc0f685c70b82373c01286c11e421202000c1610b820a8405d802b2792365c15b8dd902060094368878b03b2074c3c28def033a009402d86c1056e00ac04a81610b822a142e38dcf01ea4c7415080bb020600040e981dd03be4f540be811b0f2a2e8c0d9915d02a62cea0d9c0250382016a015c1610b822a142e38dcf004a016c36082b7263a0a8405d87470aaa00ac2de82d303661494313886d09010b4e23783d725dd046e480811b11e100ae02d82a10aae05842e085c71b9e0adc05d87470f2200ac237891d024d016e15b82a102c202ec0818747004a171c2e0805b1b9e376416982e10ed615bc0f681bf18a21202170c1030176058415085c1056e376416985c71b9e016c3a380250b7a06fc04142d388fa17046cb80250da21e2c0ec81d30f0a552c3708def033b06745fd42a182c202ec01285c30b820a8428482b98312379a150c5c30b820584706828b1b820f6c6f34161802e0094282816083130a2c70d844b08aa3d2a0b0c0bb0e8e0a2c70d8161089611542ee8f4a82c302ec0818747004a171c2e281610542127c0c48dca85431d1c0818161017600942e282a103122e7a150c7470206058404a800103a607740ef81530b8a2cdc05d80250313049c3c8852f0ddd058604a80010b8e170c0e981dd03be37345d0849f02a62ce205dc0250a0a009433b862701761b0498e8f0b0542157c075886d012502ee1458747004a02ec0c4846702c20b3c33b862705721ddc3b48a08859f17142e082cf1b750ae63a386f3004906264d686f282c312743a340bb8e8e17743a380250a12156c15c846908ce02ec081828b123a0b4c33b816107b60622169c0250da2170c0e987850b82379c5d18d8f0ab2179c1eb8dec85731d1c44081bb8bba1d1a0cec3a1033902ee01285530a121d1c0dd82b9017651ca15cc28b0b8e17146f98dcb07b636aa0ddc0250aa614243a3828b0b8617142329473057206ec1dc83db1c110b3e2e285c11bc20f6c70541bb8aa61194a39855903750ae601285530e8e1194a3985c50b8217746dd42b78a0a0092154c62700490a8627c86c111350a2e012878d1c710a1e33a877509fa0f5c23841c38b4605f410681c2832310047294189804a170c2e08dc11b0e15641eb4161804a189c2e385c50b8217743ba86ad0d622a742d98df7008e382a0adc78d004903f62ee86c10eea53dc4a886ad07ad026e0df802480df026c0ad81610991016e2e285c11bc100ce105819e8037145c232840d062203f42f0801a805713fc2598989123e4822012c2cf1c7200ac72b86190516112c14f84df004a025478140259cae1864015828b053e1364265844b004a17142e080330ec63a742ee8de10d62145c75284171d2900ce3a38e570c3200ac145829f09b2132c22580950d621ab47838f0109ea105c77d402b85723902012c2cf05720a1c0378e570b86170417082a1006600ac02d8f2309ca009479b81891e961ebc22a82f0831315c408185dd055206240c882b703363bf215bc5c30b82339466d84cf177d0aa64cf846d0bba17043bd801321ea3bf4a5d819b012a1bfc3b2405b9cae0b3c037828705720a84309803305a60b8402d84e31e5e17742e082b71ded016e150861300660b4c02d82e10b8e170c17d87fb10ca3eb43388431089a3ba433782a91e5d0bee17080330542184c16985c111520a9c7978ef70bba0ade0cd8ca285530aa478887bd1d7218ac15b8ef6855355343158498854f170c2e0844d1f4500ce15082e11cde39d401987fb10ca19c473186791cca066c15b88b90d1d00ce2728033004a39c42e185c50b82231c25a8e7d0d5a39940cd8095054e112473f8555038e17e429182a908150a8617082a105f60bf417fc6b11e9d0bc6178884885f7139417d42fd85f6186414f42fb8d623cca178c19308550b863a1871d0eae1864169c4e5053d0b463588ea4859f18a447d42b98e8e38b4143819b0b82328c1438677056e18a40cd85c70b8a12742ee85e119a2245c261819f0a52146c4c38cce856f02140cd85c70b8a17043488963054e1d340498cd10553127466f42a78b8e170c2e08cd3093a3392143c06f050e386c823887d11990a863588e80853f112c7d6885f1e990a1e716806f050e386c71c8095053311547274287850e1d1a149c00711b90a1e143828b80de386a023c093008e15640ea855505150a1e7168013012a38e422582871c810a2e3268246804b105c0128289a5321002143c677003e171c2e285c10d161ac43568287012635d424e8d64850f170c2e08aa10ab2)) (q (ReplayFast.packedGroup 6 0x3b7435983d1038e1cbc33187ef039a4a9c0ea82c101d5022e009808704d6066c042808b07a21acc95383c70e52198c75581e50b9e09e40e692c924ae002c45b4087812a09ac440821925ba4ae43e386b10446001401c89b90d7a04ec13089330716110476e8087107209ec2ae841882cf14ac39a8039031e1ccc2ff853904d61cb413789150d662204135803904de173c0cd8357134605842ac8167104e0a3a0b3c26b1dba1a341f290572072105c4f892fd2059058631089a282b7080c81841558e0e1cdc009801f0fd211144c286c30e15054e0848b8682a304245ec4141800e0a4208dc5d116bd040e1428d3e81fb3df47b486b91ec23cc493a40fb99163aea07bc1c703aa1aea037c03700de32f2018c0310fb61ff43e587f511061a9c25a8585250903be953888081d7123c063c02100e5022661180891876004c56d8205018e03ac00b8b5e81d70e7491b80ea811329c461787150b021d742498089186a25ec37783db119a3422044c0a709260eec2c085290a6e30dc5af8137024a0804619849d196a2ebc0758173294a4b0c04440eb873a004c56d8baf00fa0f0496e8357187632a461740c780262b6c39f8495256d02ee12782648143004c00f886c800300040d4409d8002084204dc00102a1024600086fa811300043f5408380021eca03cc0690fd9019e121806680c3066c417405f937a224c2488493168d016e0c18c4c807719dc009801f0d1a1a243bd803b010a1a7434f869b0d5621b421c8a1f24ca10f495d89ad18d6272ca1f800d249e274440f8cb91a1626ac6c9403b8d121a3433b8013003e246445d80f307f5009692680fe800b004c00f8005004a1b7c3b481b4804b009400286270e4a00b62e78690804b266c3998005aaca004c0028025084a0ce4358809f0d5a533c015891500be00b42f0853b093a03dc473803a805b0094440805f00b600140098025005a027401b86ad0d620ce4ab294cf0056245433a872d013e062c21285ff246e4b6c105857b0f3a23ac37a90f5007252ec36789a90302120202fc05b000a004c012802d013a00dc35686b106725594a67809f031610940f3805f110202f423685ff078a1e74130870d00721b3c67089a880bf00140098025005a0ce424e8223017d016e00280130506027a01dc675133e53e4440852f0bc24b6c29a814d05ea255c5178690805b004c002809f0506004c00280250d5a1ac419c9565299e00ac03081551dae027c0c5803b00721b3c016805b0bc212742078a5301ee26a202dc881102a52ec10584c880770ce404f8265005b4b6c87a402b92120a5c33480fe804b5594012800500261fa435988ed0d3e533c015836905220ce4414402b804a00143598085103e1a7c78988ed299e1fa4967802b005a0cfc499402d802653e401c80c7005a0f0c0c1870d086500b601c8c4c8057004c01286b3000a021440f869f1e26533c3f492cf005600e40638c251fa60a6c624839507361c340f185e301823fca015c025000a1acc34f801306722e12012c6ab0aee004c00f86630c3e1d24002c2e707820094009801f0d160b9c34695650e6a0f4400292cf0d36207ca7c802d06f90096173802525ba2202012c0130d620b9c34682df05ca127416a802b05ce500c356849d00261a2c343801f0d62248445d81c705ce1a34ab280248057050469f80390bfe0f1491b81e32a1a0cb43544025942a12040b3892525520cdc012827f0a7d0096ab28091090d0016009801f0d160b9c34686b3259e1a6ca7c802d0026007c34584570d6a4b3ca7c86b30d360254173956505ca1c540cd8403293204f400280252442455c90f8035014249d4901892712f1009637c8449241e073c8a74005833647cc8fb914523ea1d7c13d86b6800706ac02f4001800a00ac00180250b861704145803b1c7a1d1c7128001013618747278e2109c2087c4218849110622a402d859b1c921d742769512807738cc145802b0006009471e87471c4a09c404d8e4f17ce1ff44258001043e29b426884e11c9200ec71040018e8e000c71e809b1c9e000422480891c8100ee36094c68057533c00040038e8e1ac4001828b082e394a001c02b00063922015c15b1c7200ac154802509da1b04378872f1ca500ae154802509da1b0432886150c6a05ec3d488c50de200ac38a87330cc209c4719402b8002009437893310e2a09ac33040038002000c01d862d0049000e0018e388037001c3bc40038006134c26d80010e8e38840778e4e8007000c42187a90035000e01285c30b8a00ac7b884b1095e000c2f486b507c6105c71086c91ca500ae442885100370014729841703210016358874680031d1c01585dd0036020c3a38e1b0516170c2e08e4f08aa001400081930b3a22a442481ef00d61ac47a040018e8e020c000806b1d29001670d828b08aa00043a380fb05a2386c1458455005e171c2e185c50b82064c2ce88a7115622a43d487cd10923d242f28405000a044200dc28b01d6138426d8f5300363cf405d8f5b082e100442a87ff1c3601e47648e851e0501e614580eb09c2136c7a98025005601e495340bb851603ac27084db1ea602ec01240eb80020a2c70d8ea108aa134c74e801b1d2a03ec0758ea48037020c00d874681f70a2c30a8e1b005e105c14483e081d70094000828b1d42134c74e80bb8d82134475e40838106) (q (ReplayFast.packedGroup 6 0x11d450f412d890625f424740a98a1a1464054407b8e4601ea038c041000e0d5c009808503360d84359812d00e2329a096c75d051d044e34683f48223066c64b410994863272044c4830111041e0208ff281fb190407440f9800e0a5a075c0b90fe62252074c61f010d039e5ed9223177d0396355823a81bf052c0c740d3834e06c40cf40c983f607f455f40c38bf617cc04340b782b6413a05ad2e3063902ae2bb8099863a021a044c08909f613ac00e869d098a11fc0f680ab04124ac404c81ed0ad61e4c0f88013003e00743f780170e7902ae00e897d0d3a175a04cc7e90ace15ac0f6937b122d022606f8120806300c406d407792aa31cc63e859318dd00c661f8c31011230e200ed5652aba18a4926878d003a030c52f401d8c5249340058031003a1dc4526894f0a3a1a7448c401d8c52493400580310156030c92b83d900ee004c00e818f081a289c01c8291215e120c53d8099293e1b844b988890ada2eec63e8981042d026608983ab00410076314924d001601dc00888cd01561e34294801d0bfa101c05a8456803b103c452869d05f2007404c4077806218a4926801100160b3440890f510da104428e81c680630324314924d001a495c92c922b119a134405580c30f1a039403b8031016e186c11c865511aa1ffc3de8f5e816f3e6c07380e902221f243fd8f7d01a63a342a488530a9500c63c6925724b202ac06480c301ca01dc0e48629249a002c4668f8b204613440559257006209ac49d88590ee634dc0c7852907ca209c4b24077839203ac05b907102f22f6c226807714f644f2075cf9b04ce41fc5ed8453089a456c53d9154816f48ac07590e720ba184c0cb8bdb08a6113405b8a7b21c503ae32a81950c262f6c83e8453089a456453d915281cb18a452f924c819318a492680c30f1a297c0618f7701860324229844d2092030c53d904081930254314924d01861e3447240ab8156041a061c51709d60fa205bc0c921ca195489f40b5853a2202058c97510cd02ae31186410a16021c005852b298902a6171940903461eea04dc61f12b1021e003866c810709ec30b823080f7049c7cd40418336303c03d80130082088c3bf4041802e066c5b9801901b6004c0cd8af100261dfc0cd9239177e004c00c8041010e194404f808301350106009808509061acc0209352810f005c00c8085010e0ea477c830107822d9c17c864b06922fbc38940878336329c00b8019033603943d0835f033648e45df8017003202143228ca30b221c44323871f14ee02d495488b3115e1b540ed8131026609146508809113e1b9c9e88143050101ee00c819b00f62efc96d8017273e0b0c1b9407b8026062c04f819b002e2dcc009807b002e053c0c58019010a066c04386b30072120c1228095013601f43b2836f1606263c3d2858f083a0d7c32d815924f6415c1f88afd06422bfa04dcf7b04f644dc7b040878336005c00c8087012a01f43ee8f6b025a3d8413680b11ec5021e0cd8af0810701f404a407b802e00640cd8223010e026c041807b1605026e0cd8b70810f4b7437690ae810707ec95392dd0f8e0d5c1118219002e066c03d8aef15ea2bec05581710106341c0a8408383362bbc1dd81fb06ae062c0428afd024e042404d80eb027604dc91f8819262623bc69f8aff009603e4a39407b83f64a9c1ab92dd0446062c042819b061e322464180a9076e05c403d8135026e320464687110ef901ee04185ec8083066c0618eaa80774ba43f24035806a00e439a80a4806b09ac020807b077a00ec01a808704de245201dc03b25b60e42043c1ed03d61e5412f8306806b09ac020807b077a48ec0c689b9067600d42e5808704d6010403d83bd044626e201ac26b008201ec1de89b90446010403d83bd04d6063401a89b90676021e00c848f11023fca03dc26b122601041e387df03c6079c989808700f60e0c9bc40878fbe4e7c09783b480f74c4c03d8795071220fa03dc8970aed01061358953007209bc1e0872d0b9e09ac4a98039122648ec1ab83c5042a48dc96e82a300321acc04f8f6700820a3c47080a300f5010691d882702c2129201ac9a3075200d416a803b84c626e46f48932806b1a0c4e283890319006601a8039044e021c135869d00321a2c34388bb0082268c91d8161007602dc07b4041803200d41b28e5b05c63bca01dc019006a021c01c826b00760b6416a8f3e807700d401c864d00761ccc4a0403b810e1a7413580350d6600e400c868702c202dc113868b1176071c3ac89a3148e0014484803b13723cfc1de95028077021c34e803500321a1c01c82270d1622ec0e3890904d61acc0b087590bee268c2af85591dba025400290af00260a8c38a82d5023a0b641e281e50a4e14fc268803b24b24cf40b38bd8807727840cd80fd08aa2f1200cc087006a1a743598039044e09ac00c85fb049e193487a890311821d340b04019806a00e4135803b06ca00641988262807700d413591371de500d6358803503ce084c00f808704d61cd41e0869d0cce010423f86770076069439481cd2a8a03fc16a81b6806b1cd41e3402f805e00d47b040a584d603fc97480a482a3066c1aa40b5816a49f209dcf7f04da3e02075c5891f31022e0a8815316b1021e043826b01161a2c34380eb0d3e1aac01c8cb706ca0552075c68b0026007c34388bb0d1a) (ReplayFast.packedGroup 6 0x72c1e384f322fa4ae447080cfa476237a063cedd181e3b7489b800500820a32061c13d0d6500c6003803101861cd406b812122c23fcc020868d075e0dcc5ba80cf018d035e01880c3000e035ca1940318e6a00c2061c735000e279c00983bd01d204847f9804101860e9439395db065d03a634e8115031207cc535897d0a8a157c11b40c38026007c003873501860ebc1b983b1077a0e94086869d01d2045491e90c7135d043600389e7018621745ba85450eb6060c59940e9800e34fc0bb4031800e095c0ce800704ae00c496e810c80630cfc021800700261ac435580fd0d1a4b740cb80e9146e215c096857d006103a634680e901fa02d400b8b74833b001c30f8d3d095105fe30183230575043639a86b102fe190431f8625000e279c0868013003e005c1e2923706e607940f3852d2a3a2dd409080c6832f1ac40cb41959f6623d48164179832a0436346804380861cd40bc4043800e01043588ff30e6a48dc88f8013003e187c35586850526062407e85c913ce04043a6809f0592010c9288fa11fda20c40868801171d065e34f800701ae2d9a0cac0070449064640f825280db1a0403641878326061a069c0d30959062631f80e8826b3d8413e8f7a81cf039c5e1813481af187c355820e811f035c159808e830720e405d40cba1ea099203ac18325b601d461f8593186901d600981830ae230fc2c08189032214a461c81c300ea005c56d8b5f185e30dc06587a718650646281817b032216fc61c4191a9320ebc02082f324a601ac46f4189987e163461d4183975e060c2cc8c3e8307060c61d8013175e160c2ca8571003e06243a68f1d254e1a2434286ad031b265400b891506e506266368ae700fa526424e8ae718a614dc5b48c67019614a463a41838b1e2eba0c0c72f00360d7431f863d129105f682f90a909ca4272033c80d00cd05ee0dc81af078905e606182be8077189488f803a82cb296c0b2406980d207120bbc007047905760f5815c82e719ec50d41538c02054a0b8cb7b082505b62fe82c081c712cc071404385d2010a0b3c6030a9d059612888bc82b7001c37641598afe1db2087c2ab021d05564fe8fec82a717c44da413f844e04fa0a7c39d02970e9441a414389824262058c86f01622362012c677004a1a4421f80ff07ce13ac27d83eb003a13140a1814b265a4ac424d856a82971a74009801f00aa0cda0a1c69d0026007c14986b10f261d4423f82370fde139c2a24025801a009209dc013003e0f5c490413591e62c52099c7a3049904c640794c0823f1e8ca4840f786ca00d2062c0951ff5023e156808e812318a404a956507ce49343c684eb11c900fe08a8830806f05c4000402b9fda42547d040299dba00ac343868d0d160314a0f8011805200fc01b800d001613fc008852924a642bca9f840d05e62942008c4ff09de047c014803f002200342a2805501221a7407b80e90d62190411b40f781ee35140318ff681ef3fdc40f880d004237e420387e6818b00ac014868d02ca3b749b2941f0a6a0f947fb409180522204041c1211fe500f64bb834e805700fc07f92a7005600fc04880c50d5615dc30f80290022003400586432236004c0ea822b0d62214ca62812d1fe500ae0068037007e00f40148fe90fbe0a5c00580831ece207c4068d311bf203dc8d18c31194a06fc8d287190056036a07bc03f0052003440f880d1bf200dc7b38ff1089630c2041c03d0fbe086a014c131010604cc01f8135012a1ac41b18edd024e004c1b0803d006e00340059511005212741118529081a54fc04684610da6263413d841e805304c40998edd2a221b6c008868701061a2c4a5803f012a04d435686b106c6049c1b28361007a00dc014800d11021514416840701ee28ec230841908ee24aa09ac131010604cc008800b0d1604d41b283631dba049c09d86ab022a20b209dc6b308ae1a7418a4135826204cc76e9511293104c601e81311de604cc4748c01012204d41d283c0826b4a9c35441318122020c01f86ab026a031630f87e4812300f407c408382864a9c0a5814f028604ec1358133033600f401f803700520034005801304324b7476e8f9502620e9409386d90d620b7408e86ad028242bc04a8507140a09a452c80bf2a7e18cc39c92e30b3e14a423084190af2020c11a80e102d61fe43fb88230f5a087432f80a7298226344918717018a01f41778b5701222f520a7cd7d0275050e0a18165026604ec0a58b4f029e0044346803d052209140a1826b007e00dc014800d1dba03cc089868b0d0e23e40938483110205444f7812709a200fc01e8507033600a400686d30db6151411a82470a1e1fd43fb885311061eb42a48335095e414c81b81772055054604a850705220414326818f1bf211b411f84b904ba0b04148826b048e106408282eb01c1053e003813a829704ec1b68142827704ec0a1c133007a00fc00583c1078e03fc16e81e7079d04ee00b83730e6a00fc099801706e6006438a8edd024e0254346819b007a00dc014800d00161b6ca8885350d520a94a4f826110a61f4423084191f9a18dc04141378d3a3aea099c017008200f409980f8826b396c47383c9070a1542099c041010a066c01e800b06da0d840a080070d66120c32292dd04460ac2098c2192886178a07bc46701ed00be0178f311f5104be34f869b0d3a)))) (q (q (ReplayFast.packedGroup 6 0x1d42ee80411fed00c600280430082088c10c80131a7e23bc2e780310d5a4b7448c90f511c2099411785dd101a0ce40b980ac8063001410c822302ba34fc021804100265264aae8e9f1a8a00c496d8ed901961b1419c80448063001410c822300620cfc0f04031800a526411188ef0b9e0864018876f1e3a1dec22c81828063004c04f8005044634fc02194992aba3a7c6a288ef0b9e010410c90f5045e23f402240278232036a006c61f0132021c05a867d28e60192002c08f001a01047f98005002e004c01f808f001a010402c9137006202c42e781c700d2287403b8373004e23840408423158a1afc324806d12fe15a41144081901a2dd45c04027804e4b6c03cc0e71ecd01de00680f700d3023c006804100b2005c00980b10b9e0014018807911c201a41b280ce80d300340478041002e004c05885cf00b201e44708005007e00c41b988df158a1afc324897f12161d4a002c017002600c401c80b1001a023c020805900f2303c01f913721ea2204a1980810be6033400280770a560a3438d806901d6120203bc0771fed033600980310072003400b808f0082016444094330162071c607913706e6151459987d7051a027c21289a7246d02c639689b68103003487a808f0082016400b8013003e1a443a485cf122a26da03cc041003e1a14344802725b60154095830112320e7c84d403f801a023c020803f00b31ab47f9403f801a00fc0098041006228e402c80391ece039c00690f51022005c91c9237041606b44cb8a5b02ca0d942e78cbf0eb5016600b8059007e0034020807906e622042a68545140e11b438881c7010201b40cf83bd04160e8c7f54081801a043203cc017001a44dc0208079181e02c4146403f802e023c00680411fe61dbc34486850026007c356803f132a0dca02cc08f020e003600b868b01a2493400692fd019a220453786870d1a00c476e80d700b2020412b89a301aa2b5408b40818d1603441f383650101035e34580d107ce00c401c80d501020dca06acedd01a24bf4346808f029e03ea068c68d0d1600c4047835701aa0b9417192cd1dba03a401c80d101ae2d7c61d933d185645c45dd40d781aa0b8c76e8031019a03a401c80d1078a079434580130482003c966888114de1a1c346801f132a0d944d783f5028a4a1c23283250042046c06b40e981aa0b8c06683c503ce1a2c120800d0016220416c82d514de3cfc081836509022dd421d40d580260334537868b0d0e00c406a803900b22204346801f1dba03a4084811787ca2872084c5b9008e0192074c039149600141b280192476268c7b3880d02c235142ac84551fed0356346808f1dba045c06a814b01f5035600982bd0d1a03a406a8357185e036c0848c3a822f004c15e868d01d203541ab839d187603ec06d8c2f02133fdc028841f100503ee76e800501620ba2074c07700ea134404a802a81ab1a3406a80e9075e16e2074c013003e03343458a6f0d0e06343c9839d0d1a023c9548edd1069035676e80d1819a29bc346868b0b720f140f186a925521c0c08b40cd815e00c63588030811f023c021812109064b3a060c62901120f9a047c483011e00c600b8030811f120c05740818a8a0074a2d405f910253342da86890d0a00fc023853c807f1a243428a4e806b367401a8d7d00262cd45c48201006a001c04a803f1bb24a9ca2f90af06ae36346e488a1091a4fbc976403f80262cd45c48201012a125c7f9803f116a055c3e1835701a203341e0805f014e047467b405f802609d40ff403f80262cd424b803519d6047c6ed8a3d1bb900d601f82a318ba00d40098095007e017c7f98a6f110200146ec8b35040a36745c48f67018203440ed80a719ee0b5446680d51bba33141ab82750782023c04081ff0b7a0b5c0ca40d580264b6c34681fe8183004c59a87c10f861f4c45a8767023e36346ee81591cb500d601f803518b900fe04a803f1fe631746ed8d9d0cb61ac47fc403f80262cd401f8dc9091a367201fc483012a1a74048803f1b39017e009805e806b0a8c04a8219257200d476e81f7024e3e12057c017015d02ee4a287de815f02bc34586b30d3e042405d812e815f1a2c057924d001604dc35940af815e34dc35940af8d16004c00f803901fe02bc06082570d66051c9c684570d3a3aec00a817e818300e434687e9018102be07f868d0fd202bc060d2cf0852253c295812901d102be07f80fb0d161a3400982570d663b740a3869d1d762c741f7800b002a12b41208a1f2456141c61780d5103e241c3ea811b186203841768529018202ba07dc0130d663b7434e80fa825f04bc16f927d027904be9e5801315b6024403a812e827b0424ab293ca825f557450b40bb8fd234fc05d800b249a4f2a084c68b0fd2004c01c8d3f0d663b7405d812f1916002c9268e9f0482292c6a289c908a2110c7b940438e6a056c021407b821201ea096ca01200903a607480790235043689b8041051a303a074c0c700f2165c06b40c780f20d9411187350a6a14bc08d8127018e42bc61780e90906107c51f40e9919a0352063c535024e046c0028f5e816302c496e82dd25ba0d94297872d018d02c61ab801311220d940588c3b185630c403a85d511661f4c5af88a115b5035e2de8f96818f0ef418685150d3e16ba03cc20b1dba010491b83a70766031c9ef80790cf2) (q (ReplayFast.packedGroup 6 0x6676e80008023004c00f944b079a5462006c035090a3272000c0012a22003400080290022004c002836b024e3a1c256812301ea009c028800706da006434e86b3003e044c3c7806f0d160fac343868d057a15140a48df9080e061423088a500421ad4015828505b23f3431b90591fc2184c17680dd208500ae009801f000a0db434e8113000e1acc343868d0d1600bc0a84027800a001c006801106da006434e86b309060004014836b0246049c1b0868b07d61a34015802713ea50ca015c80d09fe01ac25f80211fed009e01383bd0026007c006800506da004400c869d000e1acc000802906d6048c07a80f10f1e3a1c037868b07d61a1c3468d45005604146fc82d913be0e4ca56402b82921512013c005000e0034008836d00321a74359848300020dac1b080290d160fac2ed83c508da0b8c40689f502810066440812104e63fca008c00d000200a40028007002642bc1b5822304320162000c019004e004429a822300010046013800506da0042013c005004e010c1394027801a00647f98089000a001c3f486870d1a207c01382e505b20b8c6a2804513a223f41cc94ad1fd5009e00680191fe602240028007103e134415e801304d605040188027005500c60098005191600e2013cff313aa11440aa8b1280030044356800d000a000496e82e3004e411c0a0800b14b1009e00680110026007c356800125ba0b8c00280190bba257c452824f0281000600885e1003214a42ee8005000e42bc006868d0d5a0fd40098793000200744c5850d0f36038a000c793002217743568019001a0014003800124ae0a144af8096800300040a08004800300442f0800d00020b9c1e2400180221774006868d0d5a0fd400c80270a1a00040079046804f0014915824501b61ce400885e1003214a42ee8007215e00fc006868d0d5a0fd424186870026007c1358357094e13ac25980e30a0e2294124875904b602cc3a588d708320bcc23081311246263401380e10e2e0bbc4e3807d0d262f52000c0050e7200442f080190a52177400390af007e003434686ad07ea120c009850d208e02441b087d90016036c1ab814d1406067c0b5800117b204e46a98cf11a8e03241d6400194be009c4d28201000233d42138cf8800308041dd80a7000202746944027962e2c1c58d8125157d0046006868d0d5a0fd400c80112aca411caae84eb07ca297a008c00d110200fc34686ad07ea0064343868b0026007c002800700aa15140e38027114a004420380310a1a4a94a32875b074a043c32983c48063011c2dc4027838e1b2c0b6895e803300340188037008600fc34686f30d5a2334009801f000a001c6ea89e5009a009c2a185170031013604592911f3500de002836d000a001c1b58037215e151a01bc00506d62e341b0800d0062004c440865725ba33dc1d283bb1632029c06d8bdf1a4e00dc69c4031919a001400380130062010c35982730d3a06447f9404386da0012018c00506da00fc00688cd0d1a1a2c009801f000a001c018845704e625c425d81990b7500fe1b58004804f177402f400d801a0134013800506c200fc02186ad06da0fd41b5862b0d2a43d440888810d22173c38985cf02ce25ac28c82090b710136002803f00260dac04f804d00e201e2026c00502820d8401386ad007e220402490f5048a010c1b5836d0026027c241800706ae041413485f5002a012ca2b848110a621ac1da89ef01460a3a021c6ad000a18a431881410092220201fc00506c2004c00f822321ea00fc3148631208e1d242898140807f001496e83b5004e1ab4111801306da0fd41b58361013e00fc0cd811100f6010c31586910a5207a2021c00700260414073898c807f004c0138005000e20441b090af25ba0ed4512809f007e278c6a2403f800a001c87a8223215e20342078a2d0209009e002802706da03cc139869d010500e61b08038804f00140798085007e001c40f869b169a173c9c6801306da0d8496e8219004e0b2c0a04027855e52f4013403f8c52001400386910d321aca01cc0f303ae35c2018c68d0ddd008e64e82c71a910066a60894d09ca53044d9894c802317f412d8152801b004c006801f000a0dac1b692dd0ef61dc4a4c80230d5a1a1434480930a850036002836d06d6008c2a34005800a004c00f8219044600c4345868d0d0e0f14171800d0d621ab424e818d007e00641b283f5007214a402681450022010c11080c500ea4162021c4d106661ab41d783a505ce0b8c346801f008630c403a805b208e13ac52f405ba4561a1c34682bd0a0e257c28688a50eb6157c31984610832221c3fa87f7104a1eb432f8f97205a0c7c096404380862872008c039000a086401883c50d1a003400c8365093a0ebc343868b0446005c009801100b312b42ed878f017d010e199922b13ba036c32d8f7b1f32061c8024039800a086401883c50d1a0034356801906ca0fd401f86b1075e0b9c17182dd002e23340938043007228741108a4b2522211422a89288087233c08d8f9a8033001401f80310d1a00343588219078a0e94111801704ae031c29a8733007200644668d3f02be158c033403f801a1774002400d8062001410c83c5074a1a3400b80af293203b439a800d04ad00c600280130082010c018803f293255748578ff30072207c02d403f8062001402180391862) (ReplayFast.packedGroup 5 0x6402083c1040e0f1a00cc19b192e0064a4581f906da0a0c6868007147a174c00f82db0e6e1b441ce809500c6353c1ff8d528033007c5a78001078e079400c811100021a1c345830b13f60d4a00cc00700020f0413984831afa0004953819b192e0b8c39d89ee802b1e34004400f801e00044a2800f015e004600080f8801f3fcc1b88ff3000e0102006c00102850026aae95650002030400886b124ae233482384eb14be003c006800920a63ec413e9012801f1ac40074011aaca18a4466924d09d6284a007c09100020a5c03a400d826a3daa005c18102f2006c321800a800b1ac4009801f000e0014355823b022a1a34ab280411061002e3c680fe800b0004009801f000e1a34072810102b600ec05282c9181d000e95380018002006400180210cf248e415a4003801e000496d8019102243d400186290142004c00f8749001a0084002814100162962007d565000700340018019001e00840028c97000e0414406400380020034007800302f60a32001c00d00024b6c00c8811002600140018011084a54bc0a040118006000496d8019102243d4008800d001e00840028007002609ac3cb806101b21394011801500ad008e1a085a0802b20ac0a0400380024b6c00c90f5001a003c0028015051a001c91b8141101a207c06f8002802b010c06d800125b6006440890f5002200340028007001e0f4c0c5801304d605c42518341207605f48bf913b0e1a0b14363400f800a0db400c808500024b6c87a8021000a004c1ab836106d648dc10580f3002a003c0cd85dd051d00560d38014801f00141b0800104164b6c00c8021102243d4008808506d6003c3e78015855e0502007c19b0e2625ac28c85290bb23272006c00125b6006440890f50026007c31586310d2a533c92586910e920284008800f0cee00540e381c927aa02a426685d90019005600280190c62000401092db21ea004c31588110142005448d924b001e05bc0038023215e009c348867702c6004434a818b246e1bfc6f2880d1399009e96d801306ae066c1b0836b051d008e4cf80158032000496d88110c56028400a40218046004c32b80208047001401f836d000a0b5405e8007215e0064000923704160e9c0e5819f140e172a010c1d7000900560798004801700540058005003250240a08053004254fc0119047000a001c74f811113d5008e0108017002a0064002800b2812050412a945704b2000496d90f51022004435690471102083415787cf0282012c027888104b2014c003872d0e2648dc294851901a609dc011402180320014005940902820964029804f0096000496d869d009212042f991dd0065))) (q (ReplayFast.packedGroup 4 0x2409d89090e721b4405d8ae118b2313462a82050b1a0682005c67708420004348862b0fbe304c5708c59189a315403f82050b1a0dfc0994009803200047f4801710250016003800d000225f4007861f02ee3fcc00c80050049001e005800d0002006c00e800700120a5c04d94cf24ae263401181750336267c13a8bbf03a2064c6a0894c8013003400e80071d3e00241ba8010803b010400a80228037007400c8ff28017008400580191fe6006400086b101f21f7c6268075133e3fda005c0150042000407c86870d160af40068023012a002c358888102ea05a42ee807503a1002e00080ff01f20034009801f20521d8474f8a2307b61aac00580ab0c86006c03a80b710f61c540e680730cfa08ca011c00d05ee3fca010c2e300020f0200ec00101dd0036000800d101e0082006c001001a001c14a802300022514011862b031e147400e802c80470044006c69d001a000430f80ab01fa19d40e6803d24760082006c001001a34fc010c01501fd0036857869d003a004c00f8001021608b405c94330cf2147c28b840724760d44967806b038e08ac0fa838d0d1618ac31388770c5e010402e87df0ad2036c006812b027e32fa00ec013003e0004344801d00421a7447f80fe80430074000880f01fd006e00393488033004c00c808d0002) (q (ReplayFast.packedGroup 2 0x1c000869d001a002427b848080130024000800b128a03e2005c0090cee000404d86908013003400286b100120054003880d012a000400587df00ea074400e868b02ea19dc24e869d0026007c13a85b908e6011c49093850a89002e0048001128a0072004c677000e001424e86b10d3a004c000800b0d16) (ReplayFast.packedGroup 1 0x28483001a000400a800301fe05dc95381208007001424180030185001600b8007000a0024009801f00021a14344849d0d3a015448c83c08013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37025 : (runProg 6 (evenMask 217) (s37025,get4 s37025 0) p37025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6239 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h4 h26 h68 h88 h90 h96 h100 h102 h108 h118 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u120 (R u96 Z3299 96) 120) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s37025 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R (R Z6812 u4 4) u68 68),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),Z4356,Z7769,(R u15 Z763 15)⟩,⟨Z1786,Z5167,Z1786,Z1786⟩,⟨(R u113 Z2533 113),Z5828,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z267,Z3696,Z6917,Z267⟩,⟨(R Z994 u4 4),(R Z4602 u102 102),(R Z994 u4 4),(R Z994 u4 4)⟩,⟨Z2029,Z5314,Z2029,Z2029⟩,⟨(R u113 Z2744 113),Z6091,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z455,Z3974,Z7131,Z455⟩,⟨Z1174,Z4795,Z1174,Z1174⟩,⟨(R u108 Z2176 108),(R (R Z5430 u26 26) u90 90),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3045 127),(R Z6379 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4158,Z7413,(R u79 Z657 79)⟩,⟨Z1471,Z4965,Z1471,Z1471⟩,⟨Z2356,(R (R Z5582 u26 26) u90 90),Z2356,Z2356⟩,⟨(R u63 Z3233 63),(R (R Z6732 u4 4) u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3546,(R (R Z6836 u4 4) u68 68),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4396 u26 26) u90 90),Z7829,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,Z5207,Z1871,Z1871⟩,⟨(R u113 Z2569 113),(R (R Z5959 u4 4) u68 68),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3735,(R Z6951 u88 88),(R Z298 u102 102)⟩,⟨Z1046,Z4666,Z1046,Z1046⟩,⟨(R u120 Z2066 120),(R (R Z5335 u26 26) u90 90),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u127 Z2846 127),Z6155,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z503,(R Z4010 u100 100),Z7191,Z503⟩,⟨(R Z1260 u26 26),(R (R Z4824 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2225 108),(R (R (R Z5511 u26 26) u90 90) u100 100),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3096 u44 44),Z6536,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z696,Z4206,(R Z7527 u88 88),Z696⟩,⟨Z1510,(R Z5024 u102 102),Z1510,Z1510⟩,⟨Z2377,(R (R Z5756 u100 100) u102 102),Z2377,Z2377⟩,⟨(R u63 Z3265 63),(R (R (R Z6750 u4 4) u68 68) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R (R Z6857 u4 4) u68 68),(R u65 Z71 65)⟩,⟨(R Z914 u90 90),Z4440,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1923,(R Z5237 u100 100),Z1923,Z1923⟩,⟨(R u113 Z2623 113),(R (R Z5999 u4 4) u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z353,Z3773,Z7001,Z353⟩,⟨Z1078,(R Z4741 u100 100),Z1078,Z1078⟩,⟨Z2121,(R Z5382 u102 102),Z2121,Z2121⟩,⟨(R u113 Z2946 113),Z6203,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z545 79),Z4056,Z7244,(R u79 Z545 79)⟩,⟨Z1370,Z4879,Z1370,Z1370⟩,⟨(R u108 Z2291 108),(R (R Z5530 u26 26) u90 90),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u63 Z3128 63),Z6591,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z718,Z4262,Z7612,Z718⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),Z5075,(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5779 u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3394,(R (R Z6768 u4 4) u68 68),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3663,Z6891,(R u65 Z221 65)⟩,⟨Z964,(R (R Z4556 u100 100) u102 102),Z964,Z964⟩,⟨Z2001,(R Z5281 u102 102),Z2001,Z2001⟩,⟨Z2671,Z6040,Z2671,Z2671⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3863,Z7042,(R (R Z405 u68 68) u88 88)⟩,⟨Z1119,(R Z4774 u100 100),Z1119,Z1119⟩,⟨Z2154,Z5406,Z2154,Z2154⟩,⟨Z2994,Z6279,Z2994,Z2994⟩⟩,⟨⟨Z603,Z4108,Z7291,Z603⟩,⟨(R u96 Z1425 96),(R Z4927 u100 100),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2339,(R (R (R Z5558 u26 26) u90 90) u102 102),Z2339,Z2339⟩,⟨(R Z3198 u54 54),(R (R Z6714 u4 4) u68 68),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z741 15),Z4300,Z7734,(R u15 Z741 15)⟩,⟨Z1735,(R (R Z5109 u26 26) u90 90),Z1735,Z1735⟩,⟨(R u108 Z2498 108),(R Z5803 u102 102),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3454,(R (R Z6789 u4 4) u68 68),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3510,(R (R Z6818 u4 4) u68 68),(R u1 Z18 1)⟩,⟨(R u79 Z786 79),(R (R Z4374 u26 26) u90 90),Z7795,(R u79 Z786 79)⟩,⟨Z1809,Z5186,Z1809,Z1809⟩,⟨(R u113 Z2537 113),Z5838,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z272,Z3703,(R Z6932 u88 88),Z272⟩,⟨Z1005,(R Z4618 u102 102),Z1005,Z1005⟩,⟨Z2034,Z5319,Z2034,Z2034⟩,⟨(R u120 (R u118 Z2790 118) 120),(R Z6115 u88 88),(R u120 (R u118 Z2790 118) 120),(R u120 (R u118 Z2790 118) 120)⟩⟩,⟨⟨Z472,Z3984,Z7145,Z472⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z4803 u100 100),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2181,Z5442,Z2181,Z2181⟩,⟨(R u127 Z3056 127),Z6419,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z669,Z4170,Z7485,Z669⟩,⟨Z1482,(R (R (R Z4970 u26 26) u90 90) u102 102),Z1482,Z1482⟩,⟨Z2360,(R Z5613 u100 100),Z2360,Z2360⟩,⟨(R u63 Z3238 63),(R (R Z6736 u4 4) u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z35,Z3560,(R (R Z6841 u4 4) u68 68),Z35⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4405 u26 26) u90 90),Z7850,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1885,Z5218,Z1885,Z1885⟩,⟨(R u118 (R u113 Z2573 113) 118),(R (R Z5968 u4 4) u68 68),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3746,(R Z6958 u88 88),(R u15 Z309 15)⟩,⟨Z1053,Z4680,Z1053,Z1053⟩,⟨Z2084,(R Z5342 u100 100),Z2084,Z2084⟩,⟨(R u127 Z2852 127),Z6167,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z509 u90 90),Z4018,Z7201,(R Z509 u90 90)⟩,⟨(R Z1282 u90 90),(R Z4860 u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2269 108),(R (R Z5515 u26 26) u90 90),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3105 108),Z6544,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z704,Z4224,(R Z7540 u88 88),Z704⟩,⟨(R u96 Z1530 96),Z5031,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2384,(R Z5761 u100 100),Z2384,Z2384⟩,⟨Z3318,(R (R Z6754 u4 4) u68 68),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,(R (R Z6863 u4 4) u68 68),(R u1 Z104 1)⟩,⟨Z924,Z4456,Z924,Z924⟩,⟨Z1929,(R Z5248 u100 100),Z1929,Z1929⟩,⟨(R u113 Z2634 113),(R (R Z6007 u4 4) u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z374 u4 4),Z3800,Z7010,(R Z374 u4 4)⟩,⟨Z1084,Z4751,Z1084,Z1084⟩,⟨Z2131,(R Z5386 u102 102),Z2131,Z2131⟩,⟨(R u113 Z2955 113),Z6219,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4066 u26 26) u90 90),Z7254,(R u79 Z556 79)⟩,⟨Z1382,Z4889,Z1382,Z1382⟩,⟨Z2295,(R (R (R Z5544 u26 26) u90 90) u100 100),Z2295,Z2295⟩,⟨(R u127 Z3151 127),Z6608,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z722,(R Z4274 u100 100),Z7689,Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5083,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5789 u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3417,(R (R Z6772 u4 4) u68 68),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3672,Z6900,(R u65 Z232 65)⟩,⟨Z969,(R Z4564 u100 100),Z969,Z969⟩,⟨Z2007,Z5288,Z2007,Z2007⟩,⟨(R u120 Z2686 120),Z6051,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3874,Z7052,(R u1 Z415 1)⟩,⟨(R Z1123 u88 88),Z4780,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u108 Z2163 108),Z5414,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3008,Z6311,Z3008,Z3008⟩⟩,⟨⟨(R Z612 u68 68),Z4126,Z7354,(R Z612 u68 68)⟩,⟨Z1429,Z4932,Z1429,Z1429⟩,⟨Z2343,(R (R Z5562 u26 26) u90 90),Z2343,Z2343⟩,⟨(R u118 Z3208 118),(R (R Z6718 u4 4) u68 68),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4313 u26 26) u90 90),Z7742,(R u79 Z746 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5114 u26 26) u90 90),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2511 49),(R Z5809 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3460,(R (R (R Z6794 u4 4) u68 68) u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,(R (R Z6822 u4 4) u68 68),(R u65 Z22 65)⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R (R Z4383 u26 26) u90 90) u100 100),Z7804,(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1815 u100 100),Z5195,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2541,Z5853,Z2541,Z2541⟩⟩,⟨⟨Z281,Z3715,Z6937,Z281⟩,⟨(R (R Z1019 u68 68) u88 88),Z4632,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2041,Z5326,Z2041,Z2041⟩,⟨(R u118 (R Z2804 u102 102) 118),Z6131,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z3993 u26 26) u90 90),Z7159,(R Z484 u26 26)⟩,⟨Z1194,(R (R Z4814 u26 26) u90 90),Z1194,Z1194⟩,⟨Z2204,(R Z5469 u100 100),Z2204,Z2204⟩,⟨(R u127 Z3063 127),Z6495,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z688,Z4186,(R Z7512 u88 88),Z688⟩,⟨Z1493,(R (R Z4974 u26 26) u90 90),Z1493,Z1493⟩,⟨Z2364,(R Z5624 u102 102),Z2364,Z2364⟩,⟨(R u63 Z3247 63),(R (R Z6740 u4 4) u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,(R (R Z6847 u4 4) u68 68),(R u1 Z43 1)⟩,⟨(R Z885 u26 26),(R (R Z4413 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1897,(R (R (R Z5226 u26 26) u90 90) u102 102),Z1897,Z1897⟩,⟨(R u113 Z2577 113),(R (R Z5979 u4 4) u68 68),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3759,Z6978,(R u79 Z334 79)⟩,⟨Z1064,Z4706,Z1064,Z1064⟩,⟨Z2105,Z5348,Z2105,Z2105⟩,⟨(R u120 (R u118 Z2897 118) 120),(R Z6177 u88 88),(R u120 (R u118 Z2897 118) 120),(R u120 (R u118 Z2897 118) 120)⟩⟩,⟨⟨(R u15 Z513 15),Z4028,(R Z7206 u88 88),(R u15 Z513 15)⟩,⟨Z1287,(R Z4867 u100 100),Z1287,Z1287⟩,⟨(R u108 Z2275 108),(R (R Z5520 u26 26) u90 90),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3112,Z6556,Z3112,Z3112⟩⟩,⟨⟨Z709,Z4238,(R Z7549 u88 88),Z709⟩,⟨(R u96 Z1541 96),(R Z5063 u100 100),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2393,(R Z5768 u100 100),Z2393,Z2393⟩,⟨Z3325,(R (R Z6758 u4 4) u68 68),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,(R (R Z6870 u4 4) u68 68),(R u65 Z129 65)⟩,⟨Z940,Z4484,Z940,Z940⟩,⟨Z1937,(R Z5271 u100 100),Z1937,Z1937⟩,⟨Z2647,(R (R Z6016 u4 4) u68 68),Z2647,Z2647⟩⟩,⟨⟨(R Z378 u4 4),Z3847,Z7016,(R Z378 u4 4)⟩,⟨Z1093,(R Z4758 u100 100),Z1093,Z1093⟩,⟨Z2136,Z5391,Z2136,Z2136⟩,⟨Z2965,(R Z6239 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z586 u4 4),(R Z4084 u100 100),Z7268,(R Z586 u4 4)⟩,⟨(R Z1390 u95 95),Z4894,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2319,(R (R (R Z5549 u26 26) u90 90) u100 100),Z2319,Z2319⟩,⟨(R u127 Z3162 127),Z6628,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4284,Z7705,(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5092 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2454,(R Z5794 u102 102),Z2454,Z2454⟩,⟨Z3433,(R (R Z6778 u4 4) u68 68),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3682,Z6906,(R u65 Z239 65)⟩,⟨Z974,(R Z4576 u100 100),Z974,Z974⟩,⟨Z2015,Z5296,Z2015,Z2015⟩,⟨(R u49 Z2719 49),Z6067,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3879,(R Z7084 u88 88),(R u65 Z437 65)⟩,⟨Z1136,(R (R Z4785 u26 26) u90 90),Z1136,Z1136⟩,⟨Z2167,(R (R (R Z5421 u26 26) u90 90) u100 100),Z2167,Z2167⟩,⟨(R Z3015 u90 90),Z6335,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4133 u26 26) u90 90),Z7380,(R u15 Z621 15)⟩,⟨Z1440,Z4937,Z1440,Z1440⟩,⟨Z2348,(R (R Z5570 u26 26) u90 90),Z2348,Z2348⟩,⟨(R u118 Z3212 118),(R (R Z6722 u4 4) u68 68),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u79 Z751 79),Z4320,Z7748,(R u79 Z751 79)⟩,⟨Z1765,(R Z5153 u100 100),Z1765,Z1765⟩,⟨(R u113 Z2525 113),(R Z5816 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3465,(R (R (R Z6798 u4 4) u68 68) u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3536,(R (R Z6829 u4 4) u68 68),(R u65 Z26 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z4390 u26 26) u90 90),Z7816,(R u96 (R u79 Z794 79) 96)⟩,⟨Z1824,Z5201,Z1824,Z1824⟩,⟨(R u49 Z2549 49),Z5865,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z294,Z3721,(R Z6947 u88 88),Z294⟩,⟨Z1023,Z4648,Z1023,Z1023⟩,⟨(R Z2051 u56 56),(R (R (R Z5331 u26 26) u90 90) u102 102),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6140,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨Z492,Z3998,Z7181,Z492⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z4819 u26 26) u90 90),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u108 Z2218 108),Z5484,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3086,Z6511,Z3086,Z3086⟩⟩,⟨⟨Z692,Z4196,(R Z7521 u88 88),Z692⟩,⟨(R Z1497 u95 95),(R Z4981 u100 100),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2368,Z5694,Z2368,Z2368⟩,⟨(R u127 Z3257 127),(R (R Z6745 u4 4) u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3593,(R (R Z6852 u4 4) u68 68),(R u65 Z67 65)⟩,⟨(R Z889 u26 26),(R (R Z4418 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1918 u102 102),(R (R Z5230 u26 26) u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2607 49),(R (R Z5991 u4 4) u68 68),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3763,Z6995,(R u79 Z343 79)⟩,⟨Z1074,Z4733,Z1074,Z1074⟩,⟨Z2112,(R (R Z5373 u100 100) u102 102),Z2112,Z2112⟩,⟨(R u49 Z2921 49),Z6195,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z531 15),Z4042,(R Z7212 u88 88),(R u15 Z531 15)⟩,⟨Z1363,(R Z4871 u102 102),Z1363,Z1363⟩,⟨(R u108 Z2284 108),(R (R Z5525 u26 26) u90 90),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3124,Z6572,Z3124,Z3124⟩⟩,⟨⟨Z714,Z4254,(R Z7563 u88 88),Z714⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5069,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2398 u102 102),(R Z5774 u100 100),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3378,(R (R Z6764 u4 4) u68 68),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3656,(R (R Z6880 u4 4) u68 68),(R u1 Z200 1)⟩,⟨Z951,Z4500,Z951,Z951⟩,⟨(R Z1948 u54 54),(R Z5276 u100 100),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2663,(R (R Z6028 u4 4) u68 68),Z2663,Z2663⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3858,Z7026,(R (R Z400 u68 68) u88 88)⟩,⟨(R u118 Z1109 118),Z4769,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2144,Z5396,Z2144,Z2144⟩,⟨(R Z2987 u26 26),Z6256,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4094,Z7275,(R (R Z591 u4 4) u44 44)⟩,⟨Z1402,(R Z4911 u100 100),Z1402,Z1402⟩,⟨Z2329,(R (R (R Z5553 u26 26) u90 90) u102 102),Z2329,Z2329⟩,⟨(R u127 Z3166 127),Z6672,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4292,Z7714,(R u15 Z734 15)⟩,⟨Z1712,(R (R (R Z5105 u26 26) u90 90) u100 100),Z1712,Z1712⟩,⟨Z2478,(R Z5798 u102 102),Z2478,Z2478⟩,⟨Z3439,(R (R Z6782 u4 4) u68 68),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z256,Z3689,Z6910,Z256⟩,⟨Z981,(R Z4593 u102 102),Z981,Z981⟩,⟨Z2024,Z5302,Z2024,Z2024⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6075,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u65 Z447 65),Z3884,(R Z7091 u88 88),(R u65 Z447 65)⟩,⟨Z1155,(R Z4790 u102 102),Z1155,Z1155⟩,⟨Z2172,(R (R Z5425 u26 26) u90 90),Z2172,Z2172⟩,⟨(R u63 Z3023 63),(R Z6364 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4142,(R Z7402 u88 88),(R u79 Z646 79)⟩,⟨Z1465,Z4944,Z1465,Z1465⟩,⟨Z2352,(R (R Z5576 u26 26) u90 90),Z2352,Z2352⟩,⟨Z3222,(R (R Z6727 u4 4) u68 68),Z3222,Z3222⟩⟩,⟨⟨Z758,Z4340,Z7755,Z758⟩,⟨Z1782,(R Z5160 u102 102),Z1782,Z1782⟩,⟨(R u113 Z2529 113),Z5823,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3491,(R (R (R Z6803 u4 4) u68 68) u88 88),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,(R (R Z6814 u4 4) u68 68),(R u1 Z5 1)⟩,⟨(R u15 Z765 15),Z4368,Z7778,(R u15 Z765 15)⟩,⟨Z1789,Z5174,Z1789,Z1789⟩,⟨(R u113 Z2534 113),Z5830,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z268,Z3697,(R Z6918 u88 88),Z268⟩,⟨(R Z996 u4 4),(R Z4604 u102 102),(R Z996 u4 4),(R Z996 u4 4)⟩,⟨Z2030,Z5315,Z2030,Z2030⟩,⟨(R u113 Z2745 113),Z6103,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z459,Z3976,Z7133,Z459⟩,⟨(R (R Z1176 u88 88) u95 95),Z4797,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u108 Z2177 108),Z5431,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3049 127),(R Z6387 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4160,Z7446,(R u79 Z658 79)⟩,⟨Z1478,(R (R Z4966 u26 26) u90 90),Z1478,Z1478⟩,⟨Z2357,(R (R Z5583 u26 26) u90 90),Z2357,Z2357⟩,⟨(R u63 Z3234 63),(R (R Z6733 u4 4) u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3547,(R (R Z6838 u4 4) u68 68),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4398 u26 26) u90 90),Z7831,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1873,(R (R Z5208 u26 26) u90 90),Z1873,Z1873⟩,⟨(R u113 Z2570 113),(R (R Z5960 u4 4) u68 68),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3739,(R Z6952 u88 88),(R Z299 u102 102)⟩,⟨Z1048,Z4672,Z1048,Z1048⟩,⟨(R u120 Z2076 120),(R (R Z5336 u26 26) u90 90),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u127 Z2847 127),Z6156,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4012 u100 100),Z7192,(R Z506 u90 90)⟩,⟨Z1274,(R (R Z4825 u26 26) u90 90),Z1274,Z1274⟩,⟨Z2229,(R (R (R Z5512 u26 26) u90 90) u102 102),Z2229,Z2229⟩,⟨(R Z3097 u44 44),Z6539,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z697,(R Z4214 u100 100),(R Z7528 u88 88),Z697⟩,⟨Z1520,(R Z5025 u102 102),Z1520,Z1520⟩,⟨Z2378,(R (R Z5757 u100 100) u102 102),Z2378,Z2378⟩,⟨(R u63 Z3267 63),(R (R Z6751 u4 4) u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3632,(R (R Z6859 u4 4) u68 68),(R Z87 u68 68)⟩,⟨(R Z915 u90 90),Z4442,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1925,(R Z5238 u102 102),Z1925,Z1925⟩,⟨(R u113 Z2624 113),(R (R Z6000 u4 4) u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z356,Z3774,Z7005,Z356⟩,⟨Z1079,(R Z4742 u102 102),Z1079,Z1079⟩,⟨Z2125,(R Z5383 u102 102),Z2125,Z2125⟩,⟨(R u113 Z2947 113),Z6204,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4058,Z7249,(R u79 Z550 79)⟩,⟨Z1371,Z4883,Z1371,Z1371⟩,⟨(R u108 (R Z2292 u100 100) 108),(R (R Z5531 u26 26) u90 90),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u63 Z3137 63),Z6603,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z719,Z4264,Z7645,Z719⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5078 u100 100),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5781 u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3395,(R (R Z6769 u4 4) u68 68),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3665,Z6893,(R u65 Z225 65)⟩,⟨Z965,(R Z4558 u100 100),Z965,Z965⟩,⟨Z2002,(R Z5283 u102 102),Z2002,Z2002⟩,⟨(R u120 Z2678 120),Z6043,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z406,Z3866,Z7045,Z406⟩,⟨(R u118 Z1120 118),(R Z4775 u102 102),(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2155,Z5407,Z2155,Z2155⟩,⟨Z2997,Z6280,Z2997,Z2997⟩⟩,⟨⟨(R u108 Z604 108),Z4120,(R Z7293 u88 88),(R u108 Z604 108)⟩,⟨(R u96 Z1426 96),(R Z4928 u102 102),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2340,(R (R Z5559 u26 26) u90 90),Z2340,Z2340⟩,⟨Z3200,(R (R Z6715 u4 4) u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z742 79),Z4306,Z7737,(R u79 Z742 79)⟩,⟨Z1736,(R (R Z5110 u26 26) u90 90),Z1736,Z1736⟩,⟨(R Z2504 u128 128),(R Z5805 u102 102),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3455,(R (R Z6790 u4 4) u68 68),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3512,(R (R Z6819 u4 4) u68 68),(R u65 Z19 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R Z4376 u26 26) u90 90),Z7797,(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1812 u100 100),Z5189,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2538 113),Z5839,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z273,Z3704,Z6934,Z273⟩,⟨Z1011,(R Z4620 u102 102),Z1011,Z1011⟩,⟨Z2035,Z5320,Z2035,Z2035⟩,⟨(R u120 (R u118 Z2792 118) 120),(R Z6116 u88 88),(R u120 (R u118 Z2792 118) 120),(R u120 (R u118 Z2792 118) 120)⟩⟩,⟨⟨(R Z480 u26 26),Z3986,Z7146,(R Z480 u26 26)⟩,⟨Z1183,Z4805,Z1183,Z1183⟩,⟨Z2182,(R (R Z5464 u100 100) u102 102),Z2182,Z2182⟩,⟨(R u127 Z3057 127),Z6448,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z671,Z4172,(R Z7490 u88 88),Z671⟩,⟨Z1483,(R (R Z4971 u26 26) u90 90),Z1483,Z1483⟩,⟨Z2361,(R Z5615 u100 100),Z2361,Z2361⟩,⟨(R u63 Z3239 63),(R (R Z6737 u4 4) u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3561,(R (R Z6842 u4 4) u68 68),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4406 u26 26) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1893,(R (R Z5222 u26 26) u90 90),Z1893,Z1893⟩,⟨(R u118 (R u113 Z2574 113) 118),(R (R Z5972 u4 4) u68 68),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R u15 Z320 15),Z3749,Z6961,(R u15 Z320 15)⟩,⟨Z1057,Z4692,Z1057,Z1057⟩,⟨Z2095,(R Z5343 u102 102),Z2095,Z2095⟩,⟨(R u120 (R u118 Z2886 118) 120),Z6168,(R u120 (R u118 Z2886 118) 120),(R u120 (R u118 Z2886 118) 120)⟩⟩,⟨⟨(R Z510 u90 90),Z4020,(R Z7202 u88 88),(R Z510 u90 90)⟩,⟨(R Z1283 u90 90),(R Z4861 u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 Z2271 108),(R (R Z5516 u26 26) u90 90),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3106,Z6547,Z3106,Z3106⟩⟩,⟨⟨Z705,Z4228,(R Z7542 u88 88),Z705⟩,⟨Z1534,Z5057,Z1534,Z1534⟩,⟨Z2386,(R Z5762 u100 100),Z2386,Z2386⟩,⟨Z3319,(R (R Z6755 u4 4) u68 68),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R (R Z6865 u4 4) u68 68),(R u65 Z126 65)⟩,⟨Z927,Z4468,Z927,Z927⟩,⟨Z1931,(R Z5249 u102 102),Z1931,Z1931⟩,⟨(R u113 Z2635 113),(R (R Z6008 u4 4) u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z375 u4 4),Z3823,Z7012,(R Z375 u4 4)⟩,⟨Z1087,Z4752,Z1087,Z1087⟩,⟨Z2133,(R Z5388 u102 102),Z2133,Z2133⟩,⟨(R u113 Z2956 113),Z6220,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4068 u26 26) u90 90),Z7256,(R u79 Z557 79)⟩,⟨Z1387,Z4890,Z1387,Z1387⟩,⟨Z2300,(R (R (R Z5545 u26 26) u90 90) u100 100),Z2300,Z2300⟩,⟨(R u127 Z3152 127),Z6615,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z723,(R Z4276 u100 100),Z7690,Z723⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5084,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5790 u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3418,(R (R Z6773 u4 4) u68 68),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3677,Z6901,(R u65 Z233 65)⟩,⟨Z970,(R Z4568 u100 100),Z970,Z970⟩,⟨Z2009,Z5291,Z2009,Z2009⟩,⟨(R u120 Z2691 120),Z6056,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u1 Z423 1),Z3875,Z7067,(R u1 Z423 1)⟩,⟨Z1129,Z4782,Z1129,Z1129⟩,⟨(R u108 Z2164 108),Z5417,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3012,Z6312,Z3012,Z3012⟩⟩,⟨⟨Z618,Z4128,Z7355,Z618⟩,⟨(R u96 Z1437 96),Z4933,(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨Z2344,(R (R Z5564 u26 26) u90 90),Z2344,Z2344⟩,⟨Z3209,(R (R Z6719 u4 4) u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4314 u26 26) u90 90),Z7744,(R u79 Z747 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5148 u100 100) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2515 49),(R Z5810 u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3462,(R (R (R Z6795 u4 4) u68 68) u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,(R (R Z6823 u4 4) u68 68),(R u65 Z23 65)⟩,⟨(R u79 Z791 79),(R (R (R Z4384 u26 26) u90 90) u100 100),Z7807,(R u79 Z791 79)⟩,⟨Z1817,(R Z5198 u100 100),Z1817,Z1817⟩,⟨(R u49 Z2543 49),Z5855,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z284,Z3716,Z6939,Z284⟩,⟨(R Z1020 u68 68),Z4634,(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z2043,(R (R Z5327 u26 26) u90 90),Z2043,Z2043⟩,⟨Z2806,Z6132,Z2806,Z2806⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z3994 u26 26) u90 90),Z7162,(R Z485 u26 26)⟩,⟨(R (R Z1204 u32 32) u56 56),(R (R (R Z4816 u26 26) u90 90) u100 100),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨(R Z2212 u44 44),(R Z5471 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3068,Z6496,Z3068,Z3068⟩⟩,⟨⟨Z689,Z4188,(R Z7514 u88 88),Z689⟩,⟨(R Z1494 u95 95),(R (R Z4975 u26 26) u90 90),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2365,(R (R Z5663 u100 100) u102 102),Z2365,Z2365⟩,⟨(R u127 Z3253 127),(R (R Z6741 u4 4) u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,(R (R Z6848 u4 4) u68 68),(R u1 Z44 1)⟩,⟨(R Z886 u26 26),(R (R Z4414 u26 26) u90 90),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1911,(R (R Z5227 u26 26) u90 90),Z1911,Z1911⟩,⟨Z2594,(R (R Z5983 u4 4) u68 68),Z2594,Z2594⟩⟩,⟨⟨(R u79 Z335 79),Z3760,Z6992,(R u79 Z335 79)⟩,⟨Z1070,Z4708,Z1070,Z1070⟩,⟨Z2107,Z5350,Z2107,Z2107⟩,⟨(R (R u120 (R Z2910 u88 88) 120) u128 128),(R Z6180 u88 88),(R (R u120 (R Z2910 u88 88) 120) u128 128),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u15 Z517 15),Z4032,(R Z7207 u88 88),(R u15 Z517 15)⟩,⟨Z1341,(R Z4868 u102 102),Z1341,Z1341⟩,⟨(R u108 Z2278 108),(R (R (R Z5522 u26 26) u90 90) u100 100),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3113 108),Z6559,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z710,Z4240,(R Z7551 u88 88),Z710⟩,⟨(R u96 Z1542 96),(R Z5064 u102 102),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R Z2395 u102 102),(R Z5769 u100 100),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3327,(R (R Z6760 u4 4) u68 68),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,(R (R Z6871 u4 4) u68 68),(R u65 Z130 65)⟩,⟨Z948,Z4492,Z948,Z948⟩,⟨Z1939,(R Z5272 u100 100),Z1939,Z1939⟩,⟨Z2655,(R (R Z6019 u4 4) u68 68),Z2655,Z2655⟩⟩,⟨⟨(R Z379 u4 4),Z3848,Z7018,(R Z379 u4 4)⟩,⟨(R Z1100 u54 54),Z4761,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2141,Z5392,Z2141,Z2141⟩,⟨Z2966,(R Z6240 u88 88),Z2966,Z2966⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R Z4086 u102 102),Z7269,(R (R Z587 u4 4) u44 44)⟩,⟨(R Z1392 u95 95),Z4896,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2326,(R (R (R Z5550 u26 26) u90 90) u100 100),Z2326,Z2326⟩,⟨(R u127 Z3163 127),Z6659,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4286,Z7706,(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5093 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2475 u44 44),(R Z5795 u102 102),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3434,(R (R (R Z6779 u4 4) u68 68) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z244,Z3683,Z6907,Z244⟩,⟨Z975,(R Z4588 u100 100),Z975,Z975⟩,⟨Z2016,Z5297,Z2016,Z2016⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6068,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R Z7085 u88 88),(R u65 Z440 65)⟩,⟨Z1141,Z4786,Z1141,Z1141⟩,⟨Z2168,(R (R (R Z5422 u26 26) u90 90) u102 102),Z2168,Z2168⟩,⟨(R Z3016 u90 90),Z6336,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4134 u26 26) u90 90),Z7382,(R u15 Z622 15)⟩,⟨(R Z1444 u90 90),(R (R Z4938 u26 26) u90 90),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2349,(R (R Z5571 u26 26) u90 90),Z2349,Z2349⟩,⟨Z3213,(R (R Z6723 u4 4) u68 68),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z753 79),Z4324,Z7750,(R u79 Z753 79)⟩,⟨Z1770,(R Z5156 u100 100),Z1770,Z1770⟩,⟨(R u113 Z2526 113),Z5817,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3467,(R (R (R Z6799 u4 4) u68 68) u88 88),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3538,(R (R Z6830 u4 4) u68 68),(R u65 Z27 65)⟩,⟨Z811,(R (R Z4392 u26 26) u90 90),Z7819,Z811⟩,⟨Z1830,Z5202,Z1830,Z1830⟩,⟨(R u49 Z2550 49),(R (R Z5955 u4 4) u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3722,(R Z6948 u88 88),(R Z295 u102 102)⟩,⟨Z1025,Z4656,Z1025,Z1025⟩,⟨(R Z2055 u56 56),(R (R Z5332 u26 26) u90 90),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6143,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨Z496,Z4000,Z7187,Z496⟩,⟨Z1235,(R (R Z4820 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u108 Z2219 108),Z5486,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3092 u44 44),Z6519,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z693,(R (R Z4198 u26 26) u90 90),(R Z7523 u88 88),Z693⟩,⟨(R Z1499 u95 95),(R Z5015 u100 100),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2369,(R (R Z5753 u100 100) u102 102),Z2369,Z2369⟩,⟨(R u127 Z3258 127),(R (R Z6747 u4 4) u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,(R (R Z6853 u4 4) u68 68),(R u65 Z68 65)⟩,⟨(R Z911 u90 90),(R (R Z4420 u26 26) u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z1919 u102 102),(R (R Z5231 u26 26) u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2610 49),(R (R Z5992 u4 4) u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3764,Z6997,(R u79 Z344 79)⟩,⟨Z1075,Z4734,Z1075,Z1075⟩,⟨Z2113,(R Z5375 u100 100),Z2113,Z2113⟩,⟨(R u49 Z2932 49),Z6196,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z539 79),Z4046,(R Z7214 u88 88),(R u79 Z539 79)⟩,⟨Z1364,(R Z4872 u102 102),Z1364,Z1364⟩,⟨(R u108 Z2287 108),(R (R Z5526 u26 26) u90 90),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3125 63),Z6579,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z715,Z4256,Z7578,Z715⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5072,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2399 u102 102),(R Z5775 u100 100),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3380,(R (R (R Z6765 u4 4) u68 68) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3658,(R (R Z6882 u4 4) u68 68),(R u1 Z201 1)⟩,⟨Z952,Z4510,Z952,Z952⟩,⟨(R Z1950 u54 54),(R Z5277 u102 102),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2667,Z6031,Z2667,Z2667⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3859,Z7031,(R (R Z402 u68 68) u88 88)⟩,⟨Z1110,(R (R Z4770 u26 26) u90 90),Z1110,Z1110⟩,⟨Z2145,Z5399,Z2145,Z2145⟩,⟨(R Z2989 u26 26),Z6264,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z594,Z4098,Z7277,Z594⟩,⟨Z1403,(R Z4912 u102 102),Z1403,Z1403⟩,⟨Z2330,(R (R (R Z5554 u26 26) u90 90) u102 102),Z2330,Z2330⟩,⟨Z3175,Z6691,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z735 15),Z4294,Z7722,(R u15 Z735 15)⟩,⟨Z1723,(R (R (R Z5106 u26 26) u90 90) u102 102),Z1723,Z1723⟩,⟨(R Z2479 u44 44),(R Z5800 u102 102),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3449,(R (R Z6783 u4 4) u68 68),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z261,Z3690,Z6913,Z261⟩,⟨Z983,(R Z4594 u102 102),Z983,Z983⟩,⟨Z2025,Z5303,Z2025,Z2025⟩,⟨(R u113 Z2738 113),Z6076,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3885,(R Z7094 u88 88),(R u65 Z449 65)⟩,⟨Z1167,Z4791,Z1167,Z1167⟩,⟨(R u108 Z2173 108),(R (R Z5426 u26 26) u90 90),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3024 63),(R Z6367 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4144,(R Z7404 u88 88),(R u79 Z647 79)⟩,⟨Z1466,Z4948,Z1466,Z1466⟩,⟨Z2353,(R (R Z5577 u26 26) u90 90),Z2353,Z2353⟩,⟨(R u118 Z3223 118),(R (R Z6728 u4 4) u68 68),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u15 Z759 15),Z4348,Z7763,(R u15 Z759 15)⟩,⟨Z1783,(R Z5161 u102 102),Z1783,Z1783⟩,⟨(R u113 Z2530 113),Z5824,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3493,(R (R (R Z6805 u4 4) u68 68) u88 88),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3505,(R (R Z6815 u4 4) u68 68),(R u1 Z9 1)⟩,⟨(R u15 Z767 15),(R (R Z4370 u26 26) u90 90),Z7781,(R u15 Z767 15)⟩,⟨Z1791,Z5177,Z1791,Z1791⟩,⟨(R u113 Z2535 113),Z5831,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z270,Z3699,Z6922,Z270⟩,⟨Z998,(R Z4606 u102 102),Z998,Z998⟩,⟨Z2031,(R Z5317 u100 100),Z2031,Z2031⟩,⟨(R u120 (R u118 Z2781 118) 120),Z6104,(R u120 (R u118 Z2781 118) 120),(R u120 (R u118 Z2781 118) 120)⟩⟩,⟨⟨Z460,Z3978,Z7136,Z460⟩,⟨(R (R Z1177 u88 88) u95 95),Z4798,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u108 Z2178 108),(R Z5433 u100 100),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3050 127),(R Z6388 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4164,Z7464,(R u79 Z659 79)⟩,⟨Z1480,(R (R Z4967 u26 26) u90 90),Z1480,Z1480⟩,⟨Z2358,(R (R Z5586 u26 26) u90 90),Z2358,Z2358⟩,⟨(R u63 Z3235 63),(R (R (R Z6734 u4 4) u68 68) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,(R (R Z6839 u4 4) u68 68),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4400 u26 26) u90 90),Z7839,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1874,(R Z5212 u100 100),Z1874,Z1874⟩,⟨(R u113 Z2571 113),(R (R Z5963 u4 4) u68 68),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z300,Z3741,(R Z6955 u88 88),Z300⟩,⟨Z1051,Z4676,Z1051,Z1051⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5338 u26 26) u90 90),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z2849 127),Z6159,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z507,(R Z4014 u102 102),Z7193,Z507⟩,⟨Z1277,(R Z4828 u100 100),Z1277,Z1277⟩,⟨Z2230,(R (R Z5513 u26 26) u90 90),Z2230,Z2230⟩,⟨(R u108 Z3100 108),Z6540,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z702,(R Z4216 u100 100),(R Z7530 u88 88),Z702⟩,⟨(R u96 Z1528 96),(R Z5028 u102 102),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2380,(R (R Z5759 u100 100) u102 102),Z2380,Z2380⟩,⟨(R u63 Z3270 63),(R (R Z6752 u4 4) u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z88,Z3633,(R (R Z6860 u4 4) u68 68),Z88⟩,⟨Z917,Z4448,Z917,Z917⟩,⟨Z1926,Z5243,Z1926,Z1926⟩,⟨(R u113 Z2632 113),(R (R Z6003 u4 4) u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z367,Z3793,Z7008,Z367⟩,⟨Z1081,Z4745,Z1081,Z1081⟩,⟨Z2128,(R Z5384 u102 102),Z2128,Z2128⟩,⟨(R u113 Z2952 113),Z6211,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4060,Z7250,(R u79 Z551 79)⟩,⟨Z1375,Z4884,Z1375,Z1375⟩,⟨(R u108 (R Z2293 u100 100) 108),(R (R (R (R Z5542 u26 26) u90 90) u100 100) u102 102),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u63 Z3139 63),Z6604,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z720,Z4266,Z7648,Z720⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R Z5079 u102 102),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5782 u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3399,(R (R Z6770 u4 4) u68 68),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3666,Z6894,(R u65 Z226 65)⟩,⟨Z966,(R Z4560 u100 100),Z966,Z966⟩,⟨Z2004,(R Z5284 u102 102),Z2004,Z2004⟩,⟨(R u120 Z2680 120),(R Z6047 u88 88),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u1 Z408 1),Z3868,Z7046,(R u1 Z408 1)⟩,⟨(R u118 Z1121 118),Z4776,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2156,Z5408,Z2156,Z2156⟩,⟨Z3003,Z6284,Z3003,Z3003⟩⟩,⟨⟨(R u108 Z607 108),Z4122,Z7296,(R u108 Z607 108)⟩,⟨(R u96 Z1427 96),Z4929,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2341,(R (R Z5560 u26 26) u90 90),Z2341,Z2341⟩,⟨(R Z3201 u54 54),(R (R Z6716 u4 4) u68 68),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z743 79),Z4310,Z7740,(R u79 Z743 79)⟩,⟨Z1737,(R (R Z5111 u26 26) u90 90),Z1737,Z1737⟩,⟨(R u49 Z2509 49),(R Z5806 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3456,(R (R Z6792 u4 4) u68 68),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,(R (R Z6820 u4 4) u68 68),(R u65 Z20 65)⟩,⟨(R u79 Z788 79),(R (R (R Z4381 u26 26) u90 90) u100 100),Z7799,(R u79 Z788 79)⟩,⟨(R Z1813 u100 100),Z5193,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2539 113),Z5843,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z275,Z3706,Z6935,Z275⟩,⟨(R (R Z1017 u68 68) u88 88),Z4624,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2037,Z5321,Z2037,Z2037⟩,⟨(R u120 (R u118 Z2794 118) 120),Z6120,(R u120 (R u118 Z2794 118) 120),(R u120 (R u118 Z2794 118) 120)⟩⟩,⟨⟨(R Z482 u26 26),Z3988,Z7151,(R Z482 u26 26)⟩,⟨Z1185,Z4809,Z1185,Z1185⟩,⟨Z2187,(R Z5465 u100 100),Z2187,Z2187⟩,⟨(R u127 Z3061 127),Z6464,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z676,Z4174,(R Z7491 u88 88),Z676⟩,⟨Z1491,(R (R Z4972 u26 26) u90 90),Z1491,Z1491⟩,⟨Z2362,(R Z5618 u102 102),Z2362,Z2362⟩,⟨(R u63 Z3241 63),(R (R Z6738 u4 4) u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,(R (R Z6844 u4 4) u68 68),(R u1 Z41 1)⟩,⟨Z876,(R (R Z4407 u26 26) u90 90),Z876,Z876⟩,⟨Z1894,(R (R Z5223 u26 26) u90 90),Z1894,Z1894⟩,⟨(R u113 Z2575 113),(R (R (R Z5975 u4 4) u68 68) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3756,Z6972,(R u79 Z328 79)⟩,⟨Z1058,Z4694,Z1058,Z1058⟩,⟨Z2096,Z5344,Z2096,Z2096⟩,⟨(R u120 (R u118 Z2888 118) 120),Z6172,(R u120 (R u118 Z2888 118) 120),(R u120 (R u118 Z2888 118) 120)⟩⟩,⟨⟨(R Z511 u90 90),Z4022,(R Z7204 u88 88),(R Z511 u90 90)⟩,⟨(R Z1285 u90 90),(R Z4864 u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 Z2272 108),(R (R Z5517 u26 26) u90 90),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u108 Z3107 108),Z6548,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z707,Z4232,(R Z7545 u88 88),Z707⟩,⟨Z1536,Z5058,Z1536,Z1536⟩,⟨Z2387,(R Z5764 u100 100),Z2387,Z2387⟩,⟨Z3320,(R (R Z6756 u4 4) u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R (R Z6866 u4 4) u68 68),(R u65 Z127 65)⟩,⟨Z935,(R Z4476 u100 100),Z935,Z935⟩,⟨Z1933,(R (R Z5268 u100 100) u102 102),Z1933,Z1933⟩,⟨(R u113 Z2636 113),(R (R Z6013 u4 4) u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z376 u4 4),Z3830,Z7013,(R Z376 u4 4)⟩,⟨Z1088,Z4753,Z1088,Z1088⟩,⟨Z2134,(R Z5389 u102 102),Z2134,Z2134⟩,⟨(R u113 Z2958 113),Z6223,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z562,Z4072,Z7258,Z562⟩,⟨(R Z1388 u95 95),Z4892,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2312,(R (R (R Z5546 u26 26) u90 90) u100 100),Z2312,Z2312⟩,⟨(R u127 Z3153 127),Z6616,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4280 u102 102),Z7693,(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5087,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5791 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3420,(R (R Z6775 u4 4) u68 68),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3679,(R Z6903 u88 88),(R u65 Z237 65)⟩,⟨Z971,(R Z4572 u100 100),Z971,Z971⟩,⟨Z2010,Z5293,Z2010,Z2010⟩,⟨(R Z2697 u100 100),Z6059,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u1 Z426 1),Z3876,(R Z7068 u88 88),(R u1 Z426 1)⟩,⟨Z1130,Z4783,Z1130,Z1130⟩,⟨(R u108 Z2165 108),(R (R Z5418 u26 26) u90 90),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3013 u90 90),Z6319,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z619 15),Z4130,Z7358,(R u15 Z619 15)⟩,⟨(R u96 Z1438 96),Z4935,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2345,(R (R Z5565 u26 26) u90 90),Z2345,Z2345⟩,⟨Z3210,(R (R Z6720 u4 4) u68 68),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4315 u26 26) u90 90),Z7745,(R u79 Z748 79)⟩,⟨(R Z1762 u100 100),(R Z5150 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2518 49),(R Z5812 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3463,(R (R (R Z6796 u4 4) u68 68) u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3530,(R (R Z6825 u4 4) u68 68),(R u65 Z24 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R (R Z4386 u26 26) u90 90) u102 102),Z7812,(R u96 (R u79 Z792 79) 96)⟩,⟨Z1819,(R Z5199 u102 102),Z1819,Z1819⟩,⟨(R u49 Z2544 49),Z5856,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z285,Z3718,Z6945,Z285⟩,⟨(R (R Z1021 u68 68) u88 88),Z4636,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2045,(R (R Z5328 u26 26) u90 90),Z2045,Z2045⟩,⟨(R u63 Z2824 63),Z6135,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z486,(R (R Z3995 u26 26) u90 90),Z7169,Z486⟩,⟨(R Z1205 u56 56),(R (R (R Z4817 u26 26) u90 90) u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2214 u44 44),(R Z5477 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3071,Z6503,Z3071,Z3071⟩⟩,⟨⟨Z690,Z4190,(R Z7515 u88 88),Z690⟩,⟨(R Z1495 u95 95),(R (R Z4977 u26 26) u90 90),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2366,(R Z5665 u100 100),Z2366,Z2366⟩,⟨(R u127 Z3254 127),(R (R Z6742 u4 4) u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,(R (R Z6849 u4 4) u68 68),(R u1 Z45 1)⟩,⟨Z887,(R (R Z4415 u26 26) u90 90),Z887,Z887⟩,⟨Z1912,(R (R Z5228 u26 26) u90 90),Z1912,Z1912⟩,⟨(R u49 Z2597 49),(R (R Z5984 u4 4) u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3761,Z6993,(R u79 Z340 79)⟩,⟨Z1071,Z4718,Z1071,Z1071⟩,⟨Z2108,Z5351,Z2108,Z2108⟩,⟨Z2912,Z6184,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z518 15),Z4034,(R Z7208 u88 88),(R u15 Z518 15)⟩,⟨Z1343,(R Z4869 u102 102),Z1343,Z1343⟩,⟨(R u108 Z2280 108),(R (R (R Z5523 u26 26) u90 90) u102 102),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u108 Z3117 108),Z6568,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z711,Z4250,(R Z7553 u88 88),Z711⟩,⟨(R Z1551 u90 90),Z5066,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R Z2396 u102 102),(R Z5770 u100 100),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3328,(R (R Z6761 u4 4) u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3651,(R (R Z6873 u4 4) u68 68),(R Z139 u68 68)⟩,⟨Z949,Z4496,Z949,Z949⟩,⟨Z1942,(R Z5273 u100 100),Z1942,Z1942⟩,⟨Z2656,(R (R Z6020 u4 4) u68 68),Z2656,Z2656⟩⟩,⟨⟨Z383,Z3849,Z7021,Z383⟩,⟨(R Z1101 u54 54),Z4762,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2142,Z5393,Z2142,Z2142⟩,⟨Z2976,Z6244,Z2976,Z2976⟩⟩,⟨⟨(R Z588 u44 44),(R Z4088 u102 102),Z7271,(R Z588 u44 44)⟩,⟨(R Z1393 u95 95),Z4905,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2327,(R (R (R Z5551 u26 26) u90 90) u102 102),Z2327,Z2327⟩,⟨(R u127 Z3164 127),Z6660,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4288,Z7708,(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5102 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2476 u44 44),(R Z5796 u102 102),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3436,(R (R Z6780 u4 4) u68 68),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z247,Z3684,Z6908,Z247⟩,⟨Z977,(R Z4590 u102 102),Z977,Z977⟩,⟨Z2019,Z5298,Z2019,Z2019⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6071,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u65 Z441 65),Z3881,(R Z7088 u88 88),(R u65 Z441 65)⟩,⟨Z1153,Z4787,Z1153,Z1153⟩,⟨Z2169,(R (R Z5423 u26 26) u90 90),Z2169,Z2169⟩,⟨(R Z3017 u90 90),(R Z6356 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4135 u26 26) u90 90),(R Z7400 u88 88),(R u15 Z634 15)⟩,⟨Z1447,(R Z4942 u100 100),Z1447,Z1447⟩,⟨Z2350,(R (R Z5573 u26 26) u90 90),Z2350,Z2350⟩,⟨(R u118 Z3220 118),(R (R Z6724 u4 4) u68 68),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4332 u100 100),Z7751,(R u79 Z755 79)⟩,⟨Z1771,(R Z5158 u102 102),Z1771,Z1771⟩,⟨(R u113 Z2527 113),Z5818,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3488,(R (R (R Z6800 u4 4) u68 68) u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3542,(R (R Z6832 u4 4) u68 68),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4393 u26 26) u90 90),Z7822,(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1843 u4 4) u44 44),Z5204,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R u49 Z2551 49),(R (R Z5956 u4 4) u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3724,(R Z6949 u88 88),(R Z296 u102 102)⟩,⟨Z1027,Z4658,Z1027,Z1027⟩,⟨(R u120 Z2064 120),(R (R Z5333 u26 26) u90 90),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6147,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨Z498,Z4002,(R Z7188 u88 88),Z498⟩,⟨(R Z1257 u26 26),(R (R Z4821 u26 26) u90 90),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u108 Z2223 108),Z5508,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3094 u44 44),Z6520,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z694,(R (R Z4200 u26 26) u90 90),(R Z7524 u88 88),Z694⟩,⟨Z1500,(R Z5021 u102 102),Z1500,Z1500⟩,⟨Z2370,(R (R Z5754 u100 100) u102 102),Z2370,Z2370⟩,⟨(R u127 Z3260 127),(R (R Z6748 u4 4) u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,(R (R Z6855 u4 4) u68 68),(R u65 Z69 65)⟩,⟨(R Z912 u90 90),(R Z4432 u100 100),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R Z1920 u102 102),(R (R Z5233 u26 26) u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2621 113),(R (R Z5995 u4 4) u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3765,Z6998,(R u79 Z346 79)⟩,⟨Z1076,Z4735,Z1076,Z1076⟩,⟨Z2115,(R Z5380 u100 100),Z2115,Z2115⟩,⟨(R u113 Z2940 113),Z6199,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z543 79),Z4048,Z7240,(R u79 Z543 79)⟩,⟨Z1366,(R Z4875 u102 102),Z1366,Z1366⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z5527 u26 26) u90 90),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u63 Z3126 63),Z6587,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z716,(R (R Z4258 u26 26) u90 90),Z7590,Z716⟩,⟨(R u96 Z1644 96),Z5073,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2400 u102 102),(R Z5777 u100 100),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3392,(R (R Z6766 u4 4) u68 68),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3660,Z6884,(R u1 Z212 1)⟩,⟨Z960,Z4512,Z960,Z960⟩,⟨Z1977,(R Z5278 u102 102),Z1977,Z1977⟩,⟨(R Z2669 u56 56),Z6035,(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨(R Z403 u88 88),Z3860,Z7033,(R Z403 u88 88)⟩,⟨(R u118 Z1111 118),Z4771,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2146,Z5402,Z2146,Z2146⟩,⟨(R Z2990 u26 26),Z6268,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u108 Z595 108),Z4100,Z7279,(R u108 Z595 108)⟩,⟨Z1404,Z4921,Z1404,Z1404⟩,⟨Z2331,(R (R (R Z5555 u26 26) u90 90) u102 102),Z2331,Z2331⟩,⟨Z3177,Z6700,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z737 15),Z4296,Z7729,(R u15 Z737 15)⟩,⟨Z1725,(R (R Z5107 u26 26) u90 90),Z1725,Z1725⟩,⟨(R u108 Z2491 108),(R Z5801 u102 102),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3451,(R (R Z6784 u4 4) u68 68),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z262,Z3691,Z6914,Z262⟩,⟨Z985,(R Z4596 u102 102),Z985,Z985⟩,⟨Z2027,Z5309,Z2027,Z2027⟩,⟨(R u113 Z2739 113),Z6079,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3886,Z7129,(R u65 Z450 65)⟩,⟨Z1168,Z4792,Z1168,Z1168⟩,⟨(R u108 Z2174 108),(R (R Z5427 u26 26) u90 90),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3025 63),(R Z6371 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4152 u100 100),(R Z7408 u88 88),(R u79 Z648 79)⟩,⟨Z1468,Z4950,Z1468,Z1468⟩,⟨Z2354,(R (R Z5579 u26 26) u90 90),Z2354,Z2354⟩,⟨(R Z3226 u128 128),(R (R Z6730 u4 4) u68 68),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨(R u15 Z760 15),Z4352,Z7765,(R u15 Z760 15)⟩,⟨Z1784,(R Z5164 u102 102),Z1784,Z1784⟩,⟨(R u113 Z2531 113),Z5826,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3495,(R (R Z6808 u4 4) u68 68),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3506,(R (R Z6817 u4 4) u68 68),(R u1 Z12 1)⟩,⟨(R u79 Z785 79),(R (R Z4372 u26 26) u90 90),Z7783,(R u79 Z785 79)⟩,⟨Z1808,Z5179,Z1808,Z1808⟩,⟨(R u113 Z2536 113),Z5834,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z271,Z3701,Z6925,Z271⟩,⟨Z1000,(R Z4608 u102 102),Z1000,Z1000⟩,⟨Z2032,(R Z5318 u102 102),Z2032,Z2032⟩,⟨(R u120 (R u118 Z2783 118) 120),Z6112,(R u120 (R u118 Z2783 118) 120),(R u120 (R u118 Z2783 118) 120)⟩⟩,⟨⟨Z470,Z3982,Z7138,Z470⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z4799 u26 26) u90 90),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2179,(R Z5434 u102 102),Z2179,Z2179⟩,⟨(R u127 Z3051 127),(R Z6391 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4168,Z7473,(R u79 Z660 79)⟩,⟨Z1481,(R (R (R Z4969 u26 26) u90 90) u100 100),Z1481,Z1481⟩,⟨Z2359,(R Z5611 u100 100),Z2359,Z2359⟩,⟨(R u63 Z3237 63),(R (R Z6735 u4 4) u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3559,(R (R Z6840 u4 4) u68 68),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4404 u26 26) u90 90),Z7841,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1879,(R Z5213 u102 102),Z1879,Z1879⟩,⟨(R u118 (R u113 Z2572 113) 118),(R (R Z5964 u4 4) u68 68),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3742,(R Z6956 u88 88),(R u15 Z308 15)⟩,⟨Z1052,Z4678,Z1052,Z1052⟩,⟨Z2083,(R (R Z5339 u26 26) u90 90),Z2083,Z2083⟩,⟨(R u127 Z2850 127),Z6165,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z508 u90 90),(R Z4016 u102 102),Z7195,(R Z508 u90 90)⟩,⟨Z1280,(R (R Z4859 u100 100) u102 102),Z1280,Z1280⟩,⟨Z2241,(R (R Z5514 u26 26) u90 90),Z2241,Z2241⟩,⟨Z3101,Z6543,Z3101,Z3101⟩⟩,⟨⟨Z703,(R Z4220 u102 102),(R Z7539 u88 88),Z703⟩,⟨(R u96 Z1529 96),Z5030,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2381,(R (R Z5760 u100 100) u102 102),Z2381,Z2381⟩,⟨Z3317,(R (R Z6753 u4 4) u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3635,(R (R Z6862 u4 4) u68 68),(R u1 Z101 1)⟩,⟨Z922,Z4452,Z922,Z922⟩,⟨Z1928,Z5246,Z1928,Z1928⟩,⟨(R u113 Z2633 113),(R (R Z6004 u4 4) u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z369,Z3794,Z7009,Z369⟩,⟨Z1082,Z4747,Z1082,Z1082⟩,⟨Z2130,(R Z5385 u102 102),Z2130,Z2130⟩,⟨(R u113 Z2953 113),Z6212,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4064,Z7253,(R u79 Z555 79)⟩,⟨Z1376,Z4885,Z1376,Z1376⟩,⟨(R u108 (R Z2294 u100 100) 108),(R (R (R Z5543 u26 26) u90 90) u100 100),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R u63 Z3140 63),Z6607,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z721,Z4268,Z7669,Z721⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),Z5080,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5785 u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3412,(R (R Z6771 u4 4) u68 68),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3670,Z6895,(R u65 Z227 65)⟩,⟨Z967,(R Z4562 u100 100),Z967,Z967⟩,⟨Z2006,Z5287,Z2006,Z2006⟩,⟨(R u120 Z2684 120),(R Z6048 u88 88),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u1 Z414 1),Z3873,Z7050,(R u1 Z414 1)⟩,⟨(R u118 Z1122 118),Z4779,(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨(R Z2159 u44 44),Z5411,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3005,Z6292,Z3005,Z3005⟩⟩,⟨⟨(R u108 Z610 108),Z4124,(R Z7313 u88 88),(R u108 Z610 108)⟩,⟨Z1428,Z4930,Z1428,Z1428⟩,⟨Z2342,(R (R Z5561 u26 26) u90 90),Z2342,Z2342⟩,⟨(R Z3203 u54 54),(R (R (R Z6717 u4 4) u68 68) u88 88),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z744 79),Z4312,Z7741,(R u79 Z744 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5113 u26 26) u90 90),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2510 49),(R Z5807 u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3458,(R (R (R Z6793 u4 4) u68 68) u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R (R Z6821 u4 4) u68 68),(R u65 Z21 65)⟩,⟨(R u79 Z789 79),(R (R (R Z4382 u26 26) u90 90) u100 100),Z7802,(R u79 Z789 79)⟩,⟨(R Z1814 u100 100),(R (R Z5194 u26 26) u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2540 113),Z5849,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z276,Z3708,Z6936,Z276⟩,⟨(R Z1018 u88 88),Z4628,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2039,Z5325,Z2039,Z2039⟩,⟨(R u118 Z2797 118),Z6128,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R Z483 u26 26),Z3992,Z7157,(R Z483 u26 26)⟩,⟨Z1188,(R (R Z4813 u26 26) u90 90),Z1188,Z1188⟩,⟨Z2189,(R Z5467 u100 100),Z2189,Z2189⟩,⟨(R u127 Z3062 127),Z6472,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z682,Z4176,(R Z7494 u88 88),Z682⟩,⟨Z1492,(R (R Z4973 u26 26) u90 90),Z1492,Z1492⟩,⟨Z2363,(R Z5621 u102 102),Z2363,Z2363⟩,⟨(R u63 Z3242 63),(R (R Z6739 u4 4) u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R (R Z6845 u4 4) u68 68),(R u1 Z42 1)⟩,⟨Z877,(R (R Z4408 u26 26) u90 90),Z877,Z877⟩,⟨Z1896,(R (R (R Z5225 u26 26) u90 90) u100 100),Z1896,Z1896⟩,⟨(R u113 Z2576 113),(R (R (R Z5976 u4 4) u68 68) u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3758,Z6975,(R u79 Z331 79)⟩,⟨Z1063,Z4696,Z1063,Z1063⟩,⟨Z2104,Z5346,Z2104,Z2104⟩,⟨(R u120 Z2891 120),Z6176,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z512,Z4024,(R Z7205 u88 88),Z512⟩,⟨(R Z1286 u90 90),(R Z4866 u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2274 108),(R (R Z5519 u26 26) u90 90),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3111 108),Z6555,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z708,Z4236,(R Z7548 u88 88),Z708⟩,⟨(R u96 Z1540 96),(R (R Z5059 u26 26) u90 90),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨Z2390,(R Z5767 u100 100),Z2390,Z2390⟩,⟨Z3324,(R (R Z6757 u4 4) u68 68),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,(R (R Z6868 u4 4) u68 68),(R u65 Z128 65)⟩,⟨Z939,Z4482,Z939,Z939⟩,⟨Z1935,(R Z5269 u100 100),Z1935,Z1935⟩,⟨Z2645,(R (R Z6015 u4 4) u68 68),Z2645,Z2645⟩⟩,⟨⟨Z377,Z3842,Z7015,Z377⟩,⟨Z1090,(R (R Z4754 u26 26) u90 90),Z1090,Z1090⟩,⟨Z2135,Z5390,Z2135,Z2135⟩,⟨Z2961,Z6232,Z2961,Z2961⟩⟩,⟨⟨Z565,Z4076,Z7265,Z565⟩,⟨(R Z1389 u95 95),Z4893,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2318,(R (R (R Z5547 u26 26) u90 90) u100 100),Z2318,Z2318⟩,⟨(R u127 Z3154 127),Z6619,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4282,Z7696,(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5088 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5792 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3432,(R (R Z6776 u4 4) u68 68),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3680,Z6905,(R u65 Z238 65)⟩,⟨Z972,(R Z4574 u100 100),Z972,Z972⟩,⟨Z2013,Z5294,Z2013,Z2013⟩,⟨Z2700,Z6063,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z434 65),Z3878,Z7081,(R u65 Z434 65)⟩,⟨Z1133,Z4784,Z1133,Z1133⟩,⟨(R u108 Z2166 108),(R (R Z5419 u26 26) u90 90),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3014 u90 90),Z6320,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z620 15),Z4132,Z7370,(R u15 Z620 15)⟩,⟨(R u96 Z1439 96),Z4936,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2347,(R (R Z5568 u26 26) u90 90),Z2347,Z2347⟩,⟨(R u118 Z3211 118),(R (R Z6721 u4 4) u68 68),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4316 u26 26) u90 90),Z7747,(R u79 Z750 79)⟩,⟨(R Z1763 u102 102),(R Z5151 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2524 49),(R Z5813 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,(R (R (R Z6797 u4 4) u68 68) u88 88),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3533,(R (R Z6826 u4 4) u68 68),(R u65 Z25 65)⟩,⟨(R u79 Z793 79),(R (R (R Z4388 u26 26) u90 90) u102 102),Z7814,(R u79 Z793 79)⟩,⟨Z1821,Z5200,Z1821,Z1821⟩,⟨(R u49 Z2545 49),Z5859,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z287,Z3719,(R Z6946 u88 88),Z287⟩,⟨(R (R Z1022 u68 68) u88 88),Z4646,(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2048,(R (R (R Z5330 u26 26) u90 90) u100 100),Z2048,Z2048⟩,⟨(R u63 Z2826 63),Z6139,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z489,(R (R Z3996 u26 26) u90 90),Z7173,Z489⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z4818 u26 26) u90 90),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u108 Z2217 108),(R Z5479 u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3082,Z6507,Z3082,Z3082⟩⟩,⟨⟨Z691,Z4192,(R Z7518 u88 88),Z691⟩,⟨(R Z1496 u95 95),(R (R Z4978 u26 26) u90 90),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2367,(R Z5676 u102 102),Z2367,Z2367⟩,⟨(R u127 Z3255 127),(R (R Z6744 u4 4) u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,(R (R Z6850 u4 4) u68 68),(R u65 Z66 65)⟩,⟨(R Z888 u26 26),(R (R Z4416 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1913,(R (R Z5229 u26 26) u90 90),Z1913,Z1913⟩,⟨(R u49 Z2598 49),(R (R Z5988 u4 4) u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3762,Z6994,(R u79 Z341 79)⟩,⟨Z1072,Z4720,Z1072,Z1072⟩,⟨Z2110,Z5359,Z2110,Z2110⟩,⟨(R u49 Z2920 49),Z6192,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z519 15),Z4036,(R Z7211 u88 88),(R u15 Z519 15)⟩,⟨Z1357,(R Z4870 u102 102),Z1357,Z1357⟩,⟨(R u108 Z2281 108),(R (R Z5524 u26 26) u90 90),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R Z3119 u128 128),Z6571,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z713,Z4252,(R Z7556 u88 88),Z713⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5068,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2397,(R Z5773 u100 100),Z2397,Z2397⟩,⟨Z3373,(R (R Z6763 u4 4) u68 68),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z194,Z3654,(R (R Z6878 u4 4) u68 68),Z194⟩,⟨Z950,Z4498,Z950,Z950⟩,⟨Z1946,(R Z5275 u100 100),Z1946,Z1946⟩,⟨Z2657,(R (R Z6027 u4 4) u68 68),Z2657,Z2657⟩⟩,⟨⟨Z394,Z3854,Z7023,Z394⟩,⟨Z1107,Z4768,Z1107,Z1107⟩,⟨Z2143,Z5395,Z2143,Z2143⟩,⟨Z2977,Z6248,Z2977,Z2977⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4092,Z7274,(R (R Z590 u4 4) u44 44)⟩,⟨Z1394,(R (R Z4907 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2328,(R (R (R Z5552 u26 26) u90 90) u102 102),Z2328,Z2328⟩,⟨(R u127 Z3165 127),Z6663,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4290,Z7711,(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5103 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2477 u44 44),(R Z5797 u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3437,(R (R Z6781 u4 4) u68 68),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z255,Z3686,Z6909,Z255⟩,⟨Z979,(R Z4592 u102 102),Z979,Z979⟩,⟨Z2022,Z5299,Z2022,Z2022⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6072,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u65 Z446 65),Z3882,(R Z7089 u88 88),(R u65 Z446 65)⟩,⟨Z1154,(R Z4789 u100 100),Z1154,Z1154⟩,⟨Z2170,(R (R Z5424 u26 26) u90 90),Z2170,Z2170⟩,⟨Z3018,(R Z6363 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z643,(R (R Z4136 u26 26) u90 90),(R Z7401 u88 88),Z643⟩,⟨Z1452,(R Z4943 u102 102),Z1452,Z1452⟩,⟨Z2351,(R (R Z5575 u26 26) u90 90),Z2351,Z2351⟩,⟨(R u118 Z3221 118),(R (R Z6725 u4 4) u68 68),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4336 u102 102),Z7753,(R (R u79 Z757 79) u95 95)⟩,⟨Z1773,(R Z5159 u102 102),Z1773,Z1773⟩,⟨(R u113 Z2528 113),Z5819,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3489,(R (R (R Z6802 u4 4) u68 68) u88 88),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3545,(R (R Z6835 u4 4) u68 68),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4395 u26 26) u90 90),Z7827,(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1844 u4 4) u44 44),Z5206,(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R (R Z5957 u4 4) u68 68),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R Z297 u102 102),Z3733,(R Z6950 u88 88),(R Z297 u102 102)⟩,⟨Z1044,Z4660,Z1044,Z1044⟩,⟨Z2065,(R (R Z5334 u26 26) u90 90),Z2065,Z2065⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6148,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨Z500,Z4004,Z7190,Z500⟩,⟨(R Z1259 u26 26),(R (R Z4822 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2224 108),(R (R Z5509 u26 26) u90 90),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3095 u44 44),Z6535,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z695,Z4204,(R Z7525 u88 88),Z695⟩,⟨Z1508,(R Z5023 u102 102),Z1508,Z1508⟩,⟨Z2375,(R (R Z5755 u100 100) u102 102),Z2375,Z2375⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R Z6749 u4 4) u68 68),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R (R Z6856 u4 4) u68 68),(R u65 Z70 65)⟩,⟨Z913,(R Z4436 u102 102),Z913,Z913⟩,⟨(R Z1922 u102 102),(R (R Z5234 u26 26) u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2622 113),(R (R Z5996 u4 4) u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z349,Z3771,Z7000,Z349⟩,⟨Z1077,(R (R Z4737 u26 26) u90 90),Z1077,Z1077⟩,⟨Z2116,(R Z5381 u100 100),Z2116,Z2116⟩,⟨(R u113 Z2943 113),Z6200,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z544 79),Z4055,Z7241,(R u79 Z544 79)⟩,⟨Z1369,Z4877,Z1369,Z1369⟩,⟨(R u108 (R Z2290 u100 100) 108),(R (R Z5528 u26 26) u90 90),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R u63 Z3127 63),Z6588,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z717,(R (R Z4260 u26 26) u90 90),Z7591,Z717⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R (R Z5074 u26 26) u90 90),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨Z2401,(R Z5778 u100 100),Z2401,Z2401⟩,⟨Z3393,(R (R Z6767 u4 4) u68 68),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3661,(R Z6887 u88 88),(R u1 Z213 1)⟩,⟨Z961,(R (R Z4554 u100 100) u102 102),Z961,Z961⟩,⟨Z1978,(R Z5279 u102 102),Z1978,Z1978⟩,⟨(R Z2670 u56 56),Z6036,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3861,(R Z7039 u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨(R u118 Z1112 118),Z4772,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2153,Z5404,Z2153,Z2153⟩,⟨Z2992,Z6272,Z2992,Z2992⟩⟩,⟨⟨(R u108 Z601 108),Z4104,Z7289,(R u108 Z601 108)⟩,⟨Z1414,(R (R Z4923 u26 26) u90 90),Z1414,Z1414⟩,⟨Z2338,(R (R (R Z5557 u26 26) u90 90) u102 102),Z2338,Z2338⟩,⟨Z3196,(R (R Z6713 u4 4) u68 68),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z739 15),Z4298,Z7733,(R u15 Z739 15)⟩,⟨Z1733,(R (R Z5108 u26 26) u90 90),Z1733,Z1733⟩,⟨(R u108 Z2493 108),(R Z5802 u102 102),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3452,(R (R Z6786 u4 4) u68 68),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z263,Z3694,Z6916,Z263⟩,⟨Z988,(R Z4600 u102 102),Z988,Z988⟩,⟨Z2028,(R (R Z5313 u26 26) u90 90),Z2028,Z2028⟩,⟨(R u113 Z2743 113),Z6087,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z3919 u26 26) u90 90),Z7130,(R u65 Z452 65)⟩,⟨Z1171,Z4793,Z1171,Z1171⟩,⟨(R u108 Z2175 108),(R (R Z5429 u26 26) u90 90),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3037 63),(R Z6372 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4156 u102 102),(R Z7410 u88 88),(R u79 Z656 79)⟩,⟨Z1470,(R (R Z4952 u26 26) u90 90),Z1470,Z1470⟩,⟨Z2355,(R (R Z5580 u26 26) u90 90),Z2355,Z2355⟩,⟨(R u63 Z3232 63),(R (R Z6731 u4 4) u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4354,Z7767,(R u15 Z762 15)⟩,⟨Z1785,Z5166,Z1785,Z1785⟩,⟨(R u113 Z2532 113),Z5827,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3496,(R (R Z6809 u4 4) u68 68),Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37025 ok37025)
