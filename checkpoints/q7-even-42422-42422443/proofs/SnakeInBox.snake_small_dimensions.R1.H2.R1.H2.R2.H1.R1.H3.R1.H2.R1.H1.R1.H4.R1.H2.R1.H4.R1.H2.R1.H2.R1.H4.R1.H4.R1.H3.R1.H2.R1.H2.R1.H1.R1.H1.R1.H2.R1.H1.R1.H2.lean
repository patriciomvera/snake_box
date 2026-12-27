import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s27509 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (node (lf 1053937981860438154) (lf 123159127523406) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14564368581) (lf 115458653700116) (lf 14564368581) (lf 14564368581)) (lf 139104933028069)) (node (node (lf 9887580933094851559428) (lf 100065222246416) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 66524816023607) (lf 122608834625548) (lf 66524816023607) (lf 66524816023607)) (node (lf 2072789) (lf 972891874627551268) (lf 2072789) (lf 2072789)) (lf 8389615723)) (node (node (lf 1237015) (lf 7084369473998944649260) (lf 1237015) (lf 1237015)) (node (lf 11806492703664705568800) (lf 14966980688) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257831) (lf 111063962566726) (lf 15638257831) (lf 15638257831)) (lf 8658067521)) (node (node (lf 1564833) (lf 117660629778496) (lf 1564833) (lf 1564833)) (node (lf 8781650092566125297806) (lf 666607514057605128) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211047) (lf 9002956971651933814852) (lf 7584211047) (lf 7584211047)) (lf 3195179))) (node (node (node (lf 2483101701) (lf 3195235) (lf 2483101701) (lf 2483101701)) (node (lf 12617883818) (lf 138553095848026) (lf 12617883818) (lf 12617883818)) (node (lf 135804250415315) (lf 7969903248337021779988) (lf 135804250415315) (lf 135804250415315)) (lf 7986896951)) (node (node (lf 13892706443) (lf 117657408552976) (lf 13892706443) (lf 13892706443)) (node (lf 138001394393259) (lf 1004410478975811604) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450662432) (lf 7674674288259443916838) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 14020102025499227619436)) (node (node (lf 3825377289) (lf 131952938975276) (lf 3825377289) (lf 3825377289)) (node (lf 56630687948871) (lf 1004410481391730744) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803303) (lf 118761349382226) (lf 136905372803303) (lf 136905372803303)) (lf 17248821441)) (node (node (lf 270353) (lf 119860995244116) (lf 270353) (lf 270353)) (node (lf 123709085573265) (lf 81366276538380) (lf 123709085573265) (lf 123709085573265)) (lf 62129856946281) (lf 3359035))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 9298276037806919712880) (lf 1466419) (lf 1466419)) (node (lf 8120901719) (lf 12348489764) (lf 8120901719) (lf 8120901719)) (lf 70926621122665)) (node (node (lf 114359947894926) (lf 117658213859356) (lf 114359947894926) (lf 114359947894926)) (node (lf 68723839311917) (lf 122608700391460) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990885) (lf 103366038880306) (lf 1990885) (lf 1990885)) (lf 17249050813)) (node (node (lf 12550643867) (lf 116559910174766) (lf 12550643867) (lf 12550643867)) (node (lf 1486246157188947978) (lf 972885278027612228) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 16040943819) (lf 7748515317645549535288) (lf 16040943819) (lf 16040943819)) (lf 3326221)) (node (node (lf 160535408844804) (lf 119858981978166) (lf 160535408844804) (lf 160535408844804)) (node (lf 133604958691475) (lf 13288128524) (lf 133604958691475) (lf 133604958691475)) (lf 1085498367919587536) (lf 3260741))) (node (node (node (lf 79174032212100) (lf 3375485) (lf 79174032212100) (lf 79174032212100)) (node (lf 93696104730989123407757334) (lf 909832137216704520) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 1098979471933243428) (lf 1794139) (lf 1794139)) (lf 141303956283577)) (node (node (lf 7748434236364146507923) (lf 8043744272225569259548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9298023808194401632412) (lf 14966669354) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15906709733) (lf 107764756545596) (lf 15906709733) (lf 15906709733)) (lf 2105583)) (node (node (lf 103914386186389) (lf 117659958689846) (lf 103914386186389) (lf 103914386186389)) (node (lf 15906513093) (lf 1004418179583852624) (lf 15906513093) (lf 15906513093)) (node (lf 16175177963) (lf 8707809059874974351416) (lf 16175177963) (lf 16175177963)) (lf 3440927)) (node (node (lf 15570616456) (lf 123158187999296) (lf 15570616456) (lf 15570616456)) (node (lf 64327403610181) (lf 972885277557686284) (lf 64327403610181) (lf 64327403610181)) (lf 16846315731) (lf 3539279)))) (node (node (node (node (lf 155659) (lf 3277145) (lf 155659) (lf 155659)) (node (lf 33538124898341) (lf 117661971955796) (lf 33538124898341) (lf 33538124898341)) (node (lf 119311307415701) (lf 134150351650836) (lf 119311307415701) (lf 119311307415701)) (lf 9298276040563618513108)) (node (node (lf 9887652997286160605188) (lf 113259361976336) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 136902151184567) (lf 122610042732556) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 1098997064119549988) (lf 1826911) (lf 1826911)) (lf 16980599027)) (node (node (lf 712727) (lf 7084387488397454164012) (lf 712727) (lf 712727)) (node (lf 1153027620231151800) (lf 14967046232) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781927) (lf 129755660517446) (lf 16577781927) (lf 16577781927)) (lf 8657969249)) (node (node (lf 1826971) (lf 136352327729216) (lf 1826971) (lf 1826971)) (node (lf 62128917192783) (lf 891787497707962376) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449731119) (lf 9003074065242245660740) (lf 7449731119) (lf 7449731119)) (lf 3391789))) (node (node (node (lf 4630618117) (lf 3342691) (lf 4630618117) (lf 4630618117)) (node (lf 15839232173) (lf 136355548954736) (lf 15839232173) (lf 15839232173)) (node (lf 135804116164807) (lf 8560262109091584475156) (lf 135804116164807) (lf 135804116164807)) (lf 16712130775)) (node (node (lf 7600842263877932630150) (lf 136349106503696) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9224227824150620029098) (lf 1044916484390510612) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248821465) (lf 101166478721066) (lf 17248821465) (lf 17248821465)) (lf 14020102025498824900668)) (node (node (lf 10330573015638220111880) (lf 8265096202707324796972) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 12027736550504854511622) (lf 1004418177973239864) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16712016101) (lf 127557845188696) (lf 16712016101) (lf 16712016101)) (lf 3219847)) (node (node (lf 6509830161) (lf 123159664394326) (lf 6509830161) (lf 6509830161)) (node (lf 16174948497) (lf 103358119837708) (lf 16174948497) (lf 16174948497)) (lf 13577380161132323242088) (lf 3309885))) (node (node (node (lf 13355786375) (lf 3277173) (lf 13355786375) (lf 13355786375)) (node (lf 102816619585683) (lf 74773166129160) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120967257) (lf 13556596772) (lf 8120967257) (lf 8120967257)) (lf 66527500640313)) (node (node (lf 3422724115) (lf 7896026204447548293148) (lf 3422724115) (lf 3422724115)) (node (lf 106115557187757) (lf 122610042732580) (lf 106115557187757) (lf 106115557187757)) (node (lf 133056612319460) (lf 118759201898546) (lf 133056612319460) (lf 133056612319460)) (lf 16980484285)) (node (node (lf 12550627467) (lf 138550143057966) (lf 12550627467) (lf 12550627467)) (node (lf 14698504331) (lf 1062972120760156228) (lf 14698504331) (lf 14698504331)) (node (lf 15772246187) (lf 7674737348549831868472) (lf 15772246187) (lf 15772246187)) (lf 3277077)) (node (node (lf 1324114369164140550) (lf 9298122883533751631926) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1089990970954121427) (lf 14496235532) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 1990771) (lf 3211591))) (node (node (node (lf 2885902347) (lf 3359103) (lf 2885902347) (lf 2885902347)) (node (lf 135802102669491) (lf 1098983321566609416) (lf 135802102669491) (lf 135802102669491)) (node (lf 16846119123) (lf 1098981670956531748) (lf 16846119123) (lf 16846119123)) (lf 141303956185305)) (node (node (lf 46731190509587) (lf 8264925065921484406828) (lf 46731190509587) (lf 46731190509587)) (node (lf 516155) (lf 14966816828) (lf 516155) (lf 516155)) (node (lf 15906676933) (lf 118759872987196) (lf 15906676933) (lf 15906676933)) (lf 2056431)) (node (node (lf 12684861589) (lf 136351656640566) (lf 12684861589) (lf 12684861589)) (node (lf 1695823) (lf 1062964968028889170) (lf 1695823) (lf 1695823)) (node (lf 139104396091621) (lf 9003074058645175894072) (lf 139104396091621) (lf 139104396091621)) (lf 3178789)) (node (node (lf 10994736874783114616842) (lf 8855392024062220468288) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12544308436063486623764) (lf 972892974139195404) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2007157) (lf 3260753)))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 59927477723179) (lf 138552693194836) (lf 59927477723179) (lf 59927477723179)) (node (lf 16443416725) (lf 7231970434992514236436) (lf 16443416725) (lf 16443416725)) (lf 1135041812513980628)) (node (node (lf 3154255887) (lf 123154966773776) (lf 3154255887) (lf 3154255887)) (node (lf 1531963) (lf 122605478903828) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 103365233573926) (lf 778319) (lf 778319)) (lf 16846315707)) (node (node (lf 14429642899) (lf 8265006130714777223212) (lf 14429642899) (lf 14429642899)) (node (lf 178127595274309) (lf 15838576735) (lf 178127595274309) (lf 178127595274309)) (node (lf 66528037642343) (lf 127556905664586) (lf 66528037642343) (lf 66528037642343)) (lf 17249050865)) (node (node (lf 1564815) (lf 1753174) (lf 1564815) (lf 1564815)) (node (lf 1513271053890756686) (lf 103363220307976) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175194287) (lf 9002983999846767853648) (lf 16175194287) (lf 16175194287)) (lf 3195187))) (node (node (node (lf 10000343173) (lf 3342697) (lf 10000343173) (lf 10000343173)) (node (lf 11142328850567594819598) (lf 8265123242996786741326) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798002144061472918) (lf 828753594659684388) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16577781975)) (node (node (lf 10035172900632860393480) (lf 94568469331996) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1548349) (lf 516132) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 118758665027626) (lf 843877) (lf 843877)) (lf 16980599021)) (node (node (lf 1269787) (lf 9150548925446248644652) (lf 1269787) (lf 1269787)) (node (lf 117661570228358) (lf 1098983324787834936) (lf 117661570228358) (lf 117661570228358)) (node (lf 7315742795) (lf 134155988795496) (lf 7315742795) (lf 7315742795)) (lf 3318163)) (node (node (lf 15100813469) (lf 131956428636256) (lf 15100813469) (lf 15100813469)) (node (lf 50033618231379) (lf 828753594659684364) (lf 50033618231379) (lf 50033618231379)) (lf 132507192107217) (lf 3440961))) (node (node (node (lf 13355901063) (lf 3375481) (lf 13355901063) (lf 13355901063)) (node (lf 102266796662930) (lf 1004393985495842824) (lf 102266796662930) (lf 102266796662930)) (node (lf 136904298930391) (lf 15570108452) (lf 136904298930391) (lf 136904298930391)) (lf 136905775554793)) (node (node (lf 10403094675) (lf 7896071240443822080028) (lf 10403094675) (lf 10403094675)) (node (lf 139100906021037) (lf 1004403883113906214) (lf 139100906021037) (lf 139100906021037)) (node (lf 7047258181) (lf 108863999754296) (lf 7047258181) (lf 7047258181)) (lf 1007735)) (node (node (lf 1286173) (lf 123156980039726) (lf 1286173) (lf 1286173)) (node (lf 1053962173398212746) (lf 1004421477447696454) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 68727060930661) (lf 7969903268128231079992) (lf 68727060930661) (lf 68727060930661)) (lf 3408153)) (node (node (lf 15503646887) (lf 9298023806540972556346) (lf 15503646887) (lf 15503646887)) (node (lf 1089990970954113170) (lf 891813885987192844) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 7852679219) (lf 3342663))) (node (node (node (lf 11476885643) (lf 85771570872336) (lf 11476885643) (lf 11476885643)) (node (lf 135801968320663) (lf 14965571596) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843419) (lf 1062957271447273508) (lf 1843419) (lf 1843419)) (lf 9445854497302812360920)) (node (node (lf 117108525670547) (lf 1409068) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564859) (lf 14966882372) (lf 1564859) (lf 1564859)) (node (lf 7449944167) (lf 108864805060676) (lf 7449944167) (lf 7449944167)) (lf 2023615)) (node (node (lf 221207) (lf 116560715481146) (lf 221207) (lf 221207)) (node (lf 114912858300615) (lf 1062972122102333528) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104396091565) (lf 7969930291925018607676) (lf 139104396091565) (lf 139104396091565)) (lf 3309861)) (node (node (lf 129204361732267) (lf 9150548936441364922432) (lf 129204361732267) (lf 129204361732267)) (node (lf 134704738771155) (lf 936830091722522644) (lf 134704738771155) (lf 134704738771155)) (lf 68727597867093) (lf 3277139)))) (node (node (node (node (lf 80273610948740) (lf 3490145) (lf 80273610948740) (lf 80273610948740)) (node (lf 59926403915789) (lf 138552827412566) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106587207) (lf 7674728321559367811092) (lf 48934106587207) (lf 48934106587207)) (lf 8121147495)) (node (node (lf 9731956871) (lf 105562780467216) (lf 9731956871) (lf 9731956871)) (node (lf 94905178124558541550600218) (lf 860288693830090772) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 118758396592166) (lf 1827023) (lf 1827023)) (lf 9298289549712696230074)) (node (node (lf 963870385950048390) (lf 116559775957036) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15369674949) (lf 16376389748) (lf 15369674949) (lf 15369674949)) (node (lf 1621357445551800420) (lf 118761215164496) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 17249018081)) (node (node (lf 270365) (lf 2031736) (lf 270365) (lf 270365)) (node (lf 15101206735) (lf 118756383326216) (lf 15101206735) (lf 15101206735)) (lf 16040911023) (lf 3359031))) (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (node (lf 855780147877691534) (lf 9298140915524447191126) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 66526426882133) (lf 11408850980) (lf 66526426882133) (lf 66526426882133)) (lf 2039929)) (node (node (lf 114909770817673) (lf 105563585773596) (lf 114909770817673) (lf 114909770817673)) (node (lf 33539064438813) (lf 122607492284452) (lf 33539064438813) (lf 33539064438813)) (node (lf 942187) (lf 7969822195638356869162) (lf 942187) (lf 942187)) (lf 17249050869)) (node (node (lf 3959644179) (lf 100067235512366) (lf 3959644179) (lf 3959644179)) (node (lf 58829979639883) (lf 909834883244310596) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040960235) (lf 7969840217733447778360) (lf 16040960235) (lf 16040960235)) (lf 3326217)) (node (node (lf 1008911880453062800) (lf 8043618185729653817398) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12470512453668838203410) (lf 11945787404) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 141303419347153) (lf 3547567))) (node (node (node (lf 1140924421) (lf 3506553) (lf 1140924421) (lf 1140924421)) (node (lf 1089973376620322962) (lf 860288693024784392) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1117015867454570708) (lf 909828284765110308) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 136905775456441)) (node (node (lf 14161207443) (lf 117658213859356) (lf 14161207443) (lf 14161207443)) (node (lf 139100905906333) (lf 1004421475300212774) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315693605) (lf 118759604551736) (lf 7315693605) (lf 7315693605)) (lf 909407)) (node (node (lf 33537050976269) (lf 102266795671606) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663173) (lf 1004417079669555274) (lf 1663173) (lf 1663173)) (node (lf 13429788193594314407980) (lf 8560226100085774745656) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3490077)) (node (node (lf 15637733513) (lf 113262583201856) (lf 15637733513) (lf 15637733513)) (node (lf 48933972369429) (lf 1098979471933243404) (lf 48933972369429) (lf 48933972369429)) (lf 16443662547) (lf 3342667))) (node (node (node (lf 15944059559947) (lf 7084324422609508073488) (lf 15944059559947) (lf 15944059559947)) (node (lf 9076653869361651826838) (lf 122607894986764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843413) (lf 945866977925742628) (lf 1843413) (lf 1843413)) (lf 9445854497302006923448)) (node (node (lf 116558702747794) (lf 119858310889516) (lf 116558702747794) (lf 116558702747794)) (node (lf 11806208975238779568160) (lf 13556768842) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6912794663) (lf 118760409858116) (lf 6912794663) (lf 6912794663)) (lf 2105473)) (node (node (lf 86441664369572614215221262) (lf 131953878499386) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113813078204559) (lf 74769206706184) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484269) (lf 9002983988851651575868) (lf 16980484269) (lf 16980484269)) (lf 3227943)) (node (node (lf 102816082649227) (lf 9298239982621621616704) (lf 102816082649227) (lf 102816082649227)) (node (lf 14295916693) (lf 107762072190996) (lf 14295916693) (lf 14295916693)) (lf 13724936101522781798484) (lf 3391829))))) (node (node (node (node (node (lf 90117) (lf 3473751) (lf 90117) (lf 90117)) (node (lf 1053944578930204810) (lf 131955220676686) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 16443449557) (lf 118757188632596) (lf 16443449557) (lf 16443449557)) (lf 139104933028053)) (node (node (lf 9887652990688889487364) (lf 102264245534736) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8120639543) (lf 111057050353676) (lf 8120639543) (lf 8120639543)) (node (lf 1745053) (lf 1062963868517138468) (lf 1745053) (lf 1745053)) (lf 8389615707)) (node (node (lf 188435) (lf 100067101294636) (lf 188435) (lf 188435)) (node (lf 141300197728441) (lf 14094426194) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911047) (lf 114362497499206) (lf 16040911047) (lf 16040911047)) (lf 8658034801)) (node (node (lf 1826977) (lf 119859653066816) (lf 1826977) (lf 1826977)) (node (lf 8781650092566125265038) (lf 81372987424776) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211023) (lf 9002983993249698086980) (lf 7584211023) (lf 7584211023)) (lf 3244331))) (node (node (node (lf 4630585349) (lf 3228003) (lf 4630585349) (lf 4630585349)) (node (lf 129754989961386) (lf 131956428636256) (lf 129754989961386) (lf 129754989961386)) (node (lf 119311441748119) (lf 7969930269934786052116) (lf 119311441748119) (lf 119311441748119)) (lf 7986667575)) (node (node (lf 11745222791) (lf 119856431841296) (lf 11745222791) (lf 11745222791)) (node (lf 102816351084699) (lf 1004411578487455764) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450596896) (lf 8707691956389057855526) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 14020102025499227619388)) (node (node (lf 5972860937) (lf 136350985551916) (lf 5972860937) (lf 5972860937)) (node (lf 1468229559387799623) (lf 1004411580903374904) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16175145191) (lf 127557442535506) (lf 16175145191) (lf 16175145191)) (lf 9482761497348356702400)) (node (node (lf 532513) (lf 123159530176596) (lf 532513) (lf 532513)) (node (lf 132505178595473) (lf 9932275724) (lf 132505178595473) (lf 132505178595473)) (lf 70926084186217) (lf 3391803))) (node (node (node (lf 9597689991) (lf 3506545) (lf 9597689991) (lf 9597689991)) (node (lf 32439284424723) (lf 122606687084582) (lf 32439284424723) (lf 32439284424723)) (node (lf 66526963769429) (lf 12616957988) (lf 66526963769429) (lf 66526963769429)) (lf 66528306077785)) (node (node (lf 936836693155233928) (lf 123155772080156) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 68723839311901) (lf 122608834625572) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 107764085456946) (lf 1925351) (lf 1925351)) (lf 16980549869)) (node (node (lf 14698127515) (lf 119858445107246) (lf 14698127515) (lf 14698127515)) (node (lf 14698537163) (lf 1004421477313478724) (lf 14698537163) (lf 14698537163)) (node (lf 16040943787) (lf 7969876246530466807864) (lf 16040943787) (lf 16040943787)) (lf 3375377)) (node (node (lf 1315106069726666756) (lf 123157516910646) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 133605361377491) (lf 13556596748) (lf 133605361377491) (lf 133605361377491)) (lf 1153054011731837136) (lf 3293509))) (node (node (node (lf 1138699) (lf 3391869) (lf 1138699) (lf 1138699)) (node (lf 93696104730988573316399126) (lf 936853734980976648) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 67626072694859) (lf 936852081955274788) (lf 67626072694859) (lf 67626072694859)) (lf 136905641238745)) (node (node (lf 1220629) (lf 95669054717996) (lf 1220629) (lf 1220629)) (node (lf 1135011022429847708) (lf 1062972119015325738) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16443580645) (lf 108864268189756) (lf 16443580645) (lf 16443580645)) (lf 2105567)) (node (node (lf 10537361557) (lf 119858981978166) (lf 10537361557) (lf 10537361557)) (node (lf 1941713) (lf 1004421478118785104) (lf 1941713) (lf 1941713)) (node (lf 132507057873069) (lf 9002956965054864048184) (lf 132507057873069) (lf 132507057873069)) (lf 3473695)) (node (node (lf 127555698213000) (lf 131954281152576) (lf 127555698213000) (lf 127555698213000)) (node (lf 48933972254741) (lf 1044942872669356044) (lf 48933972254741) (lf 48933972254741)) (lf 16846315699) (lf 3178833)))) (node (node (node (node (lf 1161938600137375748) (lf 3359067) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 24741897609229) (lf 119860995244116) (lf 24741897609229) (lf 24741897609229)) (node (lf 134704738771093) (lf 7969795161945964691476) (lf 134704738771093) (lf 134704738771093)) (lf 1135043461982863588)) (node (node (lf 1171471) (lf 116557896908816) (lf 1171471) (lf 1171471)) (node (lf 16711622839) (lf 127550328922124) (lf 16711622839) (lf 16711622839)) (node (lf 794719) (lf 1099005860212703268) (lf 794719) (lf 794719)) (lf 16980599019)) (node (node (lf 3691175955) (lf 9297996777246626889772) (lf 3691175955) (lf 3691175955)) (node (lf 9445602264933595545760) (lf 15570821224) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15503777959) (lf 134153707094086) (lf 15503777959) (lf 15503777959)) (lf 8657969217)) (node (node (lf 1237135) (lf 138551351017536) (lf 1237135) (lf 1237135)) (node (lf 53331750412305) (lf 936823494652755976) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194347) (lf 7969930297422576746566) (lf 16175194347) (lf 16175194347)) (lf 3359023))) (node (node (node (lf 2483200005) (lf 3178857) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 138555109113976) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571270) (lf 8707836061681529323540) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16712130743)) (node (node (lf 1187857) (lf 138548129792016) (lf 1187857) (lf 1187857)) (node (lf 9224227824150620029082) (lf 1062930883168428052) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248821457) (lf 103365502009386) (lf 17248821457) (lf 17248821457)) (lf 139105067245805)) (node (node (lf 10330573028833030750228) (lf 9150539918246993887276) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 127008023109831) (lf 972882535221231672) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712081641) (lf 129756868477016) (lf 16712081641) (lf 16712081641)) (lf 3260675)) (node (node (lf 6510092321) (lf 138552827412566) (lf 6510092321) (lf 6510092321)) (node (lf 132506252353681) (lf 107756703219724) (lf 132506252353681) (lf 132506252353681)) (lf 13577380161132323242064) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3309941) (lf 11208351879) (lf 11208351879)) (node (lf 133603213631667) (lf 860268901815189512) (lf 133603213631667) (lf 133603213631667)) (node (lf 12691900407449987498068) (lf 13959299108) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 113643749955258445950943288)) (node (node (lf 5570207763) (lf 9297978754052024352796) (lf 5570207763) (lf 5570207763)) (node (lf 106115557187741) (lf 127550328922148) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876069) (lf 129754318340146) (lf 1876069) (lf 1876069)) (lf 9445872513900345131196)) (node (node (lf 14698111115) (lf 7600878309163263246382) (lf 14698111115) (lf 14698111115)) (node (lf 15772246155) (lf 1099000917779185732) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 8707755016679445807160) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293461)) (node (node (lf 12282355879) (lf 9298239977124063477814) (lf 12282355879) (lf 12282355879)) (node (lf 981902380739747986) (lf 15570108428) (lf 981902380739747986) (lf 981902380739747986)) (lf 7986913395) (lf 3227975))) (node (node (node (lf 5033385995) (lf 3383707) (lf 5033385995) (lf 5033385995)) (node (lf 135802102669479) (lf 81370235961356) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698569883) (lf 945863679390810148) (lf 14698569883) (lf 14698569883)) (lf 141303956185273)) (node (node (lf 1946329093) (lf 100067101294636) (lf 1946329093) (lf 1946329093)) (node (lf 516151) (lf 13153894463) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 127555966140476) (lf 16443547845) (lf 16443547845)) (lf 2056383)) (node (node (lf 846764701413228692) (lf 138550679928886) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 44535523139655) (lf 1098993770618060882) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175177957) (lf 7674728343549600366652) (lf 16175177957) (lf 16175177957)) (lf 3195173)) (node (node (lf 10994736881380184383498) (lf 8043744292016778559552) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 12544308436063486509076) (lf 1098993765584617484) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 66528306159701) (lf 3293521)))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 1138823) (lf 1138823)) (node (lf 59926403964941) (lf 119861129461846) (lf 59926403964941) (lf 59926403964941)) (node (lf 134704470204565) (lf 7674692292762348781588) (lf 134704470204565) (lf 134704470204565)) (lf 1135043461982748884)) (node (node (lf 5301739535) (lf 131951059927056) (lf 5301739535) (lf 5301739535)) (node (lf 67624059232307) (lf 1004393986301149204) (lf 67624059232307) (lf 67624059232307)) (node (lf 1843423) (lf 107763280150566) (lf 1843423) (lf 1843423)) (lf 16846250203)) (node (node (lf 12282159239) (lf 9150449846254446313516) (lf 12282159239) (lf 12282159239)) (node (lf 178127595151364) (lf 15839518828) (lf 178127595151364) (lf 178127595151364)) (node (lf 66528037642341) (lf 129755928952906) (lf 66528037642341) (lf 66528037642341)) (lf 17249050849)) (node (node (lf 1826959) (lf 1785946) (lf 1826959) (lf 1826959)) (node (lf 1513262256791076880) (lf 107761266884616) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16040943823) (lf 9003056057440805912656) (lf 16040943823) (lf 16040943823)) (lf 3277107))) (node (node (node (lf 13221568645) (lf 3178861) (lf 13221568645) (lf 13221568645)) (node (lf 96218744414351) (lf 8265105231896812109908) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798001593970114710) (lf 909818389160312868) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577781943)) (node (node (lf 10035389081661512728588) (lf 95667980976156) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 35738222026797) (lf 1564708) (lf 35738222026797) (lf 35738222026797)) (node (lf 876645) (lf 127554758180906) (lf 876645) (lf 876645)) (lf 139105067180221)) (node (node (lf 1946378259) (lf 8855419034664868462636) (lf 1946378259) (lf 1946378259)) (node (lf 126457663250566) (lf 1099000916973879352) (lf 126457663250566) (lf 126457663250566)) (node (lf 7315742763) (lf 134156257230956) (lf 7315742763) (lf 7315742763)) (lf 3326211)) (node (node (lf 12953329809) (lf 138553498501216) (lf 12953329809) (lf 12953329809)) (node (lf 63228026216531) (lf 11408850956) (lf 63228026216531) (lf 63228026216531)) (lf 132507192074449) (lf 3473729))) (node (node (node (lf 13356032135) (lf 3408249) (lf 13356032135) (lf 13356032135)) (node (lf 133053390700723) (lf 12818907144) (lf 133053390700723) (lf 133053390700723)) (node (lf 136904298930389) (lf 15838576676) (lf 136904298930389) (lf 136904298930389)) (lf 136905775554777)) (node (node (lf 12013707411) (lf 8265006121918684200988) (lf 12013707411) (lf 12013707411)) (node (lf 139100906021021) (lf 1004410480183771174) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258149) (lf 111063023042616) (lf 7047258149) (lf 7047258149)) (lf 1007711)) (node (node (lf 15944730714125) (lf 131953073193006) (lf 15944730714125) (lf 15944730714125)) (node (lf 14027415749) (lf 1062958370959122502) (lf 14027415749) (lf 14027415749)) (node (lf 68727060930605) (lf 9002920936257845018680) (lf 68727060930605) (lf 68727060930605)) (lf 3424537)) (node (node (lf 1035927981531652230) (lf 123157785346106) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1744981) (lf 936849882931986444) (lf 1744981) (lf 1744981)) (lf 7718199347) (lf 3162443))) (node (node (node (lf 13624369291) (lf 85771570872336) (lf 13624369291) (lf 13624369291)) (node (lf 7010591510958326464662) (lf 122606686879756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794261) (lf 1098986069003108388) (lf 1794261) (lf 1794261)) (lf 9445854497302812360888)) (node (node (lf 117108525670533) (lf 113261241024556) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564855) (lf 13289119814) (lf 1564855) (lf 1564855)) (node (lf 7986815079) (lf 111063828348996) (lf 7986815079) (lf 7986815079)) (lf 1958111)) (node (node (lf 221199) (lf 117660227125306) (lf 221199) (lf 221199)) (node (lf 131405666967751) (lf 1098997069152944216) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177901) (lf 9002947960054632546364) (lf 16175177901) (lf 16175177901)) (lf 3326245)) (node (node (lf 102815948431499) (lf 8855419045659984740416) (lf 102815948431499) (lf 102815948431499)) (node (lf 119311307530389) (lf 93468420816916) (lf 119311307530389) (lf 119311307530389)) (lf 112434676557187077582389332) (lf 3293523)))) (node (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 59927477723149) (lf 123159932829786) (lf 59927477723149) (lf 59927477723149)) (node (lf 103367511432038939215151126) (lf 7748515297854340235284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8121147479)) (node (node (lf 11745239183) (lf 8265006115321614434320) (lf 11745239183) (lf 11745239183)) (node (lf 103916399648939) (lf 1004403881905946644) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 129753513033766) (lf 1843297) (lf 1843297)) (lf 2072701)) (node (node (lf 1543675913) (lf 117659287601196) (lf 1543675913) (lf 1543675913)) (node (lf 14295801989) (lf 1004410480989077554) (lf 14295801989) (lf 14295801989)) (node (lf 1621361843598311524) (lf 127557308317776) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 17249018049)) (node (node (lf 2214830097) (lf 2064508) (lf 2214830097) (lf 2214830097)) (node (lf 16174948559) (lf 129751499767816) (lf 16174948559) (lf 16174948559)) (lf 16040714415) (lf 3424567))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664260774) (lf 9150593984532266614870) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5973401685) (lf 846770192460890148) (lf 5973401685) (lf 5973401685)) (lf 66528440393833)) (node (node (lf 87970662170760) (lf 1277980) (lf 87970662170760) (lf 87970662170760)) (node (lf 68723570860077) (lf 105015708942372) (lf 68723570860077) (lf 68723570860077)) (node (lf 1594336947366314084) (lf 8707709972986590625834) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 141304224719037)) (node (node (lf 6107389979) (lf 102266258800686) (lf 6107389979) (lf 6107389979)) (node (lf 1486246157188972619) (lf 1004413780731969604) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16846266603) (lf 8560136028093227171896) (lf 16846266603) (lf 16846266603)) (lf 3178765)) (node (node (lf 160531650748420) (lf 105565330604086) (lf 160531650748420) (lf 160531650748420)) (node (lf 120410953392339) (lf 12348489740) (lf 120410953392339) (lf 120410953392339)) (lf 141303419314385) (lf 3178821))) (node (node (node (lf 1188959098322862084) (lf 3539321) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1499191) (lf 1004403881100640264) (lf 1499191) (lf 1499191)) (node (lf 136354006221012) (lf 936849882931986468) (lf 136354006221012) (lf 136354006221012)) (lf 136905775325369)) (node (node (lf 12013756563) (lf 119857237147676) (lf 12013756563) (lf 12013756563)) (node (lf 864795044787617948) (lf 1062972118746890278) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7852564549) (lf 127555697705016) (lf 7852564549) (lf 7852564549)) (lf 115457138689183988937637950)) (node (node (lf 10477894764999764770828) (lf 105565330604086) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15906463941) (lf 972888576562495562) (lf 15906463941) (lf 15906463941)) (node (lf 13429788191944845590572) (lf 8707800052675719594040) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3522845)) (node (node (lf 15637880969) (lf 116561118134336) (lf 15637880969) (lf 15637880969)) (node (lf 64327135158341) (lf 972880879511109644) (lf 64327135158341) (lf 64327135158341)) (lf 16443662515) (lf 3359055))) (node (node (node (lf 15944059559941) (lf 94567664025616) (lf 15944059559941) (lf 15944059559941)) (node (lf 9076653868811560468630) (lf 107758515421196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2072801) (lf 972888576092618788) (lf 2072801) (lf 2072801)) (lf 9445854496202495295672)) (node (node (lf 116558232961156) (lf 123156845821996) (lf 116558232961156) (lf 116558232961156)) (node (lf 11806492703664705601592) (lf 14966931530) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040927463) (lf 127556503011396) (lf 16040927463) (lf 16040927463)) (lf 8658067577)) (node (node (lf 1319067) (lf 138550948364346) (lf 1319067) (lf 1319067)) (node (lf 131405532684431) (lf 9126903816) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298240007368016167084) (lf 9003056046445689634876) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3260711)) (node (node (lf 129205167055019) (lf 116562057658446) (lf 129205167055019) (lf 129205167055019)) (node (lf 134704470319301) (lf 108861583835156) (lf 134704470319301) (lf 134704470319301)) (lf 139104933028083) (lf 3424597))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 155653) (lf 155653)) (node (lf 1053944579064422538) (lf 136353267253326) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14564368533) (lf 127553281785876) (lf 14564368533) (lf 14564368533)) (lf 136905641205973)) (node (node (lf 9887652997286160605194) (lf 105562780467216) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 8120705081) (lf 115455096930316) (lf 8120705081) (lf 8120705081)) (node (lf 2072733) (lf 972892974139195428) (lf 2072733) (lf 2072733)) (lf 8389615675)) (node (node (lf 188423) (lf 8264961094718503436332) (lf 188423) (lf 188423)) (node (lf 141300197728417) (lf 14966997074) (lf 141300197728417) (lf 141300197728417)) (node (lf 16040911015) (lf 115462009143366) (lf 16040911015) (lf 16040911015)) (lf 8658034785)) (node (node (lf 1269911) (lf 123158187999296) (lf 1269911) (lf 1269911)) (node (lf 8781650092016033906830) (lf 7969660047360073564168) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 8707908145663846449220) (lf 7584210991) (lf 7584210991)) (lf 3309867))) (node (node (node (lf 1409392645) (lf 3260771) (lf 1409392645) (lf 1409392645)) (node (lf 15839109290) (lf 136354475212896) (lf 15839109290) (lf 15839109290)) (node (lf 135804250415303) (lf 7969939277134040809492) (lf 135804250415303) (lf 135804250415303)) (lf 16712130803)) (node (node (lf 13892706439) (lf 123154966773776) (lf 13892706439) (lf 13892706439)) (node (lf 138001260109979) (lf 1004417076045676564) (lf 138001260109979) (lf 138001260109979)) (node (lf 106390194929471083827036192) (lf 7969876236634862157862) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 14020102025499227553852)) (node (node (lf 5973155861) (lf 138550008840236) (lf 5973155861) (lf 5973155861)) (node (lf 1468229558850871302) (lf 1004413779926663224) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16712016103) (lf 129756465823826) (lf 16712016103) (lf 16712016103)) (lf 3162371)) (node (node (lf 794657) (lf 131955623329876) (lf 794657) (lf 794657)) (node (lf 16175079633) (lf 294924) (lf 16175079633) (lf 16175079633)) (lf 62129722695761) (lf 3506491))) (node (node (node (lf 10134560903) (lf 3539313) (lf 10134560903) (lf 10134560903)) (node (lf 1378164161762451474) (lf 122608834625599) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 6510288981) (lf 13153894436) (lf 6510288981) (lf 6510288981)) (lf 66528306077753)) (node (node (lf 114359947894920) (lf 131951865233436) (lf 114359947894920) (lf 114359947894920)) (node (lf 68723570745373) (lf 111057050353700) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990887) (lf 114361155321906) (lf 1990887) (lf 1990887)) (lf 139104664527037)) (node (node (lf 12550627475) (lf 123156980039726) (lf 12550627475) (lf 12550627475)) (node (lf 15772278987) (lf 1044942872669577284) (lf 15772278987) (lf 15772278987)) (node (lf 16846250187) (lf 9002893914660080746552) (lf 16846250187) (lf 16846250187)) (lf 3457297)) (node (node (lf 1368103) (lf 131953610063926) (lf 1368103) (lf 1368103)) (node (lf 120410953375891) (lf 13959299084) (lf 120410953375891) (lf 120410953375891)) (lf 1153054011731804368) (lf 3342661))) (node (node (node (lf 2885787659) (lf 3416479) (lf 2885787659) (lf 2885787659)) (node (lf 101717107957927) (lf 972882532000006152) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696389844703002650) (lf 972880879511109668) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 136905641238713)) (node (node (lf 1946329107) (lf 6715398563727063498796) (lf 1946329107) (lf 1946329107)) (node (lf 1135012671898615964) (lf 12819251250) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 15638241477) (lf 111063291478076) (lf 15638241477) (lf 15638241477)) (lf 2105535)) (node (node (lf 12684861595) (lf 123157516910646) (lf 12684861595) (lf 12684861595)) (node (lf 1941701) (lf 1062972121565462608) (lf 1941701) (lf 1941701)) (node (lf 16980484331) (lf 8707836081472738623544) (lf 16980484331) (lf 16980484331)) (lf 3490079)) (node (node (lf 15570763912) (lf 136352327729216) (lf 15570763912) (lf 15570763912)) (node (lf 64327403610133) (lf 1062957271447273484) (lf 64327403610133) (lf 64327403610133)) (lf 16309182643) (lf 3211601)))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 59926403964965) (lf 123159530176596) (lf 59926403964965) (lf 59926403964965)) (node (lf 16443416773) (lf 7231952420594004721684) (lf 16443416773) (lf 16443416773)) (lf 1135043461982863572)) (node (node (lf 1140973579) (lf 117657408552976) (lf 1140973579) (lf 1140973579)) (node (lf 16711688377) (lf 129749620613132) (lf 16711688377) (lf 16711688377)) (node (lf 778331) (lf 1099008059235991588) (lf 778331) (lf 778331)) (lf 16980598971)) (node (node (lf 5838921751) (lf 105564659515436) (lf 5838921751) (lf 5838921751)) (node (lf 1153027620231151776) (lf 15571083368) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9076870068535266164902) (lf 114362765934666) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 8657838145)) (node (node (lf 1564823) (lf 1687630) (lf 1564823) (lf 1564823)) (node (lf 62127843434513) (lf 972852292208590856) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194343) (lf 7969930299621600002122) (lf 16175194343) (lf 16175194343)) (lf 3506479))) (node (node (node (lf 4630683653) (lf 3211625) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594852390) (lf 8043735292514105196622) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8191327264458147414166) (lf 9002983966861419020308) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16577880279)) (node (node (lf 44531361882121) (lf 8265069165716397735952) (lf 44531361882121) (lf 44531361882121)) (node (lf 9224227824150619963546) (lf 1098983322371915796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 141302345441489) (lf 107763548586026) (lf 141302345441489) (lf 141302345441489)) (lf 16980599029)) (node (node (lf 10330573028833030750216) (lf 8265105209906579554348) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 118211393151111) (lf 1004421476508172344) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117024664621465828) (lf 134154915053656) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3285391)) (node (node (lf 10805813393) (lf 123159932829786) (lf 10805813393) (lf 10805813393)) (node (lf 1080987069898670224) (lf 114354578292748) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 13577380161132323209296) (lf 3375425))) (node (node (node (lf 13355835527) (lf 3342709) (lf 13355835527) (lf 13355835527)) (node (lf 133602945163411) (lf 105012487553032) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709622509781) (lf 14093533220) (lf 123709622509781) (lf 123709622509781)) (lf 113643749955258445950812216)) (node (node (lf 5570453523) (lf 102265050841116) (lf 5570453523) (lf 5570453523)) (node (lf 139101174472891) (lf 134155384815652) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315726437) (lf 103366441533496) (lf 7315726437) (lf 7315726437)) (lf 1056891)) (node (node (lf 14698373275) (lf 105564793733166) (lf 14698373275) (lf 14698373275)) (node (lf 129207314800843) (lf 1004417079401119814) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941613) (lf 7674755362948341383224) (lf 1941613) (lf 1941613)) (lf 3326229)) (node (node (lf 15503581351) (lf 105565599039546) (lf 15503581351) (lf 15503581351)) (node (lf 1089988771796639890) (lf 15838576652) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 8255348851) (lf 3260743))) (node (node (node (lf 5033517067) (lf 3441023) (lf 5033517067) (lf 5033517067)) (node (lf 100617327796375) (lf 122605478772748) (lf 100617327796375) (lf 100617327796375)) (node (lf 16846119115) (lf 972885277557686308) (lf 16846119115) (lf 16846119115)) (lf 141303956054201)) (node (node (lf 5704491029) (lf 102266124582956) (lf 5704491029) (lf 5704491029)) (node (lf 516143) (lf 13154902084) (lf 516143) (lf 516143)) (node (lf 1099008067021611204) (lf 129754989428796) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 2023663)) (node (node (lf 270351) (lf 105565599039546) (lf 270351) (lf 270351)) (node (lf 100949364644900102929465358) (lf 1044953867785855064) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823917) (lf 7969876248729490063420) (lf 132507057823917) (lf 132507057823917)) (lf 3227941)) (node (node (lf 102816082665643) (lf 8265105220901695832128) (lf 102816082665643) (lf 102816082665643)) (node (lf 14564368595) (lf 1098997064119549964) (lf 14564368595) (lf 14564368595)) (lf 68727329415253) (lf 3342673)))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1204359) (lf 1204359)) (node (lf 33538124849165) (lf 123159664394326) (lf 33538124849165) (lf 33538124849165)) (node (lf 9002984002601856041108) (lf 7969840197942238478356) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2023543)) (node (node (lf 5301985295) (lf 138548129792016) (lf 5301985295) (lf 5301985295)) (node (lf 33539064422427) (lf 12819005460) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827035) (lf 108862791794726) (lf 1827035) (lf 1827035)) (lf 16846250171)) (node (node (lf 14429642887) (lf 9298023798844391161900) (lf 14429642887) (lf 14429642887)) (node (lf 1459221260487139332) (lf 16376127604) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 13282196226605860044900) (lf 134153975529546) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 17249050817)) (node (node (lf 8191210140627507527822) (lf 1835104) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1513271052884099088) (lf 111059801817096) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16040943791) (lf 9002984000946279481426) (lf 16040943791) (lf 16040943791)) (lf 3309875))) (node (node (node (lf 13221666949) (lf 3195245) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971431) (lf 9150593983432754987092) (lf 131403384971431) (lf 131403384971431)) (node (lf 1777753) (lf 936839987327189028) (lf 1777753) (lf 1777753)) (lf 16577650871)) (node (node (lf 10035389081661512728584) (lf 100066027552796) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 35738222026781) (lf 778276) (lf 35738222026781) (lf 35738222026781)) (node (lf 876647) (lf 129753781469226) (lf 876647) (lf 876647)) (lf 16980598973)) (node (node (lf 3959660571) (lf 9150593961442522431532) (lf 3959660571) (lf 3959660571)) (node (lf 126458200121478) (lf 882808887433527356) (lf 126458200121478) (lf 126458200121478)) (node (lf 8255266891) (lf 7748515314347014651954) (lf 8255266891) (lf 8255266891)) (lf 3211529)) (node (node (lf 15100813457) (lf 7084387493895012302902) (lf 15100813457) (lf 15100813457)) (node (lf 12470512453668972429395) (lf 846770192460890124) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 141303419347177) (lf 3506497))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 133053122240658) (lf 14966390792) (lf 133053122240658) (lf 133053122240658)) (node (lf 1117015867454570708) (lf 16375513124) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 136905775554745)) (node (node (lf 14161191059) (lf 113260167282716) (lf 14161191059) (lf 14161191059)) (node (lf 106115557073053) (lf 1004411579695415334) (lf 106115557073053) (lf 106115557073053)) (node (lf 7852630117) (lf 114361557975096) (lf 7852630117) (lf 7852630117)) (lf 974959)) (node (node (lf 33537051025421) (lf 136351119769646) (lf 33537051025421) (lf 33537051025421)) (node (lf 1712331) (lf 1062972120894373958) (lf 1712331) (lf 1712331)) (node (lf 13429788193594314408036) (lf 7748569360841078079544) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490073)) (node (node (lf 12416508041) (lf 138550948364346) (lf 12416508041) (lf 12416508041)) (node (lf 48933972369477) (lf 945857082320945164) (lf 48933972369477) (lf 48933972369477)) (lf 16577896691) (lf 3195211))) (node (node (node (lf 13624500363) (lf 94567664025616) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651925158) (lf 1564684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2072795) (lf 909835981346619428) (lf 2072795) (lf 2072795)) (lf 9445854497302812229816)) (node (node (lf 85771907383428) (lf 116559775957036) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564847) (lf 14966898758) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 114362363281476) (lf 7047274567) (lf 7047274567)) (lf 1958079)) (node (node (lf 778267) (lf 119859250413626) (lf 778267) (lf 778267)) (node (lf 114912858267791) (lf 1062977062656868447) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484325) (lf 8560262131081817030716) (lf 16980484325) (lf 16980484325)) (lf 3162407)) (node (node (lf 129205167038635) (lf 8855446067257749012544) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295916741) (lf 101165002326036) (lf 14295916741) (lf 14295916741)) (lf 13724936103172250681444) (lf 3342675)))) (node (node (node (node (lf 872488965) (lf 3539297) (lf 872488965) (lf 872488965)) (node (lf 11068532865973856059404) (lf 131956025983066) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 103367511432038939215052822) (lf 7969876226739257507860) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8121147447)) (node (node (lf 13892722831) (lf 113259361976336) (lf 13892722831) (lf 13892722831)) (node (lf 138001394393267) (lf 882810540257738772) (lf 138001394393267) (lf 138001394393267)) (node (lf 12987084341976450662480) (lf 134151559610406) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 68727732084845)) (node (node (lf 3825393673) (lf 119858310889516) (lf 3825393673) (lf 3825393673)) (node (lf 125358554259588) (lf 1004418177570586674) (lf 125358554259588) (lf 125358554259588)) (node (lf 1621361844068098150) (lf 129756331606096) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 17248952545)) (node (node (lf 4362346525) (lf 123159127523406) (lf 4362346525) (lf 4362346525)) (node (lf 14027448465) (lf 7969876220142187741192) (lf 14027448465) (lf 14027448465)) (lf 8855513644349823500462) (lf 3506487))) (node (node (node (lf 4764803079) (lf 3375473) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664260750) (lf 9150666047623862812768) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 66526963769431) (lf 882798990016725028) (lf 66526963769431) (lf 66526963769431)) (lf 66528440393817)) (node (node (lf 936836693155233928) (lf 113260167282716) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 68723570860061) (lf 122607894986788) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 8707746001783609655338) (lf 1892581) (lf 1892581)) (lf 17249050861)) (node (node (lf 10537361555) (lf 105564793733166) (lf 10537361555) (lf 10537361555)) (node (lf 1486237360290619402) (lf 1004417079266902084) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 15906726091) (lf 9002857885863061717048) (lf 15906726091) (lf 15906726091)) (lf 3244301)) (node (node (lf 160535408902181) (lf 8855301946572114755638) (lf 160535408902181) (lf 160535408902181)) (node (lf 133605092925651) (lf 12616957964) (lf 133605092925651) (lf 133605092925651)) (lf 9445818464107210014928) (lf 3195205))) (node (node (node (lf 9731907719) (lf 3187075) (lf 9731907719) (lf 9731907719)) (node (lf 93694038668630720082395158) (lf 882810539452432392) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 136354476007638) (lf 972878680487821348) (lf 136354476007638) (lf 136354476007638)) (lf 141303956283625)) (node (node (lf 14161240211) (lf 123155772080156) (lf 14161240211) (lf 14161240211)) (node (lf 1135012671898730668) (lf 1099000915765919782) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7852564517) (lf 129754720993336) (lf 7852564517) (lf 7852564517)) (lf 2105595)) (node (node (lf 10478020867438799962132) (lf 1490998) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1941707) (lf 1004421477716131914) (lf 1941707) (lf 1941707)) (node (lf 13429788193594314358828) (lf 9002947957855609290808) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3359007)) (node (node (lf 12349390984) (lf 117660629778496) (lf 12349390984) (lf 12349390984)) (node (lf 46734814781461) (lf 1062952873400696844) (lf 46734814781461) (lf 46734814781461)) (lf 16577880275) (lf 3457359))) (node (node (node (lf 24740957921293) (lf 9150359758868735950864) (lf 24740957921293) (lf 24740957921293)) (node (lf 1515577) (lf 122608700391436) (lf 1515577) (lf 1515577)) (node (lf 1843357) (lf 1098989367538040868) (lf 1843357) (lf 1843357)) (lf 2056315)) (node (node (lf 954848892909928580) (lf 131952938975276) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 96718788228421268288241696) (lf 13959299135) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577798375) (lf 129755526299716) (lf 16577798375) (lf 16577798375)) (lf 8658067569)) (node (node (lf 1319063) (lf 1572928) (lf 1319063) (lf 1319063)) (node (lf 8781650092566125297862) (lf 882780298318807048) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 7969930296323065118788) (lf 1957999) (lf 1957999)) (lf 3309863)) (node (node (lf 837765199746654346) (lf 117661569302606) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 117112149942421) (lf 111060607123476) (lf 117112149942421) (lf 117112149942421)) (lf 136905641320661) (lf 3359063))))) (node (node (node (node (node (lf 90119) (lf 3211609) (lf 90119) (lf 90119)) (node (lf 1417261) (lf 138552290541646) (lf 1417261) (lf 1417261)) (node (lf 134704738771141) (lf 129752305074196) (lf 134704738771141) (lf 134704738771141)) (lf 139104664461525)) (node (node (lf 9887652997285959254020) (lf 1179664) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12953526455) (lf 118753631862796) (lf 12953526455) (lf 12953526455)) (node (lf 1135030266031145116) (lf 1098993765584617508) (lf 1135030266031145116) (lf 1135030266031145116)) (lf 8255135803)) (node (node (lf 450583) (lf 9150404810258172526636) (lf 450583) (lf 450583)) (node (lf 869299194305118368) (lf 14497079384) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577781959) (lf 118760544075846) (lf 16577781959) (lf 16577781959)) (lf 8658034753)) (node (node (lf 1269903) (lf 131954281152576) (lf 1269903) (lf 1269903)) (node (lf 1712209) (lf 9127100424) (lf 1712209) (lf 1712209)) (node (lf 7449960527) (lf 9003056050843736145988) (lf 7449960527) (lf 7449960527)) (lf 3326251))) (node (node (node (lf 2483134469) (lf 3309923) (lf 2483134469) (lf 2483134469)) (node (lf 129754989961386) (lf 138553498501216) (lf 129754989961386) (lf 129754989961386)) (node (lf 119311441649815) (lf 9002956945263654748180) (lf 119311441649815) (lf 119311441649815)) (lf 16712130791)) (node (node (lf 13892968591) (lf 131951059927056) (lf 13892968591) (lf 13892968591)) (node (lf 7010609527555859234970) (lf 972882532805312532) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101272273) (lf 7969930279830390702118) (lf 15101272273) (lf 15101272273)) (lf 14020088513050675347516)) (node (node (lf 5973155849) (lf 7896161321232462676012) (lf 5973155849) (lf 5973155849)) (node (lf 1468229559387742214) (lf 1004417078461595704) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16175145189) (lf 134154512400466) (lf 16175145189) (lf 16175145189)) (lf 3187075)) (node (node (lf 4362346513) (lf 138552693194836) (lf 4362346513) (lf 4362346513)) (node (lf 15101206673) (lf 101158828146700) (lf 15101206673) (lf 15101206673)) (lf 111225898279995991999184976) (lf 3522875))) (node (node (node (lf 11208302727) (lf 3178869) (lf 11208302727) (lf 11208302727)) (node (lf 1378164162030886930) (lf 105012487356424) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 8120901717) (lf 13288128548) (lf 8120901717) (lf 8120901717)) (lf 66528305946681)) (node (node (lf 1204243) (lf 138548935098396) (lf 1204243) (lf 1204243)) (node (lf 11658630518499585654812) (lf 122609640030244) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1990891) (lf 115460666966066) (lf 1990891) (lf 1990891)) (lf 16980549821)) (node (node (lf 14698111123) (lf 131953073193006) (lf 14698111123) (lf 14698111123)) (node (lf 13893197963) (lf 1062957271447494724) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 7453376419664914595896) (lf 16846250155) (lf 16846250155)) (lf 3490065)) (node (node (lf 1324114368627269638) (lf 8855392018564662329398) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 133605092909203) (lf 14093533196) (lf 133605092909203) (lf 133605092909203)) (lf 1153054011597586640) (lf 3162439))) (node (node (node (lf 5033271307) (lf 3539325) (lf 5033271307) (lf 5033271307)) (node (lf 101717107957911) (lf 1062954524547579912) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569931) (lf 1062952873400696868) (lf 14698569931) (lf 14698569931)) (lf 136905641107641)) (node (node (lf 5704425491) (lf 95669054717996) (lf 5704425491) (lf 5704425491)) (node (lf 532543) (lf 12819300408) (lf 532543) (lf 532543)) (node (lf 16443613413) (lf 114361826410556) (lf 16443613413) (lf 16443613413)) (lf 2056439)) (node (node (lf 103914654638229) (lf 131953610063926) (lf 103914654638229) (lf 103914654638229)) (node (lf 129756332376260) (lf 1099000918584492112) (lf 129756332376260) (lf 129756332376260)) (node (lf 15906726061) (lf 9002983986652628320312) (lf 15906726061) (lf 15906726061)) (lf 3522847)) (node (node (lf 1400875) (lf 138551351017536) (lf 1400875) (lf 1400875)) (node (lf 64327135043605) (lf 972891874627551244) (lf 64327135043605) (lf 64327135043605)) (lf 9224480056519836713138) (lf 3244369)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 33538124898317) (lf 136353669906516) (lf 33538124898317) (lf 33538124898317)) (node (lf 14295802005) (lf 9002839851673342902292) (lf 14295802005) (lf 14295802005)) (lf 1117027414004498644)) (node (node (lf 1140973575) (lf 119856431841296) (lf 1140973575) (lf 1140973575)) (node (lf 136352328261814) (lf 105013292859412) (lf 136352328261814) (lf 136352328261814)) (node (lf 778327) (lf 101166210285606) (lf 778327) (lf 778327)) (lf 16846315739)) (node (node (lf 12282159251) (lf 7822284272944942678060) (lf 12282159251) (lf 12282159251)) (node (lf 1153027620231119008) (lf 15839256684) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1908841) (lf 118760812511306) (lf 1908841) (lf 1908841)) (lf 17249050873)) (node (node (lf 1826967) (lf 1736788) (lf 1826967) (lf 1826967)) (node (lf 62128917192721) (lf 101164197019656) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194319) (lf 8560262142076933308496) (lf 16175194319) (lf 16175194319)) (lf 3162419))) (node (node (node (lf 4630814725) (lf 3309929) (lf 4630814725) (lf 4630814725)) (node (lf 11142328850567594852366) (lf 8265105228598277226574) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061571222) (lf 11140382756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16577880247)) (node (node (lf 44532435656717) (lf 94568469331996) (lf 44532435656717) (lf 44532435656717)) (node (lf 9224227823600260169882) (lf 122606686879780) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9445746397715736690848) (lf 114360618450986) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 139105067245757)) (node (node (lf 10330573028833030733832) (lf 8855401020266358947884) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 126458200178887) (lf 1062972119954849848) (lf 126458200178887) (lf 126458200178887)) (node (lf 8255283307) (lf 129757942218856) (lf 8255283307) (lf 8255283307)) (lf 3293443)) (node (node (lf 12953329821) (lf 131956025983066) (lf 12953329821) (lf 12953329821)) (node (lf 1728595) (lf 11140382732) (lf 1728595) (lf 1728595)) (lf 132507192107241) (lf 3408193))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (node (lf 133603213598867) (lf 122604673597448) (lf 133603213598867) (lf 133603213598867)) (node (lf 136903762043093) (lf 14496235556) (lf 136903762043093) (lf 136903762043093)) (lf 113643749955258445145505848)) (node (node (lf 10134659219) (lf 105563585773596) (lf 10134659219) (lf 10134659219)) (node (lf 103916399599773) (lf 12819152934) (lf 103916399599773) (lf 103916399599773)) (node (lf 7852597349) (lf 107764488110136) (lf 7852597349) (lf 7852597349)) (lf 1056863)) (node (node (lf 8043618171440365453450) (lf 113261375242286) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 129206509461643) (lf 1004418178912763974) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727060930667) (lf 7748542339243313807416) (lf 68727060930667) (lf 68727060930667)) (lf 3375385)) (node (node (lf 12282290311) (lf 8855301948771138011194) (lf 12282290311) (lf 12282290311)) (node (lf 1089990970819895442) (lf 16375513100) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 7852679251) (lf 3293511))) (node (node (node (lf 11476787339) (lf 3506559) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418983) (lf 6375637004) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 1044942872669356068) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 136904835801273)) (node (node (lf 10182981046450943836164) (lf 105564659515436) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581247) (lf 13154115652) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 134153036005436) (lf 1892455) (lf 1892455)) (lf 2023647)) (node (node (lf 778273) (lf 1523770) (lf 778273) (lf 778273)) (node (lf 100949364644900102929432590) (lf 1062968266563772504) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980517101) (lf 9002893916859104002108) (lf 16980517101) (lf 16980517101)) (lf 3260709)) (node (node (lf 96218878664843) (lf 8855401031261475225664) (lf 96218878664843) (lf 96218878664843)) (node (lf 119311307530437) (lf 9932406804) (lf 119311307530437) (lf 119311307530437)) (lf 68727597867109) (lf 3162451)))) (node (node (node (node (lf 1204363) (lf 3473761) (lf 1204363) (lf 1204363)) (node (lf 59927477723173) (lf 136353804124246) (lf 59927477723173) (lf 59927477723173)) (node (lf 1761367) (lf 9002857866071852417044) (lf 1761367) (lf 1761367)) (lf 8121147507)) (node (node (lf 9731956875) (lf 100065222246416) (lf 9731956875) (lf 9731956875)) (node (lf 94905178124558541550665754) (lf 14966489108) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 114360350015526) (lf 1827031) (lf 1827031)) (lf 16846119099)) (node (node (lf 14429905047) (lf 113261241024556) (lf 14429905047) (lf 14429905047)) (node (lf 1459221260487139332) (lf 16375513183) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 13282196226605860044900) (lf 115462680232016) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 17249018097)) (node (node (lf 1318945) (lf 1966192) (lf 1318945) (lf 1318945)) (node (lf 1513271053890756624) (lf 114358336749576) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16040911055) (lf 9003074085033454960744) (lf 16040911055) (lf 16040911055)) (lf 3326259))) (node (node (node (lf 107762072748165) (lf 3244397) (lf 107762072748165) (lf 107762072748165)) (node (lf 131403384971407) (lf 9150566962934502342742) (lf 131403384971407) (lf 131403384971407)) (node (lf 53332287348821) (lf 972868784883023908) (lf 53332287348821) (lf 53332287348821)) (lf 9150697582724241866934)) (node (node (lf 114908697059465) (lf 102265050841116) (lf 114908697059465) (lf 114908697059465)) (node (lf 68723839311931) (lf 1826852) (lf 68723839311931) (lf 68723839311931)) (node (lf 942183) (lf 134151828045866) (lf 942183) (lf 942183)) (lf 141304224719085)) (node (node (lf 6107144219) (lf 9150666019036560490540) (lf 6107144219) (lf 6107144219)) (node (lf 1035945575865442438) (lf 1004411581708681284) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7181262891) (lf 8707809056576439468082) (lf 7181262891) (lf 7181262891)) (lf 3293449)) (node (node (lf 15101075617) (lf 7896044233139708969014) (lf 15101075617) (lf 15101075617)) (node (lf 12470512451469814947858) (lf 882798990016725004) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 132507057856721) (lf 3522881))) (node (node (node (lf 1140924423) (lf 3449251) (lf 1140924423) (lf 1140924423)) (node (lf 133053390676114) (lf 860285394489851912) (lf 133053390676114) (lf 133053390676114)) (node (lf 123159866687700) (lf 891813885987192868) (lf 123159866687700) (lf 123159866687700)) (lf 136905775456473)) (node (node (lf 12013723795) (lf 116558702215196) (lf 12013723795) (lf 12013723795)) (node (lf 139101174472877) (lf 1004418176765280294) (lf 139101174472877) (lf 139101174472877)) (node (lf 7315693637) (lf 115461069619256) (lf 7315693637) (lf 7315693637)) (lf 974943)) (node (node (lf 18143888187405) (lf 8265069182209072152622) (lf 18143888187405) (lf 18143888187405)) (node (lf 15906513099) (lf 1099000917913403462) (lf 15906513099) (lf 15906513099)) (node (lf 13429734148749317144620) (lf 7969930289725995352120) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3391773)) (node (node (lf 15637880999) (lf 8043744288718243676218) (lf 15637880999) (lf 15637880999)) (node (lf 64327403610195) (lf 972878680487821324) (lf 64327403610195) (lf 64327403610195)) (lf 16846332147) (lf 3244363))) (node (node (node (lf 909820593553129611) (lf 6715389541134645952528) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 9076653869361651925142) (lf 778252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794205) (lf 936857579513495588) (lf 1794205) (lf 1794205)) (lf 9187586568371679461560)) (node (node (lf 954848892909928580) (lf 117659287601196) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581121) (lf 13557555274) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 115461874925636) (lf 7047274535) (lf 7047274535)) (lf 9445859000902036996286)) (node (node (lf 188431) (lf 123157785346106) (lf 188431) (lf 188431)) (node (lf 131405532717255) (lf 666607512983797768) (lf 131405532717255) (lf 131405532717255)) (node (lf 15906676909) (lf 8707836083671761879100) (lf 15906676909) (lf 15906676909)) (lf 3211559)) (node (node (lf 129204227498123) (lf 9150593972437638709312) (lf 129204227498123) (lf 129204227498123)) (node (lf 16443416787) (lf 103364025614356) (lf 16443416787) (lf 16443416787)) (lf 13724918087124272316500) (lf 3375445)))) (node (node (node (node (lf 1409359877) (lf 3162467) (lf 1409359877) (lf 1409359877)) (node (lf 130304812884139) (lf 136354072559706) (lf 130304812884139) (lf 130304812884139)) (node (lf 119311441748167) (lf 9002893894868871446548) (lf 119311441748167) (lf 119311441748167)) (lf 7986896983)) (node (node (lf 11745222795) (lf 116557896908816) (lf 11745222795) (lf 11745222795)) (node (lf 103916399583387) (lf 882786897200971796) (lf 103916399583387) (lf 103916399583387)) (node (lf 12986944728738332016672) (lf 7453313359374526644262) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 68727329366077)) (node (node (lf 5972877321) (lf 123156845821996) (lf 5972877321) (lf 5972877321)) (node (lf 1630279) (lf 1004406083345154104) (lf 1630279) (lf 1630279)) (node (lf 1621361844068098148) (lf 134154378182736) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 17248952513)) (node (node (lf 6509830173) (lf 117661971955796) (lf 6509830173) (lf 6509830173)) (node (lf 132506252353743) (lf 7969930263337716285448) (lf 132506252353743) (lf 132506252353743)) (lf 1974385) (lf 3522871))) (node (node (node (lf 4764852231) (lf 3457393) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664227982) (lf 9298240000213807661152) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510288983) (lf 11945787428) (lf 6510288983) (lf 6510288983)) (lf 66528440393785)) (node (node (lf 114358941237384) (lf 116558702215196) (lf 114358941237384) (lf 114358941237384)) (node (lf 35738221912093) (lf 107758515421220) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925349) (lf 7969930282029413957674) (lf 1925349) (lf 1925349)) (lf 141304224653501)) (node (node (lf 10537361547) (lf 1425454) (lf 10537361547) (lf 10537361547)) (node (lf 1486246156383641610) (lf 1004418178778546244) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 15906726059) (lf 7674728341350577111096) (lf 15906726059) (lf 15906726059)) (lf 3293453)) (node (node (lf 1315106069726666756) (lf 113261912113206) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 118211795902611) (lf 13153894412) (lf 118211795902611) (lf 118211795902611)) (lf 1153054011731837160) (lf 3227973))) (node (node (node (lf 9731907717) (lf 3219847) (lf 9731907717) (lf 9731907717)) (node (lf 93696104730989123407855638) (lf 1004411577682149384) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354476007636) (lf 1062950674377408548) (lf 136354476007636) (lf 136354476007636)) (lf 141303956283609)) (node (node (lf 14161436819) (lf 138548935098396) (lf 14161436819) (lf 14161436819)) (node (lf 1135012671898730652) (lf 12819185706) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6778560549) (lf 134152767569976) (lf 6778560549) (lf 6778560549)) (lf 2105591)) (node (node (lf 10478020867438799962124) (lf 116560447045686) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1712325) (lf 1044946171204460618) (lf 1712325) (lf 1712325)) (node (lf 139104396091627) (lf 7969939296925250109496) (lf 139104396091627) (lf 139104396091627)) (lf 3408159)) (node (node (lf 15570763942) (lf 119859653066816) (lf 15570763942) (lf 15570763942)) (node (lf 64327135158293) (lf 936856480001851404) (lf 64327135158293) (lf 64327135158293)) (lf 16577880243) (lf 3490127))) (node (node (node (lf 80999653353768227677749252) (lf 95667175669776) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362543159) (lf 108858027065356) (lf 4362543159) (lf 4362543159)) (node (lf 16980385949) (lf 945870276460675108) (lf 16980385949) (lf 16980385949)) (lf 8389615731)) (node (node (lf 116558702747780) (lf 138550008840236) (lf 116558702747780) (lf 116558702747780)) (node (lf 11806492703664705601568) (lf 13960208464) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638257863) (lf 134153572876356) (lf 15638257863) (lf 15638257863)) (lf 8658067553)) (node (node (lf 1319055) (lf 116561118134336) (lf 1319055) (lf 1319055)) (node (lf 8191291231262545068174) (lf 891787497707765768) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211051) (lf 7969939303522319876164) (lf 7584211051) (lf 7584211051)) (lf 3162411)) (node (node (lf 1053944579064430763) (lf 119860592590926) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 134704470319253) (lf 114359142055956) (lf 134704470319253) (lf 134704470319253)) (lf 139104664576213) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p27509 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa5e174829685330ba414c4465891a119220dc48f08351076247841c86df12441b744a18916128224ec48b0939127e245849e984b06ac6124e2985e238a2187c1b7061d39ae1788e6a9c8f06a47234e218e1a3882752c1b31c9938ee2f28e3a9be313646f84dd385ea374a6dec4e51b7908ee17a823a870b12641c2437f89320dfa1bec49906f90e0e24c838284eb0bcc13a427985e609e213dc2f304f50abe17882ae85530bc415442a785e20a9a219c497086510c624b8430885f125c217427385e609ca13bc2f304ed36b61788dac8857125c215442d892e10b2184c2ef06110c2e177830a860f0bbc183446f892a11ba6f1c4971bc537be1798dee9d47138c3054ea18b22171274fc12b1d3b20543a9c8570ea53a6e06a80fc8ebf1d7c0bc4e99898a182a402c81b10091e6e42b879a9d2f16442df4e95828205aa749c5f71d230c543e1884a9d1f06bc1864e8d8a1214043394e8b8abe15a4264433780a6142c19b409f8146027c00c4c2589161c342504c1b984a0f5c1f283e1183535fe15a8e78984b30941ef83db1839309661283e71afd3a2615f8e789d0f0bd404d8dd29d0b067415a8e83826a0572740c19f103a05743adc7b90eb539e60d58e788d0f04ec34383b108c938a634682a882b738a40ad44a58916129273fc033063939f62c6858b099139ee40a885590ae21526c0c48b033e128260fcc1f1b060f646c04d2799fe30241ee8d269cf3122c38684a11c460bfa3c3c54909910aae17882aa83d314cc03284bb03d220a43d587869cef03541e74e75892e124c22c4e73892a125c1e44e718a12141437b4e6f84362e92736c0d5079939ae34682aa9c3b1c4470e4737901e1cda6e3c4ff06651e2e6e3878a9cd3024411842ad85e20ab2733c2f10d1a0ab2732c1ad018108fe17a823e9cc70bbc0d7830684232ecc5de821117993986268851a9cbf08ec72ec5990b2a132272dc06503d53966220843f14490c3e390830e9caf134418a4989971e02b45dd49699312256c1428968931309fc14189889cab1b9c36e86789ca71bf4351482380520c5e26b83168f87203c3e1474b901e1d2a3c1c4e70d8a182a3bcc6c7080618323a6c7c50f561d323a2c4c3098a1a62310c4bf09821a62098c4430941042e1c781a90e12122c2c282ed01220a44408881710d621043ae878b10d21d1441f8e4f046202cc05a85ab0b5a079c27b803b00ca007429984cd03d61e143c1880f109e1cbc4118779001612ec0e4810b0c4205e436d81310cfa0ab2728c721036e0c32727c58505da02441174e4d81360302725c7150619392638082fc9c8f122c384838f094539160d9830c9c87135c189482d89aa20b2720c6890e1e1bda71fc499092e0cda257c721095d1e3e32c866b0ded031642e878e817f03140bf80be895f124c0db84ae817b027405e4e3d9c7a137426c8d889c7b31c426a8c729c77037c1e8425f85d6097a71cc7350f7938861738e209c6f008c1894e35803236cc12682769c6721ac3c54e318916128c0ad8e2f90261d5e43287568d131a2c34484c89c5b0bbc38d8289061d38ae177830e9c5305cc0594e27836603121c0c499014e0e02712c48b035638842518e238f6a206640d88189c4306ac1804e1f85e21a5470ec58b0ded386e24a82f10d2e1bda70cc1b7061d385e2f280df04a9385604d8e13836602ea708c3e7019203ba707c4d30381383627c8041064d382e03884c3040a051400c4e09837e381e02d876b0e6b217c39a467b8b22170a33bc67b0dbe19da702c8370ed9380e3fe886b0e9d380600e80ad010537fe25d883310ba207a6f8c0271be137f62d28dfb8a62155a6fcc29f032937de189855b1beb1efc41bc84f106d37ce34f85f88e631dc439887c306251cb639688490bf137c610c81c29bdf18d408b82768fa71f4c42e87ba9bdb009c0e14deb8026003c0304de989b600b41f383169bcf0f7c06580ee9bcb13740e14de38c6a045c2174de1833e05e4250875d10d620423a4c0ef0ede20ec3a44ddf8fa6217439d4ddd8ca2197437b4ddb825a193c42cc755103621626ecc39b1baf163c2e14dd582fe05f411f86ed04f1374e2c8823e81ff1e64435885081f303fc00880f88abb124c25745598cae19a437b44b38aba12cc2ac45c79b8a03d22e0c5c10dc2171a6e8c5310ab5373e264859d0bae1bda6e6c4b50a31371606880cf03291dd66e287748703166c1c0423d85ea08f26e5c49907011f3e40787ce9b931b6c2d688691b8f21ac41e47c790ba1f4a393c7270f8d371642e882a8eff21743bf4dc38f921f526e0c53303d120b634f855a8fe31cb43f847298e5220b22f9c51b096e17ca3c9c72d0f251f2639487c88f2314c419f47778eee217c3c84dbf90be1dda11cc2f5047136f6204831c9b7721743ba4db9902e36de42087449b6b044408a80189b67044c0878018861b0bbc1864db1812202d26d7c5c309c217126d6c2cb035e0c32430c7a110d6218217fc2e705fd36ae06982548c27017402f8018816301f4058460d8c2613043064da99766086465a4da7974a314c1098c389b4b08645e74da38bb609526d0c265051d367e262824b03a5367637286dd02820aaa5d0cced0b4a33aa5c0c04b009e06525bbcd9d16ee00740108ba096ef36745c0802716ed367600f802500562de26cdc211042e30e26ccc1ab05f9) (q (ReplayFast.packedGroup 6 0x16fa7e0c70f0c0619d271ac6ff1c693efe38c86749f7b025c04c80189d7b3af41804297826a1a1414b4fbb85aa0c327dcc1b31f6f0a3436a4fb58212186c20d4fb38ee61d9a36ac71b1c55169e40a881710aa20fc32786d50b4d1e7e3cf881c9f333e6451440dd850603727d8c283020e098630e82609f5f2f2c10c8c509f5b2eec10c8c409cb3396450a4fab989e34ac10c8bc89f53045c2194ef9834a3be27d3c1a502593e9621f8449142d3e8630d864c81bb041c7d040d981ba03640ca4fa3888a283a7d0c705034a112477c4f9f85e205040ca4f9d82820ab27cdc71f1bb13cc66cf8f309e8f08042c98f469f330e245024f978b36029c1c14f9191523e445144f9584162aca764c0a11d913e4e6218bbd041632aa7c8c38f14491e8e3d187ae9ea73d4c1894f8f8a7e080275cc1ab1d713e3651288a9071628127c5c2d90af208a27c4c1411cd53e1e2ed860e9e5f20947974f859b7202ca3b1c76301653e0e1dd842e9f03139c3054f7f807607227b7c59b1edd3df62a382029ef71a0c35247a58f4a05727bcc03100c13dde08782729eeb1f7440b4f7381a609427b8c117086138d62508e350d45392637f8e489edf029c11f4f6d80623dae0308f69802a03d23f0c7610fc13d7e1438e2b0dbe1b847af4f678eb6057a3d2c7590f491d763a9875c9ecb1d6c3514f6383de08f27b0c72910413d760e5823b04721bb47ae4f5f839608fc7aec18b04f13d6e285805306693b761648edc9d4f029c7534f5981061d043e24f5783d600ec7aac72f0f093d4e28d8f518e521ef27a7c055038a143c0f14f4d86ba170a795c2f11e553d2e0188e19003130566bc8c1507ce35b27a4ce3509413d1e2a48dca825f067c22280ed025e36027a2c41306393ade0d58eb69e87034c07d4f41897e131c3074f3983e63ce279fc7590f693cf677783149e77347410b8c4a9e13120c3064edd9dba07b4186817b02fe3c2279cc24900313cde38f8e44827b04f409f86128e57041408182450f261caa14cc13505313cd609e813f00310a6615e82989e67041c0964e4b8366392a798c26d04a91d8e6db87629e5f20f42d5412f9d3a04ba792c5850122204440b8e331b6e20fc7278f25016520e63a088389e5b18b437b4f2b8d220aac2efc5df0ded3ca60d78f278e3e0c32792c2130b553c8e28d8f218e521daa78fc7b51e3b20642524f0b82823c2a78dc029010d3c6602480609e2f1a541564f158e4a1da40e14f1385861c0417f4f11812202ca787c6ff09453b760f686dd0dc20ab40c38edc9e1b079c7274f0b83da3c2676e86e905590a6634282989e0f14fc0ff4f0589d60c72781c7011dfd3c0638f85c49dff0bfc77ec6a51df720ec3d74827904e200420e4eaf9d5e16aa77cc4a51d3a04b277bc239047e16541014ef589be3bce0178ef186220704777c7730f893bb602f80be9dd70bf43aa812c9dd336cc13c4ee78d2e11ba772c56d09913b8e2b985c09dc30e3c75b4edf8d22051412782ae9dbb07b411e486786a20d9a3adc75b10cd3b6e12482729db308141124ed783ce089276ac09b1cc93b4e04e80c09c9339242514ed189fe0df2767c58306d93b3626c82191be23b2e702855a9d930d1c03b4ec79c6608ba762c0ed02b93b0e37684309d83067475fc70b05fd3af63a387b49d77026c11e4eb98e1a0bfa75bc70d05fe3ad671184a29d6720fc2d64eb18f6e2112757cea909491d563aa87b488cb0ec42324ead88e20f22755c4a31d5320644214ea78b3608f2737c44d066916262c482309cd31fc43e04e5f8d06119272bc4a11c931a9471ac83b102538c67238e259b7202d2187c2ef061d387620280f89c33010c02281949c231cbc3b2417982f21b6a6f2c58f0705378626d8e92897720a425d4dd5812602d26d8cc4509b631526ccc3db17f11e9e3d3881c983f037c2f2825682170bc4085486f85e638d2436c48b1bc117ce26785f290d70bd472f4869833e38c2432cc1b183d04c6382813090c70b9c71240b1833602c2343c48d0d0d217e0118e568d171a2c70e485d842e39ba42bc2ed1cd1213e1738e48909306046ea48418e3a386240dc02b1bc9203e0168e1086030b9c180422f85da08ba3efc1a71b61128e24584a284c30bac130423185da08c2131c2eb04c50976175825c845b0bb411647b985ce366217ec2e705f90bee17382fa85f30b9c17c436d89220db23b0c7b90ec11ede3dc87b68f4f1ee43d3479f8f721e7a0bcc81b02f11d6640d87588f57206c3ef474790361d1a3aac81b0ea9002e3d5800a8ee71eac3b947418f561d0239cc7ab0e711e5e3d587968e5f203c39747eb901e1faa39fc80f0e7d1fce40787f2907f210441f47dd90821f723fdc8570ff5200642b880090772194431480d90ca20323fcc8650ff11e8e43287a28f1321943c4482590d62092399c86b0e65202e435880a8ffb21ac3fe47db90d61f6a3d0c86b0f411e664358798905320ec4244809907620223f3c84f0fcd1f5e42787d68e7b213c39e480790be201a3f2c85f0fc9207e42e881e8e4b217439247ef90ba1fba36dc86f0db5209e43686da904b21a436d44bb904a12ea410c8210975207e40f84ba8ecf20a425d4765904e12ea0bcc76502f11d8e3b181788ec31d9c0bc475d8ec205e2399c75d02f1002e399800a8e5f1cbc005472b8e56002a392c7250015) (ReplayFast.packedGroup 6 0x130c0098350a14300d420480faa13f19cc22e509da12a128a403c8070f79426e06585cf1c2142667598300a12f1c241c78e47212b3aa42d64eb39d661eca849c493092e1124848c4411351423624b84952119423e2ec8e72a11b03541e54a818d9205a42434a7395020cdc539508b80920cc2844c6ff0d51421e34b814d05593bfe38086831dfd04c624585f1026239ec326508587f639fa841c7170cf142067a88518a04f133c81347f38fe611041db507f8082071a83ec219103540c6033853120611e563f98794a0f71c5c33886ed0b7937fe6ff902ea0f3190c2255077899a298c83acf21037d01fe02b807ea0e7019c041507188be41b438b86f6a0df050c237506d88be18a422b4de78536095a3c8c0670f21298627a803d0649291e27a8a46909729840ac884b0e96379a72dc5330426396a835c68d0d953dfe27b8f7ea0cb13d428d4dbf9b7e06fa820c3b70bee105c31c845aa00718d47d44b7d804e00845be4dbf9b7e1daa7e9c2fd14d219326f9c4dd0ba2070412280c50ed1370e33387789b7b137c01781c296d7137c7e94aff8d862bce2738610959f0adc4774aad89ce400a553c6670c1d2a76333860c951f1c1c326830114d31edc42d47979cc220bc3e183108ecf091c3cb876694cf1c1c180490b8586242a532c4c70c11155e29985568f9f13843e74a6187be173c6f94a5d85e20bcc7b94a5989ea00f428c805b071a0c9252bce050aad291e01e8a5880732b3c81b8af30072298452b8a5d1566134c0df876b0e52298c523835f15fd298e27a85a50a3129865878365148f2acc5678a4714ba2acc01c84d303862974559803909a61dc43e1831315d9295e52b8ab294bb2acc0138a7494b30dac1924a4d922606fa01cc0391615292e27a85188f0b370c19f40c38f0a1cfc8084039959e07640eb8a630072293455d8121151d00e65318acf05e60bd428081d3001a075c0ec8a590186137c26e8a57037600e454e8a4b15322ab45b58127154d295e5678a47840e200c56f820b14e900e65678a6305e60bd406184dd1b7a136426f81d914b214040e9801500721da40908a5714ba299c392835b148e019c53040c3959e07645318a590186070252cc02b2082292a061c0c314c62b3c17982f50a02074c00681d703b21dc43e1906514b2292c534802b062629745b5812514c9419e2ec83cc96d7138c203831c94af03240658b6b14ad41965678a631b7a048454a4dbd83ae2b9a061ca63018641040e080c30ee21f0c71b8acf03ae2b9c6de80c314c6048454e4dbd8bd22b3c17982f50a02074c00681d70dea1b9437884e5063a10041af83650cea170c29640c394c62b3c17982f50a02074c00681d9149600ac0e087710f8637a452e84e501862dce200831c94c72b3c0ec8b73156613745318dbd20ca29726decab30042298c5b984dd03821dc43e18e3715d9298e5b98acf05e60bd428081d3001a075c6de80c315ce049c58340c3959e076453281d714b2191c37286f10bd219d481b835f0dea064437281810706030c2ae8f8d14c52dce1798acf05ea07640eb850103a600348338dbd002a41b48358a69024e2dca835c015001a41aa836cb3120d7104c07d506985e20bd482f506795da2acc26f8acf03b24196804802f00462932831c6630a592dae17882f3204209642ed8b6aa0c3008c18a8e3900b5417e11482210a7e0812398c731037d1f3e2db852c8ecb1f3c3b2503385060a14480480385e20bcc17a81ff206607f23eec7dd1005145e39485169f4304247d0885990b204aa82ec4e70d86182282dc7c10ba2416641485f6a0af131c305505582d20b7a829c00d002a03ea828c25304a2131400a81d2a09f0194041504d8e521462825c7c50ee6383a824c54900ea0812823c0211c1d3d867b0851aa08b3c8428c50438a6e0cfa820c021003e2a3a78ecf1d0f3940e62679038a07f0edc81ec7f10f9940ee2698f231c1d40e62e89026a06f0bcc17a90358a16014c0e950338986004c0e950318ed21dc43b687c70e7e20dc19f8083071a155a812c06720490c8e27a8322a05f16942ab502d883e40ae0248334a053129c22b50278c860f942fb50258ee21cfc04345f58ede20a42fa50238bb21822810c2f105e6037c2f28258a03f129c22f501d806a36f280dc1bb12271cf40414907922609fc483501985e20bd478350178752030280ac5db04a5404e15a897aa0230194043500f802e03ea39ec73d0ed93d1601a8f44a01b0bcc177828ea017139418e50098e620702803c4e30c1d4016361860ca00717643618610a00322e445b82b7118d3ffe32189989ffb155c25a85169ff713d401e83269ff313d47304e6d883e39b27fbc4ff06693fd62e980cd076d3fce01883ff1fe3035407d4fef89d6101c73f4fed85e60bbc7f5c95d04fe25f27a2c4eb1e893fa60e185f71fcf20a43b74fe5806a0c727f1c4eb1cfd3f862e885f69fbf139473f4fdd8bb239da7edc5850b5537961d18de49f6b11047da4fd985d21a144124fd782fe061c0b54fd592fa0adc4b748a78f321eb244ec8a7113a28041c688a4913b0e3c1c4889c914f229c501838b14453f4e01783111dde06fa7e8c4c506663f3e1e384329f9b1c5c29585be8bbf178c2ef4fcb8d0a1a927b1c019013e3d8a7e4c23d047e07c40e684c89f8f05fc6e54fc5830a11ba7e1c6df0dda))) (q (q (ReplayFast.packedGroup 6 0x2ba60d48ae8a1c700ac0e050e180520c52531c4cd14c5374626b8dd09bfb13346fe4fa388923e8a785c2cf1e1542160d38f109dc306a47704a9789be2a5a6e0c2131b812ab61fb8aac9d271c7c715411382263a4a5a7c635169d02f61ce80bc96ab00845aa4fdd89d642125bec02f16f93f3e3168fce852f0af414b4e6d87e639b2789c19d1e253c3e0cf8f0e90830bbc42047b98e1a1ee21ffc3ff1fb9379604e8de4a1bf05ec0c380c0a1bb134471b4dc180ca370286bc4db062901fe033807f0e4903f66e280fca18f0d1c050837ea17f00c407d4f718c6a3dc285bc4fb09fa1bda851c7250ed206ea7ddc1af1f7504c6221813084bf187412f4f7589463dd41b7509f9436228c1c589fea11f00cc030508d80a20cc27e8c01502223f4283bc54106a1402629c84e109913ea628183329de301340ca4e93839e09e273aca27088a2842730cb99015a2f2271fc1ad01320652479c87511e60e2c47d4dff8bbe095a5abc499013a06525a8c1a302552d3e7d4811707e210c2591c8b901da25fa58cc2b511852c4e15a88c09477111421d8a3a96030b5c7254afb8b26132257ac6e91b952ba6048838f1f0a391a431c70d10c52b86049838d0b060dba56ec5db0c112b66387867095af06d41d580c095ab0e74569c09d15a306cc06040bd835a02f2557c19f02bd2a4e40e87b71c4129ce2e8824494db10647fa4a51808e0182522c5db0c151d2601587490381290e10c907690a31ff4428499f89d600cc206831c904f034c07e44f3801a0c721dcc3df0bed0cde27a84f709de143c568899f15b2290c5698af515aa0754528833716a229b219bc4f509ee291456e899f15b2290c569833709e613c425884b7092e122424a801f155e07043b4876f0fde20a41dc8b5715ad0ee606583df076e0ee42fb85f9021219043418826948b290c56984f509ee267c56c8ad1080e42da521c4f509ee29cc52183d307ce0f7456e908f15ad290e539802d15262aba19bc4970932291419b8a42952712c47784a7389ea13dc4cf8ad915a212c42878a6d155e42fc574802f15ae2b741ed8ef094bf3f9c0e0499f89ea13dc4cf8add086a2bea4cfcad109ea13dc2778497092a267c56b8ae10bb22a4c1e880151c7e048c56a81d514bd267e5398ad109ea13dc24984970a1e2c045898a6d0826268c21f899e9627048c52890b503aa2b52582c60305c92c0653984b1096e2b4c58084111526032c01683150f761fbc1db843f09262652580c98f14e713d427b8b0114e62b72580c4f509ee143c1eb83e515ae2b0c5364a7387a613d427b850f211e2b5c1ec8a7295a313d427b850f15a229ce1d98a7295a32c0427a84f715b204945684ad7892e126456b8337169d2c065808a93160a00ac5574b05955e12c40e087710f8612c43718493092e1bbc287845d08ae19cc1e98407062a2b4a528c4970932297c19b8a509603124c24b8b010816115a580c50f0dc6124c24b86ef213d2bee2f484f509ee1b8c377850f0ce23ffc56c4af5892e12641974ad1892e1264591833715a129ce24b849914e52abe24b8499155d2ba6333840b1ce92b8e017900895c30ffc8464a6d876629b256dc26504a52a5e0178312950305a407c43b387662ada499cf511cc124be00b80fc8ab7173c2fb43b38ab62c345748ae1076624bc24b849909ee13d456d492f8932134c8588ae3004e124c0df87710ed61cfc3e18729209e0c4c28c80ab1692167c1a98a8087672a5c570855b21622ba45718b0d0de61b8c2df822507662b0c58243b389a60ecc8518af4876714cc27a83b306aa2c021d9c497092a16946ff892f076624ca578c7c50e82413a570c55b21622b82571c21904162b8a574c55b21622ba41058ae095d3009c58684d315e21f141898ae895e312542ad84990a7a0d4400b8063001e009c3a0808702a203d454b4ae98ab60d6c5784a81913a2d922adca97156e2a040138b0d09a62bec58982191be214c40338ac30ab60f4c207841121ad2a060138b0d09a60d9458c8af106261f143b98a811d262ba2540c493092a2a02749c215218d2c6658683d3082210141b2802715e22c645848ac3160a134c32185cf1d25436e06980f49e473c8c0df50d9819a091a861c36b2185435e3b487710f860c5459f8b4b15a6173c40f483390661f1c3c8455b892612543b8876d0e7e20dc043855b21ab0544869c69b090d071e27b803b038d2d5626981be95b72d5419b8adaa15b05a42498495082242b2868c53f04052b0e1fc908c955f13dc27a8aaf066e2b0a867c5db08222bfa42fc3db10bd2a8e0d5870d0602388c6124a93892e126427b84f515260cdc55150b9892e12545abc3ef21712d4620490a88fc31f841b6475d8eba04a2569c497093213dc27a8ad3066e2cda56cc49709322b6419b8b5095bb125c24c8add066e2d5a866c493092e1172865c4e90639432629f857aa18f134c6f650c58bb6034c12b4de78bb6379a861c04109f20c92860c493092e100422b5093a12617da85fc3f3211942f62e885f8a17704240d2843f0dfe3a7c25050b9879639cc00884c1063942de3338e74a16b125c24c908a8e5b1cb43e050b387de39fa858c495093242be03a854906a142b63638486a157176c12b4f999f322892854c493092e115a853c481214b121407c4e3b892e125471d50a3892e125424c832f0662) (ReplayFast.packedGroup 6 0x48461c78996836306c42ae520f983e378a8f1c5af23c5473e23983d108293e8e7d191cf088e2832307c4810c1d43662e890d8a41b2664142897ca41710140b551898dd21bb48c452099e4206f2903c3a906cd481623c91bd917625744cd91bd131d480e0f98076a25b0524896520184ee075413d51ff80e247ca12ec10704b947f607c80e0a3f702741bf497992f2261a890c707224138260108e08809f013c8e851f9877e10ba8fbc39d23c147d64b48cd89413111c2208a08a3e7150c10251f1836a15728f7cf711cb147b627191a4a3d713948d251e98a060cba884c17d2211477e25e91dea3cf47440f04fa5850a281272ccfa51cb121be089886e9477089411482cf0409234e0cc88d2946b28ec7d18a34a3cb089c1558204a3c713848d251e18dea1ba437986e1216e46948efc4bf0b39477637486ed0bce0f0400c4979918a0ad44bc51d18dea1ba437986e123a13bde37a86f3046a08dc77b4df98dea1bcc8e0918d1bf1476e006800f015147660268332a3af0e9c05f51d58a8608028e9c07103293aa6754849ca3a339c40e951cf9f4628928e6c117233609ea8e5c36b13b1472623889a0a38f0b144c5517b82fa45ea095c285025521864308fca8257111c09551c5826e21b28e1c283127147062a181fea37b1bec8de51bf88f2263a8dec199088e03b42f888589cf70a0c73d51bb8bfa13228dcc48108ad445e3d587b481ff140c88b408581fe02128dbc3c30bcd46d60d4838b0949468e0ce82c3109e29a48d14759898a131c2ce412b81da068c161884f0f621ed43a9875902552166083861d10b146ce0be842ea3630ad447650e78552439c15551af829208028bdc18b01813a7e1d480be9cf706948bd8e7b08921c1474f4935877a10ba495d1af125624d28d7c447125624a28d6c333200546ae0d6809d073a03028d4c449123d05c629c857a825705c409547a5852e0af409a87a4a34f11f407c51a589f614b257dc59715f54676376919ca3471bec2f8864c9d3b03b424f8e9d0251246e0db8fb68873246c491843912314686491844712314676227919ca33f072c0f0519d877a4536217842b022a0cca819d14d1219241e8198906a33717942645199887e246a7afc2871ebe465e0e588489e3b247c1c489169d3f3c7406e8f4f0109360622281a501da3a7c6c051959b6a10c28c9c6c70c1946462f886a2a31f15ac8c54aaf955e127a8afc43122be10aa8c6c06f0401462e1d485c0a31311bc0c28432a2ef03b4459475b834a041c8bb415d8eb605728c3c1c503bd3d267a48fcaa30b032c3a4518387de10ca8c0c4a70ce145fe1af84ec90b32164326517d853607fa5a7cb4f09d945ee2248705094945e61d285c0a2d345a44cc51779d3e127a8bac11704f542267a49088821b043420d5173918a03b44d25171915e03b447a516f80aa0782740ce81094538be0e581de955f38bc557516d80920dfa8b5c7091d6945a606e8902a2cf11244ca51658762106a701c1ad16ad04b6701812ca2c70b0c61251618136413a8afc111079d0e860da809d0742030275ac1071df1097e083825e8f731c3475a87b8a2bb1c1478e441d8c36107278ec1a51e39456e38484a4893b1c2424e4fb183c2072c14781e49e3b3ec42248f1ca2b304540e94ef79dee06528abc4f520751cd6010803d00b61cd43b58e0ea2ab0e9c4ca5153854606528a8c61d0506193a495c445089224aa8a7c0db0329376e30e81071bb5453613f88eaa2971a74412514988be0eec22e5147882e117283fc14d028a0f3a6dfcdbf20fd45160108b55007a381a8a1c11704f145062028a80a27f00bc0e04a518066294289ed0bf223300540304731805e1cc283fc4f920fd24c688c8930a277206424e5139833a0b0c4275137901a1eba2f6c5ed103d413e0da83a701813dee013873d209d000e01380030e7b1cf40df4f67826e3d9c7bd417182e205720bcc2e9026a1a140bc513587ce2daa899c333014608e2883ce4d220d44c622f845d07da10ca897c9e304fe2712896c1450c2544ae3838eeaa25309dc0e9496793320a0c4b35107a20e0302775c1a31dd5449e22e847908b544960228432a247053415748a78e0e068c453512185fa29a43274e39807638e288fc61d02613bde0c38ef70471050e0a6814305c542460288427066928d68488a34a23b120422f41798c3a041c0bc511b8e0a069422484a4a2331124220892c926324d421f89309bef008c6fb4f1f83563c7a88bc37300a60cca88ac44d065d418601e9060a227110470648a79f62229c17e51118e4e0c9a77bc29f00e23bda887c29f0405443674f84a4a217266414288eea213062c05d5107813a1672612cc251c461ee278fc70d1e3e1ee2882c1b31c55440e0e58278a203100c22f40898cce117a042c61d0c9d000e0448003010938e60118e38a1ff01246e350fd88f20eb271cc05b1c7238da87dc09b047143e64c38285133143de11a859ca1eb05ec0c380baa1e706b40b550f180920cca877d081062543b61b98fa8a1d713dc28c400981de002404350e9835a02ea539c0c914e5439e03882009ea713447a94fa188823e827e4ce5d1f9107a610981e89bef135c6fb4a43804e290a872c029062504c637d813090971354425502f899a40ba798c04f1e613ebe7d78d2e9da70ea4769500989f6402251dc4471475)) (q (ReplayFast.packedGroup 6 0x1fb62d2849109160e443f68773208d2a2e248848b06760e443f287d48e731ce483e8a8aa5af1c5c2de507d89ca13a496b83870b82169483e52d789d22c4283ec48d0916288c2388a1ca0f3123c24590789cdb124424585a51cda0e42545c739162e139456584e909960c645458b75891a122c23b847d14352a2e545802716ea08641ac8b5f206241f407c8aa88e731ce45774e6d8fda1dcc6f847e78922122c3f34807891a123c509444b891e122c1f086430622201c225433d8922123419e4a6b950a29ac53f8e6d150d2ad61fc8e768e732b8c55a43b5891a123c2e783b48677124424685310675016e02d87390fd90c8e248848f06450cf6033833ca5ab1394969c035081e0c723f3c5a507211dfe06a80188ba71c9c7fd41eb8922122c50041398922122c3f340698efe01a40f581390e4909162e98244a5a31c5418441cf802a073c12852cf85863b82966c70909451ee60d587b8a59747048248dcaa59317ec3008afa9dcb0bcc31586f68ac7158c77252c78b2249ca961c05325854b16314867297032e040e952c38a160cca960c63108613df61508f7ca57f177c12952bd93364aec4c74fe989ba3fa295dc5f113314ae62f085dd0ded4ade31686f70bc210ca3f3ca970fce0e428eccdc709fe47640298dd2872f0e5c3f3c7e70f7d4ad62eb85d50ded464e3329192a5671a3415752b1834e2cb616082fe813f03c4079809e8b1302542c44b2b965a2cac0ca52af89c214b275ec6270c4a1322745c7171d1618942fd86728b57160c1c685aa9acf069c75e4d5f9abe359c1ed8d428c9f186c220864ea55b06d43908e2aa55718a422786709bbf41cc6ef87909d7b3af405a52a9873e163c38e85c4883b0424220841ca54f1c6c88247558eaa4912952c70903520e3c25252a3850a3882950c62908614a7e29e8350a53b141c37b529ba16e14b294cc7211f754a5e2c18585129d4a567ad823f0b3647a2949c019013e011c11f5291932e221c1c6898ca51f069c17f478b8b0a16ac3c58230a51b3af40594a6589ce29942bd528b809a0df2944c5d90791496e0ee85010a594966262852c976b2ed492d9258a50f23c4942c97d0582266a941c4c523b14a0625e84c30af5013619a804d1b952b3e4768acf11fd3d9e0cd82c500fa3d9a93fc53b0af549f637486dd0b7d49ee5d08ce6a4f31ba436e85c2a4ef148c2938688a4eb1c642ae52738a5649a638b85c4a3633a4c0bf8dd2a13b1c240cf909c9a6b032c0648d34a28713ec83149f98e121bfc4fc5125944e278416188dca1ef135c872484b804a212a798c0d71e61428e2a190f69fa315348d849358c5a24d212fc28304bd3f3e3168fd09f1318d48a14eef82223f3a169c2d31f113b0601590a280ff007403f47e189221f823f9c0cb0fe51cae083872a9b5301248924da79d82456a6cdc43308b930f628184c8974f33746678bbb1882135c5d38eef1be12e9e1898a9700522e9a578c02915e20c4a5eed23f0c8e19246984ba997522f7261dcda724d236a41058bcc976f24a421f8926976b49641f083e318112eae5d58219042630f25d5cbb7041a2eaa5d4cd9b18762ea41068bb49877086461d51cda39a378a938c0491f5149be27d859ca4af312c5b58cf4984f219460d83e307aa309a693c50306ee43c2571c4df15c5300692b8c011a4d49b62d980be93ef026c05d49ed93da27da755c7091d5616aa933d267248943de28290f69e3b3c74490526b921a218c48f52699b4e08346d44c3b8426086c61d43738a060dcc2ce4ebf9d7e499e7588d98a08701b48214e1180823842643c3d5190d322e26d8c8aa4cb0f6c6f0526389ba34ca930cd3307ce301a92fc4f7207549760118de09b6336c426e84df19fd496e69683e71805496667f8cf907ca2fe2830cc4720c2311292bcd2707be0f9c67b52558b9e17e2557c19f155d494e801845ca4a333ec5b58c509c0f00ec703524f846a4752703c0211c0e07024f1cfa913c600541e7524d805a0f9c6f052158bca485280dc0650416406a925c4d90381492626f8f7aa363135c71e5183989608645e24cb398a232cc1068d2e919b2334467890d0572273265ac20f1b3632d2469c1a311a53b06384909499771c2c7598ec0919b233415f91b0919b22c415988cc98cf117c8c1845c90b30a0c42c48d3834a234a5eecbdd1976082c633524781b20f2a504ca09141e10ec50b49e38dda140c8a691e893b327844ec89e2a48b1c2c18049ed888227b2921ccf90e62313a920c4311cb126e609b8135137137ce0648df29b331c2c2d54c019b323002094c1a3025148fe66c8d290c8a34b24ecc38913b13abe3848eaea47b06ac38684a51c463ae291dc34306fd16a638585a9235f3ac475f4f7b84163dea735ce29235e39aa91cc40508bd48de22f83bf08b948d606f841482bb1a1409a815d0d491e9e78787a70531487e21a921ea467139c52251ff8dea1bcc2a1820523fe01bc0ca523189023e1a917c5f1088638d2916c2cf045148ae16b8228a4530e2c4ec4895912a2212913cdeb0409489660f9002839301040e452238df61124250486190c20a62910c0930122255a90fd1951cb135666ac86431ab948766ab921b9b2219146c752198356129290bc83b0d41485606f83cea427476421951218c3a0a04890473189be1cc28ded1bd1331225644a82c310e1) (ReplayFast.packedGroup 6 0x1c9239cc4191c191b661b5841913f91b5e26e8a5f24a91b4e37f90888d9f180c56c469389a62d5479090648c971c7c2df44eb833e38d2244c17d1c55112e314842a86ef20343ff433b8c0a46ea191c2f50b321bda0a5ce7d0b8904e627f832e825704ac248848d13fe11c409c41478296051a0f5c66308bd04e60f5812b82720d0c19d812b02720ddc19186b908e6184209cc12b091a122409c88090e420a144ef416f83660c1a09cc48d0916286c095871d091a2874095872109120c8c2f486d7091a1b3c09c84350c9a216c3db89df02de1b3c180413982561c842448377064612344ef864b09d6139c09c844b08f2282a09cc3230bd21b5c0b786cf0b4a04e2325c12b0e26122431c8377064611e43044489901204ac38c848d143d0dde095864b0e261c6419186930bd2176c2448721086a0ddc226860c86ef1b5c246816f0d9e123c51c89eb146e1b4c1bb8fd28d27122434988068da7123424782b105860adc4708d9d13ad1a4e095864b0e261c7438c84890646176426084c51bc614b423c83230bd21b5c369848d0d9e282c50f8a1d1442270414184470c9a2db442985a5242d192e40484898646176409586e10dba0e1c1a184888b533bec17f448986fa29ec6e543bb8d260e0a095c489077604ac24584731419122640483bb88f204ac24691c886ef1234247828513d5053614091a2825705340958a6e829b11c40a6417589fe40aa0a6c807025704ac3f14139860229a4325412b829a0d0c095847508e206442448323256a0f4c0ba8fa30c12117c27584e709c62d0409c8b6e82eb053423a83230da605d40b786cf091618a470d84710bd211dc1dd414d8256062c24586ed06f610c40a6845113290536376812b03160dec219843108e24522095c7e3070e29fc3f186e90256152c2d4841f06ee053483783230bd21b4c0ba816f0d9e122c23a83bb944e23741dd89d28b530e1c91d454b88e21f8a1ddc2bd1eca3b121a6c4e30c1104ae191848d09160e1c1a6812b0dda0eec2ec842f02fa157450d43bb8dda164c1e9832322be0ddc1dd84eb18790eee2c78323091a2bec27384e3089604e41dd8a1c82570d34191848d0912122c1c38dcb07060f2c19585a90a9615343d284e30b7a286c0d8847b070e12bc1e9848d13be236c50e8a2101da16940958aa9143e39dc51845a989d61e922a5c35d08970f4c5a38b6f07c60f545558e7716d10d361c3834d14fd0f2e95a85d90baa0634217434d869a0d0c19d43bb8b4a2d121a6c323070e0d342ec8afa86770c8c27584e3077604e459c844b168904e61e5833b16be2b142d2813887971f1c3dd87d50fca1f9c54b8aca87770c8c2738b10869b1bb4524842f06ee11ba191c7e308e20c8a0a3c14700310c8e248848b14021f8c1e583230e722c5c36c848902de1b3c2458387150629bc1dd83c3141a2bec545842906561a3c264834d0702372c4a88191013a1bdc4528a8d14462dd423a8a270be2289438d89e1224a16a4947854d0f5a152c7198f0c951b1224245868b0e2e289c2f88a2495172bec1be8383069a062c543d2c109912a16370858f234a076c33a4a83891e122c54189a888df06140c58af508dd2a0e3f183cb070e292454186ed0dd20ddc7e2842e95070e1c3f18a83031629fa541c387079629243f1842f0dce29ec53fc3431b9529ee0c3837908dd2926216842b03161bb41c14a31a4ea18a48d942fd9dfa0bf2517cf3f05f91f8e24689928f4b0d1426443cb8fc6123424583cb14351a4e0c5843287971f8c1e5848b08ea289a1e5c7e3091e122c4d483cb070e1ce45248a2f070e0f2c5248a7b0d2610940a68a310fc61ce40b7848b0dd241bc46e89d315f6179c12080ed0f4929ee1c3873907961f8c5248a6f083e0f0c53bcafb06f929be247848b135129ae27f84329493124424587e3133928ce8188df0829b05347734a318fc6123424589ad08e61f8c2458a0c8fc711c44038b17089a114423d848d08e21f8a517c37d1b96107c1958187145b1a3c2374693a3120df2347c68f0d261322509c58f1b9524be94092ae905f02741c143cb891a123c1e58a130922123c2458471068628ba3f4d1a50a5a13fc1c143cb87962c5c246882f089a1fa2417c3cb101312342458a1a8fdb1bb41bb84328fd3114423d87e3941628842f88a1e8fa71244246848b146211345164515813a39921e5c491091611c41a1899c8723003c497433d89fa18b4264432387222c5c19e8323079629ea225c5a515150f2e1c88b17067a0c8c7368abe87230e4419e8739080239fc1ac83cb0b4a2a2c7368ac4879729243f68a6e876b00cc78c4391962e133c19e85a5076a124424583910fca20d432187eb105e145425a832315161fa440485550d3e0f2c1ac8ac51cda2a0a1e5d07907ca0f4c54f8a8116690ed658b833d06462d042d28a8b06b22d6a191c4cf0fce112c3f187e50e4e1ef41918de90622390c71b83db14d50cf658b84cf0fa60cf45a3844b16de0ed41f383db15562da41e5841f16a60c8c39387bb062600a454643cb81aa0f4c247848b079611c450a43b5899e2d1c2258b6f091e122c18887bb0e4e1fbc19183b516a62da420f880708e20fb4519433d8fa60d7419e8aee94d700a4535433d962e0cf457c47d386ca2c4219ec4cf14ee00a419e87d3062529ae5428a6b14fe2924262902d150d)))) (q (q (q (ReplayFast.packedGroup 6 0x1d9e06485d10ecd3e167c28366a62b1ba42e24f49833e3d2274ec4451d3912263808488a6270b0c96d52dd8b0a4b72911c0312445400617b9000a29302748a451438056492a1e5c49707953bde27191429bf33bdc6fc512b877a44aa428c14510a13a462278e90a4331c3490c42898e360a22196c0a506592d162c88b44943f137c50f51ad89a6438a4fcc70d13f10d3e2c9834e82bb0af40ae4f498dfe3d2274ec1991d392f7613e8bdca037009c80d4ec583323b126fcc5431bf121be317886ea33b13148ce512b898a46b2821c2852255229e13f88a69f0b11dc1a8455589ae15525d9c09d1b9508265d9820917491f5e3eb904289473e142515311851a485a987c6e102fe38aa959d2b305b5359e0498d66957f1a146e446cd834e2afa244c2b7251d0dde311837684e709d413986df09111aa63838d668d4f1aa436686a690a30924157464f883e3d6a20ec64f10a21072986c6530cbe1bda985c5b10b724ad2984cc4f07b23132983c4f709a6146a982c4df09a23142616c9a3071e222a613c6ed0dc219c260dc6270a19219660d8865184e30b2981c99510c625f2980c58f24d14bfe0cf819d0336226a97ec9a7058622fa97dc1170c6a44c47b850998e1642625a8c5fd0c0a3f223aac1a30eaa2d4297cc28d1515482e0d6920a95271c3454952658b9e4992759c38507590bfe75982fe9c2313e40658e10a5e318ac13c46818d0219fc4104377a5e20ddc34352f7850a4bd60d19244a5e71bb421952f187620432549ca93243144360d2910ca5df1c5488252ed835a27da975cca91882083466e4a4983522922974cca91882082c5dd52e783523892958c09b168946d637f92b11c4646d2972c1c50b114b8e38e83ab0b854b8615e8e8295df1c545774abf8b062afa6b1cc410e62333a5f4cbe907c20f546b152df845208941648204a5bb1c2c2d652db8d061c0435152d986c630ea965cc4f17c332c41058bc8943b28745f0513f89be44fa91dc62b04e948966dd81c8a02705041534f15804e019c78a4fb389b214c47d981c2a00340048095223882203ea52bc02109b2295c0df52178e360c224ebc62b13ad38de26b8e369b2b1b9c36e8674839313e40e44c2d985a0f746ca52038ce61b9c3654c27886a309a8d9c45720da10ca165c2cb2365474e0d78fb6a39b1a1472451c98b063aba7e5c2bd1f9546ee2c7837ca3673674747428985120c22716c2890c5609dc0be8e2c8a4312f4262852110a51e7e0d292230f3e097a8d1c71f1e4e3c34715500185864002809d013200145d61cd92c28f471e8c89c41659eb63dbc845414f8022003c0b2814ea2a73dbc7d4823ea29f1af435886f6a2930e74892c35d1b9542fe10f82e4879f11c41e74e95859e3a5284ac14120bd4226241845ea103141c31a902aa0fb1b7c88250798292480a837cd7d1b220f9c6114e81833e3a02724c19f1c9141ae0398350a0af141c314902aa09b151c1508204a06306d493a50178a7214ec37b4fa78892041c1418fa69fa718d48e64fc58b2231c27b2c4e70bb218427acc5770ace1322799c26d22a53cb636e85e69e4b1c3c33c446788ce121a790c4bf20ad3c367be83030ded3bf65ad80df81be378a0d8c71903613b9e1f18ef49d8f04446e24e918c5247e273bc6ed0dc219e21a7c0a1069d398e2fd86010991350616a8e62982f1dac25a904c982b06d40604c11982a350460883e1182d35061f183e51add2fb638a906a97d335041eb8d44943b28745f483db17d939b618884f72101208e41180291eb138d674885f89b8b18a42174d978e2e052a6c7c41115012dd629f8b749aaf087c7c74cbd805a0c4a65ac5d1048d322e26884f721dd31c638885c497d71b7c8d94be58dbe2eae37685c48fe70f643f94b75a1a207fc037823e869f0d3c6e54b6f983e37ba096c441021204b420e4b6d9c2e33125b4cd1f1a320f8467a4b5f813608fa3eec09d0b1e0e8c6e5441b86764aaa1b6c61b088204241c6858301260db43ee841a84230ac465a821090bb2174629821517992d6e31a9174926724cc86e40c38186396a5a9cd33179e084c65b4b4783ea1a54157437186e242323fac4c5098214b2005c03d0832002c3fa83b6968b072c11f4b4184fe499a0afc135057a057a196c58f065a0e0a59cd2251bdd07f60fe80a125952cd625f84c70c212c5e13f8f329623363c0ed8d5695f308545b54af588ce0ffa577c2d706190e4620783909597125c7964ac5835a405a55fc38d1d7d2aae08b8635039609ea554cdc501f50b4e16982ab0d2218423fcc1d923c608fa3bfc0310efd1a8617581070ec117be2f785510d41128625083eb0ff2204a54fc2c91ca12a3638f830895170b5c9684a838e3e441253dc4bd098a18420b6c16d1d8e20f2537c1fd00de474a534c62b0cf1297e2c28709254a0e3c84a4a498e124a941c78f249437136450d4a39a42a400a122c0cd048928de26981bc9467149429484c8946310bc0ca80d51f79288626b84d109b6365a50fc4d1191528761ea83e117d5286e01389ff843228ca4f5c4c3097e14b24ebc52b0e2e0a2c33c49c185e6043c8a788e18c5609da42dcf3502d5214e73e85be901b2eac65e8c7104162f92404c02502b2021a403c4d914ae37c23ffc017001e03d23f3c21f20311f966e290be8fc7064c24981830932030444e47a580ca) (ReplayFast.packedGroup 6 0x2fbc5d18a1b17f900163e887cd0ee61fc400248478c524532209c3d3189633546818bff0812104c1fe8d191a3e345c32384dd0832173c2fb8847109a1fbc3b98005876e00140e04b8186760e525b8c4011fbd2d9e2c5933e96cb30ec4784b63978a312c1058cae96c3177c12a4b5d8a8a0d4244bc897071626fa5acd2291131281e4558a070716289a5a6c5cf09aa019c01285311c211ce663d8c7918fa30cc63a84190196173c81f873896970dac6ef4349828e0d2403b4b49932e26341c489949687030486f80e11f792cf664c8d2d189e341c5e48d0f09ba2f8459dc0411e292cde39484b096670e8c6eb4b2f8e2e14ac74b4b2ba236388c9514a73835a2032430c33d23291d7617581070eb91d7e3c3853f06cd054e14d8c1e807f136c01485d101920f9c6f4874d0f761f040cc8de102a603144148a73048e17e408386850df61a94430883b0f4a00fc3af4b2987ee4a22593c5cf1c69203e1f38ef48e9b0f9c407874d21ad2c96018849896430a0c4e14b1fa06a0a2c6f74b1d8b1e0e6c6e5838123192c6e0388194961b13747f0884d0ee6438a584c23523e52be60ca8f3509312b36376850717660cca564d2590c11049e0938ef08a3b049c28e4ac7824e4a72561c12726152b06093930c957b049c95f4ab9824e405a55bc127229d2aa60938f0c954b049c8d14aa1824e3cca54dc12715511566093855894df049c5374a31824e28c2191c12706451f9609387e49383049c4e04a91824e491a544c127256d29f60938dfe94e3049c94d4a5b824e4ae252ac1272569293e0938b80945f049c77240fd824e03f250bc1271c7d244e09390b690b3049c83845df824e177a406c1271f3d036609380d88fc7049c7a5478f824e3caa37bc1271c311a2e093868a8de7049c73846ef824e1e3a371c1271c81171e0938ddc8977049c70f44b9824e373a24cc1270b8d125e09386f6832b049c0ca44958df64642249c0ed088e216222ac19d056a28bc74243959d7a19d202dc36b007a016c1ca43b3824e3bc4199433989720cfa093c127156d0cde2e78e1086430a0c0e4412795c6049a0c4c0291bc1060e16187b8824f06241b2818906be1bcc37185c30312049c1af87e2824f06241ac833706be060c5b38b6516b22d8c26a8531024e0c845b04337a1820622093c18303120d7c5b385cf024e42d45a6841907ae0cdc5868fdf081e2a940658455076d0cde21a818906be060c5b386e3092e1bbc28786430ce2285a190c35f024e2b0c71d90b907ea2a9458e8b631fbe2c3419b84bb204d064e01389128313049c85a8b370de61b8c2498499132a26340c48b3d06d60e2459d8f4d132d06260c48b3b21620d74406822511e1062653e81831696049c56084dd0932263485a8b37092e2644190849513262c6c19c881f06c61da46f88b488307060c249849703124cd422b8b428307267c093ca550766060c0938ae3149e10142008192949f42a41d9c12703122b8c5a1836506be0d641d945f38b9e17ca1d9cb7116ba2a2450d8b628327048455041278306293c0c981271591064e52781830242433431c8a4f1522064c1d98b0d0cc640745668ac115720f6c92e43b38a1e038c1d98a7083072adc52d818314aa433401086390cde2be253cc8ef184a23ea52dc189161127763b58729149511562e783d30fde211c8494193958e2b0c548418f887e27720c4c493092e264421f89948307060c0c784550326062452d90431655296e249849708ae100c9264455957a296c0c9818f0926125c0c18189153629e4595840508aa2a6c5618b29004218e458f8663203a2ccc9328b20963f008457ccb0d066e40ea53ccac316522af43718493092e1bbc21a932d146a19d48568b1f164a2c841ea8af914f12c961ac836506be2c945978a7914362c9a996c411249b2ccc2498497265a0fb4202845d16522a6c20086390b9e4934590532d8326063c3718493092e060c0c486ef0cea4cb299fc5610b854cf62418458a677103c540533984321cc299bc48305c945be273916ea66b100c2068b42a6670f545b54f69801a3da282ccde90f7603142e88a7309b637a43e0828320b140f620c8739207a3fd2998d2250ed14cbe114822503ea0b7a996ce5916554cae01880f4a21b4434513516f8a7e1b1410f857a9fd3009c7f450bd89ba42f255cc5cf0ba22b1c71d8ab8a21b10fc50c50438246049452d4e73805640ea58ec5c90b9e17447398b1c9d7f04248864b3f83563afa58dc5cf0ba22cfc71d8b1a8ac7189c31286ed0ac63f32453c1a3114e448408381c50a1e45bc821410d8c4604328f4c5610ad613225cfc5650aea3af2588cb11173d40460d187071bb513ce27d84e523d20ccc49a84f29c6b032c1ee83b68be7137c01783db1c690c4632183110f821ef441487290be51cee39d9010a65318a433a5327835202ca992c7090b594c8e0488764a643138c308522f9322265421b898e976f13842bd492d976e111421d892c9de30144778513980ea15241005137814a006272fc1a9245d38c609b8e5f226e44e23b2c38f035238c2192c76506494c7e083910ca63b2ce49618f88a6371bb437086728a3f00d406a83fd01f5147628084e30cba377495a8547099112c628f84b10a394a76281929c87830f042ed80e09df70b0c89c86a79df61a9a98cd0df00ed4c5e01585d11fd1)) (q (ReplayFast.packedGroup 6 0x138c3578a708d2b0abc34886948c17138c52a860aa163140452750ad94aa296c20a50a986c602fa35fc4e1255e4a0435f86b314e1424e11a81dca0e31bb4370867481bf037c6f74dff89fe4b0225dc2f1092e12ec6ff50438de20634218503f9c0a2b2a80bd0d90f2b1e547fa4fad8d220aba7cfd23701c1351e002920694df351c537429f9f1e0a7c80c809703293d4675e86709e9b1bc40c69241160d3d2e7348b269e6b12046cd4f33874e40c2795cab90af53a3674686730c56074a786c45d03660bbc86f917b15a22d5c7de90f1246e10ca738c5471ce11a5e34b91229de71c442df4ef189ce3c842bd4ee58aea15942cc4e8b828a065406b82ae9a97004c6a54e859bde3d6a738c2a103fd397e1a38dca9c831b7498a4b6f96de378a71fc4770d3138ee373829d04f5053630e814c93d31ad44f44803900605fc8c684c3149d38d62cc8496802b004c00a4e23824e0cc270fc70f145d38661b184ae9c2310d48f74e058a7637fe34884c8802b003400a4de1959618c42644ddf850625aa6eec6fb1ecd373e442827f1101369626382029b37117c96284569b231b7c38b9201051d04c60d48e5f0da204c26bdc62523d135e675d86e1220935d676f82af0d2b1a54264468f8d1e46da6b4ca5b01b20f324f4c6c1092d119e2338366938f296c070463393d209fc4e3462f958e0cca2ccc6330c5e13222cac5990b2a358619d8c268a8b151424b4d5d8caa198424b4d5b9e3e26ea6aac3db1de5354e5ba823a9aa314fc2644d4f9ea23fe26a6c3631da9352e00b81189a931b24172429f853e01c48684d47853e06520c7c18f13c134f635986bf092d196e32d866d092d34ee19890f1084e382c0ca4d398c263ef403b49cf939e34e46bd86471ae934e632286491af11b9637286f50b7d32ee89682ac93e748dc6cd49ef9d7a19ca4e7cd3d1a76190c69c49bd93e6273c4de837713dd32be36e82aa99474c6c7e64ca1838a00e40ca8db3149d327e38786ca802b00549494c838dce1b743394c7f98fe471c4674c7f85820afc46f4c7d878a121a616cc2d134931ee02492c322a530ce08c8194958715a43888ac30d5630ca63cc3d308be304263ac2f5046a140463a4c77849e132263ac52d18c33af43714c5f8d6e29525eac4f517a93166213833097ab134487749558b5e3e3c29f8b7500e22f524a6c94d050a255262bc6f303a530d62c68e8a98671bcc2644c31a10619dc2738ebc97ab148c27085b50f1e1322425c0d30031104e021916c8643222c0768870800b212c1908fb90a560d9419b800508263f7c287886112fa23c442e8bd3074e120c5ea812524792f564ce88c31362160c65d486188f22d22190cfdf1096258487f8365000a0764209832106ca3f7c425852b21fa2f4a425c84b06ca13945ea871f10c239f41af85c297b3470c4cc48619096001413e8bd50826076419b836510c237ac8d88fdf08f243fc2638201187623cc1904bd586be206a4ffcc551b4a34ca40dc1d9000a0d94425886104fa13940198deb103625a2430c27d07522a0c8bd89690e7209e2425c00504fa07642728861109627fc42581d910c20d9419b800504fa0e9c4b48f8908ba39647d5910a90972184272800504fa0764019884b12d12f4e8c18d1c976300243b8486189ca14b427e800504fa43fc7ef830f10c205bc1d6889d17a521861af8860967b459c4cc4861a3d607645ec8b5f05de13942968bd512260c14002827d061e13f4261833721fe3f7c01980c117623ef48c68861018e0d642068b3c97b3001413e830f113a0eb4272852d09fa3f7c87f8bd280e701cc0ca4bd380662f4a5eac00504fa0c3c272852d09fa43fc7ef80330dba44141d6889d17a737ac90f8bb11a312d366258bc5042a339a50dc1810322030236cc52323d10c861ac8320808b01145a64337866e0e1c87f8fdf00660fd420086d9085a04545a646d99fbe0d9419b83f508f210041ac8b490a5643fc72c83870db2343c6278a1b1a55206e6d9827910961ce636f86ed0b850cde1ac8365040e00140ec84131fbe43fc1904009804a1d2c39f800886430f4c20683f506be10045e9802510360c8439c8c83186a31dc19b8c7e86430c8468b481b824a3642190c81b0b9e1da40928fe91b76362c1908ca697a704945f3484b909601140304bd18bb628cc91948618a5a396443092c122f637aa5d8c03307de11742198da9169b45ec03049ffa2f625a4425d2f104f213f4296400583b6001236ccbc3178a2f245e386d917811f5616f905e8f9b33a45e48d2d1a56212c6904791889e10cc36f86e70dda1bc42e18a70800b0d64002432989ba438a002c9ff03b2104c7ef83d321fe0d941fa835f08022d340028d4718ae2f4450d8d4a800b001462c8c9f1aa2353c26e87cc800b0dac002853109aa1e445d88bd5008213e42e78324800b317c6b08d65194613742e78419008213e400283288f230dac3c887d90faa1dcc3e49143218630c25a6cca11a9a2f4c6a48d5b169a355219bc0670a62135419b49ff86b23f7c4ff8bd897fb3eb466e4bd9881a0d7c6ae49ff88263f7c206836518c235a45ec8d53005613644ff4be189b237ec70281be8f9b173c20c80051c191cf6013873d0f992586295847911391fc64c0827f12c11f466da842c8f9b009c839441383b643fc7ef835f08260d942078359180e) (ReplayFast.packedGroup 6 0x148c3e791a9249a0894107845f08ba0cdc87883a3075245ec3c843a388ba117c91b83bd0c2607dc264433788ba117c8d482250452076474385270a461f746f283a30f0e412403a8427084a107c93c90df0536184c2f3840b1f3d083e8d482250a464b14878833707521f3c9398a83041e1ce48bd924112d2498a962c05f00ba149c29187dd1bca0e8c3c38075066a1ce430983c724ed4b0652d842ea57f31745b58d42a57307cc1575241886a490295bc9c304fe278295ac4d91c114ace1688204a557398c33a4c7798ee0ab2951c0db03294a7683988391bf54a6e04b82049633261458c89769f9f0a3416f42fd833a0bf24e9c2511f9e094a17ec70105f91e8e51388dd13c21e8c4e95293a25a49924e9c8dd0532274a63bc1f518ee0aaa1e0c60d07823e02944c75b12b549de6da842e8f9f49343e75273a16e1b92936c05f0c2636d406c84328a431c4429085bf0b16398c613526580e20812926c57323511b961d486e4986b22ec4be82c313352b0e82682248dcb3b8c8d4468b8c523c922b4c52b15861a2c2b481de8d171c44372868a95871c442e28c350b811a2e7e1852119461a2c7314569838a00e438885690abe2b0c4f74daf875202fc8bd81d904f21b7c37684fd0e7236bc92652639a861cc462e525d817202dc0ca4de19bc2125a92cc7170a413d2615e8f48a49b0bcc2da856123d216642ef827aa48f247c549890ca45345c4601520798ca2dac6b651ef98862dac67051cb99f22dac62751c7853a29f28e1c48505b529ce1728a7305b946de549891ea36311ec88e51a9841e23c28ccc2e51999463e48c8445123d242615e890892170ad4485516d924a0b0c45842fb8e0e0bea877d199123d439695982e4a1c70d2c2644c6788ba18d463350cda352248a379c0390de5338e4868f1f123d32ae6558ce71922338c0368ce487f74aac22783fb1b8942e623e933ca02f061403b8db29f8b0ab40a28b6105513e961798db30032065406d827a9f2b352c0ca4e57a2f62d0a71fc6ff1cad365e38b8be51b2e139c3394c338dee30ca170ce3f05c12a1e5448a869f2718c42864f378222438a786cbcf18aa082c65b4f0185e20652769cbbf188a082c6564397872e4392739c6731fde19e26c8d2fb08b91e16203860c8c1312f4262860880db14dc036836b0f0a430a62cc3d700152ea66668c41042e3372562c12718b206524eaca75161e086455949d19cb238449618b5a842308445d4463789fa18da3bac2bf058a0ae44e842b385662752138c7750391083e74f820f0a5618e402f82711e6e081c40d82090a7e2b140ea8e87231a3e3c78380710752390406082ab035a436c6c8856f18fd36466218c9119d62fdc27b8e72958b09c440d820f0a5601740ef83a924e64b1c8bd931b23a2238427385db1b2d25566218ae319c1083e1d4805f04e23cdc103881b21be082429f820f12aa390456281d51d0e3e3c783918d002e0aac73280f5049636447c08c7f188633bc5fb83290ee21f0c6f4836519c12b1613883a9040e206c1048955041e14fc8bd85b903be072c0e88f07049647a24aac1d91d0e2552107c2711da62b12104cf93041208541078c389da73cdc1474ac584e23cdc4b48ac49a8f081c80c8d46958b33345dd82151881206e42e8c43177a086467642719d3e3b4c40d82711f7214ac103805f075249cc2c68539231e15bc16e82e5219a2b12769c81b04e23ee410383a922f649cc6fc81ad22d9206e13887cf8a56462a317cc4f15c633e2138ce9f00be206c13882070f9e0ea4317871d15ae1714364858d0a7211f4171856b219918be13883a90f9e39046a3805f00ba3e540d9871f1e023b4c31786ed0b1a2b4404b921f1e1a4b2a7cac2711f2a206c103856f266d3e567d1845f2595364638885690295355699b845e9a8f2b7c7ca8a748f9f017c40d8271040e149c29187cf143645ec6aa8d4715ae1b242b0847d219a0b8a6aac1db1506148c3e78a1b0b5e16d42938de50fba3b4c0ba853d035a43bc2644d478b5e16d429390ff0ac2351c22e8a890db1351e9658e59067a10c25d5c4d1099a33f240dcc3b04e33a7c1038d4704e214fc0ed81d51d0e46348be83a922f62b441478d91175609ea14fd01719ed09c674f881b1506351c138809b07523f1406081ad217d09c602e881b1a8e077c29f8207231a2b5c89c87dd22fa2a0c138917b0b720a7c0e945b984ee45dc36f86ed1b5d0a7e9618509226210c472c8d071a1e346466c836b1f4a472a138ce71203216e42d880b918ae125c138829e90372a0c6a3853f040e406429385230f9e16d42d784c9017e295452d81d916be39c489c918d15961f7456b8e5908ba206c6278d2d1a4236c46aa8cf89a8f3a7c6a38e8703b2462a6a3d18b2172351c8c551a389b2498a8c8cc3f189a405c62a4d47a16e462c10391390fba39c45fe89691a8e0bcc0ee80bf24da4b0c1d585bb1c22125c7d5863508b940fe22d903f05c5460e8a6818b1b9545de2cc8276a1df43bc565516d8ade42fa4e3c5df138d443e038910e90cf11c443343c3878641da8b3c36708e242ba8a7c4491345450e2cc827aa2472c844cc50fd835e3a4a877c5270a461b9c93b84bb05c1438e1df842ca19b132476f8fbca18313847954a3f8e0a1bec51f50b9950642de0ed8e9e9fa345dc4a04c8d89b6137c7e88c8ca16b))) (q (q (ReplayFast.packedGroup 6 0x2dac63142a5832a0a941634d6f943e13742698d8698d331a43988d6e9b0711441984a358dbe360a4d9cde3146917864d989848553421c90a82a9054e178483f50e18b0a499a759c3571d65360e37386ed1bc1269e4d3921497e332243988d82934f421c60f49a192fe22fc4d389a1033a4bf477f43c987921d647f24bad943e4382004cbf1175a0564004539d8dce1bb43788de09e033c0412a539b932a48f44be48d591ba0e2c46a5399933225fc140895ea72f1a243655395977a339c0568b90963701bc58d534fa69e0d9a9c9d18d14dd45b60698a7c98ff31fc8b65391834e44829c7cacf14f115562aa8316a71b312c9c5cef519e94e265d180ad17fd4e1e5718ba487870f0c73e501795060fb41dd4b5996b227826fac18b202d34fe4cc8285130915566fa855498b734fc5718c5aa6f717fc30384c89c6338c44c74d5fa6f6333a5f4cbe91abd4b066ff84c9067a4b027f2ca5b0791295e2728fe4827314c452b404d809a04e2223c44713314236961908ca27713fc1c24d45a276210a606c54106cd26264c48cd487c70f8c60683e51a894b4e48984c8a11b3e24197908d0a0e09e27b3cef5170d303e96983669393166413a49b7801e0c72464cb9b170e08645bd415d939223240ae89b687c70f841f18c0e8dfb154c37e8f669af7189c6bd53858cba19443718a5526414e0e59e8cd8a703083c4434fd5873a20ba5aec5851d5d1ea604d918c858f035c12b400980121ea416349b392ee0adc4d946998cc2295434c446d86ce11b45ae457b898e15ea60cc40523e12f7e9c08334976330645d88bde9f0b3f544cd4e319326266c4be899111760ec471844679f0a119a4b8c9711f49472683c8018a1570e248e446998d3235724b8c0172156065217ec97f12e2269c45f90010d0a0bf2635cc7318da0f5c63553818e8a2b1a9bcd37919b54dfe600898ea6fb2ed44c74d758c563e920a2c1451ae945ae616916a8fa303643e84f7785e6035c7bb4e99897a3a629bdcb6b18814a8e3a2849681af035c95153798b4a33722cac59516bd1c4e38c87130c1929a638c8a68a6ef0d8c1145375932a266c4b787a711754dce98a833aa6e30e1c02a9169a2d223ea9b7c2d521e53c8e2698f22a68708949a18228a6db383461750ab84f60524855536b932a2a4c4be516b9346257c8b589a4a6d3368c2ed8f0181b6035c7808252a6cf0e9c59e536598760a6c40d4d4f9a5233e468393051a9e0c4a9b1d2bb11fd4cf699e8c80a6c31c3c339535f8af2089411482d120914d7619d8e63090d4d6e66c8ccf07c62fd29acc6110a8b1d6452a45418a8215126b0c5410b2e35829abc81b11e148961039224a6ab2c8c6015353841223c29a8c995154625f29a7c343090d3b8e771802d00522e8a9a6c4c325bd4c3e1bf930f06f94c1e23c92bc9d2b06b474a5075a60e134c83a4a0d93b62a8c506534ba11640ac2cb8bb2a69333d46258d1f226a2ffa9a3cbdd13314d16167929aa68707b416f5341955a371206ac0d526554cfe30086e2a67b1cc46be523581a648d299ac71b1f754cb61bf837d1f2e05fc0c591fea6331e4412b53178b4a314a98ac5470a863572986c79121550f661ec8bf8a6171b0c7784ec385e618ac55c4b339b622cca543cec3150d45b68b6890c9e973d2c62651818e32460271ac2f31c690f661ec8cf6a0b30f9c82c4ebf805e3afa8c4c4f5188d1d7e26184bf0ebd11ae1d386f506aa121c2359188a613125c5af904ca0b705049324b3396662dac18a8c5520b630fa235c42308d6497297dc04921d94b8e37386dd0ce14b1e7de8ad0a58b1bb4939c6e90bce2bea004c159001149366778bf707ce3382233ca8308cd48fe674821b179136462538d90a44b44e461d51a993d21c8a8c5c4e91cfd451638c845323e1331e7f085f70b9e331a895cf590dd2306a883cc1b1eb106268838ba518aa062462251078e622efc7f48cfea16f4c245f7457b898215ea5eecbdd247e336c3218cde976305645d8501b95f60e0a808ce5d047d3b8e5df802517f13b6e5e58c51042a33aa75fc029174932a661792250f752d3e5a7873119e233cc6498cf500da32b2647ccd5191e3344654806d19a53a7e65484d115e13a461ce8bb29d0f16647744de58dda09ea6d7ccbf20362f9a6b9cc4f1792085467444938332124a63bc43f1d7d2fce14290109683025c98c480383462d02119c23310051d36016874c947f1c0c51f410f821e3b6a088c1111d211bce0e286f2954b0bbc55245a78e06169a554c2ef15510b4e0a082d2968316145a04a858dda2a12550c20f220d084e1798aa08187084c06145ef8e0617ba403c219100d2ca65fa8ccf188244d466f420b97de2fcc1058ba295bb2b7459480e098cf311467e8219177d304e5f78c0704322e8a5ccc14518ed2d3e6238c49185e312c0368c388ebf131c3af4b3399fe330c622931717f12b5e6b98d6b07ce304a541c36708e60d421d5cef51af9083e10783ab23523b8c8d485731d3e083c38e8b33000a083c1d5871d16664b8c56b809706ce11c483b49e7a002279a526cdb304ed279e7ea89e68fbb00647de93188f9f08941028791844a0a6c11446e59a0e313c69491451731083e8d48573041e462a1d4c02714990e8e22e845f18ce2d3a19bc45d2256117a107d0b7235215cc1078daf2315083e74f86e50a4e) (ReplayFast.packedGroup 6 0x81c22f83d30eee495a06ec0dd110d0f2e178825086570f4c599416582ca012c19587e525f61bb402f8045085e2ab40b2853900960cac281927103aa15dc3f28fd315aa309c147432b82ca140c025927106f61f9469392fb0a721bd437080490af2081c2a68061006215dc7ac832b0bb24e8c0c2817d08de15741e5828d08364d740b582b124860f644ed8e751416068c77f43cba5f61b843f285770a72140c7ac85d9274605f42ae8207167a490a195c7e5184e490c5da832b2796283a195c3bd082905960258165009215e402f832b06c6011434c934107950eae1d58c808d333e0474c860d126a0cd21e5c35d26950cae0b2804b03aa2d7c1b1832b051a0a2c818854d22922d2497e432b82ca012c0ea836300be15e42bb8567008a437c50d832b095e06d460a828f1c46025c77e86128657286c86f805f008a0cac1e581b315a22b4c711809721e2184c28391f88797012414787232102480424b923514fa471c79c82208657286c86f805f008a0cac1e581b315a22b4c711809721e2184c283842f078a4dbc24343cb80be0a3c39190812402125c1e58de308d248521e5c0492696422c1a182a504922f7a195c0f91fe206b47118a310dbe4e8a152c0190142397a0b2c04b009215e42a6827d03aa0a94146828b065619842b38165079611e464443cb94f62bcc1e5833482cb198482b804905ea0594198915303da29540c586991f062bca195c04900c200c400d90570c72081c2a686710e3230b4195888b082a385c5994c2d8662087c634432b87a630b2152c363009601242bc82a51f023a642ea85d906660cd4217818b22490a96025836300920154103827d00c200c415284af050e0cac1e98aab967a472a195c4af176a453a152c04b00920184018801103aa15e414782f315564df420a85770ace11e424184730e4606e48568e35239e0cac5ad811723b60a92555c165066207b49078aaa9f273e4c640514fa29e45aa899cc3523dd17d62e885f4a16f0a3c86d92008fcb140c81545f58bea06f20b5c7e502d53e9604d81d500be017487d828f03de3e92711cb571c4535ae181872298230cc481a45a797de2dac5fc43319d4e169a051d2950146029c19845a7a5064b0c25e91328097012c608866f0af2169c27082070a5a3a6485b4c118b4e11f42bc85a70096081c6088567263e199431c8a330b9211e46b5531f89c214b42628f81216f4c1c9d64c118b4e012c2bc90b70cca39449e08c11237d42de025857909c214b42628f810b4e15e4728820727824efa713c9e707a10f6692190b70e620f622f9cd1f19ea17cc68b45a7a74a389c2d34bf19bfe4a8495745a7a74a0a345f893a50af2221c24187770b4d2fc69d28579040e0a3430692bd1f46117c5f85211a0924cb26b5c18915022ed2634c20703da3dbc7c283ad113a31a46b88c6307c235aa35bc54d18c1193635586b714e1012e025864d1ca20b5c94c827d12360a1c23c91bc8c9b012c713864ca39b0bbc1438a4f03c11936025864d05aa0b2416b82b10eee15344cd8995117647344b7464d80961934713c3631c4d39869d38994996b3f5c892464d80960a34025864d242232d444390891cc132d62a6827d050e48444ca8cb5110d48462418fa2996b26647dd86f90dc206a42528817107e265c4ae931f1fb64574071893f038a1e7e7eb823e8c9b19343bbc88724222652326c5790096221c2d3c54d04fa0a1c06ec995167a266c52081a9094a4f4440a88171332265c4ae88bb10aa20fc2d3861d01ba45743cf8f4901ca19347ed81c70eee32d29e8ca41263f4c7c4ae53b1916a457446153a7933245744ae514fa29e26628f3c95922ba25da718c28723cd1c4e382864c80974e948eb93a50af238c49d8847903c2071401c860d14f61c4c579828b27724e9c2a2835d03a6012c1bf4e318ace15dc2bc93a5040e11e413e93c92786114423e84711c614f3e23c8a80a79b114c9e153c9a57a4eb29d8d3c9043e0ac42a693b0a7974eb43218c0518a244d467d51fd8bb2176c2fe91fca79315e49d2847d040e30d49e3cce10e62310a406c80d04094f166218ce119de47bc89a83d301f22fda608c3d301f230429e1c7191ea14f0623e8c34a77f338467791ef07c233a2630cf8507a107360e6823518c14ef620b8326a777120c61a53b983c20a2c81a505184ca414215ac96f12fa0ad445d53b79eb6378c81a44558e1611529dac26b051d4ece78f8b232511458e4cd897d132a458c45d4c2592fa30944ca53a5a1524e929d8cea707a14e9613e93a4a75f25fc78f89a2a75b31543988cfea5073a9c961886b250608e29d5cba516d62efa8a1d2331e433c848a1828ea75305fc0b5513783c20a2c5274c2d976a222e616888a8d9b4af469643d1931a221c4be86cd132d0cae7ac83d106563dc285ec5850db5290651f86ff0e122902050c0a1226d3f9e02583829f272dac6be4b7d95f63e4a0e1cb7d09ba070c7f390bca1c32a4c4d890e112894e9e1cc85449f270cac7c953a5932a265c443897d071e218a9d1d39d085d32264cb92fd110e0e3c4ca4c85990a0f6c64449a796b6269c6f1500f801e403a4d2c0771b692506321925e9117222c4bf8941134a069c87053a1a57a2fc29cfc97f1656268a97ec93f132e25f4401895c9ee73dcc6d585e31f3941fe4c28965128a200c4d84c639ad6)) (q (ReplayFast.packedGroup 6 0x26963808b2c93070b345f649819a8e2752119c18704651e8e2a187a28257012469d403f825600fa4abc5cf18b1250e02f8d38920b365c2e049018d7642d245fc8bf12fe0afc9d7457f8afe160440f486f90de07447ac4215842a311246ec309060e1b847e348d98b06255a445c18503162692435cc4b15c633d210acce1042a2efa428c1d3191d0b2e16590d081e303cc07880188927266447f88af11ea23ac95d8492819f033c21945f38be6312a401c3e1190d0c4626783e106211f9629f8e6b1e0d1f8e4808a931209094e12a825301b6399a3d1c23723191e7e47d8b2b11dd1e5e0e58f888e431b7c9ce46b7a43a3564323c6470c92364a34cc9cf13311a4606b8250827f064437a8dca80ef04fc03b46619b960dfc2cb8334892326bc4c189631006250a237c28b03c208d48e8441b91ba10fc46c43d981420f4657d8dca879b048c5cb406d996e3274685806d1a290c366968c03189e37cc66442fd92e62c4c4c041b186ca00220bcc28f1bc6396206ed2c307024eda025cf6303a50056675864319dd002602581db0af2012c0ea801500120bbc1468f8101ba2b540bc821f060643ec2a24179801215e400a828d01ba06cc025805f03aa139c5228e450dc22d7c24882fd002e0d8c96340dd801215e400a828d0c1a120c2a68479050e0a3413e877701b900260bc80090af2005418691ab0ace012c0ea821f21f606c433083631436120c2a28af2861b06b4025805d00be139c0ea885b2446433c0678411002e3c841b18af320d219848d58ed50a8906c6273804b03aa0a3c8a18f8105e616640be818b22f63e94827839d0e461512004c04b0af200540bc836303aa153400482b11e12199c14581b107a23222004c04b06f605e41b1801509ce00242bc854d1e120a2c6d192231fae120c1ae82d306fe31820bcc0150bd215e42a6827d12fa266c77d88ba81a746247a940d190d608e40c38fac802b0054143828d009605e41b180090af2015413e80d105aa2b4c8de84790799034602a8e511c8a1be4370882f167a0f6200ac17906c600542bc82070a9a034428a80d305164bf423e8b4881a7120c9e440d18af2034c16f80d1043e0ac4025817900be0d8c0ea800904fa0c34145841b1c2e4dfc20a9145086a309220dd0df08dd0c3616f917b04fa0a3c71d88511f7a3054708935081a303440b480d281a305e41b180d321be087c025805f03aa00242bc82df01ea436c1578edf01a21ba4883828e81a7012c0bc805f06c600540ea8009061a399409e80971f7a3f5c82f80d305561b9c374869108350c362bc8207186a4f120bcc363009615e41038179051a0c3416a8f6d26924f2423c8776861b05e472882ef06c600540258207061a3eec0d786e10d324d2465a889c8d3337ac1bd90950fc50c367288f6d0eee4d220bcc04b066207540048579040e05e412d828b27920f4c18693ab0d3231146498027266206fa34ccb6b19522eb2281c3f324a505e600a81790a9a11f4644417986c6012c0048579040e3db40bc821f03aa0d745a74179986a05e2248c2210a7e4a4a237c2af1f5a44aa0b0c16702c21bda20dc50d1eb105e69269132802b012c0ea85791ede005410f823b21f608e42be86e10116106c1468fbb050e3b740bc88ba8837012c0ea8015043e43ec158854d07a33dbc1e841799332221c4c6899b12de257437d819b092205e200ac04b03aa00242bc82070a9a08840f781ed06c6106c76a80150dc23eec2374015802a3de43cf446f83aa3dbc35b441b83ce07547b7805504fa106c02f8b5f22f6026c60a8ea50c261bb44f387a313f211bc1458c27086a0f62237d0b7248227cc63c9206883707547b7841b051a389a20dc1d51ede389c02a827d050e39441e6c999167a28fc1ec437b80224462198cd6f143e31cc2678c6e86571b7c8af430d988e2dac67842fd861a32bc82f416589a21e5a068d32b05be03440678e3b055d0026025800902ca49c4195837b086a09f48278ad526a100260258165009215e419580090cce0cc417e844d0c120e8419942fd8096199c198842709ce075402f845f08160bf486f8a4507824b1c79042fd8096199c1ce8e9921e10026195804b02ca012400482fd0742360a17ec04b02ca0024145828d20ae07541958b5f0af215341b18a1b0cb60f34227914921e20bf421a827d08ee1d1474a80e3169241fc94481ab21c10bf633680f905fa386c24342fd851a09f47e789e716922b5c17e43cda292422a004c04b02ca07541958b5f00be15e41988425084e00241d090f1074e286c1e68a9f0e4211c495143cda09e3ef404b828f04f6092482f847d05bd00260b2804b0af20cac1988427083e109402f804908be0d8c1e6828715a606cc17b845f07a6081c91c8b4313a60a441648b4918c600246b781bd16d62ec21ecc99512ba2d2475a43cda1be286c025805f03aa0a3c391827b092e177c7ac835d08e61d141248f391a710cc622e83a121150cae025816503aa01242bc82070a9a09f4030803106c615dc2b383d90cce0a34145832b083e114422783311802222a198c2070662454c7b781ed043e3f5c44e89e715ae318a195c63900920184018801b002240ac262825506564f341e68c0116650cae195845687b3012c0b280490af2106c1ec8e991cde183220dc1650af2081c89383d9089a4f221ecc16506c6) (ReplayFast.packedGroup 6 0x38c13e80ab025e027c87a910904d605448748483142e463452b845f1f46371c61d8c8908ee121455a842d061a24a449389af18ed0c364018003143909ae05e80f1041e27ac097809f0ffe08045b2409f873a0e9c0eb809b16be43a437680f91ed212046e391091c2a490404f828f18fe140c674412f841e27ac1ce83a703ae08a4112812f061a1ffc13592df051d0c369a290e884d7442410789eb01561ffc07c8f690f9e371c4e8827b0a06166426584e50a1104be70a92ed03da03e424082de823f06940d1898481e342a40788287023e09ac09781e084d730ec478811f81e206cc05d809721ea38549a691cc81e302fc1ce83a7070e09f40f092c301e2117c7d18fab023e0a3c7b88c2c823f03c405f83a7017a083c11480f9201e414c24290e9059e4bb4391811e81e302fc1ce81e125860e9c05e828f1b42274428182d9221243d405e80f104d50b667d588f084d702f405f83a703c21ffc147826b233e0e741078229044a428c82686c1092d073616a8228825f0a3c1198e12823f07841128abb16120462078ca1721d2025c0784119892e09ac62b40bda152073c05e8fb9023e073410786bf017a3ee40d9811f039a083c70a80bb13d646345b240f39332124c37d88fe817b047c0e6827d025e1494294866f0cb219ac05e847b0cde09f405f838706be120407940bd8562083c17282dd1e5606b423e8477017a05044fb80bf22120ecc1af8483070e04649508c3b079243bc432890e825f047c0e6820f0d7e047c158827d017e0e1c1d3830d025e0d7c22a8fab09020b6222ad1b1061b02fc1d3811f061a4cdc7d1430d817e0e9c1c3811f056209f41af8d551f564cdc16ccbb5121d0a7e8c88ef519860a7c67f412f88f612047d1411f839a083c05f8ad7044a047c7dc8e131c2a0b244f5929a823f073410780bf15ae0e741c390f523ae0ac40eb827d061a149414586590cd61e6439a82d909021e741078cb508aa1c243dc88b912fe360408f812e88ab11544d1479d841e32d49d793b308ab26144bb845511851e66112820f0f2207cc0f68b470b3a4c2239ac22522123f3c0d690e925da47fc55d86ee861b083c05f8ad7073a07348eb81d704fa27ac14787350f320b44186843502f2307c4e8430da3ae02fc1ce820f13d61cd43cc82d104b61fd41128b770f3a081400b931916b61174186479da3ae442405f8387073a083c4f587350f3208941588b5f0dda47ac13d848102a6117c657479985be1e444e891628e6b43a4976809719091cb656c92e3173e327a0e6c1cd017d1c8639689e08cb710041b345f189d20022284c50915c632947038b9c8a1331b461b8e39171904667388df9092d01460288118895b346c6258b970e6a340a255c5f1275907361b181cc88df099478042db84ce1c840ca41cd839a0a1c0d98fb703c209761d381c5070e3982120caf9165a418477a873519e107360e681cf903608a447841cd856207840e2838704fa07341208da104ca073c237809b13ee43a40cb81b505b64d9414d8ebb184e10d43f1825d0f3a1e6440c87ad093e0be4488446f83c207340e7905126ca23c20e7c1e11b420894255879105be073c56d870f08de177a0e6d10921ea078459984ad0a12026c8748a7305b643940fd917f03991426256828b166643d40f093b90cb606d489b85092301196e88488f1187639c41198a730e1e315c009924f0cb64a847d58481245d12b6599910903c20a3c8cf826b0f3e06d44cc88f118763ebc4ff8e711bf2190c24b84ad1f551e7e1c3827d13321e7c7d789ff0c864daa65ac9870f7226c2599c4ab06be2cca255c225221243d40f0820f035a43a416c92ed1d2a025c55d91ff190a130c527913704d612ac24b4b33996a18e41038b77070e09f41d38b3326d610d45da445581da115265ac22503c2083c65a839d214532d60f0828f04d6089465a828f09da083c16881f5054238d41d38722996b27a416f491588b235a4432490992122452657c865275d321674a8ed88d971b8437486ca98d70a6c3484803900632146354ca98d86299264ecad1012e4b7a646c4ed1ea12cc633b8f250c21200e4018c6a95872b1c19a4abb812e2b0a079cbb501e51b063608d6a95332a6455d9135166128e651c8dee829b2464481890d124622c40a689249913323471e4c8780a60062639c8bb11e225f47448994944323345104c6f98fe288647d8e7911dd1c8603882a31b4a0b1a26ac7210865133e51084cf1b0e13546c244cf899a133c6c444ab895635aa197c39d065d31a600482248e5b0afc46144db89b61cb2630d1a318a613346284c59930e218c4d84c2d91de24c48db4c2589020b924b8c2f312e12fb62d0914a9137068c0d0889a97bf062c07080a0976309342644bad8dfe12925ccc57b15e52d869828c4509a633ea1dfc017077e49da57ccc511dea33ea0b3c1cb1edd03ce4bf88631345027e172816701e6027c57c4b43a70e2efa1e5c3cb16c12cb67b38b929657385c60048af91fe23ec4578f4911d92c4e1628e3e921f243c78f892895af0d840044a9f8ae60022191ce631d7a0c8a53ec6f303a5291600b8b990409098e0838262948318248118a2c947f1c8421746b7840a49940378f9481f71adc4cc40cf81f63fc40674a1f86ba28b42434a0f9c1e134c82249d589a6482428d46478c8e486a4d7c49b1481))))) (q (q (q (ReplayFast.packedGroup 6 0x2dac001804101d23b0213ac45f1f46286c10782751ae61afc7d5427588be3e8c2288d18828b43fc0ae805f021e005c96382590252076c1e9814504ea0d9c03a82251876433488592be84eb286c8bd820f17e2396413a82070d7e35ca13ac45107550516087815d22f6017c1078017258e096409481d903b611740a283ed0679051622e8f8907a60d9c03a8274821f057412c820f13d604a402e805f0032051422f845d1b6a0f14087809d1505043e094820f00be017400c815d04b2051422e8db5078a117c4f58a830252017c02e801902ba09640a2845d1b6a0f140ec81db1f12043c7b78f4708be0f4c5688275987625a46af4259841e0014272809d0fd1051612c810f041e017c02e815d0fea04a40ec81db06a23eac13a809b22a6051213acfab041e27ac0558201054209d4774907d221509d6055820105423eac4838ad3041e02ac78e827486a32c1c10789eb255e478c5db84fd156d0966087805f00ba00640ae812903b2433472c8fa31b6a0f1479b83bf21fe2b347b79224821f04a459e815d21be017c022820f00ba00644f5812903b2076c12c810f06ee07b41a88c9d0f9e25a466c92391f3d0d4612c820f00be017400c837703da05740228207018e27ac09481d903b64abc8f18d570af20f1427e84ff105e05bc22e80050e46386c1a884511afa32045f38ca71b16363426f8b3a88a3083c7cc89d9050a498a1bbc1db03b2043c0ae805f008a04a42878055041e089411092af23c60f1416484ff105e11744b4829f162109660ae805f008a083c02e801913d604a4055825906ee081411292af23c613fc41783c508ba0a7c13a43c5841e4abc19e92371bfd0dde0ae820f13d607647b7809b000a0d443fc836684b3017c0ae8045041e017400c89eb03b209641e2833d044a081404d8b5f22a64bca19ec9eb09c24abc19e8a6a84b3057410789eb025202ac22e817504b2081411291e3105e001414f8d7d19022f9c9248cbe853f083c5a442759b5e320212cc15d03b2076c7268ea519b221244b4415d86aa0d8c0ae822504520e7487f8005017202dc1c3820f0fea27ac09481d900ba017c0ed825908ba3d3414f801703de01c461991e104ea0ddc0b487fe86ef441498c89c909c6473c4cc8915273d09d636f931904e90a7e22e8f4d1cb2089410787f513d600647bb8637053e478496f91a926110a7e5af86e1053d09661b1815d044a0e7487f80b9016e083c4f5812903b2017402f8259003236d41bb89f30dda1bc45af929324b90dde7a687d084b307640ed8f89073a00141b1815d044a08a487f8129041e07bc8f0825908be3d347d1820f040e0ddc4f4879d27410dde36f829fa20a47d212cc01703b2076c7c4820f0fea02dc0ae907904b20e741b1822503de001411482070252143c240848308e60a7c1e9820715550a7e1e9841701720e1c88083ed0fa60b7c71586f9041e357c3608bd912ce266414f82ed0b0a377c31f8abe82bb0d8c1ce8005041e27ac09481d903b6057422f845d07a6105c1bb8c3b1302206c633910f1d7e497420284232202304c64489ff1dea3d2c18a437788ba3e249b8415d86c60e7487f8005016e083c3fa812903b2076c0ae8b5f0dc244141bb90cd02890dde5fe8fab1c2225a20aec12906c60574139cb3d1f5505760ae8129070e083c4f581d903b601548668cd906ee45f4139910a86ef02e402f8055221638ac36f838722d209e41aa8df484e709cc8b442a19aca31746a18bd71972135c7bd415d82520d8c0ed881b02de43348858cd8828b08ac80884cb19f232646278d071d7e36fa094c3a7025104ee37486eb0542178c5af923b0d6d04a60ed81d900be015439a83a1182a286c00290ff012e1e7c81887190cae04a460688668253083c38c8a1b206211448a283a121f60c3c60a85250a52195c23883c908fa11ec21a917b25e2022c86f81b50a9a2ae41ae8bb7154208842ac82b10cfa200c071882701ee0514647863302761c2c13f81a302ba068c173848f021204a43a787510e6620ec4dc86a5119504ee4ed89bb13be2734246813b06ee1d740cc88d08c67083c31989bd041e09fc0d18f0313951a9638086a490073ef43f1c0e10bbe28ca3cfcc15012e0e8487f80050e6a076c0ec805d00be00643f1820f0fea27ac60a809722f60e84187886709c24abc74384fd0f3e10cc1e2929f12d2323a3cfcc15012e3a1c23d917b21be200c187847908e22b7422d886527321e7a401c4791d591f8e1078735074227ac00287e3279e08823f1cc15012e0e84107847b176e219a3dcc45120611e762718ac88e6b1cd40ec805f03b60e84002879d036a393400b84e11f1e355c29f8e87040e417c3dc853f002e355c7c78e0514891ee6187852512d2358a3cfd195141233623cec3a10f3300148b3473580be3ef460a46c199fe2dac62a4509892e09a455e44278a562822028c42700a1140e81a8fe703a5124e490887b071e247a22ac043015110b643c8877114e21f2135c18717bd0906500809512a1073e9308cfc817b02fc1b1809f839e02f40b4809e819f033c22b412f932a266c85d8990813f027c7dc80bd01f2309405f90f5073a04bc0eb85250cb219ac3cc84810e6904be05e80f9017e0e741e981e125860d7c19880ab0481027e04f80be81e31b7c796409f86c603c410789eb0fea0e741d38387017a) (q (ReplayFast.packedGroup 6 0x1a0e3418e3e80a7139c029850b066a109419990370cbe2ae426485d70bb62b2c2cd8b1e88ff102c04480f908fe2a723ced1a5227614b23c7c30717d60c223aec40901f1033e3ae835f081206b473f84bd019e43c4848813d16ae0d6409f40cf88fa1024018906d019d1d761bd90a08c9b26c41078890861b139c186864c8ea30fb480f46f58dea1b8437685af21811d3e38e8ea0846f08dc11242bb85760ace4c582b311fd0aee34d8acf05760b044b6448da45e4e6a037c06f09191cd60a08f73054d1c561be87a306fd0c2e38a830a8de302f40f2430b83660c2a369c4030c2101ce06b807323920b1a039c0d704da01cc00c443d833e10f436946eb8b060e2459f46e39a962c6a1dcc5cf07711a960e28f88810f37c43b8873f0ed21f1c013853100ce0d04766808708c24352213cf5b1f2e140a0c0c1810b6e16d42d786a50aba05f437186d908f20d9454484268dc71a942db85b50aba05f429181810b5e13842b0835d25820132352c35d030216dc2da85af09c21b642b08a5b0dc628d4352842a8dc714ac1b286c59cb218ba213c4270c5d1ade85f878e8d5728d421541818b6e16d40c0855d160e063429585730db22604498893512551a9627f804d23064b0233ec363044d17de2719062883b173c41492550bee1bec090841c8cd300d42048f428c7f1b14778436da0ca292c530836d1ff505c6273927f02e23574778463789a627745aa46338e7e380228bcdf1100e1dac25a85168c37307c80189d28bc71a1415e8e48869b138c331840309960d322dec5cf0ba234da2afc0671ba220e478d454193320a144bf44df8d963bca26bc70f0a4a14a49cb40b381664c9c44d44cb8d721ab452a92d2891f009c8128dec891b3df43d1849688cb199c7c344518e3e3a5a1cfc2db0fc90dde63f89ce86a30b8c87e82dc861b1c4427186ab0abe16bc62f92d285ff3dbc8ec42d9873e375a13ac13708c909660e28039267d082e0d184410c360a1454740f38ce635ec2de406d80da075402e805f04fa0a3c079820b01f2403c4258a811daa46ac23e84851f1e404c4e88209271d082e107930b06ba0d9410581b508fa30541d0847b1c9a352404b92811f1e43c41048b4e84173e8c22f8bb5141903ce036836504fa0f4c24184790902352463f80f3042a3bd462140f3a19a29e2036c1d500be0a1c7528ad115a6025c7c782591d4a2b4404b8f8f06ca03a4107930b066202ac03680f915023fc40a8847d04123e8c22f830d11e901b67528ad1012e3e3c1b2820f26162b4c0d98a1b21be0d7413a847d08f64a041d980f316c63b4c105806d07ce263a13acfa308be4b2c478425988f2083c4788b4916c5054e0a98b5a849f0b3c76c413b87e63fc2094c3a71f46117c16c40f787f23fc2074c0e900be14a407b8005073a02747ef805d03b645ec200812902ea0e0c80d85fd20e104a6088893515f60a9207bc27504b2076c0ec80e9247603dc05b805d00be02e46ba82ff044a07dc51985db19123e24114813b0a4a14a48cd81ef040e3ee41278129031e18ac179820f01560e743ac86e30ab205140a88483061a276a17fc129049e03a40ec81db1f1203dc91d82f304b202e405b8fb900be0bfc486881b26ca0b7217fc18f090a120424c845726a9093e1bb8129041e26c41bb835104b203dc1c3812903b2143c127848d08a22d7c2be82fe891b0e1c2c282ff85fe23ea228c38711d20bfc1ce88d8849f093c1bb835104b203dc05c80b7070e03a409481d90a1e089411482b1078a25147dc805d00be07bc6ba92b6878b46bc96e4377841e265c28781d9025203dc12c835106ee03a413a80b700ba017c05c8d75070e0f1449f8b5f21f607bc2be82ff11e10f161c392dd0b0a0efc42182ff0562206411490ef24310dde07b839d01d207640ed8f8906a2096412780f70a5204a428790ff1f7218a495b870d070e09fc1bb83c508a212345af8e5d0afa467417f9325231e3512246c94b11ca160c17f4451877e217481943c5841e44ba1bbc27f070e083c112822905620ddc49c912f077f4b747588eb886ef02e405b82f503de49b217fc70b10ba0bfa1a8c1a3034a04a40748fb913c10cf610f90c885431c3c5cf8565255509d612780e91f723faa127c1db01ee093c6b1425986c603da127c36317f903de07481db03b245ec97880f71f7204a41078b491fd6316a0aed0ef075503de04e81d91ede03a42948fb90a4a04a402e805f03b6437c8bd8a1b018206b407b801702ba096457d9071086a09d48ee844f049e1984240835d0faa043a13ac59315f61bb400b809d018206b486f805d00be115c77783c71a4e49cc516824f109608141b384870af21b24600820911e9096607490df22f6286c04e80c1035a03dc41781750222096426383c71d8e19a407c87e284b32ecc1a28a3282bb14a4328865d02ba2ecc52a8541146505768fe8afa828b089411481f305bd043e172881b18dd03de02e805f0032027406081ad22f6437c07485291f721494094805d00be076c1a790c7068e0a9475e817506ce03dc21a902d089e287c2bc8c7281ef1b8433a8aad085d03a602e805f041e1fd40ae8259021e005c07482a5068e40241b340e9821e025c0ae80c1035a017c00b92c700c6096409481d903b602ac87f81451f46117c07b8275040e11446be8c8117ce329c6c58c2309be) (ReplayFast.packedGroup 6 0x19c4168839101118b668f80ad179d17d65c8812319d117c6934866f0301136e26d90d68bc71344736432586d614c419245df917603b44c743898712446a2eac1a50aa642aa2e9d08104f5000627a90651e4620ac00091108b6f154c25845b5a16612f481645998ede20a43b885cf0fe60ee20c8c181186101be0c8806e8adb0bc474542d98e3a0b620a4c149257114160d2889a897715b42f84045841e0112235d2fb08d5119e433846682f310d40bc44a989c64e12213d3b903c90ff61788fc48693004c1a443c7a0862a1a1e1c4dd0be90e7e2c783c2809b13fc026438b841e08a4022822085e704f487a42ef8bc61e9c2a68ed68543171401f85c284ab26544c68b4907164e0210acb1b0401084e2728157000a0d4c3ce4203845231fa0b2c03507fa3a6a07dc99b110e22ec4788ddd132501b61778b4280a315d453889130541011602291d700d9011607d806d043e39440748051008a11ec23c8f330aee11f473f8009186a1a6207dc06d0a7e1ea4827406da1520144022806d01d2028e33b934680db028c07d90c9215203a402880450d921cb41b1806c81f714fc05187a90aea0d8c0b28e6501f63ee417240fb81460d8c854806d00a2011485480a306c6080c07d416581460d8c0b282038a7e1ea45684165814601441b184c1215203a402280fb03aa01b429f828b184e4b8c5af8b750b6e439a07dc0e902c9028e854836300ba017c074857700a2011429f917b014616649008f39183e378c1b28009042a19dc71780fb1eb641248fd829e814745ec074857700a2011429f80a303aa3bb402380e90cee03ec14f809d0406474481a882e8407080c7e482351ec6109c1e38a3e82cb19dc9069382810b021412f405182ca4584028416580a20d8c1b2835d07020a7c4354099932a39e44be405180a2084c1b1853f231a2b4482790c909d202640228363017e38746a48c7f19ce059492691ee8427084c07490a88427011404c8051043e0d94004816f040e07940ef805f00ba3874109838722f6095414f82f3206a3d6c6f78f392092279c5d9931b18f247ba179c82f0dda4c6c898425589523a349068b2884270264028821f06ca00240b78363186a339a08ad25b03c903de6cf84c903a20952028c0510af21b2435e8045215203a407b81b5017204540ea8f34822b03a425d81de81ef14fc78387e5231a0bcc1cf821303bd01462bc853f2032080402886e3036a46e2028d0190a7e080400b86c90fca44e404c843501ee2adc12a875908f60e748fd8051163606cc63940f78d7a14fc37686310b6902666a680f7013242a207bc53f20b6482c10f80f7231a43a207bc483013311f408a853f08ae026407b41158a7e003c0188f8f1d2a081204cc1ad0026026408a880c81ef115c0d685050846174c07b885a8ba714fc10f87e727251416865845720da0d8c07481ad0a7e46ac8bd80c1086646349618214808b42a407486c309ce14140ea80450bae1b4c2eb8e551f01141627386c3219242a407480a386ca0852022c36522de42a40ea816f0d86011405193bb15e5028e27380451aa2142c28286f322de1b0c8648fd5040e2bcc7c083d30e320a7c1b18c62808b45bc85481d502de071401c84e70d86432402f85d90baa01140f681ef0136458411a8a550e46197c5a8927701463f5414f922f1a9a279c1b18d70808b17542ed84c52152017402f81d324020d8c02245b78402005c12a43d98136404210ac00903bd05960b28ae3042905961048f071f1e01c414f838722722ecc37482ab0dc2017400b800f203216dc0748c4307b2315c2e9806d1b463b6c10a91ab185e18e407a84f7165605921ecc24b250a15d41ec45d381d2315c0ef45b7853e0e1c56945b58aea1a246f045af8a72167226ad22506cd12ee145806c88c74b0c0ef43fb898a12f4553435186a21c1438389e086a3289438689e485df221c03e88ba847708a4959822484073dbc2858f96831b08645b54021807a00840df8e090d2618dc0d087690e063e842e94157873600120a7c58f10b1053627b8a0e827f0fec147403f830200fc20280f9030214ac01f847d247102a620b8ff4807f06041b2852b09c216dc1ae85730ac21b6401f800d006e076c0ec91271f1202a4177818d15da04fc6a38dc7120e13542ec8a98815315842b9803f001e16d427085230b5e1b640c0852b224e18b425d820314aa177c05481570d1e053a054c181007e00340a68dc70b6a1b642d78365006e076c2ef81d9001e15bc2b9852b0a46138405487f91f1e1a541a881578ae64d4a054c56f0ae6083c0bf818b015238ac544823b1aa642e435b414d8b6a1b642d78365007e00dc0ed85df09c215842b7857306ba148c2db8b1d1b96061c0bf86951c560b749a9403f8db20d742d785b70b6a00fc6e5813f030e062c4e380a0807f1b642b7857303020d9421a852b0a4613842d785b50a9a00fc23c847108fa053452d8a55180240fc72889a0829b0bbc1798d47029900fe10781810b6a16dc2d785230a5615cc2b786d9007e004c2b084e108ba117c31684830976080c1719352807f0d741b2854d08be371c21a83d3080611cc1f6879f213e23cc4c08ee31b62177c01f8c4517f233cc6788bbf19fe33dc69a836b0dae118c3a4807d02ae2c4c456403f9dea2ac45d28c4717de315461f874d02b200fa3cfc3d32719))) (q (q (ReplayFast.packedGroup 6 0xc8c158838700aa10d4107845d0a0a3e241a6c999069a26148908964869b1c1478f8ddb12b50c8e0f3838721fa0b245459374858f210422f42ad9332479c59093b10f4e377a151cbfd1abd09be1128b6484d33eac92142678e3a0a82132cb5b224d07ae20181eb08f6094e295860c842b198c77b89eb0fea0d32010c6c7090a392c01084bd097e138c300860709ce0a3c6d080f904de09a4133805d00be08544b881b501123e8c40d838b2451085602f80f9013602747de89dd21e2206c11382490c3610e48b8845b18050086356802108ca1b0c10a81b50d8e12142ed805f21b6206c1c5860f090a180c8c79228804302fc12986b9042a05ec0be88cb0d861b1c7258485041e09f42f4881b07160994137860311ca21dc07c917106460dcc010426f9b420782132c6c71c96176c33290070fce0a3c137937b0a86125a129c21502f605f446586c3036a1b1c2ed825304220ab41138265218a24b40f086b9041e202210ac6c30bb61b1c10a9369058e099c3468195054632ec10a936904ce43d40ca4215842a0b6e363838a842b176c0c386c7042a399c862825304ca0b6c23d892d0c1d08560c585db07b20854472923085b7176c363820704220b6c3d488e50c1d0b6e16d936887b30f6404d846e925b1214301866722e2269c4968c0293bb005c124820484df09a413781dc93b70a3c8fa427184e2298a46ac8d510e526ce21a89b293b336e495249d383be07940238a7c8d2727b421f844913e1122e2458692939f122c5f649cd89163cba4e5c48b1b911a8624586a0904b122c7ec476389161d8a399c48b0e651d8624587608db7122c36d46bb89162092357c6bb0d5e125a4e4c1e503c221dc9da44db999e337c26d8bf4938f212c52649bd983e30024ddc56f11390306060809d053d26e68d5829e85830b045ac468989c6200c26443f187e21a222a5ce851821122e2a5848b132926be24184771472115a43cc0e913ee21e24d1d2f5222e2b824d0c1a72519264600482289303163c1504127824e371a4bfc28b03b90d5e1ab807682d706b409e816a92cf20b401880ba9297117c6014941a57a302249ac0e90179142614d85089263136476581be925729440ef4929922a3df2347cc090c8a301201cc0390d1d014601c8050924f00e4701414f8072053a371c0390dc51bc601c86f080e700e4039409f8072027a186c0390619058601c8160922b00e458d44cb8072132a0b8c03902e10d3601c834c8d5700e435540bd807202f2284c0390a11244e01c8ac285b700e416d411980720462487c03918d50f2601c83c8921700e49b9469180721a420b5c03902d5242601c916c920300e47f244a9807212a2163c039058d035e01c80d691ff00e479548e580724c522a2c0390a89236601c8d3c91a300e493648cb80724972456c0391865229e01c8ac4913700e44f4487d80722402305c0390c1521e601c90b08d7f00e435f487780723572095c0390255217601c8b24876700e41d941278072049a28ec0390a39216601c8ac6909300e4560483980722ae2416c0391535156601c8558904f00e4518480d80722a42404c03914e1200e01c8a548fff00e452747f980722d5a07ec03901f91fce01c8a168fcf00e448940d98072036237bc0390ded1bbe01c86ee8b8f00e42e344b9807212e224cc0390931125e01c8496832b00e40ca47e5871e48f211ac039046a14723f1c4071e0900865f78bfb180a2e0c17880208fab062c90947d384a638a20d1c1a3162d1f464858908842f314410b8d2e8f4b11e48d3479da1de338a3aec1ed04450a6640887a105311d3638f82a083df026c7ae81cb1eee07bc5af861321251d2633c852917011cb60e58f5d03de3ba238ac28715151c0e01c935885333b5c14c423f807237e411f8a6e8de700e4270865d0ca2149455c8e631e551ba67cb91390e29155e7ad8111190d083610685568db303a405f46d791e225f415f88ba842b00e410a45718ae2137a35bc5cf07be032c82046999ada35dc99c8c648d2b113c225469385da42f220ec9e718fe0ac411081ed03ea49ba1dbc66523d90bd668d84f51a050bc626c84d31a5d00ee0489326807300e431c869480733fb4573803b162a00e4332899880731a6454a8ab3005600e492f8b0a80772acc34c8a9500561a4c01c803b161613dc1788b0320422b942e88365161e260435b42f1956600ec5858699152a00ac707876f10521da43f786d9160e137434980858b9e032c1ef83b9076e18e420b840108b500ee36c8ab30d322a5426e802b1fda2b9c01c850f03b60ca452987690ede36ec3f7882900762b948108b030b9e032c1ef86d707720edc37d841d010a072201dc699152a032401c8fed15ce076c529803b15661a6454a83290ed2137401582f105ea29d44c08f1515ee41243d28ade8db31a6454a8fed15ce1b64585812303b6294a36ccab30d322a5426e802b1c1e1dbc2cc8829160640e48108ae48d331b6434c8b148db33d1434946999566260434c8b0b14ea009c01c86d912822c1a36cc693007207140f086d3819e1d7235bcfb306b22bda34ccfed15ce29745728a750d261a5431c8665162a17447f483d314ad1a567f6900d15cd1a4e4c08ab30e622bb2347c9130cf11a2620f90668c6f03a40304631979a02b468e44658806119226dc02d07ce136a10dc21b0a62) (ReplayFast.packedGroup 6 0x8642474375a33645da1b5c0130bed0d36523836b0fae1f2a196c0f918110c968ea8aa8815b0d8c74b4007815a13646f68e090ee2001c319432387ce33ea152c2a504fa43f490642a584fa43f4009871706460c9426284c7098206444f785db1fd60a94470432584fa004c4828363064709f40098fc30646044c38b85bf2106170487684a7135d0c8e009827d0e2e3a5c93e89d2863704248b243178d5a1ae424b42c78026170213cc0451d75086e07688ba821f190c015832920761dbc25b8829204d03fe29881bf126217b43b4409b8b1e0952041c01303c1020604d83a70dc203a41079109010224d488281dd23ee1bb407f9241220644c44ed4081874e0e741b180810dc20c5c3379105086a03a4884809b070e15f4376850f041e086c13c908d0106428c4d782251876234c16386cb021d0b1e21a820f05620b1c47e421b841e4adc8978ea92649020e18b866f01d24424376910281030d8c1d386e1062e19bc882809b06be0e1c074831b17762e3c00e8355199e2eec66f84350156334c04091411c3a2ea466681510d3e157a040cbbb00ce337c5fa821b07ce37a466687c50e82020c040820702a2309445f431b86c60c5c3378cdc862f03a404d80bd20e1026e04d83170822429459a4317874e026c074820f1dee0edc18b8483041e0edc37691ed1dee03a41d386e101360c5c7e085930a72441420e831b265e0b9218dc5f517ed0c5e3709105166a12142c985430a72131c37686c708ea43d433e8f170422278c8af90ef1441026e074820f0dc247b427183a709f61bb426485d901360d5487490f505ff28b49ae42d981f206b44b3409b841e027404d84b8858f369c48883c511d10a96848847d135d0996478899b0aa6265a129c44b0bb2457a0f5c01303c906e638389a082af39647089159248100fe00981de805f35f4640906f16d5004e295815703723e8c5048195005e1c742ae817d08f6149c291803f05b22d9c15084c927460f1c7d484f30026119a02dc22900b506e6295815708f22cf20cac3a51f45055e0ab802f007e34ac2cf8c4f1792201c29883591a1d055e017862e827305a411440db85be1e44172405b90364332017c05b02ae00fc2cf8139080a100c06d8195005e32241aa8b7718ce06fc3b6883719fa37ec679402f832a04e420283d3007e00bc6098b6a805f065409c840307a6016c01f802f19123cf46de832913fd065606d84a7007e016c09c840307da10141e9852b1dc631146298bef18aa313418b87bb0fde451c59340db807e016c39c813907da14ac06d865b032a163c16c83bb08b906561e9820f08f211cc9c690af044a30ec47940db8a4600fc02d813903d6055c293852b04a6117424180da81e333dc77a8c4c81b7083c1f6909103d6163c6eb871f065a100c20281b901b60de432d40db9b9606541a2803709920a9406d80f084a7148c01f805b027207ac1e98255271907ae16c91148273016c295803f04ca1c7416c84a70cf611ec12984d522ce089448c89230956249202dc52700b60e6c20089b703d5016e163901d02ae149c295803f0b3e10041af8359063a00346e3805b05fe4e2409c8bd3103602b45e18ba517820dac26c803d024227ec502898903ae464c5d7862d09f217ac1924139863602b4686813918950c6e5e1813917490bfe5ca853116f6201c5c3405b82ae2ddc01f859f00b6232418d853105fe2e244038b7e8637055c5ca42ff97c22de45a58b8a80b7055c5bb859f00b6311c5e08d010432136494e405b807a016c6248bc304324ad202dc53100b62f144038c4a858f40740ab85270a5600fc2cf82ff180e0c6c16383ef063a117c22d8b77001e1c741d2841f05422e6c68e8d09073e016c689431b86be18c45cd42ff8a5600fc200845f08f6094c69942c7807e083c692840107be227a132c52b08bd07ae01f82d924f207ac1f7814e83d700fc6eb871f05b2055c293852b0a46083c16381eb044a30ec43d82ff03ae0a3c132845f08ba196c18d832d068a2ec400c42ffa2162622163c03f1bae1c44295878483d707ac1ac838083d700fc293852305b249e439c81eb0cb6053a0f5d1390f0e15243e785e682af00fc2958157058e083c6f582250e72149c191845f08ba0d341ba83ed06ce1b8401f82c7044a055c39c81eb03b2149c29187870a9203c43e782ff202d0dd68598da9211d0d3601f8dd70b8600142c58a82864700fc16c8798858f07640ed852b058e3e2489342c783b60b1c5468055086a14ac01f850f103626644778bf311d505860188f7902c203d2163c20f0562055c0ed84350a5600fc28782c7069a0c8c4208f9b11e50c8e1078322869b083c6f5803f0e7207640ed852b17fa30ec1a6817f0f462a944b4434d9876374c7a3800509a90b1e0ab803f17a6076c0ab8cd50a5600fc483871f058e375c1e9800527190c8e216890312464e44486419788660dd43ea41578a560f6429583a508be0f4c0ec81db1f12065c2d985bb02ae07ac01f832312d20a8a191c3a508be0f4c107837b1f120f2c20b838700aa43f4546916918ce3bd41e984810ea20a6617182912321065e1c381d903b6015421a852b007e083c287822905620e9422f845d1f121204241834d1d260b240cb83230532127c891429993320a0c6ef88b5053225621a6c50512d20d321ecc3a508b90c8e1d28229044a)) (q (ReplayFast.packedGroup 6 0x2146628fe1109a1dcc6f88bc4810b01fc207807f006a3d0a03fd38d007b312c0118d1900fe33d45b483d51a2e00f4011807f16d2346467a83d5155a345a03fc0231a323d1468f83d71a2e0d6468683651896010468d84d302ca2f145e98151091d01060118d190082345c04283d307aa01fa042cc4b1dea4b5467a404d80262a14026404180820fe4011808516d2263a042c3f914ad01fe52b8cf480830fe41ff8af51a1a2ab468e8c4b08e22f145e98086807b2bd46868d1d0a620ffc2308a970f761f1c1a080671789008e03f804117fe12ac5ff802307da312c01e83591a1a021468f85d90cce417468e8bc502b20de2042cc4b00822e5c00f8023075e2bf426e83290ed21dac3938729018a346c0f0864f1a06023404240c580460d646868c4b07da004c337836520161fd45e28bd31a3a00441e78086807b2ffc6258cf5007a44fc3b887c3031601ae0098214807b2ffc0628d1f271a01ac01e40c599ea0f9c9c6408da2ae3fec5308a4b0b9a172c3208fb50b0610b2035c041172e346c6258023208e1dc41f880110fc607fa01ecd1b1896134c0208b971a0600f400f8023075e2bf482384ad0ed21dac0d080e702361c9c394872506da023403580670ec501fe625807f006a33d48a08b4d0e6102160208b971a36312c823876b0e521da439384d300460ebc57e8d0305ea12b48328a611496207c1b6863b0c82161c2988535139901fe09d802380fe008c68f840b080e0c2c5ff402380fe008c625808508120ca45ff40858f3e01fa011c07f08021dc43e1807f07a601045cb8cf50046435a03fcd1700fe347c62584dd010a2ffc06287690ede1fbc41486b6818b02145ff8c4b00fe0ca468f408580822e5c62580851a36411c0428d1b00fe347c68b8041172e1da43b887c3018a217c67a40c5818a345c03f8d1f0cd2331486c82910cd233146258365228234746738f3b0d3e0f0c31c836508be08a423d8e510565021603f8d171a3e407467a83db131d01fe1f78041172e0dd40428d1700822e5c23f8bff07ba032c67a81c91b86346c5e28159169a312c5aa87690ee21cfc03f83591a19021604283ef97fe0ee67a2886a810b01045cb808506e90726331836b0c1203fe23d845e810b345c0428d1b07f60daa042cc4b09a605648c24041989601049c5804119ea0ee425c8bff07a60f9c68f866708b60ee462584b917fe00ac0ed8d1b008233d470787690e4e0f7468b81d5192e105c20f8e0d1a0501061dc81db1a36312c26984b917fe00ac0ea8c9709ee3fbc68f804107a6462c1ac8d1d17a603fc6864041877212e45ff8c4b1fde347c19487691b761c9c0ed8d1b09a600ac0ea8c9709ee02141f785b51a0601040e4825b096e18e49de845a810b0ee425c8bff18963fbc68f83290ede20a43b487ef03b6346c26980851a2d0ee64358b7110d63fbc68f8c4b09ba12e45ff802b19aa346c8d686450ede20a41dc8d1721660fbc2da84e905ea34741ac8bc517a6343404380ff08e22c3490a8cc4897300c425c8d1f0da633d425f83db0276345a25fcc4b0da64e2a25cc7e310d512de707876f10523f841dc8b6d1a2d05665e281591b86339a255c375172d119e27f83de86eb048466a430b99ea345c1ee938c83ff346c3e18cf521ba2e5a0c5cde91a3d044e27083de80a315d42b286b10d921af41858e3506c60d94240847b08ea15bc2bc80510d861a6c2338113147237bc42c8c3d0496466c0ff84b882271a6c36186c900a215e42b7847508f612041ae836506c60c2c2ba85650d621af471a84671dca044c48984ab096e165c330818b06ea12e62f98209092512de44e83c90be512ae374926f2146077a233c1670f2e3d748cb889d0f4620342f9430b8d924b447f5846680a31af4361805108f612041b186d91b35014610786bd0d621b0c18580510ced0c2e364830b241a119e36186bd08ce15942ba89ef090211ec22f8fa319b111be07c8b2317e9119e34d86c30d7a1ac43f384e106ca429c2b284c90b92136a232d17101f22fd221ccc7f233105ae2429286827b04f405b920b02d50f660da80f9093202dc60c43a98c1a4aec604439182164a921b0c413211d013602683d8869f130c25f83de83df465c0f7433f8e8a1f9a19cc7e707bd08d62298fbe843340d411a8c1083fb0ed40248033002e07f421c833906c2086219cc1fd076a10e45e18ba5012e413c0318bcd0a620d7c7328bc5053e0e441b48ba3067e00ac3ec8773249507f61af8017076a012401981fd06b6086602287dc83fb0ed404b904f00c602ac0ed81fd0752064c6288c4b053e0da41a38c49106637f20fec3b5012e399482781d50092454c03181db040e3ebc61d8bd3244a206c14f8369069e07f41c8917d0522304c0128339043213346178c49187e13dc2988767133e315219ccc531a26332c0648e0f0ed203143e38339048d10e604b904f06a60d1c14f8bc48327064c6f843a9876a02ac0ed8c53179a0bc41d4442d900a1b6a1bbc3771331107627081e487bf004c29643c780660dec1e3437d9f2e4842026c04d06f9028683883ef258901366e5804d022202821ecc4e523d63b4429643cb9eb60772067c0cf01f10f1e2728005002602843f442458f2a0912056c01301590eee6178c4d207a311a1dbc2eb05ce0ba44da439f8ac20642056c59124d21c5c056437989b2) (ReplayFast.packedGroup 6 0xc3408d931108fa0d9418dcc3512a90c36009830d0af21bca156c0130cca0c34156431985ae15c20c4c137031105861bd816085bb44b42b688ac85b33af433c422f90ae3d5c1174279871e3a740bb876484eb09d436882788587232c2119028857f2e8c5e783e7177d0ace698832318090ab6332811a81e74c6c07942998d322f6a144c0f906422fdc4428875057e21c20e4c387039109e621d831a80770e3c01d420d89b2083212cc7750fa100e63138038801f003c1a44033806618da0cdc5450991056e03e819b02b501ce0398f0084a338c40f2424f8b46273a11fc4e3099508de25e8b7c843b11ec2bd41f192fa221c4ca8ee1132d070e02092ee837f0e6401141899e260b0c79f8ec4825f185c35d411980824412078c1c5010502b615f807d043902a65e18bcb069a2f0201ad1c305b900c605f90df1285006e12c9360800f06241149141000d00461d6812e800f0624003813901f1001e056811901e2062411f82070022075c00987f526320f4c28780351b6200c400d800d2396001c18a8b6b0f7630fc3f783f9077631340548ff6800f4eac6d88c45172633f45758cff198606fc0e18007132e26642e887690df61a742bf863d139504660c480ad006a08fc103811903e203e41e991cb1ffe49420f8cc551a6633fc99c8bce8233062409c40ad81e200d454f8119044a07b405680f1045204e47e7412f913a008a08cc0f1023208a4112800f209a0acc32c813900220a6411f80f907f2179c5194119827203c41468119047e03c4056932f006a13b475e93c3006203e409783f9084e10aa097c27d01c604ba08cd141045102b62428e1d01e208fc1148225001a003c01a8031023207c43878c8d015a1964007889b0b3611d483b40ad806a08fc3878225001a003c01880f1045204640f88c8d015a093c2cd823708f612041b382d90759093e32c889a823308a4168870f044a08ec82691f3056604640f0423f8312363c114418984f203c6078803103ba00f4008800f0f22094498c81cb051103c601881e503ba14040f5803d044a08a400780f10dda1b842a190930b3a093c07c92df031214a419d874907e64b12078c03103ba00f4078823f03960ab401a8969174d0ab601881dd007a089411f81f103da03c40f281eb045214a463a9054847f03c401881e503ba140428781eb007a08a41588225001e00340e9904d0312238428e862b0ab244247df85050eee25f44cb83c5127d062601e8035241a2e9a078c03103ca0774280803d001e003407881d325be08fc1a740f1861e00f411482c91516350401881e503ba07140f5822503ce081c0e581f11c2a03c40c48b3d0eee0ab466c41898a3a1c6c294839481e303e41e98501038a00d41b583f301e21ddc15186c10b9e0ab431c818886173a1491d42f5a45e490a01ec363006207ac01e80bf0f4a1dda159c5430a8e1bba14ec5311bed0a6698c8289898e1f3a13cc035153d09ce05f808104f109ae2279328847f1c6c1448e2d145e0a7448442038562080a0d0c3e319b103561a28384814b1c3c5cf8496811b365410b8e5480c30d9c0288486804b00940d08405003600940d08061013a40c407480e3011a415c36780a521be45ec49380d5085e09f409740a5803600940d0806101d2104433b406180c23c641c1808d0dda1b842c9859703b61d22030c0a500c108ce25e84c50c4e2cc210bc52509510686012801b0342027410ac0f9035a20b20d0c025003644f2079c71701e500960d08bef004a2e920ffcc7f05ca00520e4c82f053d068601580271745062e50c8a1513fa46d44504165802a47ba073c1a701cd05668b9821b064245c450588d70dfa284209dce5908ba3362092d1710659039e38085a925b50316020816e81830d9454f40419f7201044cc80c501822c0413e8995050e4812062c2d507150306020849b16022b541c582c905aa09544cd88bb05de25ba05dc3870181010602088f080df4d8c47a4041818a011410381b3051a0104011881b15a202fc060917b060624a403787a300be12bc23e83d9224e14242108e56808306cc10380c50082039c143850f03c208cc05d40e7851a0a1c0628045040e06cc0ea80b7074e206c11f890f01ce04947d5845d08be108c20b83d309060d7c63384811dea0a62092c28d1679039e1d3804504e6370c40d4041818a011402081db1f5d010614680c5008a02f4020830301ce3eba020c20f1c96010408dc7f51d45039e107808110fa182a062d2d9051a30ec01181b301820824103820f0c7e11e423d92bd1e19010610b8cea802b03140658015008211e414f40c5808211e400a800506ca0314065c35f004503161c385c1113902361bf8d61070500561af804106320052026c4d90a2d00561ac803306ca01045b98c0f08262fdc20683f5103608a4026927b0b8200547488060802b309c3e68015126d0136019804c810f2cdc41a408594ee0dfc2ec85db04d501fe73b8c1a808300cc7ef90cb06be49ec2e0881b04522482011c03d17fe008c68c83cd00fe010468f8fe310d501fe0208d1f081a21aa020c0231a32010403f81db1a36190c01e8bff1896266426e80231a320f9414583290ede16644148d171fc22db203fc03d17fe008c68c812519a9010601e8bff00460f3468c403d80fe0d94020803d1896346c26980231a3234741dc8d1f0c86)))) (q (q (q (ReplayFast.packedGroup 6 0x1b610d894080c300242b783630012004c107859f06ca01841728c7f19c233ac5de8029110e322c05240618012018404d874c80c300241338365002616345f2871d10721d3c24d820f0b3e153409f828d050e39440db80fb0b3e004c13392a9093604fc257828d1ca21de40db82870e9e2f9410780831bd60dec938832508aa01b4456844d257a3c34030406d828641ac0368b4e81f71ffc0a180fa827f008c63f82e519c233ac5de802909a2322c1cb80a5992207549ca402f93ce0052004c009005e1ddc0b7400986c6011401780a5097600241ad8b41017e017c18e81d500ba45ec36c8041004602ec14f817f1d2219843708159027d029601180a511e10566376827b0c26093457d40a5a1be011401780bf053e3b244dc804104120b9401a90e50aea1acc3098edf04922bec052828e805f00bc23d83a708fa0d941ae80092502010402283a1017e07548788c7f1a9232aa017c1b108f605c41b2800908f205641468287005e08748df92bd034203e48078dab05963c3447841a188fa086c604415988f6002423c847108fa1e941728c7f02b22fda0cdc4c503a208da0c8cff91a0900be23d856f051a447401740fb81f626620bdc90d124a3bfc48e4175919e237c77f88da82df0d8c011415d91ce247c43d8925012206947128bac829716c40114125912e270a08ac69b0751044e272846681a31c3c26b9202814702f48748b35012e28ea042c38d1ba900c61b18030807b3e8c3664031805e38640c080d0805f0d8c70c802f004601043bb402f86ca00bc20e803d00621c7c08a406180de049201ec71b006338ac0bf9105083a38640308031007a14e42b0853f1d863acc60881dc80c3107403085730229018618481eb0d7e079201ece2b02fe441420e8e19006214f429c856100c100c6042803702e900be017805106c612bc1ae8031254e1c6c715817f073e15ec01e80619b96004201ed0091ced00c6017805106c600c4940930b0226028a018c1810ac22a342b590fd0e3e3904171814b1c563a844e9817d049616e2017c36306ba00f402880310aee159c2b98061005e2ab401b808524663a640ae878f0d56087c2a581de82bb081c257902b1cb24c3c44e8f92810b1c6c16c402f86c60d7401e8051006215dc2b38573040e12bc0ba8777167a00ba018c207095e3ee402291050db2437c8bd8b4103661fe402f80310dbe077c05d83c12586487c017403d80c20d8c2578085082205742b985670aee2a7c01e816f02f63ee488290df22f606cc3fc86df104e02ec8459241075505ee1b1808502ba15cc54f84830822159c2bb816f007a3daa0b7c17524b605ba0bac71b072905be05f84af0cee008c5ee8f9082bb0214241848106c60d740ae80411eda05ec7b4817502de0e04940828703c20944281417b83022edc37a853b0dde0d3a0bac4af002205be25780d18e3e03420aec085082212041fc806106c612bc1ae816f254e1c6c8388d95265219dc33a8039251614a431289611aa22d8c0ae416f82de0604497416f895e05bc107871f0b8a008c5ee858f1f1905be940816f008a441405f90df22f63a940d980310dbe1bdc0ef9235225105be2578011261e03740ef408586c612bc042406186c612bc1e98061010b03e40b48e8f0e363e8c6b9924280c30f4c1b184af06ba018436480850ae6159c2bb8a9f05aa121c0b786d50e3605ec1ca8aad14f628b20b7c6c907a612bc3068865034211a40b7830502ea02ec3bb4175888e41ba0b7c999095e441419c87770c8d021603086c907a60d8c257835d02de02142b081910ad643f438f84871c562ed40bd8a40810b05bc03086c906c612bc1ae857b010a4a9c38d8e2b02fe2ed400884e707a1021636483d3010905be03086c906c605bc2bd828d0f062ed20b7c303095e0604068c5c50137026c011406187a60d8c257835d00c20344146816f0ade15ac7938f2902f62ed4520848682df0f4c6548bb481a301841e98051242e2a34042ca65176901861e98363095e0d742b985790aee2a7c0b78d41242e0c1c03088dd1f4605ec44e8a4120dd00de15684e300260c3408d85250ca21974331883911fe2f44102819b14662e0434485d70bb200dc1b181d900260cf42928273010a0344715817d02fe371411c81750b5e0d7498740d183b23f7c009833d040e149416f80d1055e1a5c2d7818500c21fb417a40859a820ac400981f0806f004c27182ad061a046c33186510cba23fc102819b0a4a20e45c081dd17a20cf42a58a330bb210ac1b185d704e60b4c103836506ba05a401b8085245e227499e42d3867a0b4c16f8e2b02f60d7417f42d38d2e4d72139c30f08fa157416f817b055d066e00984e3061a046c328865d1072149407480bf04e60e740cd420580260c3408d86510cba20e42928689040a03a404080be84433e1410ccfeb19990816191801300220ab4009830d02361974328883909c623fc5e885250d12198c5c093110b36088410c8fdf1bd60814169831a8433004c186811b0cba149432888390d12166c15684e317a228cc2eb866317024c440ee821905560b4c0c2917714fa0034865831a84330ab400984e3061a046c328865d11fe20e45e8821902ea08841b1837c82eb05d41e54219946617642eb865d0a4a1a2433184e30896211c6f793a30b3608640c281dd0556489c11043238026) (ReplayFast.packedGroup 6 0x25ac341896280ff012c02d8063016e005c00780e9263608f433b8fb9070e01540808073027a0ac403f898501334adc775407f809604047dc805b070e01547f58ef880ef25ac0d1898a80e7047c10782df13ce089c2a6849120fe1a0c77c896b04fe262a031c0b7002e003c074931b047a320c89682af11963cc40ef405b802e003c074804b2636320c7dc8a2f1c3e1c6402d8063197601c6158809880c70aec04c405b8096016c074800f1906005c89682af119609b40ef405b80964ddc00780e919064c6c05c80b71382184c70f8017044a02dc00b804b1f720d5c16f404b874e26541d3805b00c6012c906813b06a20e741c380551df23ad408088cb225a0ad498e8d5a80c70e9c025805b241a422466c405b873a012c1d3805b070e02e418382c91332003c0748bdd08ba4c748c38e6080b7012c00b805b1af24bbc1ce83a7001e0e1c074820f00c62f7422e807112a6280c511911b1cf6204403989c480e30e9c00780e900960e7402d92ef00c62f7422e81190df2005c6bc838700e2247c4a88241144e4ba42a98b210d4a1e2a038c39d0096005c02d8d79252e0e9c00780e925de018c5ee845d070e01c44738917071239ec408890300e738cc9728f8880e3003c0258017070e4ba40d28eaf1b4e15343228b5280c7083c4918a29140a28942ea8a2a80b7005c1d3804b241a0e1c974924680970e9c00b838704fa002402082251876491a00cc0090449005e1af804501560d5400b801919e6019c63381928033005c074804500960064697818d18a1006602280170096006402d8029001e03a426783150f7a1ca43e287730e820d5405580631c1e314a031c029031a313c62483110c8616dc839405b801e018a00cc017001e011402580b9016e017c1ce805b0032018e699818d18a9016e63d812a803303a4007805b07da005c0148045099e012c18a87bd0e521f0441480191b2218e42ad81911a450066074800f00b60fb42028045002e00a4267804b062a1eec3f78727003218e489384171dea018c0ea936d188d018e0318b270d1e2fd2031cd230c8a335a00cc0e9017202dc02f805d001e016c1f68045002e00a4267804b062a1f044148999089e1b8c00c80d7198d016e4c7804b816e017c00783d30096016c10a8c0080b702dc05c80d9058601c4309404b87a602dc02f800f042a2ed200bc017177e0f4c007805f016e02e415f8bcf01fa058c1f083db17920b0c5e34017808a4eac6338ef51749003e02d8129001e1834241801706c6017c07481df00820a3c17282df028a012a02dc129001e183424180171d320d8c02f80b70172018c02d82e480c704a4007860d08060d8c1d383f71d320e740ea91050dbe453472c8fab06be490a02dc2df028a4d0c8968ca0809744b46d988ca802f017c094800f0c1a104405c805d10b603142018c35001e0e9c1b1835f00b60a62007c36302523ee403184350cbe194c0398a7b166a40a4253800f027a4d742358e1b0716206c510400f80c6129c039902902522cd402f80b7017229ec07486670ca6197c7dc805d041e0e740c288d1002e003c6f38def03be428c0e988491006012c0fc82e080e7100c031cfb900c63fac1c383a72605018e02f80b7017201cc416812914f6018c31c835f00ba03a414589c114d2184c48a81171dc60cd49178d4e80e70e9c1e980631f720d8c094807f0676120c039861303ee309463f881b02c901ce03980771f7202dc05c89c11fd501fe03b8111073a3ee4074908b00fe3faa088c1110a160fdc34a411181d201cc0ef407780e60f4c1b1835f054501ce241812906be083c031827d03aa03a42ca807313220ac4103805f00ba242c70588cb06c63ee42f48387028a36d42398183248501ce7dc8363090630949ab406380e604a40318b3500be02dc05c882d14f63ee4074811104fa3fac4e08a690c26003e1aa800f00ee4d72088c35f06c60e1c107935b18d230ec1d3926a80e7263c031c0730222184c314814906960cec277806307a618e41b1835f01d202ac61d81931d7e3d4c928419399fa31140c98bbe8293017c44583f7085d01ce241807280ff0a2c0e8807e80e70e9c2fe860507a63ee4094805d00be02dc05c80e903620a2c4e0862b1cee395430981b705be2c14896814920f2232c03983710a1a438a0dbc36302520d7c113821118fe43bc90341b1874e3ee41b1812906be0e1c10781b104fa31a41018c3b0f3906c67dc8129016e02e40748e5505ba063e16f81b0825304a430185fb15fe063a0d0c70f13a5063e05c80b7090a2174094860305b6070c363881b22e21b5c5fb41298902401416d8128830b0e7402e80b701720ccc0c288a68307234c20d818f221a213c0c187af10764c4c4d6402f85be00ba0c2c507074e0e74845818505e6012402f8147034106c64f382188343121c1fb8403085d05c60038ff082db00240f24159801208a208dc8b904fe22d201bc11b10fa00dc114414b8e1216142d6816d1b4d050e9178cd8827f19941a784e307be13ec11f8e9881f74b24357405180120142060c51b0e521e02052c1a90945018630e82830e250026004806108fa12140528483200a00f2052c00900c211f48444009801203041b185f10296083c030847d051a14140099301090a153423b909f16b24a1c77f8a06813714fc89c918d14250186004857300c1)) (q (ReplayFast.packedGroup 6 0x24678802319fa290c5df408d81c63b8c81d8c448103001c05f805f041e2d240da87b9228a1c6423d847d08e21e941e480db1cad01de007800705360a3c13d8b5b0ba61b7c0e4912723e1018e08181050e5d016e0208037861e06cc05d800e802b07b416781411e161cd49d4400f800e008a005c0bf000f018c02d80370c5213f41978363016e018c02d80370cb2195c32886290c56189400a820706be0e9c00780ab00ee001c6d5808117d2050c241835501ea031c0058cd28103018c01b862b01323faa03bc06300b600dc32c86570ca218a4315801501320d7c1d384151fd6050a01bc06300b61bb436f803701320d8c1d3800f0c16027c03b843508ba18d40ee896921ea21e40d6916280ef0d8c00780630dda00dc36f805b0c16027c1d38077027602dc03186df00b60d8c00780990dda00dc305809f00ee143c1d38387041e25a469f90f903de02344a6407786c6003c04c80630dda00dc36f805b0c16027c1d3863512d24e0a02dc0630dda1b9c04c800f13921bc200ac037016e02641b1800f00b60d8c03b800f0132028c04f808100c60e9c0f1825d0c6a0052051c0770102003c03180bd0cee18a41f690288103018c040862b1c2e196431480b7001e43d42ee8037013228cc5a3818f00c61bb436f848308ee2402040c3630132018c28780b7074e0e1c107808112d234fc4a690f90c6a02361c582250562079c1df8693029502061b18077001e027c06c4077801e026401b80630bba0fdc37686e726422722031c00f21ea4424031892725da00dc1d3820f090601dc37080810eb2477c30880bd1b3619e401e407780c60e9c00790f5013201dc21a80c500e243ca03bc07700c6003c23b8483016e4bb41b180370172125c0628e95067e18841ef80a3011902e6031800f21ea442403b80b7074e43a404b87f3006e026410787230cd602e4003884b02d2271c6ce822081730e9c04c807700c606b400790f52212249c09380b909060e1c87982b1091901de03183a7016e00dc04c8363041e01dc06b87230272018c0d6800f090643d48848927006e03f41d98a7b017a08ca07ec00f21ea018c1d390f30562120c04c83870172123206bc07700c602dc1b18497245a018c1d3800f08ee120c87a9109124e4bb401b820f0c421c0c971803c80ef018c0078477090643d48848927016e4bb401b820f203e01dc24b80c51d2a188438180bd0ce5031603180b706c604e203bc063001e120c81480b721d2025c87a91090fe64bb41b186dd00ee001c425816902e24794261819680ef018c1d3800f0906407c3369029086a43d48848927016e02641c38e95263a3fac9b54063870e0e9c04c8037186a265475b897c8017018c6998bcd1736349468485bd1a56019c00e800a80c7018c5e08b7b17922efc5dc8bc714da39a471b406380ce208c67f8cf919ee2e4c678801d12ad00de03180c5062e026401b800f00c604fc03b80c581ae0e9c062845f016e00dc06b806301320a3c07e81d106be083c9bd854318d103160838099006e035c14780b700c60084103835f074e03141e9860723962bec4e840c5813200dc06b828f0dda03f40e880c5016e018c09f8207074e003c10780ab1e820dcc0ab86e4820f026401b80d7051e031405b8063027e081c1d3800f041e02ac26385ff0bb20dcc4d9845f0dc903f601b8063027e003c0f040c5806e035c04c828f00c6008400780c481af0d5403180370caa17ec300831715f6018c242860301f20e1c1d38099006e09f406b8655062e199c2fd869b016e081c1b1835f001e11d44f18253245e2e1460e8c2b053a308206bc99510c62c8a062d2b1039644246f240778dce272201bc063006e180c0628076817302e42184037816e018c107803700ed02e6007910880c71204031838b016d018e05c809900c602dc4b4827d001e44242a082d1090a03e41af83a701ae18d422c8bb481af26f413b40638d6a02e413e809900c6387c7f540b9890a455404c8387090202e4431846e8173003c1b1809e816f45541c380b9016e09f443140b7816e12148aa80b901320e1c06b843501f9035e05b848522aa02e404c838701ae03f636b923c81af02dc1d38b3d0902035c91740d986c60d7c5d340d78e1e1a2c99480c58102085a05cc09912f902de107826511e202641d3820f073a4a144ca897d132e1bac4c64099801e026402081e481333ee4007809903ba0e7496191050dbe0d8c1af83a7221249048988268813304fc05e407f801221ba03bc00f03c901ce10789f5041e0a1451e406381024c6a02dd2ed2685012e3939112806b01947aa8dc0802f00240ef4015a41a04ea007c363002e089400a8435002e003c07480350cee00245b24035a6ce005600b8015001209ba00ac04b001e03a433b8fb900be02dc05c805b00c61a441d38073006a04f424c88cd17ee333467780151982416467040738096016c05b8017001e03a498d823d190606840258fb9023e016c03180b7002e003c074931b047a017402f838700aa083c03f8073028e232c08080991df21294897881510321d4c03b80c512da24f44ad86850916188c3f883551115031613f8959056e48f204cc9850bc2026203fc20f015627e44c2870b0c9901ce0258fb9023e016c03180b7002e003c074931b047a0e1c02a807f11960bcc16f89e700e6089c083854d12ca) (ReplayFast.packedGroup 6 0x3a4020899f000e077c1c5805f258614541d0920d1eb61094961805301f6113c9a7405f8036081c0748007241a18e40468ebf0e62034c6284041800e003c020829f20620084956920d0036267c01082071ac501064cf80210036081c6b18007013a2b44906801b000e3bb41d080e922f602745688021001e39dc0e48bb320ae0d1c1a28feb0e5a4bc4185807f0f9d00864cf801b001208940078207000e0084921802522ce0a7a012c007003600240ea80e9044a08a4020800f040e0e8402f8639004a00dc3988cfb20ea324a02fc179051e054c72c4021803600246e18228803702b44cf80210036010400480b718fe0b9440d93c68043001c011802108f60a7a010d0a708f6006c24280ad0082008432a86030dae177c07d8bf68043006c02f80ad004201040ea828f16b61174362405f803612140568021000e008c02f804103aa002413e80e900aa3f8c3f18fdd08f60f4c30188d3051e05e412d8d2b1a5232646648d21048a09c40968998815b001c00d80bd004602b405d847b008211f40ff40bd803600245b2801b03aa001c01181b5053e3dbc0bf80ad1e8e07f437440b7800e008c0d6847d017502b605680070036008c02e805f00820024074820f21be0d9c05b8c3b124202f40bf8097013a02ec425846d08f611f487282ab116209645d040bd841e006c0048c3b1242001c86f802300ba017c02080e9182a399414f8347109643945d082a7119902b6074801b0012075400380231dc600dc05680b7803600240038367004607543af91390f523dbc60a829e815b3b8c63081c1015a32cc1599250815b02b467e81cf1de902b63b688370ee21f0c2d28e43041a32b201bcc51185e314c62285a51915006e0038023015a0a7c04e803701d2001c1078e6500361bb4370931b2592164c2cb8e73067602f200dc0ad053e03a40e480b703be001c5d98347006e415c04e8e6501d2017c056820f0a16006c2ab8fe3017b2e649a740b7815a0a7c0038bb3068e00dc0e49057013a29fc732805f01d24d840ef8557090d02b601b8007036a451493a847d08f60c3c63f8e1d015900de05b830f241a02f4003820f08f600dc940857b017e43c466c91f108f22824238832a806f02dc187920d017a00dc07480070156459c6678cdb17764bac74f40bf817a083c05b847b250243c4022830f241a01740da80071c9a11e4238912706ba28e442840bd813a413c05bc0bd006e333c62080b70e6102f605e92ef241902f600780b9001e0a7c003920d21be45ec4938438817306cc05e4037806e02e205ec30f017502e690680e9001e083c1b280b926f2248205cd20d016f4ba40228bfc816318e492f403f93320a044ac4029841e004c1bd8099002e0154024927d1f860e1c014871721060e6c5978fcd194649642b4843521e2162c19d845713a600fc6f78b3926ca0572057cd0719f22f5469440298052083c00981df008e24ac00b8fc324fa01246f5809908a23a4c38f864b02fa37644e992fb0b16490496f82011876490c19b83a310a500fe4e9930d1bdd00a60098049005245d401f4029841e004c49580130b3e00a2056c5df05ca2fda054c7070d52359c048894e814f03e4036c60d00d9028e3428494813f16040f4409b80263a5a04cc013002e45e2024c0170b8100e600b82c68063005c1cd82c6802f05bc1c3801700620d748dd4031807200240c0816f070e2f9484180170b3e00c41878365005348340144031807200240c0816f070e2f948418573002e083c2a689bb11e63e34503803117ba2d6402485e901323dc472c813b054a34fc0c5843d11a90266107816f0ae600e40c08009070e2f948418f8d17ba17a44dd803100922d64503854d024a0a0435382fa807315cc00983650072002400b859f054a00a65dd8ccf0052026201cc56f02de002401c830f18fe083c2a684710146027c04d40a390e6226445588a3033a3bfa04dc30f18fe0b945de40398136004c0b78387002e15bc21a820f0a9a0d748dd88d511e6281c162803916b24bfc4d28e790f6a1ebc50088a50e8e1e24049807d016202a4056403982de0e1c00b835d2376004c2b780091d2605f489880f300723d948d9409f98fe02bc0ba807d02f5026e009816f070e2f92013cdbd037628dc0138be28093027c50340178026005c0048462802f026c00992a9073639040a784030136028c009820f002e15bc2c7839b1c8215cc28591e906f64aa40a785610ad61d347ad84250c9e012421a854d0bce120c1ae82e5163a0e0410480f7115d005e00980168147004c0b6409f858223ca04dc009014e423404f839b0135027e7ad80a281370024053908d030215cc0b3809b013e066c6f18def01be179405b84c90a7a284c0c38f1704ad02de004858f05421c440c08167013639044eb8a8d09ce0ddc7ce8b6e814f028c9619035014e0e6c1ae8a12813f02dc0518f5b013e0d7406e40b7a2ea028e004818103bd027e0c0850b2586163c21488d907360024841809f0e3a47a41de85d90079027e4c092c28133334466d8bd5199d00e61c3803908a6095201cc03910c24b5c83d858d0b160cea01cc0090cee39542fe88610e2e00e48f4408d813209f40f28639013233ec67884f5011a2fe413e81df008e3de467d863916c233c427a851b10621dcc6228bbf1be237b467e80451da502666678c4519f6))) (q (q (ReplayFast.packedGroup 6 0x400c13a89a8806702ac23d803280271b1c356887700261c3c18440138d5a1c3c24b86c700ba180475e8a2f0bf61f4c0fd80ad015e11ec24286c70c06021c356870f0b8e212443b8a2f0156004c66c8033888a2652009c603090a4adc0098387071e31c489740138066004c601405d815e1ab438784970c5218542e3884910ee28bc36180ab090a17a446683b7202a0bf423d8b19086e336408d805d0ac625e4384838f254a20440768c2b1852302c05485a112da0a4c35d40af890a180c07c40ad945e125c1fe81f51d7902ae301898e815335fc90c88150ff60fa41d8847512e90296222923d090a0bdc15a40a3857a028a050c3d30229020e04181cc813b29241c8409b839625fa046c38f13b24c9a00bc137155d001e00380170732010a00bc0230012023400b854d008a266c03a897d034e11c44c993c11dfd001e0b78017000d023618780428107010c004830e81030e3c97392a4809f21a40b980a48087005c03a816e8067263c22292b68027047c02d899516463f4424f8817152636dc09087de800b07640028f6f002613940ed8fdf000600cc041804f0086149404d84c70c4a17f411a808d06b60d4c912838301421f3c0408022811b00141af808c8137132457d80d4810701fc02182130105026617680910ec1025e15a8018800f001c948408d800e0d82045c00702c1021e00382888023001c0084083800e0f1a040c007092501fe003908e80ef001c0594075800e1dda039c007112901760038dce80b7001c190404f800e37aa026c007075901260038882808b001c4434041800e220201ec007111900e60038890806f001c4554031800e21ea017c00710fd00a60038888804f001c4494025800e21c2010c007111d000e00183b4803714c43dd87bf0f8e20dc1a08dd108c2434a007c01b001e1c4436383088037005c915800f027e006c00b84511de630ec40d82cd2381006e00b800f027e006c2428ef30b1a162c9bd91a101f245c407f8c028037003c09f80170cce1482007c0170026137c00784811501003e009804906be005c00983191306114477991c10e223f0c024869b1dc60d540078671176a006c24081948037005c2cf8cf91a56343c65885370aa9003e2538481001e117a005c0170042026c38e80130b820e1c005801b05ee483401288631449009600b802101361be4005801b05ee48341078887034e0c043d8879b004a022c0bb80931ba62d140e28261006226fa012c01b002e008404d86f900160bdc90681a706021ed43a380130b820e1c05a80551f610086107800b00360bdc9068021056200943d68e3300720e1c1cd83a51d6e22944a88a01144a02a42c4805501e1008600b82290041009617d82f9034e22a2010c01b05ee00840b5801b041e005c012821110f6069c00582f7241a248c53387ad1c66239c04880130b3e33ac62184d3177a37b43b587290a3243ac27882308043005c012821100360bdc36b8c430026006c17b86d719d6167c2698bbd1bda1dac01087291b9a009a012c01b05ee004c2cf80250dae33ac62184d3177a00846f88c17004f167c403402582a2006c17b8485250e310c00d82f7250e44e45de802106f23392010c01719d9006e010897d002601241d2802507a6009c009871f002e192c2c6858f1f8649f402484510016167c00d8029258629f402781571ed20d7c7719131015d00a6013820f00260124041837b26560d7c00980170c96012404192fb0b3e00a47d7925080533b8c01485e317aa3252014cee319260534622401b80260a1c00d402780261c7c00b864b08a23eec6d691c111e2005c61d40258016117c306803c8043002c009848500920e94240819501f2177c4a5400b8132003c00b82c7070e002c13e9302803700a40f2401981f2177c5fb400f851a002e01481ea800f002c001c01b00060024010801903aa0174007820701d2001c01383670ebe01d401783a10a2a3dbc1a1802526be121c3bf83d307da3b8c2d386c1248600dc0879250805f003c0038867053d009600d8003000e45ec86f80090032009c1b380750c261d7c0ea8207074214547b7834326be1f3c24380e1080a0094921402786b2006c0018009003207541c5805b000e3bb48bd800f041e009c23d83a108fa458423c802f01020c748ef8076804f006c0018009004e184c1c580072676075402e917b21be003c14f89b9013a19847b78bb30b261f3c11d80e107ea31f2013c01b000600640078007012e07cc0fe8c1506fa0a7a001c0210036081c07480ab004e0d9463080031776310439e835919a5000e0138365004e03a4010801b001e081c0018c5118aa314c32285a5010e37f41ac8c48800700840748c6103be006c1c582b100b6003c10380ab008201145e78d33000637c452185a50eda342c0268807106e4b0c31c86490a5e12cc1d084eb00e50116020802101d23184013801b001e081c0558645037a1db43b588370e5201145e6873d00bf0d6468940538a3e3492022c5a51ff9010601080e918c2009c00d820701562f2c39e83591a21009e00d82071ac603a401083310036003c10380ab275a010467d8c45177e19140138f7b13aa1db465684b5106e01148178cfc8083006c007820701d202ac75f8731062631445d287bd0c8a2bc43948c390962011498b40218036081c010899f1ac6008400d800f0172) (ReplayFast.packedGroup 6 0x3b7497c8003132a067c005800d259a204c3ab921717ea0ac400f82ef002500e60198999132a067c005800d259a204c3ab83d30002238c97c80391291000e13e803d001e000c023404b83ce088a023c97d006626644ca819f00160034966881d0f6e011c789827904fe015404d896a808f25f47898036800709f40078033133226540cf800b001a4b344098757006a3b7490b82b10006004a00dc04900b64b82009c01b12f5000e00180351dba26540068ea703ce1e9c4b7400f806626644ca819f0016003496688111016000400c870f001e004c23a9329008e4be416688f911ee1a1c47640478066266400c82b1132a067c005800d259a20743db8eb912f900f60198999132a067c005800d259a20743db800111c600f497c801912fa0ac475c403d805e00044718033133226540cf800b001a4b34409875707a62524967897d0073054498882c91fa24b8449d4033932a067c005800d259a20743db803312fa3ae41588039006a00f413e8639102e20fc4088e330086088c0f3894d0b0a4b74015822c806700e401a803d04fa2654221819f0016003496688111c660544545804b007e00cc4a4403f8b0a4c8c52f8f4f10ad00e601a803d04fa00e44ca819f001600349668813107600fc4be8a8b008d00fe01c800b006a00f40168041132a110c31c80430fca35fc01f82b10eb9012e5458033006d011e7af8edd12d6028c4ac403d806a00e44ae803d0e2a266c0a88032807b26542219350807300e413e803c807300e44ca819f223e266a01cc03500720b5c0ac8a8a807b003473d899480732654221897d05022a8a01ac00111e1003600680391332246c01a897c80730114006863908f60e1c4cd8471132600e44be84af08fa11e470e85df0142263a01cc47b13360bdc23e8c35260e039a01ac47d08f622ec4cd847908e2263c0c48992806718e41e980f90d3601b200fc0ed116d001e14681e28003000400f80068003000400f899b0aa6002a00fc481003e1b1c23d8032803f11ec01a8485003e12041af80f926f900d6007911c80670144000801908be3e8c91f401f88f6007a016c167000500ae287918680530a14220810904163ed484d8754803f0034011400b8016265a008c00b04c900360058074800b002c026400380160042000c00d18a6000400183d308123bd467e400398a600a45cd800d0002033c016400180522e6c695802b19fa00040018d08800334ac0158cfd001a014c695841900522e6c0158cfd000a34bc00f8d330c86314c178800d0066000200fcd2b0056007c67e402b805634cc6298029173600347f98d25266600ce045881a80570f8477a8c52805300cc1af86310089007e7a2800d801a00ac00f8d2f027e34cc67e8c07101e314a00fcc53001a2eac0148cfd180e32f43e287731736007c707400d8052314c01a82f11a5e00ac6038b9b003e048c6958e0f06be1da43b8876f0ed6008c39387ef0e6e1fac414872914b234240068d33080200d41788d2f180e00a45cd801f0d6e3494327841f193602c422d400d880e199c3f18089001a18c424d847b072618241b48332806b00ac6038029173604fc69981231a560ca43b48727019600ac337811303ae00e2015ccdd180e00a40908b9a8053301c0148d2b007a34bc01980031a1213d40158cdd006a314a015cc0718a600ac0ea8c9b005234ac01e8d2f0066000c6848e0f22ae012c3b4403d800a314c7738cfc805300a400280328053301c6978c530056412c01e835f005100f66038c53004600a4001807f1fde34cc19487690e4e011c01ccd091936430c02f40358056192481d403398a600b65718cfc805333f4603802d1bd234cc0358d2f17560c4a013c58501220bb40d4915b010229245ae8a5f011a204440e805700b238cc72788570a660194013806900421cea013c6a10e663dfc031877c8043024409a8133045d005e723881310761d5c40887a1103a0e3c37f82e91f960a5c09a815f0d0a1e9c03c86a30ba21cac04c8733011e00d2007c4350042009c21a800f00ea006424282b1008a22ec4ca801708ea264a013c8f1086a006416b802180e2006200bc07d002d006e0768e82803300640098009090a327c346828d0902025a00cc01300a20342009c0130d8e180c2428018802700cc2fd8601002639f472e8afb090a006c01288c5116622f41c6802108f6230a010c485004a1b1c0558a49013a22c405292f91171006e01985fb0c02004c73e8e5d15f615f437680ab0bd203b40cc801b004e00a401782ed012a11ec5a48039093e1c2440a88111eea20043fd880b063e0fa41d784750042471413a8101086600f200dc47b033202ac07680330bf618040098e7d1cba2bec5a4801b1362251c24f82ed0122204c40b87571b6e056c49092f9130e01dc05a8c590e1a055408e886c803718042fd801315f639f45a48199015603b401984850c0603e472e857d0d8e17a431c801b051a4be45fa804f133a251447d82b900fa25dc788805d0e85013e0cc80ed093e1c2413c881d009e047403e81550132238a00dcb49033203b434d801b0e1242747558279009e128403e8df7096a24ca00dc19901da26744a292210e42261458c82ed00ba1d0c3d687f7107a421405a924507d636640aa807921ee047400d87e080bb38cc3ed87fd1016393c57081e7063e421c15487d3135a)) (q (ReplayFast.packedGroup 5 0x3c240896a801f26540058e47000a20743db881310761d5c408822b035200d4384800d0026266497b897d1dba256434285ef002a22d4007815f1f961e9c30c861703d10056001848312bd004e4ca800b1c8e001440e87b7002622d48e9897d006a00542448958802726540058e47000a204c3ab81a9006a4b3c4be8edd2622256415892e101ca005a002c995001a00144be827f10c5001e003915c800b00d476e899500060034002801313321c6c97c93351f6e263c146817f16a209ac00d8623135623041778972803700d476e89950016391c40a879b000a004c4cc92f9266a4c441588003131e0a347db817f0e362d441358263003626ac46089730486005a00dc9950016391c40a879b000a00d476e801313324be499a93110562098c400843f021a266c45d80cd132a002c4b780179c8e204c3ab81a9002e03ac9704013801a45744ca400f8f421c240af8685052e3f2c41282bd0f4e17bc72985d1013d001600681c51ede001401140078c3a0bac72388131076205442a879b0ea6204438484490506097c7d3875b00c245442e880c900b2144c0e3877d0ef61d2c414879301de17e4123824f1f95000e00088f10006003c4be8007001a26540218f8b002600bc01b8eb705620adc3ae80488033010c1144013932a002c007897d1dc2010c158822880072654005800d001e25f40d592cd103a1edc003800311664bd4016811a801f020c00188ba800f002c001800d132a001c4be81ab10c63adc02292cd102238cc40e85851d562ba49918e4f003a030c14a811d0131001e01a800b001a001c4cc8995088612744088e330006010c00780251c9e079c01f822304fa0ac416b8131118d003e005800d000e26644ca8443093a2044719804305aa003c0258e4e801f06bc6a08aef034a09f41438037223e0102003c0030002001c01893350049001e0058585132a391c9918811212e0154719850f10ae0714003400380662664001801300320a34007401980062654005801b006600344cc801300020064158931080334c8c0cf92cd102e36dc01d807b107e1c247ed88111c66393c29980650b0a03b400c401b803e26540cf800b001a4b34409875702a20f4c00d8036803f00cc4cc80030026000400f803105924c4200fc291132a00cc001800b0b0a067c00692cd102e20fc6db88111c661c24727803b10ae3f6c9928e5b09ee1334060401980423a02009c995033e002c00692cd02a200044be8eb705620064039810b2001000e4ca819f00160034966881d0f6e000c0098e2112f9004e0018013000200cc4cc815107a60a34232401380662664146815107a600cc4cc803901f2) (ReplayFast.packedGroup 4 0x898f08f2000a000c001000600144be891b08f60f4c0534001800600144be891b08f60f4c3068001061e4a64004806f002234ca002c007000a2632003c00308f6002c3858045001a0bdc2c180070b5a21143db8012800f000c23d899b000e002c3858045001a0bdc0078013a7824a3a007c0930b061c2c0d382e70f6a1eb43d987470f5620fc042836f0b56015c27a85510a9e3d8428d867f10561aec393861f064d001e0228005131a024c0058583000e18e4385800d034e0b9c17b920d25ea359c84c89a324ce06e43d887b50f5a016402b85130a22153c40087ab1d9e019c0148ffb0f921a040978820800f000c23d899a800b00340df8003808a000c15880048007000c4be89951dc2002a002c0190069000e01a800305ae0012001c003000b001c4cd4003806a4be4001800b132a010c11181e71c9e1e3440c8b3d2549000e0038005006a252497c89990e2a000a003c005006a26540058709001a001c4cc933526220ac4164800f116624ec09a801701ca3a02007c00713320a3401a9335132a002c384800d001e16143c6884310ae00ac2d6400f801a265440c8f0f1175001e005800d132a446c4088e33000e112401f8005127d001e143800b001a2654224802700070014001800b001a26540038938800b00b4001800512be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27509 : (runProg 6 (evenMask 217) (s27509,get4 s27509 0) p27509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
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
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h70 h76 h82 h84 h88 h90 h100 h102 h110
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4381 u26 26) u36 36) u90 90) u100 100)
  have u81 := (R (R (R (R Z4382 u26 26) u36 36) u90 90) u100 100)
  have u33 := (R (R (R (R Z4383 u26 26) u36 36) u90 90) u100 100)
  have u97 := (R (R (R (R Z4384 u26 26) u36 36) u90 90) u100 100)
  have u12 := (R (R (R (R (R Z4969 u26 26) u36 36) u76 76) u90 90) u100 100)
  have good : Claims4 f s27509 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1072 u81 81),(R (R Z5764 u36 36) u100 100),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u110 Z2173 110),(R (R Z7089 u24 24) u88 88),(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3002⟩,⟨⟨(R Z269 u38 38),(R (R Z4813 u26 26) u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1401,(R Z6068 u70 70),Z1401,Z1401⟩,⟨(R u110 (R u102 Z2391 102) 110),(R Z7273 u82 82),(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,(R u63 Z3126 63)⟩,⟨⟨Z512,Z5341,Z512,Z512⟩,⟨(R Z1631 u24 24),(R (R Z6376 u24 24) u88 88),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2624 113),(R (R Z7531 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z745 79),(R (R Z5536 u26 26) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2027,(R Z6731 u82 82),Z2027,Z2027⟩,⟨(R u63 Z2811 63),Z7758,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R Z5782 u36 36) u100 100),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2218,Z7147,Z2218,Z2218⟩,(R u63 Z3031 63)⟩,⟨⟨(R u79 Z341 79),(R (R Z4862 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1482,Z6132,Z1482,Z1482⟩,⟨(R Z2477 u46 46),Z7336,(R Z2477 u46 46),(R Z2477 u46 46)⟩,(R Z3198 u46 46)⟩,⟨⟨(R u12 Z579 12),(R (R Z5379 u36 36) u100 100),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1782,Z6456,Z1782,Z1782⟩,⟨Z2678,(R (R Z7552 u24 24) u88 88),Z2678,Z2678⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R Z5567 u26 26) u90 90),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z2065,(R (R Z6884 u70 70) u82 82),Z2065,Z2065⟩,Z2860,Z3589⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1235,Z5872,Z1235,Z1235⟩,⟨(R u12 Z2252 12),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3082⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z5109 u26 26) u90 90),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1515,(R Z6196 u82 82),Z1515,Z1515⟩,⟨(R u113 Z2527 113),(R (R Z7490 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u110 Z3219 110)⟩,⟨⟨(R u79 Z647 79),(R (R Z5424 u26 26) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6551,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u113 Z2738 113),Z7646,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3380⟩,⟨⟨(R (R (R Z888 u17 17) u20 20) u26 26),(R (R Z5612 u36 36) u100 100),(R (R (R Z888 u17 17) u20 20) u26 26),(R (R (R Z888 u17 17) u20 20) u26 26)⟩,⟨Z2119,(R (R (R Z6950 u24 24) u70 70) u88 88),Z2119,Z2119⟩,(R Z2908 u88 88),Z3637⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3873,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1366,Z5998,Z1366,Z1366⟩,⟨Z2295,(R Z7237 u82 82),Z2295,Z2295⟩,Z3110⟩,⟨⟨Z455,Z5178,Z455,Z455⟩,⟨Z1550,(R (R Z6296 u24 24) u88 88),Z1550,Z1550⟩,⟨(R u113 Z2568 113),(R (R Z7512 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3250 127)⟩,⟨⟨Z703,(R (R Z5515 u26 26) u90 90),Z703,Z703⟩,⟨(R u102 Z1962 102),Z6632,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u102 Z2782 102),Z7676,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3463⟩,⟨⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R Z5713 u36 36) u100 100),(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,⟨Z2150,(R Z6996 u70 70),Z2150,Z2150⟩,(R u113 Z2955 113),Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1081,(R (R Z5768 u36 36) u100 100),Z1081,Z1081⟩,⟨Z2177,(R (R Z7094 u24 24) u88 88),Z2177,Z2177⟩,Z3012⟩,⟨⟨(R Z273 u38 38),(R (R Z4818 u26 26) u90 90),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1427,(R Z6084 u70 70),Z1427,Z1427⟩,⟨Z2401,(R Z7286 u82 82),Z2401,Z2401⟩,(R u127 Z3151 127)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z5352,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R Z1654 u88 88),(R (R Z6384 u24 24) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2635 113),(R (R Z7537 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z750 79),(R (R Z5540 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2038,(R Z6755 u82 82),Z2038,Z2038⟩,⟨(R u63 Z2826 63),Z7768,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3774,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R Z5786 u36 36) u100 100),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2229,Z7164,Z2229,Z2229⟩,(R u127 Z3050 127)⟩,⟨⟨Z349,(R (R Z4866 u36 36) u100 100),Z349,Z349⟩,⟨Z1495,Z6159,Z1495,Z1495⟩,⟨(R u110 Z2492 110),(R (R Z7399 u24 24) u88 88),(R u110 Z2492 110),(R u110 Z2492 110)⟩,(R Z3203 u46 46)⟩,⟨⟨(R u12 Z587 12),Z5399,(R u12 Z587 12),(R u12 Z587 12)⟩,⟨(R Z1791 u33 33),Z6472,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u84 Z2688 84),(R (R Z7558 u24 24) u88 88),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3320⟩,⟨⟨(R u15 Z767 15),(R (R Z5573 u26 26) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z2072 102),(R (R Z6906 u70 70) u82 82),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R Z2881 u24 24),Z3603⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3847,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1273,(R Z5955 u70 70),Z1273,Z1273⟩,⟨(R u12 Z2261 12),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3091⟩,⟨⟨(R u1 Z414 1),Z5121,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1528,(R Z6216 u82 82),Z1528,Z1528⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R (R Z7496 u24 24) u88 88),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,(R u110 Z3223 110)⟩,⟨⟨(R u79 Z658 79),(R (R Z5430 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1906 102),Z6564,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2745 113),Z7653,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3417⟩,⟨⟨(R (R Z941 u17 17) u20 20),Z5642,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R Z2130 u97 97),(R (R (R Z6954 u24 24) u70 70) u88 88),(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z2912,Z3644⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3880,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1371,Z6026,Z1371,Z1371⟩,⟨(R u110 Z2327 110),(R Z7247 u82 82),(R u110 Z2327 110),(R u110 Z2327 110)⟩,Z3114⟩,⟨⟨Z466,Z5323,Z466,Z466⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6360 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2573 113),(R (R Z7517 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u110 Z716 110),(R (R Z5519 u26 26) u90 90),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1977,Z6667,Z1977,Z1977⟩,⟨Z2790,Z7687,Z2790,Z2790⟩,Z3488⟩,⟨⟨(R Z1046 u17 17),Z5735,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z2159 u46 46),(R Z7022 u70 70),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z2965,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1085,(R (R Z5773 u36 36) u100 100),Z1085,Z1085⟩,⟨(R u110 Z2181 110),Z7118,(R u110 Z2181 110),(R u110 Z2181 110)⟩,(R Z3016 u90 90)⟩,⟨⟨(R u15 Z308 15),(R (R Z4822 u26 26) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1447,(R Z6104 u82 82),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7309 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z551 79),Z5369,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R Z6395 u24 24) u88 88),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨Z2652,(R (R Z7543 u24 24) u88 88),Z2652,Z2652⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z754 79),(R (R (R (R Z5545 u26 26) u36 36) u90 90) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z6795 u24 24) u88 88),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2841 127),Z7826,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1154 u24 24),Z5828,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2240,(R Z7176 u82 82),Z2240,Z2240⟩,(R u127 Z3061 127)⟩,⟨⟨(R Z374 u24 24),(R (R Z5078 u36 36) u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1500,(R (R (R Z6177 u24 24) u82 82) u88 88),Z1500,Z1500⟩,⟨(R u49 Z2509 49),(R (R Z7406 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u110 Z3211 110)⟩,⟨⟨Z618,Z5406,Z618,Z618⟩,⟨(R (R Z1813 u97 97) u100 100),Z6490,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u49 Z2706 49),(R (R Z7565 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3326⟩,⟨⟨(R u79 Z788 79),(R (R Z5581 u26 26) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2084,(R Z6920 u70 70),Z2084,Z2084⟩,Z2888,Z3616⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5968,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2274,(R (R (R Z7212 u24 24) u82 82) u88 88),Z2274,Z2274⟩,Z3099⟩,⟨⟨(R u65 Z437 65),Z5142,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1535,Z6248,Z1535,Z1535⟩,⟨(R u49 Z2544 49),(R (R Z7503 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3237 63)⟩,⟨⟨Z671,(R (R Z5469 u36 36) u100 100),Z671,Z671⟩,⟨(R Z1923 u97 97),Z6584,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2764,Z7662,Z2764,Z2764⟩,Z3433⟩,⟨⟨(R u84 Z952 84),Z5662,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2135 u97 97),(R Z6973 u70 70),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u49 Z2921 49),Z3651⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4754 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1387,(R (R Z6036 u70 70) u82 82),Z1387,Z1387⟩,⟨(R u110 (R u102 Z2376 102) 110),(R Z7255 u82 82),(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,Z3118⟩,⟨⟨Z492,(R (R (R (R Z5330 u26 26) u36 36) u90 90) u100 100),Z492,Z492⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6364 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2595 49),(R (R Z7522 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z731 15),(R (R Z5525 u26 26) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2004,Z6684,Z2004,Z2004⟩,⟨Z2794,Z7713,Z2794,Z2794⟩,Z3495⟩,⟨⟨Z1053,Z5741,Z1053,Z1053⟩,⟨Z2165,(R Z7046 u82 82),Z2165,Z2165⟩,Z2977,Z3703⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3762,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1095,(R (R Z5778 u36 36) u100 100),Z1095,Z1095⟩,⟨Z2191,Z7130,Z2191,Z2191⟩,(R u63 Z3023 63)⟩,⟨⟨(R u79 Z331 79),(R (R Z4849 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1471,Z6122,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7315 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3175⟩,⟨⟨(R Z562 u76 76),(R (R Z5375 u36 36) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u102 Z1755 102),(R (R Z6400 u24 24) u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z7547 u24 24) u88 88),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R (R (R Z5549 u26 26) u36 36) u90 90) u100 100),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u102 Z2058 102),(R (R Z6801 u24 24) u88 88),(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u127 Z2850 127),Z3572⟩⟩,⟨⟨⟨Z88,Z3817,Z88,Z88⟩,⟨(R Z1176 u88 88),Z5856,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2245,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2245,Z2245⟩,Z3071⟩,⟨⟨Z397,(R (R Z5104 u26 26) u90 90),Z397,Z397⟩,⟨Z1508,(R Z6184 u82 82),Z1508,Z1508⟩,⟨(R u49 Z2518 49),Z7429,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u110 Z3215 110)⟩,⟨⟨(R u15 Z630 15),(R (R Z5418 u26 26) u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1885,Z6539,Z1885,Z1885⟩,⟨(R u113 Z2727 113),Z7638,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3359⟩,⟨⟨(R Z810 u76 76),Z5593,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z2108 u33 33),(R (R (R Z6946 u24 24) u70 70) u88 88),(R Z2108 u33 33),(R Z2108 u33 33)⟩,Z2899,Z3620⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3863,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R Z1287 u81 81),Z5982,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2291 u76 76),(R Z7230 u82 82),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3106⟩,⟨⟨(R u65 Z447 65),(R (R Z5151 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1546,Z6276,Z1546,Z1546⟩,⟨(R u49 Z2548 49),(R (R Z7507 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u63 Z3244 63)⟩,⟨⟨Z688,(R (R Z5509 u26 26) u90 90),Z688,Z688⟩,⟨(R u110 (R u102 Z1955 102) 110),Z6604,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R Z2777 u38 38),Z7670,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3456⟩,⟨⟨(R u84 Z1006 84),(R (R Z5709 u36 36) u100 100),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2140,(R Z6981 u70 70),Z2140,Z2140⟩,(R u113 Z2946 113),Z3670⟩⟩,⟨⟨⟨Z249,Z4788,Z249,Z249⟩,⟨Z1392,(R Z6056 u70 70),Z1392,Z1392⟩,⟨(R u110 (R u102 Z2385 102) 110),(R Z7266 u82 82),(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,Z3122⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5335 u26 26) u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1627 u24 24),(R (R Z6371 u24 24) u88 88),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2610 49),(R (R Z7526 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3264⟩,⟨⟨(R u15 Z741 15),(R (R Z5529 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2016,(R (R Z6714 u70 70) u82 82),Z2016,Z2016⟩,⟨(R u102 Z2799 102),Z7726,(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3501⟩,⟨⟨Z1063,Z5751,Z1063,Z1063⟩,⟨(R u110 Z2169 110),(R (R Z7085 u24 24) u88 88),(R u110 Z2169 110),(R u110 Z2169 110)⟩,(R Z2990 u26 26),Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3721,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1074 u81 81),(R (R Z5765 u36 36) u100 100),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u110 Z2174 110),(R (R Z7090 u24 24) u88 88),(R u110 Z2174 110),(R u110 Z2174 110)⟩,Z3003⟩,⟨⟨(R Z270 u38 38),(R (R Z4814 u26 26) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u12 Z1404 12),(R Z6071 u70 70),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u110 (R u102 Z2392 102) 110),(R Z7276 u82 82),(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z5342 u36 36) u100 100),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1645,(R (R Z6378 u24 24) u88 88),Z1645,Z1645⟩,⟨(R u113 Z2632 113),(R (R Z7532 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z746 79),(R (R Z5537 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2028,(R (R Z6734 u24 24) u88 88),Z2028,Z2028⟩,⟨(R u63 Z2814 63),Z7762,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3769,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5783 u36 36) u100 100),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2219,Z7153,Z2219,Z2219⟩,(R u63 Z3037 63)⟩,⟨⟨(R u79 Z343 79),(R (R Z4863 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1490,Z6136,Z1490,Z1490⟩,⟨(R Z2478 u46 46),Z7341,(R Z2478 u46 46),(R Z2478 u46 46)⟩,(R Z3200 u46 46)⟩,⟨⟨(R u12 Z580 12),(R (R Z5380 u36 36) u100 100),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6460,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u84 Z2680 84),(R (R Z7554 u24 24) u88 88),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3316⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R Z5568 u26 26) u90 90),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z2066,(R (R (R Z6887 u24 24) u70 70) u88 88),Z2066,Z2066⟩,Z2870,Z3591⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3831,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1247,Z5890,Z1247,Z1247⟩,⟨Z2254,(R (R (R Z7204 u24 24) u82 82) u88 88),Z2254,Z2254⟩,Z3085⟩,⟨⟨(R Z404 u88 88),(R (R Z5111 u26 26) u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1516,(R Z6200 u82 82),Z1516,Z1516⟩,⟨(R u113 Z2530 113),(R (R Z7491 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u110 Z3220 110)⟩,⟨⟨(R u79 Z648 79),(R (R Z5426 u26 26) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1899 102),Z6552,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2739 113),Z7647,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3392⟩,⟨⟨(R (R Z889 u17 17) u26 26),(R (R Z5613 u36 36) u100 100),(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,⟨Z2121,(R (R (R Z6951 u24 24) u70 70) u88 88),Z2121,Z2121⟩,(R Z2909 u88 88),Z3639⟩⟩,⟨⟨⟨Z194,Z3874,Z194,Z194⟩,⟨Z1367,Z6002,Z1367,Z1367⟩,⟨Z2312,(R Z7241 u82 82),Z2312,Z2312⟩,Z3111⟩,⟨⟨Z459,(R (R Z5313 u26 26) u90 90),Z459,Z459⟩,⟨(R Z1551 u90 90),Z6344,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2569 113),(R (R Z7513 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u110 Z704 110),(R (R Z5516 u26 26) u90 90),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u110 (R u102 Z1964 102) 110),Z6636,(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨Z2783,Z7677,Z2783,Z2783⟩,Z3464⟩,⟨⟨(R (R u84 Z1021 84) u88 88),(R (R Z5714 u36 36) u100 100),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2151,(R Z6998 u70 70),Z2151,Z2151⟩,(R u113 Z2956 113),Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3733,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1082,(R (R Z5769 u36 36) u100 100),Z1082,Z1082⟩,⟨Z2178,Z7102,Z2178,Z2178⟩,(R Z3013 u90 90)⟩,⟨⟨Z300,(R (R Z4819 u26 26) u90 90),Z300,Z300⟩,⟨(R u84 Z1429 84),(R Z6091 u70 70),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7291 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u15 Z524 15),Z5362,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1655,(R (R Z6390 u24 24) u88 88),Z1655,Z1655⟩,⟨(R u113 Z2636 113),(R (R Z7538 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z751 79),(R (R Z5541 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2039,(R Z6757 u82 82),Z2039,Z2039⟩,⟨(R u127 Z2834 127),Z7777,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1129,(R (R Z5788 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2236,Z7165,Z2236,Z2236⟩,(R u127 Z3051 127)⟩,⟨⟨Z353,(R (R Z4867 u36 36) u100 100),Z353,Z353⟩,⟨Z1496,Z6163,Z1496,Z1496⟩,⟨(R u110 Z2494 110),(R (R Z7400 u24 24) u88 88),(R u110 Z2494 110),(R u110 Z2494 110)⟩,Z3208⟩,⟨⟨(R u12 Z588 12),Z5401,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨Z1808,Z6474,Z1808,Z1808⟩,⟨(R u84 Z2691 84),(R (R Z7559 u24 24) u88 88),(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3323⟩,⟨⟨(R u15 Z768 15),(R (R Z5576 u26 26) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2076,(R (R Z6907 u70 70) u82 82),Z2076,Z2076⟩,(R Z2883 u24 24),Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3848,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1274,Z5958,Z1274,Z1274⟩,⟨(R Z2263 u36 36),(R (R (R Z7208 u24 24) u82 82) u88 88),(R Z2263 u36 36),(R Z2263 u36 36)⟩,Z3093⟩,⟨⟨(R u1 Z415 1),Z5126,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1529,(R Z6223 u82 82),Z1529,Z1529⟩,⟨Z2541,(R (R Z7499 u24 24) u88 88),Z2541,Z2541⟩,Z3225⟩,⟨⟨(R u79 Z659 79),Z5435,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1907 102),Z6568,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2750,Z7658,Z2750,Z2750⟩,Z3418⟩,⟨⟨(R u84 Z948 84),Z5651,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2131 u97 97),(R (R (R Z6956 u24 24) u70 70) u88 88),(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R u49 Z2914 49),Z3645⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3881,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1376,(R Z6031 u70 70),Z1376,Z1376⟩,⟨(R u110 Z2328 110),(R Z7251 u82 82),(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3115⟩,⟨⟨(R u12 Z470 12),(R (R Z5327 u26 26) u90 90),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6361 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2575 113),(R (R Z7519 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z718 u70 70),(R (R Z5520 u26 26) u90 90),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1978,Z6670,Z1978,Z1978⟩,⟨(R u102 Z2791 102),Z7690,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3489⟩,⟨⟨(R Z1048 u17 17),Z5738,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z2162 u46 46),(R Z7026 u70 70),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z2968,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1086,(R (R Z5774 u36 36) u100 100),Z1086,Z1086⟩,⟨Z2182,Z7121,Z2182,Z2182⟩,(R Z3017 u90 90)⟩,⟨⟨(R u15 Z309 15),(R (R Z4823 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1454,Z6108,Z1454,Z1454⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7310 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z555 79),Z5371,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R Z6396 u24 24) u88 88),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨Z2658,(R (R Z7544 u24 24) u88 88),Z2658,Z2658⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z755 79),(R (R (R (R Z5546 u26 26) u36 36) u90 90) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z6796 u24 24) u88 88),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2846 127),Z7831,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3810,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1167,Z5839,Z1167,Z1167⟩,⟨Z2241,(R Z7180 u82 82),Z2241,Z2241⟩,(R u127 Z3062 127)⟩,⟨⟨(R Z377 u24 24),(R (R Z5088 u26 26) u90 90),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1502,(R (R (R Z6178 u24 24) u82 82) u88 88),Z1502,Z1502⟩,⟨(R u49 Z2510 49),(R (R Z7408 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3212⟩,⟨⟨(R u15 Z619 15),Z5409,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6492,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u49 Z2707 49),(R (R Z7566 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3327⟩,⟨⟨(R u79 Z792 79),(R (R Z5583 u26 26) u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2095,(R (R (R Z6932 u24 24) u70 70) u88 88),Z2095,Z2095⟩,Z2891,Z3617⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5974 u24 24) u88 88),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2280,(R (R (R Z7213 u24 24) u82 82) u88 88),Z2280,Z2280⟩,Z3100⟩,⟨⟨(R u65 Z440 65),Z5144,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1536,Z6256,Z1536,Z1536⟩,⟨(R u49 Z2545 49),(R (R Z7504 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u63 Z3239 63)⟩,⟨⟨Z676,(R (R Z5470 u36 36) u100 100),Z676,Z676⟩,⟨(R u102 Z1951 102),Z6595,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2768,Z7666,Z2768,Z2768⟩,Z3434⟩,⟨⟨(R Z969 u81 81),(R (R Z5668 u36 36) u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2136,(R Z6975 u70 70),Z2136,Z2136⟩,(R u49 Z2932 49),Z3661⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4758 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1388,(R Z6040 u70 70),Z1388,Z1388⟩,⟨(R u110 (R u102 Z2379 102) 110),(R Z7256 u82 82),(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,Z3119⟩,⟨⟨Z503,(R (R Z5332 u26 26) u90 90),Z503,Z503⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6366 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2596 49),(R (R Z7523 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z732 15),(R (R Z5526 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2009,Z6686,Z2009,Z2009⟩,⟨(R u102 Z2795 102),Z7717,(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3496⟩,⟨⟨Z1057,Z5744,Z1057,Z1057⟩,⟨Z2166,(R (R Z7068 u24 24) u88 88),Z2166,Z2166⟩,Z2986,Z3704⟩⟩⟩,⟨⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨Z1096,(R (R Z5779 u36 36) u100 100),Z1096,Z1096⟩,⟨Z2212,Z7131,Z2212,Z2212⟩,(R u63 Z3024 63)⟩,⟨⟨(R u79 Z334 79),Z4855,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1478,Z6124,Z1478,Z1478⟩,⟨Z2454,(R (R Z7318 u24 24) u88 88),Z2454,Z2454⟩,Z3177⟩,⟨⟨(R u12 Z567 12),(R (R Z5376 u36 36) u100 100),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u102 Z1756 102),Z6412,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z7549 u24 24) u88 88),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z760 15),(R (R (R (R Z5550 u26 26) u36 36) u90 90) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z2059 102),(R (R Z6804 u24 24) u88 88),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u127 Z2852 127),Z3575⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1177 u88 88),Z5858,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u12 Z2246 12),(R Z7191 u82 82),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3073⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R (R (R Z5105 u26 26) u36 36) u90 90) u100 100),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1509,(R Z6186 u82 82),Z1509,Z1509⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z7442,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3216⟩,⟨⟨(R u15 Z634 15),(R (R Z5419 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1892 u33 33) u38 38),Z6540,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u113 Z2731 113),Z7640,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3372⟩,⟨⟨(R (R (R Z885 u17 17) u20 20) u26 26),(R (R Z5598 u36 36) u100 100),(R (R (R Z885 u17 17) u20 20) u26 26),(R (R (R Z885 u17 17) u20 20) u26 26)⟩,⟨Z2110,(R (R (R Z6947 u24 24) u70 70) u88 88),Z2110,Z2110⟩,Z2902,Z3632⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3864,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1341,Z5984,Z1341,Z1341⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z7231 u82 82),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3107⟩,⟨⟨(R u65 Z449 65),(R (R Z5152 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1547 u90 90),Z6288,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2549 49),(R (R Z7509 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z693 u46 46),(R (R Z5510 u26 26) u90 90),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u102 Z1956 102),Z6611,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2778 u38 38),Z7671,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3458⟩,⟨⟨(R u84 Z1016 84),(R (R Z5710 u36 36) u100 100),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2144,(R Z6987 u70 70),Z2144,Z2144⟩,(R u113 Z2947 113),Z3680⟩⟩,⟨⟨⟨Z258,(R (R Z4789 u36 36) u100 100),Z258,Z258⟩,⟨Z1393,(R Z6063 u70 70),Z1393,Z1393⟩,⟨(R u110 (R u102 Z2388 102) 110),(R Z7267 u82 82),(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,Z3123⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5336 u26 26) u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1628 u24 24),(R (R Z6372 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2621 113),(R (R Z7528 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z742 79),(R (R Z5531 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2022,(R (R (R Z6717 u24 24) u70 70) u88 88),Z2022,Z2022⟩,⟨Z2801,Z7731,Z2801,Z2801⟩,Z3503⟩,⟨⟨Z1064,(R (R Z5761 u36 36) u100 100),Z1064,Z1064⟩,⟨Z2170,(R (R Z7086 u24 24) u88 88),Z2170,Z2170⟩,Z2992,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1075 u81 81),(R (R Z5766 u36 36) u100 100),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u110 Z2175 110),(R (R Z7092 u24 24) u88 88),(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3005⟩,⟨⟨(R Z271 u38 38),(R (R Z4815 u26 26) u90 90),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u12 Z1413 12),(R Z6079 u70 70),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u110 (R u102 Z2394 102) 110),(R Z7278 u82 82),(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z5348,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1648,(R (R Z6380 u24 24) u88 88),Z1648,Z1648⟩,⟨(R u113 Z2633 113),(R (R Z7533 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z747 79),(R (R Z5538 u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2029,Z6743,Z2029,Z2029⟩,⟨(R u63 Z2815 63),Z7766,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3771,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R Z5784 u36 36) u100 100),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2223,Z7158,Z2223,Z2223⟩,(R u127 Z3045 127)⟩,⟨⟨(R u79 Z344 79),(R (R Z4864 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1492,Z6144,Z1492,Z1492⟩,⟨Z2479,Z7357,Z2479,Z2479⟩,(R Z3201 u46 46)⟩,⟨⟨(R u12 Z581 12),(R (R Z5381 u36 36) u100 100),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6464,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u84 Z2682 84),(R (R Z7555 u24 24) u88 88),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3317⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z5569 u26 26) u90 90),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u102 Z2070 102),(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z2871,Z3595⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3832,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1259 u17 17) u26 26),Z5918,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u12 Z2255 12),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3086⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R Z5112 u26 26) u90 90),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1520,(R Z6203 u82 82),Z1520,Z1520⟩,⟨(R u113 Z2531 113),(R (R Z7494 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3221⟩,⟨⟨(R u79 Z656 79),(R (R Z5427 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1900 102),Z6559,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2743 113),Z7651,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3395⟩,⟨⟨Z917,(R (R Z5614 u36 36) u100 100),Z917,Z917⟩,⟨Z2122,(R (R (R Z6952 u24 24) u70 70) u88 88),Z2122,Z2122⟩,(R Z2910 u88 88),Z3641⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3875,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1369,Z6010,Z1369,Z1369⟩,⟨(R Z2318 u46 46),(R Z7243 u82 82),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3112⟩,⟨⟨(R u12 Z460 12),Z5314,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R Z1552 u90 90),(R (R Z6350 u24 24) u88 88),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2570 113),(R (R Z7514 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u110 Z707 110),(R (R Z5517 u26 26) u90 90),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u110 (R u102 Z1967 102) 110),Z6648,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u102 Z2787 102),Z7680,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3465⟩,⟨⟨(R (R u84 (R Z1022 u82 82) 84) u88 88),(R (R Z5715 u36 36) u100 100),(R (R u84 (R Z1022 u82 82) 84) u88 88),(R (R u84 (R Z1022 u82 82) 84) u88 88)⟩,⟨Z2152,(R Z6999 u70 70),Z2152,Z2152⟩,(R u113 Z2958 113),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1083,(R (R Z5770 u36 36) u100 100),Z1083,Z1083⟩,⟨(R u110 Z2179 110),Z7108,(R u110 Z2179 110),(R u110 Z2179 110)⟩,(R Z3014 u90 90)⟩,⟨⟨(R u15 Z302 15),(R (R Z4820 u26 26) u90 90),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u84 Z1438 84),(R Z6095 u70 70),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7292 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u15 Z531 15),(R (R Z5363 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1656 u88 88),(R (R Z6392 u24 24) u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2645,(R (R Z7539 u24 24) u88 88),Z2645,Z2645⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z752 79),(R (R (R (R Z5543 u26 26) u36 36) u90 90) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2040,(R Z6759 u82 82),Z2040,Z2040⟩,⟨(R u127 Z2837 127),Z7798,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3794,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1151 u24 24),Z5818,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2237,Z7166,Z2237,Z2237⟩,(R u127 Z3056 127)⟩,⟨⟨Z366,Z4879,Z366,Z366⟩,⟨Z1497,Z6166,Z1497,Z1497⟩,⟨Z2497,(R (R Z7401 u24 24) u88 88),Z2497,Z2497⟩,(R u110 Z3209 110)⟩,⟨⟨(R u12 Z590 12),Z5404,(R u12 Z590 12),(R u12 Z590 12)⟩,⟨Z1809,Z6476,Z1809,Z1809⟩,⟨(R Z2694 u100 100),(R (R Z7560 u24 24) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3324⟩,⟨⟨(R u79 Z786 79),(R (R Z5577 u26 26) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2081 u100 100),(R (R Z6910 u70 70) u82 82),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R Z2884 u24 24),Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3849,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1277,(R Z5962 u82 82),Z1277,Z1277⟩,⟨Z2269,(R (R (R Z7209 u24 24) u82 82) u88 88),Z2269,Z2269⟩,Z3094⟩,⟨⟨(R u1 Z426 1),(R (R Z5128 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1530,(R Z6232 u82 82),Z1530,Z1530⟩,⟨(R u49 Z2542 49),(R (R Z7501 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z660 79),(R (R Z5454 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1911,Z6576,Z1911,Z1911⟩,⟨Z2753,Z7660,Z2753,Z2753⟩,Z3420⟩,⟨⟨(R u84 Z950 84),(R (R Z5653 u36 36) u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2133 u97 97),(R (R (R Z6957 u24 24) u70 70) u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u49 Z2917 49),Z3647⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3883,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1381,(R Z6032 u70 70),Z1381,Z1381⟩,⟨(R u110 Z2329 110),(R Z7252 u82 82),(R u110 Z2329 110),(R u110 Z2329 110)⟩,Z3116⟩,⟨⟨(R u12 Z472 12),(R (R Z5328 u26 26) u90 90),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6362 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2593 u82 82),(R (R Z7520 u24 24) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z728 15),(R (R Z5521 u26 26) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2001,Z6679,Z2001,Z2001⟩,⟨Z2792,Z7692,Z2792,Z2792⟩,Z3491⟩,⟨⟨Z1051,Z5739,Z1051,Z1051⟩,⟨(R u110 Z2163 110),(R Z7030 u70 70),(R u110 Z2163 110),(R u110 Z2163 110)⟩,Z2971,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1093,(R (R Z5775 u36 36) u100 100),Z1093,Z1093⟩,⟨Z2186,Z7123,Z2186,Z2186⟩,Z3018⟩,⟨⟨(R u15 Z320 15),(R (R Z4825 u26 26) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1455,(R (R Z6114 u24 24) u88 88),Z1455,Z1455⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7311 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z556 79),Z5372,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1736 u33 33) u36 36),(R (R Z6398 u24 24) u88 88),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R Z2668 u36 36),(R (R Z7545 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z757 79),(R (R (R (R Z5547 u26 26) u36 36) u90 90) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z6798 u24 24) u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2847 127),Z7836,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3811,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1168,Z5848,Z1168,Z1168⟩,⟨Z2242,(R Z7181 u82 82),Z2242,Z2242⟩,(R u127 Z3063 127)⟩,⟨⟨(R Z378 u24 24),(R (R Z5102 u26 26) u90 90),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1503,(R (R (R Z6179 u24 24) u82 82) u88 88),Z1503,Z1503⟩,⟨(R u49 Z2514 49),(R (R Z7409 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u110 Z3213 110)⟩,⟨⟨(R u15 Z621 15),Z5413,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6495,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u49 Z2717 49),Z7591,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3352⟩,⟨⟨(R u79 Z793 79),Z5587,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2104 u33 33),(R Z6935 u70 70),(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z2896,Z3618⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5976 u24 24) u88 88),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2289 u100 100),(R (R (R Z7214 u24 24) u82 82) u88 88),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3101⟩,⟨⟨(R u65 Z441 65),(R (R Z5149 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1540,Z6260,Z1540,Z1540⟩,⟨(R u49 Z2546 49),(R (R Z7505 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3241 63)⟩,⟨⟨Z679,(R (R Z5471 u36 36) u100 100),Z679,Z679⟩,⟨(R u110 (R u102 Z1952 102) 110),Z6596,(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨(R Z2774 u38 38),Z7667,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3437⟩,⟨⟨(R u84 Z1004 84),(R (R Z5671 u36 36) u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2138,(R Z6976 u70 70),Z2138,Z2138⟩,(R u113 Z2940 113),Z3663⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4785 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1389,(R (R (R Z6046 u24 24) u70 70) u88 88),Z1389,Z1389⟩,⟨(R u110 (R u102 Z2382 102) 110),(R Z7257 u82 82),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,Z3120⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5333 u26 26) u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6368 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2597 49),(R (R Z7524 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z734 15),(R (R Z5527 u26 26) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2010,Z6703,Z2010,Z2010⟩,⟨(R u102 Z2796 102),Z7724,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3498⟩,⟨⟨Z1058,Z5747,Z1058,Z1058⟩,⟨(R u110 Z2167 110),(R (R Z7083 u24 24) u88 88),(R u110 Z2167 110),(R u110 Z2167 110)⟩,(R Z2987 u26 26),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3764,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1100 u24 24),(R (R Z5780 u36 36) u100 100),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2214,Z7132,Z2214,Z2214⟩,(R u63 Z3025 63)⟩,⟨⟨(R u79 Z335 79),(R (R Z4860 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1480,Z6130,Z1480,Z1480⟩,⟨(R Z2475 u46 46),(R (R Z7319 u24 24) u88 88),(R Z2475 u46 46),(R Z2475 u46 46)⟩,Z3182⟩,⟨⟨(R u12 Z573 12),(R (R Z5377 u36 36) u100 100),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R (R Z1762 u97 97) u100 100),Z6428,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z7550 u24 24) u88 88),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 Z761 15),(R (R Z5562 u26 26) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z2060 102),Z6843,(R u102 Z2060 102),(R u102 Z2060 102)⟩,Z2855,Z3578⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1179 u88 88),Z5869,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2248,(R Z7192 u82 82),Z2248,Z2248⟩,Z3074⟩,⟨⟨(R Z401 u70 70),(R (R Z5107 u26 26) u90 90),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1510,(R Z6188 u82 82),Z1510,Z1510⟩,⟨(R u113 Z2525 113),Z7451,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u110 Z3217 110)⟩,⟨⟨(R u79 Z645 79),(R (R Z5420 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1893 u33 33) u38 38),Z6544,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u113 Z2732 113),Z7642,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3375⟩,⟨⟨(R (R (R Z886 u17 17) u20 20) u26 26),Z5605,(R (R (R Z886 u17 17) u20 20) u26 26),(R (R (R Z886 u17 17) u20 20) u26 26)⟩,⟨Z2112,(R (R (R Z6948 u24 24) u70 70) u88 88),Z2112,Z2112⟩,Z2906,Z3633⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3866,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1362,Z5990,Z1362,Z1362⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z7233 u82 82),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3108⟩,⟨⟨(R u65 Z450 65),(R (R Z5153 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1548 u90 90),Z6292,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2550 49),(R (R Z7510 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z694 u46 46),(R (R (R (R Z5511 u26 26) u36 36) u90 90) u100 100),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u110 (R u102 Z1958 102) 110),Z6612,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R Z2779 u38 38),Z7672,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3460⟩,⟨⟨(R (R u84 (R Z1017 u82 82) 84) u88 88),(R (R Z5711 u36 36) u100 100),(R (R u84 (R Z1017 u82 82) 84) u88 88),(R (R u84 (R Z1017 u82 82) 84) u88 88)⟩,⟨Z2145,(R Z6990 u70 70),Z2145,Z2145⟩,(R u113 Z2952 113),Z3684⟩⟩,⟨⟨⟨Z261,Z4797,Z261,Z261⟩,⟨Z1394,(R Z6064 u70 70),Z1394,Z1394⟩,⟨(R u110 (R u102 Z2389 102) 110),(R Z7271 u82 82),(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,Z3124⟩,⟨⟨(R Z510 u90 90),(R (R Z5337 u26 26) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1629,(R (R Z6373 u24 24) u88 88),Z1629,Z1629⟩,⟨(R u113 Z2622 113),(R (R Z7529 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z743 79),(R (R (R (R Z5532 u26 26) u36 36) u90 90) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2024,(R Z6721 u70 70),Z2024,Z2024⟩,⟨Z2806,Z7749,Z2806,Z2806⟩,Z3505⟩,⟨⟨(R Z1070 u81 81),(R (R Z5762 u36 36) u100 100),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2171,(R (R Z7087 u24 24) u88 88),Z2171,Z2171⟩,Z2994,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3726,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1076,(R (R Z5767 u36 36) u100 100),Z1076,Z1076⟩,⟨Z2176,(R (R Z7093 u24 24) u88 88),Z2176,Z2176⟩,Z3008⟩,⟨⟨(R Z272 u38 38),(R (R (R (R Z4816 u26 26) u36 36) u90 90) u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u84 Z1425 84),(R Z6083 u70 70),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u110 Z2397 110),(R Z7282 u82 82),(R u110 Z2397 110),(R u110 Z2397 110)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z5350,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R Z1653 u88 88),(R (R Z6382 u24 24) u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2634 113),(R (R Z7534 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z748 79),(R (R Z5539 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2030,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2030,Z2030⟩,⟨(R u63 Z2820 63),Z7767,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3773,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1126 u70 70) u88 88),(R (R Z5785 u36 36) u100 100),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2224,Z7162,Z2224,Z2224⟩,(R u127 Z3049 127)⟩,⟨⟨(R u79 Z346 79),(R (R Z4865 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1494,Z6150,Z1494,Z1494⟩,⟨(R u110 Z2491 110),Z7378,(R u110 Z2491 110),(R u110 Z2491 110)⟩,(R Z3202 u46 46)⟩,⟨⟨(R u12 Z585 12),Z5397,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6468,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u84 Z2686 84),(R (R Z7556 u24 24) u88 88),(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3318⟩,⟨⟨(R u15 Z766 15),(R (R Z5571 u26 26) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z2071 102),(R (R Z6905 u70 70) u82 82),(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z2880,Z3596⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3842,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z5954 u70 70),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u12 Z2258 12),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3087⟩,⟨⟨Z406,(R (R Z5114 u26 26) u90 90),Z406,Z406⟩,⟨(R Z1521 u26 26),(R Z6212 u82 82),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u113 Z2534 113),(R (R Z7495 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u110 Z3222 110)⟩,⟨⟨(R u79 Z657 79),(R (R Z5428 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1901 102),Z6563,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2744 113),Z7652,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3397⟩,⟨⟨(R (R Z940 u17 17) u20 20),Z5635,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2125,(R (R (R Z6953 u24 24) u70 70) u88 88),Z2125,Z2125⟩,(R Z2911 u88 88),Z3642⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3879,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1370,Z6022,Z1370,Z1370⟩,⟨(R u110 Z2326 110),(R Z7246 u82 82),(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3113⟩,⟨⟨(R u12 Z463 12),(R (R Z5317 u36 36) u100 100),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6354 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2572 113),(R (R Z7515 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3253 127)⟩,⟨⟨Z709,(R (R Z5518 u26 26) u90 90),Z709,Z709⟩,⟨(R u102 (R Z1973 u70 70) 102),Z6652,(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R u102 Z2789 102),Z7681,(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3467⟩,⟨⟨Z1023,(R (R Z5716 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2156,(R Z7017 u70 70),Z2156,Z2156⟩,Z2961,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1084,(R (R Z5772 u36 36) u100 100),Z1084,Z1084⟩,⟨(R u110 Z2180 110),Z7117,(R u110 Z2180 110),(R u110 Z2180 110)⟩,(R Z3015 u90 90)⟩,⟨⟨(R u15 Z305 15),(R (R Z4821 u26 26) u90 90),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6102 u82 82),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7308 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u79 Z550 79),Z5366,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1657 u88 88),(R (R Z6394 u24 24) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2647,(R (R Z7541 u24 24) u88 88),Z2647,Z2647⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z753 79),(R (R (R (R Z5544 u26 26) u36 36) u90 90) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2050,(R (R Z6794 u24 24) u88 88),Z2050,Z2050⟩,⟨(R u127 Z2840 127),Z7824,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1153 u24 24),Z5824,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2238,(R (R (R Z7174 u24 24) u82 82) u88 88),Z2238,Z2238⟩,(R u127 Z3057 127)⟩,⟨⟨Z368,(R (R Z5074 u26 26) u90 90),Z368,Z368⟩,⟨Z1499,(R Z6172 u82 82),Z1499,Z1499⟩,⟨Z2505,(R (R Z7404 u24 24) u88 88),Z2505,Z2505⟩,Z3210⟩,⟨⟨(R u12 Z591 12),Z5405,(R u12 Z591 12),(R u12 Z591 12)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6488,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u49 Z2705 49),(R (R Z7564 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3325⟩,⟨⟨(R u79 Z787 79),(R (R Z5578 u26 26) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2083,(R (R (R Z6918 u24 24) u70 70) u88 88),Z2083,Z2083⟩,Z2886,Z3615⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1280,(R Z5964 u82 82),Z1280,Z1280⟩,⟨Z2271,(R (R (R Z7210 u24 24) u82 82) u88 88),Z2271,Z2271⟩,Z3096⟩,⟨⟨(R u65 Z434 65),(R (R Z5138 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1534,(R (R Z6238 u24 24) u88 88),Z1534,Z1534⟩,⟨(R u49 Z2543 49),(R (R Z7502 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3235 63)⟩,⟨⟨Z669,(R (R Z5465 u36 36) u100 100),Z669,Z669⟩,⟨Z1913,Z6580,Z1913,Z1913⟩,⟨Z2755,Z7661,Z2755,Z2755⟩,Z3432⟩,⟨⟨(R u84 Z951 84),Z5660,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2134 u97 97),(R (R (R Z6958 u24 24) u70 70) u88 88),(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R u49 Z2920 49),Z3649⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3885,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1382,(R (R Z6035 u70 70) u82 82),Z1382,Z1382⟩,⟨Z2347,(R Z7254 u82 82),Z2347,Z2347⟩,Z3117⟩,⟨⟨(R Z484 u26 26),(R (R Z5329 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6363 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,(R (R Z7521 u24 24) u88 88),Z2594,Z2594⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z730 15),(R (R (R (R Z5522 u26 26) u36 36) u90 90) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2002,Z6683,Z2002,Z2002⟩,⟨(R u102 Z2793 102),Z7696,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3493⟩,⟨⟨Z1052,Z5740,Z1052,Z1052⟩,⟨Z2164,(R (R (R Z7039 u24 24) u82 82) u88 88),Z2164,Z2164⟩,Z2976,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3761,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1094,(R (R Z5777 u36 36) u100 100),Z1094,Z1094⟩,⟨Z2189,Z7127,Z2189,Z2189⟩,(R u63 Z3019 63)⟩,⟨⟨(R u79 Z328 79),(R (R Z4828 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1470,(R (R Z6116 u24 24) u88 88),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7313 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z5374 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1737 u33 33) u38 38),(R (R Z6399 u24 24) u88 88),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R Z2669 u20 20),(R (R Z7546 u24 24) u88 88),(R Z2669 u20 20),(R Z2669 u20 20)⟩,(R u127 Z3295 127)⟩,⟨⟨Z758,(R (R (R (R Z5548 u26 26) u36 36) u90 90) u100 100),Z758,Z758⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z6799 u24 24) u88 88),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z2849 127),Z7852,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3561⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3813,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1171,Z5855,Z1171,Z1171⟩,⟨Z2243,(R Z7183 u82 82),Z2243,Z2243⟩,Z3068⟩,⟨⟨Z386,(R (R Z5103 u26 26) u90 90),Z386,Z386⟩,⟨Z1504,(R (R (R Z6180 u24 24) u82 82) u88 88),Z1504,Z1504⟩,⟨(R u49 Z2515 49),(R (R Z7410 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3214⟩,⟨⟨(R u15 Z622 15),Z5415,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1817 u97 97),Z6536,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u49 Z2719 49),Z7621,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3357⟩,⟨⟨(R u79 Z794 79),Z5592,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2107 u33 33),(R Z6936 u70 70),(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z2897,Z3619⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3861,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5978,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z7229 u82 82),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3105⟩,⟨⟨(R u65 Z446 65),(R (R Z5150 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1541,Z6272,Z1541,Z1541⟩,⟨(R u49 Z2547 49),(R (R Z7506 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u63 Z3242 63)⟩,⟨⟨Z682,Z5484,Z682,Z682⟩,⟨(R u102 Z1953 102),Z6600,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R Z2776 u38 38),Z7668,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3452⟩,⟨⟨(R u84 Z1005 84),Z5693,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2139,(R Z6977 u70 70),Z2139,Z2139⟩,(R u113 Z2943 113),Z3665⟩⟩,⟨⟨⟨(R Z244 u70 70),Z4786,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1390,(R (R (R Z6047 u24 24) u70 70) u88 88),Z1390,Z1390⟩,⟨(R u110 (R u102 Z2383 102) 110),(R Z7258 u82 82),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,Z3121⟩,⟨⟨(R Z507 u76 76),(R (R Z5334 u26 26) u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1606,(R (R Z6370 u24 24) u88 88),Z1606,Z1606⟩,⟨(R u49 Z2598 49),(R (R Z7525 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z735 15),(R (R Z5528 u26 26) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2015,(R Z6713 u70 70),Z2015,Z2015⟩,⟨(R u102 Z2798 102),Z7725,(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3500⟩,⟨⟨Z1059,Z5748,Z1059,Z1059⟩,⟨(R u110 Z2168 110),(R (R Z7084 u24 24) u88 88),(R u110 Z2168 110),(R u110 Z2168 110)⟩,(R Z2989 u26 26),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3765,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1111,(R (R Z5781 u36 36) u100 100),Z1111,Z1111⟩,⟨Z2217,Z7136,Z2217,Z2217⟩,(R u63 Z3030 63)⟩,⟨⟨(R u79 Z340 79),(R (R Z4861 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1481,Z6131,Z1481,Z1481⟩,⟨(R Z2476 u46 46),Z7335,(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3195⟩,⟨⟨(R u12 Z574 12),(R (R Z5378 u36 36) u100 100),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1765,Z6452,Z1765,Z1765⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z7551 u24 24) u88 88),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z762 15),(R (R Z5566 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2064,Z6864,Z2064,Z2064⟩,Z2859,Z3579⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3829,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1180 u88 88),Z5870,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u12 Z2249 12),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3075⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z5108 u26 26) u90 90),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1514,(R Z6195 u82 82),Z1514,Z1514⟩,⟨(R u113 Z2526 113),Z7469,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3218⟩,⟨⟨(R u79 Z646 79),(R (R (R (R Z5421 u26 26) u36 36) u90 90) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6548,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u113 Z2733 113),Z7645,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3378⟩,⟨⟨(R (R Z887 u17 17) u20 20),(R (R Z5609 u36 36) u100 100),(R (R Z887 u17 17) u20 20),(R (R Z887 u17 17) u20 20)⟩,⟨Z2113,(R (R (R Z6949 u24 24) u70 70) u88 88),Z2113,Z2113⟩,(R Z2907 u88 88),Z3635⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3868,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1364,Z5996,Z1364,Z1364⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z7236 u82 82),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3109⟩,⟨⟨(R u65 Z452 65),(R (R Z5156 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1549 u90 90),(R (R Z6294 u24 24) u88 88),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2551 49),(R (R Z7511 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z695 u46 46),(R (R Z5514 u26 26) u90 90),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u110 (R u102 Z1961 102) 110),Z6619,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨Z2781,Z7673,Z2781,Z2781⟩,Z3462⟩,⟨⟨(R (R u84 (R Z1018 u82 82) 84) u88 88),(R (R Z5712 u36 36) u100 100),(R (R u84 (R Z1018 u82 82) 84) u88 88),(R (R u84 (R Z1018 u82 82) 84) u88 88)⟩,⟨Z2146,(R Z6994 u70 70),Z2146,Z2146⟩,(R u113 Z2953 113),Z3686⟩⟩,⟨⟨⟨Z268,(R (R Z4803 u36 36) u100 100),Z268,Z268⟩,⟨(R u12 Z1400 12),(R Z6067 u70 70),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u110 Z2390 110),(R Z7272 u82 82),(R u110 Z2390 110),(R u110 Z2390 110)⟩,(R u63 Z3125 63)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5339 u26 26) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1630 u24 24),(R (R Z6374 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2623 113),(R (R Z7530 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z744 79),(R (R Z5535 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2025,(R Z6722 u70 70),Z2025,Z2025⟩,⟨(R u63 Z2808 63),Z7754,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3517⟩,⟨⟨(R Z1071 u81 81),(R (R Z5763 u36 36) u100 100),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2172,(R (R Z7088 u24 24) u88 88),Z2172,Z2172⟩,Z2997,Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27509 ok27509)
