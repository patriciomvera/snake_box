import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s33404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224653533) (lf 6789149498030877360148) (lf 57349)) (node (lf 85837127663781805736280076) (lf 981891931351760920) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 846779546229620890) (lf 8265105198911463276568) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 105181121531399715324264476) (lf 1062930883168428052) (lf 105181121531399715324264476) (lf 105181121531399715324264476))) (node (node (lf 9740061023700435124228) (lf 3326221) (lf 6789167521225479897124) (lf 9740061023700435124228)) (node (lf 55528357437477) (lf 1008913530592428078) (lf 55528357437477) (lf 55528357437477)) (node (lf 13289160840) (lf 8855274917277769089064) (lf 13289160840) (lf 13289160840)) (node (lf 7852564517) (lf 1098989367538212938) (lf 7852564517) (lf 7852564517))) (node (node (lf 11745239183) (lf 3293509) (lf 9002893904764476096550) (lf 11745239183)) (node (lf 4094009387) (lf 6198790635077291409424) (lf 4094009387) (lf 4094009387)) (node (lf 12396644407632502292496) (lf 1135030259721961516) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 110016382146554406048989228) (lf 8117369107938839773192) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14295441557) (lf 3457393) (lf 1098979471933440056) (lf 14295441557)) (node (lf 12685090965) (lf 8265105194513416765456) (lf 12685090965) (lf 12685090965)) (node (lf 7986667543) (lf 9150593980134220103758) (lf 7986667543) (lf 7986667543)) (node (lf 16980549875) (lf 6936741460621285212172) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1597575) (lf 2105595) (lf 7305712375291212873748) (lf 1597575)) (node (lf 8117414157133615939724) (lf 1008895937198424092) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548445) (lf 981870486713892892) (lf 1548445) (lf 1548445)) (node (lf 1135030266232471708) (lf 1062940778773078054) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 6198790635083801870468) (lf 3440925) (lf 9002812838871671652388) (lf 6198790635083801870468)) (node (lf 96218610196615) (lf 1008913531397734458) (lf 96218610196615) (lf 96218610196615)) (node (lf 8634058124478159274122) (lf 9150539916047970631720) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1892551) (lf 1099000919389798492) (lf 1892551) (lf 1892551))) (node (node (lf 82209907356971112272592904) (lf 3440975) (lf 8117450191423830261802) (lf 82209907356971112272592904)) (node (lf 59927477723173) (lf 8264843985735028801552) (lf 59927477723173) (lf 59927477723173)) (node (lf 133605361377491) (lf 9150512897748741242926) (lf 133605361377491) (lf 133605361377491)) (node (lf 7449731119) (lf 882780299124572168) (lf 7449731119) (lf 7449731119))) (node (node (lf 14429642899) (lf 3375485) (lf 945859281344397372) (lf 14429642899)) (node (lf 31339772796967) (lf 756688303235072024) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510256153) (lf 9298167939321234718810) (lf 6510256153) (lf 6510256153)) (node (lf 7986667575) (lf 6936804511016068513804) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630814725) (lf 8657969249) (lf 7305757411287486660628) (lf 4630814725)) (node (lf 1826971) (lf 1008913530189774888) (lf 1826971) (lf 1826971)) (node (lf 614467) (lf 8265096193911231774748) (lf 614467) (lf 614467)) (node (lf 1153045214564941984) (lf 891816085010505788) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 13624369291) (lf 3260711) (lf 7748515306650433257508) (lf 13624369291)) (node (lf 31338833174537) (lf 1008919579315667022) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162573) (lf 1116988373152940076) (lf 59928820162573) (lf 59928820162573)) (node (lf 16711983273) (lf 6567707497755597504520) (lf 16711983273) (lf 16711983273))) (node (node (lf 82814444134824463330082835) (lf 3277145) (lf 9002857882564526833714) (lf 82814444134824463330082835)) (node (lf 3154452497) (lf 819734300642869264) (lf 3154452497) (lf 3154452497)) (node (lf 64327135158293) (lf 8265123229802647207990) (lf 64327135158293) (lf 64327135158293)) (node (lf 13577380161132323242064) (lf 9003001974662858768392) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 101715094446217) (lf 756694357259911184) (lf 7748542345840383574084) (lf 101715094446217)) (node (lf 66524279136281) (lf 963853888912719896) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139083) (lf 1004423672310235144) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018101) (lf 882782498147827724) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 8707773011286746021908) (lf 4765048839)) (node (lf 10805780625) (lf 131952334995500) (lf 10805780625) (lf 10805780625)) (node (lf 12027736550504854511682) (lf 963862685005742120) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925351) (lf 1004413780866187334) (lf 1925351) (lf 1925351))) (node (node (lf 86321394720901) (lf 3178809) (lf 9003074047650059616292) (lf 86321394720901)) (node (lf 1400875) (lf 1135024766928781398) (lf 1400875) (lf 1400875)) (node (lf 1071978770998051014) (lf 138546787221548) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846266603) (lf 9002749773083725561864) (lf 16846266603) (lf 16846266603))) (node (node (lf 83418980732527781374738436) (lf 3473761) (lf 9002956961756329164850) (lf 83418980732527781374738436)) (node (lf 16308953267) (lf 8855256889685120040976) (lf 16308953267) (lf 16308953267)) (node (lf 134704470319253) (lf 1135024762163740748) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315699) (lf 6567779557548658819084) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550627475) (lf 1134996725959720976) (lf 990902974870585418) (lf 12550627475)) (node (lf 2039993) (lf 8264961083723387158552) (lf 2039993) (lf 2039993)) (node (lf 51133398294557) (lf 1062972117002059788) (lf 51133398294557) (lf 51133398294557)) (node (lf 2072701) (lf 1098955282677628940) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 90119) (lf 139104127525053) (lf 8707610881700160389140) (lf 90119)) (node (lf 121506572230797) (lf 1116999920173121560) (lf 121506572230797) (lf 121506572230797)) (node (lf 1126002723126591642) (lf 8855446045267516456984) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139103053766869) (lf 909817291058266148) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 92918464454791) (lf 3490067) (lf 7453250307880231714852) (lf 92918464454791)) (node (lf 10773348921001831055364) (lf 1135002774548742190) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99740291233317385855918146) (lf 1008898681950797864) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1876165) (lf 122610311200848) (lf 1876165) (lf 1876165))) (node (node (lf 11745222791) (lf 3227975) (lf 9002956955159259398182) (lf 11745222791)) (node (lf 24741897609229) (lf 6862873421732043227152) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033618231379) (lf 8264961095818015064110) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104396091627) (lf 7453313342881852227592) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7822122132367603810436) (lf 3228021) (lf 8707854095871248138296) (lf 7822122132367603810436)) (node (lf 16443187349) (lf 8855446040869469945872) (lf 16443187349) (lf 16443187349)) (node (lf 1108007568553951430) (lf 8265123246295321624660) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980582645) (lf 7748398199865981878284) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1335443) (lf 2056439) (lf 8707664924895688933396) (lf 1335443)) (node (lf 778273) (lf 1116999920441557020) (lf 778273) (lf 778273)) (node (lf 516155) (lf 1134992876326191132) (lf 516155) (lf 516155)) (node (lf 778327) (lf 93464864358442) (lf 778327) (lf 778327))) (node (node (lf 2885787659) (lf 3408159) (lf 8707691955289546227748) (lf 2885787659)) (node (lf 127005875364007) (lf 113262784528460) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 8855446054063609479208) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781959) (lf 6272523563778688778248) (lf 16577781959) (lf 16577781959))) (node (node (lf 720655664502898824) (lf 3211601) (lf 1062942977796210730) (lf 720655664502898824)) (node (lf 3154468903) (lf 6420223621556246741008) (lf 3154468903) (lf 3154468903)) (node (lf 8929188018558074372242) (lf 9150539919346505515054) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194287) (lf 9002893888271801679880) (lf 16175194287) (lf 16175194287))) (node (node (lf 7896026202252887867526) (lf 3506557) (lf 8117513251714218213436) (lf 7896026202252887867526)) (node (lf 93696104730988573316399126) (lf 7822176175558769311768) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549291054145634328) (lf 630578720997998600) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16712130743) (lf 828739302619283468) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 13221568645) (lf 2105597) (lf 8707709960891962720276) (lf 13221568645)) (node (lf 999887088542466190) (lf 95660598984739) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1663171) (lf 9150566931048665137180) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 1098981670956818492) (lf 942181) (lf 942181))) (node (node (lf 15944059559947) (lf 3244331) (lf 7748524313849688014884) (lf 15944059559947)) (node (lf 3825541129) (lf 963886881576763476) (lf 3825541129) (lf 3825541129)) (node (lf 59929625468941) (lf 1008906378532012076) (lf 59929625468941) (lf 59929625468941)) (node (lf 1974441) (lf 666607517010395144) (lf 1974441) (lf 1974441))) (node (node (lf 14161191059) (lf 3473755) (lf 7748515314347014651954) (lf 14161191059)) (node (lf 7583670313) (lf 954842291477250064) (lf 7583670313) (lf 7583670313)) (node (lf 7852433477) (lf 8265105217603160948794) (lf 7852433477) (lf 7852433477)) (node (lf 1990771) (lf 6567707499954620760076) (lf 1990771) (lf 1990771))) (node (node (lf 828750302635278484) (lf 783715955024183312) (lf 990899676335702084) (lf 828750302635278484)) (node (lf 1405189058262794264) (lf 1116976278525018136) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 9224371956933029675210) (lf 738667311078342668) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615707) (lf 9002893890470824935436) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 8117513229723985657876) (lf 13355786375)) (node (lf 15100813457) (lf 136350381572140) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821735768159698950) (lf 1134999473395957800) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990891) (lf 990900776048754758) (lf 1990891) (lf 1990891))) (node (node (lf 85771571798154) (lf 3359035) (lf 6936804525309719674918) (lf 85771571798154)) (node (lf 90068884478223274941366282) (lf 1117012567442522202) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092016033906830) (lf 963886874261880876) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943787) (lf 8117315064743311228936) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182981046451145187332) (lf 3162467) (lf 7453367412465659838520) (lf 10182981046451145187332)) (node (lf 133603213631667) (lf 927820693310636048) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470204565) (lf 1135026961187029068) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867093) (lf 7305649320498383061004) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8043618171440365453450) (lf 878294296514854936) (lf 990907372917112912) (lf 8043618171440365453450)) (node (lf 12416524441) (lf 963853888912982040) (lf 12416524441) (lf 12416524441)) (node (lf 53332555767885) (lf 801722103908155412) (lf 53332555767885) (lf 53332555767885)) (node (lf 68727329366109) (lf 9003001976861882023948) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 1106053) (lf 9335178535360133824700) (lf 7231889370199221420052) (lf 1106053)) (node (lf 121506840682637) (lf 107212853051420) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860061) (lf 756690502258327580) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890928797) (lf 945846088077295652) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 92918464454789) (lf 3277077) (lf 6789203550022498926628) (lf 92918464454789)) (node (lf 1026913085091496068) (lf 1008913531129298998) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99740291233317385788735498) (lf 7822347321140702724136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676901) (lf 990907373118521426) (lf 15906676901) (lf 15906676901))) (node (node (lf 9346855575561) (lf 3162443) (lf 8707691958588081111082) (lf 9346855575561)) (node (lf 59926403964941) (lf 7895891089861657165840) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438020455122562727954) (lf 9150422825756193669166) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 131957302051044) (lf 7305757404690416893960) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 3691192343) (lf 3252619) (lf 9002893916859104002108) (lf 3691192343)) (node (lf 16443023509) (lf 9298239956233342550032) (lf 16443023509) (lf 16443023509)) (node (lf 9076798001593970114710) (lf 8265123247394833252438) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461525) (lf 6936777489418304241676) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1409359877) (lf 1958111) (lf 7305739396888977145876) (lf 1409359877)) (node (lf 778255) (lf 783718705078321192) (lf 778255) (lf 778255)) (node (lf 12617973920) (lf 954848888547278876) (lf 12617973920) (lf 12617973920)) (node (lf 1827031) (lf 97862910869554) (lf 1827031) (lf 1827031))) (node (node (lf 80396297311661228071944203) (lf 3178789) (lf 7453331372673524531236) (lf 80396297311661228071944203)) (node (lf 8486322021408760414342) (lf 123156241842252) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59929625469003) (lf 9298239969427482083368) (lf 59929625469003) (lf 59929625469003)) (node (lf 1974503) (lf 7231754255613330292744) (lf 1974503) (lf 1974503))) (node (node (lf 87970662154376) (lf 3162451) (lf 7305739413381651562546) (lf 87970662154376)) (node (lf 131403384938639) (lf 7600815242275805528080) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241820755) (lf 9150566940944269787182) (lf 6241820755) (lf 6241820755)) (node (lf 16040911023) (lf 8707773004689676255240) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825410069) (lf 3408255) (lf 9003074060844199149628) (lf 3825410069)) (node (lf 828762948696850582) (lf 9150341748868272947224) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 51133398278219) (lf 846751503112175624) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781943) (lf 7231970430594467725324) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074183301) (lf 17248952545) (lf 882786896194338836) (lf 11074183301)) (node (lf 6509830173) (lf 107214866432044) (lf 6509830173) (lf 6509830173)) (node (lf 11953868503918561476612) (lf 9298167905236374257692) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 876579) (lf 122608700489796) (lf 876579) (lf 876579))) (node (node (lf 42334217707533) (lf 3162419) (lf 7748542328248197529636) (lf 42334217707533)) (node (lf 101716168335497) (lf 1080980471888609364) (lf 101716168335497) (lf 101716168335497)) (node (lf 43435743043599) (lf 1008908577555300396) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449976939) (lf 9002677715489687502856) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161240211) (lf 3244381) (lf 7453376416366379712562) (lf 14161240211)) (node (lf 1466419) (lf 1116971880478507024) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 1080977167783411788) (lf 51132995510293) (lf 51132995510293)) (node (lf 7718199347) (lf 7453151215494289850380) (lf 7718199347) (lf 7718199347))) (node (node (lf 1269787) (lf 927848735286345744) (lf 8707809066472044118084) (lf 1269787)) (node (lf 16711622839) (lf 7600842268271616311320) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956382669815962) (lf 1004413776973873164) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 909804095912099852) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13355901063) (lf 3260681) (lf 9003001981259928535060) (lf 13355901063)) (node (lf 352291) (lf 138551552344108) (lf 352291) (lf 352291)) (node (lf 15503909063) (lf 7822203205952626606120) (lf 15503909063) (lf 15503909063)) (node (lf 1990819) (lf 111057050402890) (lf 1990819) (lf 1990819))) (node (node (lf 1140973575) (lf 3522875) (lf 7231970444888118886438) (lf 1140973575)) (node (lf 129204361715851) (lf 1117015863829921888) (lf 129204361715851) (lf 129204361715851)) (node (lf 62128917192783) (lf 1135023662652096556) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224444023324234301610) (lf 7231889363602151653384) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537312403) (lf 3539303) (lf 9002893914660080746552) (lf 10537312403)) (node (lf 12416606357) (lf 1080943082922934288) (lf 12416606357) (lf 12416606357)) (node (lf 1098995421161226388) (lf 1117024657037197388) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13724936103172250681428) (lf 8707601870102859120652) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 33537319477261) (lf 878297595049787416) (lf 1099008059235991632) (lf 33537319477261)) (node (lf 1531963) (lf 1134990677303197720) (lf 1531963) (lf 1531963)) (node (lf 53332555702301) (lf 882786897200971796) (lf 53332555702301) (lf 53332555702301)) (node (lf 114852675792889672658419804) (lf 6567779561946705330196) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 1597573) (lf 1007711) (lf 9002776801278559600660) (lf 1597573)) (node (lf 121508719730829) (lf 927848736091652124) (lf 121508719730829) (lf 121508719730829)) (node (lf 12685107357) (lf 783712100156801052) (lf 12685107357) (lf 12685107357)) (node (lf 1008927827197329564) (lf 828753597277077542) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 92919001391241) (lf 3424537) (lf 7453286336677250744356) (lf 92919001391241)) (node (lf 56628540153895) (lf 107214866579514) (lf 56628540153895) (lf 56628540153895)) (node (lf 1053962173398212802) (lf 7896161319033439420456) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 6912794663) (lf 1098993765584724050) (lf 6912794663) (lf 6912794663))) (node (node (lf 1140957193) (lf 3293515) (lf 846770193803214890) (lf 1140957193)) (node (lf 4094009357) (lf 9297843639466133225488) (lf 4094009357) (lf 4094009357)) (node (lf 118211795902611) (lf 1116988373153185838) (lf 118211795902611) (lf 118211795902611)) (node (lf 1957999) (lf 8117414143935113560072) (lf 1957999) (lf 1957999))) (node (node (lf 10268893319) (lf 3449251) (lf 8707755018878469062716) (lf 10268893319)) (node (lf 1098979476094877844) (lf 6420169582758764707864) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 8120967255) (lf 9298167937122211463254) (lf 8120967255) (lf 8120967255)) (node (lf 9298276040563618513108) (lf 7748434228663000907788) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 2483134469) (lf 8658067569) (lf 8117396136133673811988) (lf 2483134469)) (node (lf 1319055) (lf 927848736896958504) (lf 1319055) (lf 1319055)) (node (lf 17181376672) (lf 1116978477548535836) (lf 17181376672) (lf 17181376672)) (node (lf 106390194929471084095471648) (lf 909828286174543928) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 13624254603) (lf 3309861) (lf 8707709969688055742500) (lf 13624254603)) (node (lf 31338833174565) (lf 138551552344140) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928820162629) (lf 95662612267052) (lf 59928820162629) (lf 59928820162629)) (node (lf 1892521) (lf 8707493781512778776584) (lf 1892521) (lf 1892521))) (node (node (lf 3422740499) (lf 3293523) (lf 9002839868166017318962) (lf 3422740499)) (node (lf 130853629116558) (lf 8855193839290336739344) (lf 130853629116558) (lf 130853629116558)) (node (lf 51132995625029) (lf 9150666020136072118318) (lf 51132995625029) (lf 51132995625029)) (node (lf 7584211053) (lf 1098953083654373384) (lf 7584211053) (lf 7584211053))) (node (node (lf 101715094462613) (lf 3539327) (lf 8117459212916736180292) (lf 101715094462613)) (node (lf 1107986125593821334) (lf 837753097467297816) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 104576584825608357357895706) (lf 74773166686216) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121131065) (lf 8707709956493916209164) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 1105927) (lf 3187075) (lf 9002893894868871446548) (lf 1105927)) (node (lf 10805813401) (lf 117660831105068) (lf 10805813401) (lf 10805813401)) (node (lf 14295801989) (lf 837761893560320040) (lf 14295801989) (lf 14295801989)) (node (lf 1925349) (lf 1004423676336767044) (lf 1925349) (lf 1925349))) (node (node (lf 81000834017453136398098442) (lf 3359031) (lf 1062939679261327396) (lf 81000834017453136398098442)) (node (lf 12416524453) (lf 1008923975214694486) (lf 12416524453) (lf 12416524453)) (node (lf 131405532717255) (lf 116553870311468) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449960523) (lf 6936714436824497684488) (lf 7449960523) (lf 7449960523))) (node (node (lf 15944596496403) (lf 3318163) (lf 9002920932959310135346) (lf 15944596496403)) (node (lf 11289920813158002606098) (lf 8855220860888101011472) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134705007206611) (lf 1135023662652096588) (lf 134705007206611) (lf 134705007206611)) (node (lf 16443662515) (lf 8707529812508821061644) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537361555) (lf 1008895936393117712) (lf 9003074065242245660740) (lf 10537361555)) (node (lf 101717107875993) (lf 8855220865286147522584) (lf 101717107875993) (lf 101717107875993)) (node (lf 68725987057755) (lf 990868890211549196) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315707) (lf 9002920912068589207564) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 22541129293831) (lf 3195149) (lf 7231871364596804927524) (lf 22541129293831)) (node (lf 1400995) (lf 107214061273134) (lf 1400995) (lf 1400995)) (node (lf 1630405) (lf 8264961092519480180776) (lf 1630405) (lf 1630405)) (node (lf 7852630117) (lf 990902975072010314) (lf 7852630117) (lf 7852630117))) (node (node (lf 5301723143) (lf 3178821) (lf 882796791798988838) (lf 5301723143)) (node (lf 1053937981793255562) (lf 1135039058432458864) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 53331750395921) (lf 1008926169741606956) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727060930605) (lf 7231925392399170682888) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10537345173) (lf 3260781) (lf 8707773031077955321912) (lf 10537345173)) (node (lf 16443220147) (lf 8855364976076177129488) (lf 16443220147) (lf 16443220147)) (node (lf 7986667603) (lf 8855401038958056620110) (lf 7986667603) (lf 7986667603)) (node (lf 139104933028083) (lf 7231871351402665394188) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 51131384569869) (lf 927848735823216664) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124558541550600218) (lf 9150512885654113337368) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556701) (lf 81370236452884) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180253) (lf 738671708118220820) (lf 139105067180253) (lf 139105067180253)))))) (node (node (node (node (node (lf 90117) (lf 141304224653501) (lf 6936723450620822208532) (lf 90117)) (node (lf 85837127663781805736230924) (lf 1008895936929988632) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1126003273486450858) (lf 8855401009271242670104) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123709890978005) (lf 1098959680724262932) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 9740061028098481635332) (lf 3457297) (lf 6936741473815424745508) (lf 9740061028098481635332)) (node (lf 10773096719422698307588) (lf 1080959579020197934) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1663051) (lf 9150422822457658785832) (lf 1663051) (lf 1663051)) (node (lf 6778560549) (lf 115455096930384) (lf 6778560549) (lf 6778560549))) (node (node (lf 13892722831) (lf 3342661) (lf 891803991053746214) (lf 13892722831)) (node (lf 3020251149) (lf 684626311150501904) (lf 3020251149) (lf 3020251149)) (node (lf 12396716465226540220432) (lf 1117024657037197356) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 110016824881924623630434348) (lf 8707664918298619166728) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10537312389) (lf 3482023) (lf 8117513249515194957880) (lf 10537312389)) (node (lf 16443220153) (lf 8855401004873196158992) (lf 16443220153) (lf 16443220153)) (node (lf 135804116164807) (lf 9298167932724164952142) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662549) (lf 7231889365801174908940) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1204363) (lf 2105591) (lf 7453286327881157722132) (lf 1204363)) (node (lf 8117414155484147122316) (lf 1008913529384468508) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2072765) (lf 1008892084880769052) (lf 2072765) (lf 2072765)) (node (lf 1826911) (lf 1098969576328912934) (lf 1826911) (lf 1826911))) (node (node (lf 1138699) (lf 3490077) (lf 6936804524210208047140) (lf 1138699)) (node (lf 127005338443943) (lf 1080966176089964602) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388921925) (lf 8265105207707556298792) (lf 44535388921925) (lf 44535388921925)) (node (lf 1892519) (lf 1099008059235991647) (lf 1892519) (lf 1892519))) (node (node (lf 79724190736521) (lf 3457359) (lf 8707746001783609655338) (lf 79724190736521)) (node (lf 59926403915789) (lf 8855139796094808195088) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410953375891) (lf 8043735274921919152174) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194347) (lf 7748515291257270468616) (lf 16175194347) (lf 16175194347))) (node (node (lf 12282159239) (lf 3391869) (lf 990895278289190972) (lf 12282159239)) (node (lf 65424633258023) (lf 6420223625954293252120) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120868889) (lf 9150666047623862812768) (lf 8120868889) (lf 8120868889)) (node (lf 16712130803) (lf 7231952416195958210572) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 9463472261) (lf 17249050873) (lf 7453331363877431509012) (lf 9463472261)) (node (lf 1237135) (lf 1080971124227833896) (lf 1237135) (lf 1237135)) (node (lf 680003) (lf 8043744272225569259548) (lf 680003) (lf 680003)) (node (lf 140752589668512) (lf 891816086688284732) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 13624500363) (lf 3309863) (lf 8117450188125295378468) (lf 13624500363)) (node (lf 3825541157) (lf 1080977173353726030) (lf 3825541157) (lf 3825541157)) (node (lf 59929625468997) (lf 1135002771930857516) (lf 59929625468997) (lf 59929625468997)) (node (lf 1876137) (lf 6789068426640514777096) (lf 1876137) (lf 1876137))) (node (node (lf 10134659219) (lf 3359067) (lf 7305793456577180106802) (lf 10134659219)) (node (lf 7583686697) (lf 837748699420786704) (lf 7583686697) (lf 7583686697)) (node (lf 6241820741) (lf 8855446061760190873654) (lf 6241820741) (lf 6241820741)) (node (lf 16175194349) (lf 9003074032256896827400) (lf 16175194349) (lf 16175194349))) (node (node (lf 101715631349897) (lf 878294295977984016) (lf 8117477227315245695044) (lf 101715631349897)) (node (lf 66524279021593) (lf 981868287690637336) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510733373595) (lf 1062924286098661384) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712114361) (lf 7748515293456293724172) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 9597689991) (lf 3293443) (lf 9002920916466635718676) (lf 9597689991)) (node (lf 1319065) (lf 131948912074796) (lf 1319065) (lf 1319065)) (node (lf 12027664488512300269574) (lf 1008898681950535720) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1990887) (lf 108858027147334) (lf 1990887) (lf 1990887))) (node (node (lf 702640716170477700) (lf 3277113) (lf 6936741474914936373286) (lf 702640716170477700)) (node (lf 32438747504683) (lf 1008926174237950042) (lf 32438747504683) (lf 32438747504683)) (node (lf 999912930287337614) (lf 1008919572671741996) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 15906726091) (lf 6789149491433807593480) (lf 15906726091) (lf 15906726091))) (node (node (lf 10182981046451145187346) (lf 3490145) (lf 9003001997752602951730) (lf 10182981046451145187346)) (node (lf 12550824083) (lf 8264979093723850162192) (lf 12550824083) (lf 12550824083)) (node (lf 134705007206597) (lf 1008926169741606988) (lf 134705007206597) (lf 134705007206597)) (node (lf 16309182643) (lf 6789140486433576091660) (lf 16309182643) (lf 16309182643))) (node (node (lf 14698111123) (lf 1135014318145765392) (lf 1062960569982255178) (lf 14698111123)) (node (lf 12416524441) (lf 8855274908481676066840) (lf 12416524441) (lf 12416524441)) (node (lf 68725718605901) (lf 1098955282677751820) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727732084845) (lf 8707809035685718540300) (lf 68727732084845) (lf 68727732084845))))) (node (node (node (node (lf 155655) (lf 9445872513900345131228) (lf 9002758786880050085908) (lf 155655)) (node (lf 121508719730843) (lf 1135014318682636312) (lf 121508719730843) (lf 121508719730843)) (node (lf 1548349) (lf 9150593950447406153752) (lf 1548349) (lf 1548349)) (node (lf 121510733455517) (lf 1004413778584485924) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 9731907719) (lf 3178773) (lf 765702101975515172) (lf 9731907719)) (node (lf 10773348923200854310916) (lf 107214598144054) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99739700883462732043010058) (lf 1080956277062467624) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1876133) (lf 129749620613200) (lf 1876133) (lf 1876133))) (node (node (lf 13892706439) (lf 3260743) (lf 7231925411090868355114) (lf 13892706439)) (node (lf 59926403964965) (lf 684626313297985552) (lf 59926403964965) (lf 59926403964965)) (node (lf 102158438020456222141603906) (lf 8855256906177794457646) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104396091621) (lf 828737103596027912) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1237015) (lf 3277173) (lf 7305793462074738245692) (lf 1237015)) (node (lf 12684927125) (lf 9150593946049359642640) (lf 12684927125) (lf 12684927125)) (node (lf 999917328870719638) (lf 9298140914424935563348) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641205973) (lf 8707628891700623392780) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 1597587) (lf 2056431) (lf 9002812830075578630164) (lf 1597587)) (node (lf 221199) (lf 1135014318951071772) (lf 221199) (lf 221199)) (node (lf 516151) (lf 8264925057125391384604) (lf 516151) (lf 516151)) (node (lf 778319) (lf 1004423674591936554) (lf 778319) (lf 778319))) (node (node (lf 5033271307) (lf 3440927) (lf 9002839860469435924516) (lf 5033271307)) (node (lf 6715398561535624495238) (lf 116561319460940) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 51132458688581) (lf 9150593959243499175976) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577781927) (lf 6567671468958578475016) (lf 16577781927) (lf 16577781927))) (node (node (lf 79724123619464) (lf 3244369) (lf 8707854088174666743850) (lf 79724123619464)) (node (lf 96218744414351) (lf 6715371526736136437776) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206032956583854226) (lf 8265105211006091182126) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16040943823) (lf 891787498379329544) (lf 16040943823) (lf 16040943823))) (node (node (lf 1253401) (lf 3539325) (lf 8707809062073997606972) (lf 1253401)) (node (lf 101717107957927) (lf 7895963151853741735960) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900407449786155032) (lf 666607518017028104) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16577880279) (lf 7748461250260765179916) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 10000375941) (lf 17249018097) (lf 9002857866071852417044) (lf 10000375941)) (node (lf 1318945) (lf 95668450738220) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 9298140883638609985564) (lf 1728707) (lf 1728707)) (node (lf 876647) (lf 909834883244310596) (lf 876647) (lf 876647))) (node (node (lf 15944059559941) (lf 3260715) (lf 8707755005684329529380) (lf 15944059559941)) (node (lf 101716168335525) (lf 981901280086278228) (lf 101716168335525) (lf 101716168335525)) (node (lf 1695823) (lf 1080963973643681836) (lf 1695823) (lf 1695823)) (node (lf 2039977) (lf 7748299118475156291592) (lf 2039977) (lf 2039977))) (node (node (lf 12013723795) (lf 3490139) (lf 8117450195821876772914) (lf 12013723795)) (node (lf 7583670289) (lf 963849490866208784) (lf 7583670289) (lf 7583670289)) (node (lf 5704818709) (lf 8855446063959214129210) (lf 5704818709) (lf 5704818709)) (node (lf 7852679251) (lf 6789068428839538032652) (lf 7852679251) (lf 7852679251))) (node (node (lf 828746454143238280) (lf 878301992559493136) (lf 1062957271447371844) (lf 828746454143238280)) (node (lf 1515703) (lf 1134990677302935576) (lf 1515703) (lf 1515703)) (node (lf 8191345281055680184474) (lf 828739303625916428) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615675) (lf 7453376395475658784780) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11208351879) (lf 3178761) (lf 8707809040083765051412) (lf 11208351879)) (node (lf 1843361) (lf 136347495456812) (lf 1843361) (lf 1843361)) (node (lf 14430101703) (lf 6715398561528040243240) (lf 14430101703) (lf 14430101703)) (node (lf 1925315) (lf 1004423676470984774) (lf 1925315) (lf 1925315))) (node (node (lf 85771370446980) (lf 3391803) (lf 7231952430489609371686) (lf 85771370446980)) (node (lf 90068884532266470469812234) (lf 1135026965952036954) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53331750412365) (lf 1008922871206674476) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846250187) (lf 8707610875103090622472) (lf 16846250187) (lf 16846250187))) (node (node (lf 86321931657363) (lf 3309923) (lf 882806687403638840) (lf 86321931657363)) (node (lf 8929061901273685835922) (lf 954842291477512208) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098999269653364932) (lf 1080987063388209228) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727329300565) (lf 7453223273088327909388) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1286173) (lf 89620398571544) (lf 1098993765584617552) (lf 1286173)) (node (lf 16711622825) (lf 1008889885857775640) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057749) (lf 828743701672427540) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366077) (lf 9003074034455920082956) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1138821) (lf 9445872510601273245884) (lf 765693305882492948) (lf 1138821)) (node (lf 103914386137229) (lf 783715955829489692) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570745373) (lf 8264898035527627112476) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218653) (lf 1004423674189283364) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 9731907717) (lf 3293461) (lf 6936777502612443775012) (lf 9731907717)) (node (lf 1368103) (lf 1080971125167358006) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 8265069178910537269288) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443547845) (lf 1004423677276291154) (lf 16443547845) (lf 16443547845))) (node (node (lf 1140973581) (lf 3195211) (lf 7231970447087142141994) (lf 1140973581)) (node (lf 4094009381) (lf 8264825971336519286800) (lf 4094009381) (lf 4094009381)) (node (lf 102158438020456222074355730) (lf 954858784151928878) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 138554573168874) (lf 7453331357280361742344) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 5838675991) (lf 3375481) (lf 7453376421863937851452) (lf 5838675991)) (node (lf 846777896962130068) (lf 9298275985030361579536) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 6510272597) (lf 9298140915524447191126) (lf 6510272597) (lf 6510272597)) (node (lf 16980549861) (lf 7231925394598193938444) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 2483101701) (lf 1153058960071049438) (lf 7453313349478921994260) (lf 2483101701)) (node (lf 86441664369572614215221262) (lf 878301994170105896) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 17181409464) (lf 963856087936237596) (lf 17181409464) (lf 17181409464)) (node (lf 1827023) (lf 1004423675128807474) (lf 1827023) (lf 1827023))) (node (node (lf 9597722763) (lf 3195173) (lf 846766895268331556) (lf 9597722763)) (node (lf 8486322024707295297670) (lf 123158389325900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458688525) (lf 9298275998224501112872) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175128745) (lf 7453115184498247565320) (lf 16175128745) (lf 16175128745))) (node (node (lf 1204243) (lf 3195219) (lf 7453313365971596410930) (lf 1204243)) (node (lf 96218677297294) (lf 7822176171160722800656) (lf 96218677297294) (lf 96218677297294)) (node (lf 5704933445) (lf 8855446057362144362542) (lf 5704933445) (lf 5704933445)) (node (lf 16040714415) (lf 9002920909869565952008) (lf 16040714415) (lf 16040714415))) (node (node (lf 3825410057) (lf 3441023) (lf 7453376426261984362564) (lf 3825410057)) (node (lf 1107986675685277862) (lf 9297915701458217795608) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 67626206978075) (lf 882780300131205128) (lf 67626206978075) (lf 67626206978075)) (node (lf 16577650871) (lf 7305757406889440149516) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13221666949) (lf 2105585) (lf 7748515297854340235284) (lf 13221666949)) (node (lf 2214797329) (lf 13086851116) (lf 2214797329) (lf 2214797329)) (node (lf 11953940561512599404548) (lf 9150666010240467468316) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 942115) (lf 945863679390810175) (lf 942115) (lf 942115))) (node (node (lf 42334217805837) (lf 3277107) (lf 8117477209723059650596) (lf 42334217805837)) (node (lf 12416524455) (lf 1117009268907638868) (lf 12416524455) (lf 12416524455)) (node (lf 100949364644900102929465414) (lf 1080966172666970156) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8255283307) (lf 6125057697579801018376) (lf 8255283307) (lf 8255283307))) (node (node (lf 14161436819) (lf 3277149) (lf 891810588123512882) (lf 14161436819)) (node (lf 32439284424723) (lf 1134986279256424464) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327672045589) (lf 981901273039798348) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577896691) (lf 666609716033650700) (lf 16577896691) (lf 16577896691))) (node (node (lf 3959660571) (lf 954870333050617872) (lf 9002956971651933814852) (lf 3959660571)) (node (lf 12416639145) (lf 7822203197156533583896) (lf 12416639145) (lf 12416639145)) (node (lf 1810525) (lf 76972189941772) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 7748542315054057996300) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13356032135) (lf 3293449) (lf 9003074038853966594068) (lf 13356032135)) (node (lf 417827) (lf 819750800632234030) (lf 417827) (lf 417827)) (node (lf 14430036103) (lf 8264925063722461151272) (lf 14430036103) (lf 14430036103)) (node (lf 1597603) (lf 122609103142986) (lf 1597603) (lf 1597603))) (node (node (lf 3154255887) (lf 3277117) (lf 7305757421183091310630) (lf 3154255887)) (node (lf 129205167022219) (lf 1117015865977405536) (lf 129205167022219) (lf 129205167022219)) (node (lf 53331750412305) (lf 1008923970718318636) (lf 53331750412305) (lf 53331750412305)) (node (lf 1941613) (lf 8707628889501600137224) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670547) (lf 3178861) (lf 891813886658396216) (lf 117108525670547)) (node (lf 16443187379) (lf 1134986279256686608) (lf 16443187379) (lf 16443187379)) (node (lf 1098999269653250196) (lf 1135043453861691468) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13724918087124272316500) (lf 9002749775282748817420) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 33537050976269) (lf 878301993096364056) (lf 9003002015344788996178) (lf 33537050976269)) (node (lf 33539064487979) (lf 7896134288639582126104) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057693) (lf 891794096455729172) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419772) (lf 6789140490831622602772) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1138823) (lf 974943) (lf 6789203541226405904404) (lf 1138823)) (node (lf 6936696433977169445004) (lf 954870333855924252) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16980091067) (lf 837755296490553372) (lf 16980091067) (lf 16980091067)) (node (lf 9298167940976811344028) (lf 882796792805621798) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 10268844169) (lf 3490073) (lf 801730898994544676) (lf 10268844169)) (node (lf 88859811084653856798556166) (lf 954870335869190202) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982089117834) (lf 8043735271623384268840) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13208400242012120989734) (lf 1062970465587028060) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 44531361882121) (lf 3342667) (lf 8707709972986590625834) (lf 44531361882121)) (node (lf 7315365933) (lf 6198808649475800924176) (lf 7315365933) (lf 7315365933)) (node (lf 133605361361107) (lf 1135002771931103278) (lf 133605361361107) (lf 133605361361107)) (node (lf 7584211023) (lf 8707709954294892953608) (lf 7584211023) (lf 7584211023))) (node (node (lf 12282175639) (lf 3506553) (lf 9002902924058358759484) (lf 12282175639)) (node (lf 1098981675118133396) (lf 7600761203478323494936) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 6510272537) (lf 9150666042126304673878) (lf 6510272537) (lf 6510272537)) (node (lf 2023543) (lf 8117369110137863028748) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630618117) (lf 8658067553) (lf 8707691946493453205524) (lf 4630618117)) (node (lf 1826977) (lf 963877533915988008) (lf 1826977) (lf 1826977)) (node (lf 1597507) (lf 1134992876326453276) (lf 1597507) (lf 1597507)) (node (lf 140752589668572) (lf 101161445752888) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 11476787339) (lf 3326245) (lf 7305793448880598712356) (lf 11476787339)) (node (lf 22542605918217) (lf 954876383787122766) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 954858784151683116) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712081637) (lf 9002641686692668473352) (lf 16712081637) (lf 16712081637))) (node (node (lf 3422773267) (lf 3342675) (lf 7231970451485188653106) (lf 3422773267)) (node (lf 3154485289) (lf 9150341744470226436112) (lf 3154485289) (lf 3154485289)) (node (lf 64327672045651) (lf 9298239972726016966702) (lf 64327672045651) (lf 64327672045651)) (node (lf 70926084186193) (lf 8707809033486695284744) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 101715094462601) (lf 95668450910254) (lf 8707755023276515573828) (lf 101715094462601)) (node (lf 1515577) (lf 83567984345112) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 122604673957896) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259515448) (lf 9002857861673805905932) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 8707754996888236507156) (lf 2617319431)) (node (lf 10805813393) (lf 119859854393388) (lf 10805813393) (lf 10805813393)) (node (lf 1026937276495052932) (lf 92364077367336) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990885) (lf 1062957271447494724) (lf 1990885) (lf 1990885))) (node (node (lf 81000834017453136196747268) (lf 3424567) (lf 1098968476817162276) (lf 81000834017453136196747268)) (node (lf 11342749833) (lf 1008923977362178134) (lf 11342749833) (lf 11342749833)) (node (lf 113813078204559) (lf 123151745384492) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255266891) (lf 738665111048454152) (lf 8255266891) (lf 8255266891))) (node (node (lf 15944596496389) (lf 3375457) (lf 945853783786258482) (lf 15944596496389)) (node (lf 11289920815357025861650) (lf 9150368766067990708240) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510330785941) (lf 981902372551442508) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880275) (lf 9002677717688710758412) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537361547) (lf 1008913528579162128) (lf 8707773038774536716358) (lf 10537361547)) (node (lf 136901614297241) (lf 9150368770466037219352) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332555816989) (lf 1004423672578670604) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250203) (lf 945832893065330700) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 22541666230281) (lf 3244301) (lf 747687703466000420) (lf 22541666230281)) (node (lf 1466531) (lf 954858789453594670) (lf 1466531) (lf 1466531)) (node (lf 13356277897) (lf 8855256902879259574312) (lf 13356277897) (lf 13356277897)) (node (lf 7315693637) (lf 1004423676739420234) (lf 7315693637) (lf 7315693637))) (node (node (lf 5301985295) (lf 3195205) (lf 7748515307749944885286) (lf 5301985295)) (node (lf 1053944578863022218) (lf 1135039060579942512) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843418129) (lf 1135026961187029036) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722466349) (lf 7305712368694143107080) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108525703317) (lf 3309933) (lf 945857082321141816) (lf 117108525703317)) (node (lf 12013838485) (lf 9150512881256066826256) (lf 12013838485) (lf 12013838485)) (node (lf 5839151127) (lf 9150548944137946316878) (lf 5839151127) (lf 5839151127)) (node (lf 136905641320661) (lf 747674509326467084) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 85835946946058649289785356) (lf 954870333587488792) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916399648939) (lf 7896161310237346398232) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718491165) (lf 945837291984273428) (lf 68725718491165) (lf 68725718491165)) (node (lf 139105067180221) (lf 7748371182666264117268) (lf 139105067180221) (lf 139105067180221)))))) (node (node (node (node (node (lf 155653) (lf 139104664527069) (lf 7231871355800711905300) (lf 155653)) (node (lf 86322065875085) (lf 1008913529116033048) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126003273486450842) (lf 9150548914451132366872) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103322218715) (lf 882795693293994020) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 9740061028098951421958) (lf 3391763) (lf 7231889378995314442276) (lf 9740061028098951421958)) (node (lf 10773348923201055662114) (lf 1116988376039227438) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 50033081294923) (lf 927833887450169384) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941733) (lf 122609640030288) (lf 1941733) (lf 1941733))) (node (node (lf 11745222795) (lf 3162439) (lf 1062940778772955174) (lf 11745222795)) (node (lf 7315234859) (lf 6420151563962208682000) (lf 7315234859) (lf 7315234859)) (node (lf 12396716473473078771728) (lf 1135039055815114796) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 110016824868412175078228012) (lf 9002812823478508863496) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14295474325) (lf 3178869) (lf 8707809059874974351416) (lf 14295474325)) (node (lf 12416491669) (lf 9150548910053085855760) (lf 12416491669) (lf 12416491669)) (node (lf 118211661586583) (lf 9150666037728258162766) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028069) (lf 7305676342096147333132) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 1335435) (lf 2105583) (lf 801722102901522452) (lf 1335435)) (node (lf 8117414157133615890572) (lf 1080971123422527516) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16980091037) (lf 1080949679992438812) (lf 16980091037) (lf 16980091037)) (node (lf 794719) (lf 891806191083634730) (lf 794719) (lf 794719))) (node (node (lf 1006739467) (lf 3522845) (lf 7231952429390097743908) (lf 1006739467)) (node (lf 100616656707719) (lf 1080971125435793466) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132727140427) (lf 9150548923247225389096) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040911047) (lf 5460866824533992112136) (lf 16040911047) (lf 16040911047))) (node (node (lf 88520417976457) (lf 3539279) (lf 8707773023381373927466) (lf 88520417976457)) (node (lf 59927477723149) (lf 9150287701274697891856) (lf 59927477723149) (lf 59927477723149)) (node (lf 8929206034056162730178) (lf 8265096203806836424750) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175194343) (lf 8117450172732132589576) (lf 16175194343) (lf 16175194343))) (node (node (lf 14429642887) (lf 3416479) (lf 1062952873400860732) (lf 14429642887)) (node (lf 93696104730989123407855638) (lf 6862945483724127797272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967193) (lf 9298240000213807661152) (lf 8120967193) (lf 8120967193)) (node (lf 16712130791) (lf 7305739392490930634764) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 10000343173) (lf 17249050865) (lf 846758099175309332) (lf 10000343173)) (node (lf 1826967) (lf 1116999921246863400) (lf 1826967) (lf 1826967)) (node (lf 1614019) (lf 8265105201110486532124) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 103360469008444) (lf 843877) (lf 843877))) (node (node (lf 7453250302387237781643) (lf 3326247) (lf 8707745998485074772004) (lf 7453250302387237781643)) (node (lf 2751766537) (lf 1117005970372755534) (lf 2751766537) (lf 2751766537)) (node (lf 51132458639373) (lf 100060658843692) (lf 51132458639373) (lf 51132458639373)) (node (lf 2040049) (lf 6936642379230459625480) (lf 2040049) (lf 2040049))) (node (node (lf 10403094675) (lf 3391835) (lf 7453367409167124955186) (lf 10403094675)) (node (lf 7583686673) (lf 79169937834000) (lf 7583686673) (lf 7583686673)) (node (lf 7852499029) (lf 9150666024534118629430) (lf 7852499029) (lf 7852499029)) (node (lf 17248952557) (lf 6051198665889813790732) (lf 17248952557) (lf 17248952557))) (node (node (lf 6789122479188201341064) (lf 89619861700624) (lf 8707773037675025088580) (lf 6789122479188201341064)) (node (lf 1405154423445192728) (lf 1008889885857513496) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 138003407855819) (lf 1098953083654496264) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018041) (lf 8117450174931155845132) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 1062930883168305172) (lf 10134560903)) (node (lf 15100813465) (lf 131954482479148) (lf 15100813465) (lf 15100813465)) (node (lf 12027736546106338197510) (lf 1080956277062205480) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892547) (lf 122608834707526) (lf 1892547) (lf 1892547))) (node (node (lf 702640716170477700) (lf 3309881) (lf 8707628905994274553894) (lf 702640716170477700)) (node (lf 32438613270539) (lf 1008926176385433690) (lf 32438613270539) (lf 32438613270539)) (node (lf 1071978770998050958) (lf 1080977167783411756) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 15906726059) (lf 6936723444023752441864) (lf 15906726059) (lf 15906726059))) (node (node (lf 10182981044251920580612) (lf 3514795) (lf 9003074055346641010738) (lf 10182981044251920580612)) (node (lf 16308986035) (lf 8855274904083629555728) (lf 16308986035) (lf 16308986035)) (node (lf 121510330671253) (lf 1080983764853276748) (lf 121510330671253) (lf 121510330671253)) (node (lf 9224480056519836713138) (lf 6936714439023520940044) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14698111115) (lf 734172511369134104) (lf 8707809069770579001418) (lf 14698111115)) (node (lf 16711622825) (lf 927825091357147160) (lf 16711622825) (lf 16711622825)) (node (lf 51133398229021) (lf 738671709124853780) (lf 51133398229021) (lf 51133398229021)) (node (lf 68727732084797) (lf 9002956940865608237068) (lf 68727732084797) (lf 68727732084797))))) (node (node (node (node (lf 155659) (lf 9445872513900345131196) (lf 6789167512429386874900) (lf 155659)) (node (lf 88521223348365) (lf 878294296783290396) (lf 88521223348365) (lf 88521223348365)) (node (lf 33539064438813) (lf 9150666008041444212760) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053766813) (lf 90166329475108) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 10268778631) (lf 3195157) (lf 8707628904894762926116) (lf 10268778631)) (node (lf 11342749829) (lf 963877534855512118) (lf 11342749829) (lf 11342749829)) (node (lf 99740291179273090748661770) (lf 1116985074618302504) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443613413) (lf 129757338239056) (lf 16443613413) (lf 16443613413))) (node (node (lf 13892968591) (lf 3293511) (lf 9002812842170206535722) (lf 13892968591)) (node (lf 33538124898317) (lf 7600743184681767469072) (lf 33538124898317) (lf 33538124898317)) (node (lf 102157552558725185994768402) (lf 8264979110216524578862) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135039063399416036) (lf 8707691939896383438856) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1677910035) (lf 3309941) (lf 7748515319844572790844) (lf 1677910035)) (node (lf 16443220133) (lf 9298167898639304491024) (lf 16443220133) (lf 16443220133)) (node (lf 1108007568553951382) (lf 8855446078252865290324) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114405) (lf 9002776796880513089548) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 7158066364012550996100) (lf 2056415) (lf 6936804515414115024916) (lf 7158066364012550996100)) (node (lf 778267) (lf 92369915838504) (lf 778267) (lf 778267)) (node (lf 516143) (lf 8855220867485170778140) (lf 516143) (lf 516143)) (node (lf 1843423) (lf 1062942977796333610) (lf 1843423) (lf 1843423))) (node (node (lf 2885804043) (lf 3490079) (lf 7231970443788607258660) (lf 2885804043)) (node (lf 8486322024707362447522) (lf 117660831105100) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928551710789) (lf 9298167911833444024360) (lf 59928551710789) (lf 59928551710789)) (node (lf 15503777959) (lf 6789032397843495747592) (lf 15503777959) (lf 15503777959))) (node (node (lf 87970662170764) (lf 3293521) (lf 6936804531906789441586) (lf 87970662170764)) (node (lf 131403384971431) (lf 6862945479326081286160) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206034056095482002) (lf 9150548926545760272430) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040943791) (lf 8707754990291166740488) (lf 16040943791) (lf 16040943791))) (node (node (lf 31337759285257) (lf 3359103) (lf 9002956967253887303740) (lf 31337759285257)) (node (lf 101717107859607) (lf 8264898033328603856920) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248285167640) (lf 738665112055087112) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16577880247) (lf 8117396131735627300876) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11074117765) (lf 17249018081) (lf 7305793440084505690132) (lf 11074117765)) (node (lf 2214830105) (lf 95662008287276) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 8855446047466539712540) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 1004413780731969604) (lf 942183) (lf 942183))) (node (node (lf 24740957921293) (lf 3309867) (lf 9002902910864219226148) (lf 24740957921293)) (node (lf 92919941079177) (lf 1008922875703066708) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523139655) (lf 1116992771199516716) (lf 44535523139655) (lf 44535523139655)) (node (lf 1117024664420122792) (lf 8117233999950018412552) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 14161207443) (lf 3539291) (lf 8707746006181656166450) (lf 14161207443)) (node (lf 7583637521) (lf 1008885487811002384) (lf 7583637521) (lf 7583637521)) (node (lf 7852433429) (lf 963883575726948428) (lf 7852433429) (lf 7852433429)) (node (lf 7852679219) (lf 6936642381429482881036) (lf 7852679219) (lf 7852679219))) (node (node (lf 828750302635278472) (lf 878304191582781456) (lf 1098986069003206724) (lf 828750302635278472)) (node (lf 12416639145) (lf 6862972505321892069400) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029675162) (lf 882782499154460684) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 891789697402585100) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 13355835527) (lf 3211529) (lf 9002956945263654748180) (lf 13355835527)) (node (lf 303139) (lf 136352529055788) (lf 303139) (lf 303139)) (node (lf 15503843527) (lf 783718699239850024) (lf 15503843527) (lf 15503843527)) (node (lf 1925283) (lf 1062958370959122502) (lf 1925283) (lf 1925283))) (node (node (lf 85771571798148) (lf 3440955) (lf 828753596270444582) (lf 85771571798148)) (node (lf 102816082649227) (lf 1080987066810892384) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843434573) (lf 1080980466318344236) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846250155) (lf 6789167505832317108232) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268876947) (lf 3424615) (lf 7748515317645549535288) (lf 10268876947)) (node (lf 12685090995) (lf 963849490866470928) (lf 12685090995) (lf 12685090995)) (node (lf 990909030104334484) (lf 1117015860944044108) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 112434676557187077582389332) (lf 738667310071709708) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 15944730714125) (lf 107212584615960) (lf 1062970465587003472) (lf 15944730714125)) (node (lf 16711622809) (lf 1080947480969445400) (lf 16711622809) (lf 16711622809)) (node (lf 53332555767837) (lf 846758098034458644) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329235005) (lf 6125057704176870785044) (lf 68727329235005) (lf 68727329235005))))) (node (node (node (node (lf 1204357) (lf 1056863) (lf 8117333085738890510356) (lf 1204357)) (node (lf 121506572181645) (lf 878301993364799516) (lf 121506572181645) (lf 121506572181645)) (node (lf 11658900734477227884572) (lf 8855193845887406506012) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 139103053717661) (lf 1062939679261450276) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 10268778629) (lf 3326229) (lf 7231925407792333471780) (lf 10268778629)) (node (lf 30239724216359) (lf 1116999922186387510) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416439435) (lf 8855364989270316662824) (lf 120410416439435) (lf 120410416439435)) (node (lf 15369543845) (lf 1062964968028889170) (lf 15369543845) (lf 15369543845))) (node (node (lf 1140973577) (lf 3244363) (lf 7305757423382114566186) (lf 1140973577)) (node (lf 3020201997) (lf 8855121781696298680336) (lf 3020201997) (lf 3020201997)) (node (lf 120410953392339) (lf 1008901980485681198) (lf 120410953392339) (lf 120410953392339)) (node (lf 138554371817700) (lf 846751502105542664) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5838921751) (lf 3408249) (lf 891816085681651772) (lf 5838921751)) (node (lf 1098981675520901284) (lf 6198808653873847435288) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 8120885333) (lf 8855446079352376918102) (lf 8120885333) (lf 8120885333)) (node (lf 16980549845) (lf 7305712370893166362636) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 4630585349) (lf 2105473) (lf 828743700665794580) (lf 4630585349)) (node (lf 1319067) (lf 878304193193394216) (lf 1319067) (lf 1319067)) (node (lf 140750106329248) (lf 981870486714155036) (lf 140750106329248) (lf 140750106329248)) (node (lf 1843297) (lf 1098976173398679602) (lf 1843297) (lf 1843297))) (node (node (lf 10403029131) (lf 3227941) (lf 7748479277853414228004) (lf 10403029131)) (node (lf 1384489) (lf 131954482479180) (lf 1384489) (lf 1384489)) (node (lf 59928551710733) (lf 819750793317302316) (lf 59928551710733) (lf 59928551710733)) (node (lf 2040039) (lf 630578719991365640) (lf 2040039) (lf 2040039))) (node (node (lf 3422724115) (lf 3227987) (lf 828760193340211250) (lf 3422724115)) (node (lf 130853629149350) (lf 7895963147455695224848) (lf 130853629149350) (lf 130853629149350)) (node (lf 7852433491) (lf 9150593962542034059310) (lf 7852433491) (lf 7852433491)) (node (lf 8855513644349823500462) (lf 990866690986868744) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 84626873552489231146975240) (lf 3473791) (lf 891820483728162884) (lf 84626873552489231146975240)) (node (lf 1107986675685277846) (lf 783709901133545496) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 104575551798932480008470554) (lf 909801897895477256) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9150697582724241866934) (lf 846753701128798220) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 13221798021) (lf 2105569) (lf 8117450179329202356244) (lf 13221798021)) (node (lf 6509830169) (lf 113262784528428) (lf 6509830169) (lf 6509830169)) (node (lf 11953940565910645915652) (lf 783718697226567720) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 106994141370981130044981282) (lf 945863680263340100) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 80999653353768227677749252) (lf 3309875) (lf 8707773020082839044132) (lf 80999653353768227677749252)) (node (lf 11342766217) (lf 1135023667417153620) (lf 11342766217) (lf 11342766217)) (node (lf 100949364644900102929465358) (lf 1116994970222805036) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742795) (lf 6272631650169745866760) (lf 7315742795) (lf 7315742795))) (node (node (lf 7748434236364146507923) (lf 3293533) (lf 9002902918560800620594) (lf 7748434236364146507923)) (node (lf 63225878470707) (lf 6715398548333900709904) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135043605) (lf 1008922871206674508) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846332147) (lf 7748299120674179547148) (lf 16846332147) (lf 16846332147))) (node (node (lf 6107144219) (lf 963877532305375248) (lf 8707854102468317904964) (lf 6107144219)) (node (lf 12416639129) (lf 7895990173451506008088) (lf 12416639129) (lf 12416639129)) (node (lf 53332555817045) (lf 122604942393356) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980598971) (lf 8117477196528920117260) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 7305658333200028598407) (lf 3326217) (lf 6789149506826970382372) (lf 7305658333200028598407)) (node (lf 1351843) (lf 878301994572759086) (lf 1351843) (lf 1351843)) (node (lf 127008023109831) (lf 8855220874082240544808) (lf 127008023109831) (lf 127008023109831)) (node (lf 8929278100447367282850) (lf 945866978798223434) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5301739535) (lf 3350935) (lf 8707709970787567370278) (lf 5301739535)) (node (lf 837765199679471754) (lf 1135030264486920288) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62127843434513) (lf 1080981565829988396) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722712109) (lf 9002776794681489833992) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 14295408787) (lf 3195245) (lf 8707755016679445807160) (lf 14295408787)) (node (lf 12685041829) (lf 7896134284241535614992) (lf 12685041829) (lf 12685041829)) (node (lf 1761367) (lf 8265096221399022469198) (lf 1761367) (lf 1761367)) (node (lf 13724936101522781798484) (lf 6272640659568023879692) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 51129237020685) (lf 89620398833688) (lf 9003074072938827055186) (lf 51129237020685)) (node (lf 67623924949019) (lf 8265069170114444247064) (lf 67623924949019) (lf 67623924949019)) (node (lf 68725718556749) (lf 909808494965243924) (lf 68725718556749) (lf 68725718556749)) (node (lf 114852675792889672658288700) (lf 6936714443421567451156) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1204359) (lf 909407) (lf 6936777493816350752788) (lf 1204359)) (node (lf 8117288054694580748428) (lf 963877533110681628) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685107357) (lf 85767007600668) (lf 12685107357) (lf 12685107357)) (node (lf 1135030266232520860) (lf 91265841102886) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 11342585993) (lf 3375389) (lf 7748434241857140441124) (lf 11342585993)) (node (lf 88859811120682653817520134) (lf 963877535123947578) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053955576127045770) (lf 8265096200508301541416) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1958119) (lf 1062972122370768988) (lf 1958119) (lf 1958119))) (node (node (lf 5435957261) (lf 3359055) (lf 9002857878166480322602) (lf 5435957261)) (node (lf 7315234829) (lf 702640709660016656) (lf 7315234829) (lf 7315234829)) (node (lf 120410819158163) (lf 7822347324439237607470) (lf 120410819158163) (lf 120410819158163)) (node (lf 7584210991) (lf 9002857859474782650376) (lf 7584210991) (lf 7584210991))) (node (node (lf 14429659287) (lf 3187075) (lf 7748542341442337062972) (lf 14429659287)) (node (lf 1098981675520786580) (lf 8264843990133075312664) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 8120885273) (lf 8855446081551400173658) (lf 8120885273) (lf 8120885273)) (node (lf 8121147447) (lf 8707664920497642422284) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2483200005) (lf 8658034801) (lf 9002839851673342902292) (lf 2483200005)) (node (lf 1269911) (lf 981891932425502760) (lf 1269911) (lf 1269911)) (node (lf 565315) (lf 8043708243428550230044) (lf 565315) (lf 565315)) (node (lf 123709958095008) (lf 1098979471933562936) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 13624270987) (lf 3162407) (lf 7453367401470543560740) (lf 13624270987)) (node (lf 3825541159) (lf 963883583041880142) (lf 3825541159) (lf 3825541159)) (node (lf 59929625501773) (lf 1008901980485435436) (lf 59929625501773) (lf 59929625501773)) (node (lf 1974501) (lf 6051198663690790535176) (lf 1974501) (lf 1974501))) (node (node (lf 5570256915) (lf 3178841) (lf 846774591849726002) (lf 5570256915)) (node (lf 3154485265) (lf 9297915697060171284496) (lf 3154485265) (lf 3154485265)) (node (lf 64327135158341) (lf 9298276001523035996206) (lf 64327135158341) (lf 64327135158341)) (node (lf 8657969261) (lf 9002956938666584981512) (lf 8657969261) (lf 8657969261))) (node (node (lf 88520954912905) (lf 878285499884830736) (lf 9002902928456405270596) (lf 88520954912905)) (node (lf 31339772715033) (lf 927825091356885016) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003542139091) (lf 945830694914506760) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130805) (lf 7305793435686459179020) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 4764803079) (lf 3227907) (lf 9002902902068126203924) (lf 4764803079)) (node (lf 1319069) (lf 123156241842220) (lf 1319069) (lf 1319069)) (node (lf 1630279) (lf 927833887449907240) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 1098986069003329604) (lf 1876163) (lf 1876163))) (node (node (lf 81000834017453136398098436) (lf 3506487) (lf 9002956954059747770404) (lf 81000834017453136398098436)) (node (lf 12416524425) (lf 1080981571400237142) (lf 12416524425) (lf 12416524425)) (node (lf 131405532717199) (lf 131948912148524) (lf 131405532717199) (lf 131405532717199)) (node (lf 7181262891) (lf 8117306057544056471560) (lf 7181262891) (lf 7181262891))) (node (node (lf 46731190542357) (lf 3408225) (lf 990889780731052082) (lf 46731190542357)) (node (lf 12550856883) (lf 9297942718657935556624) (lf 12550856883) (lf 12550856883)) (node (lf 134704470319301) (lf 1008923970718318668) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880243) (lf 6125057699778824273932) (lf 16577880243) (lf 16577880243))) (node (node (lf 12550643867) (lf 1080971122617221136) (lf 1098987168514834502) (lf 12550643867)) (node (lf 1515689) (lf 9297942723055982067736) (lf 1515689) (lf 1515689)) (node (lf 51133398294605) (lf 1062926485121654796) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846250171) (lf 990868890010124300) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 79790579942186610048679940) (lf 3260685) (lf 8117315080136474017828) (lf 79790579942186610048679940)) (node (lf 1351717) (lf 963877534318641198) (lf 1351717) (lf 1351717)) (node (lf 1630345) (lf 9150404808059149271080) (lf 1630345) (lf 1630345)) (node (lf 7315693605) (lf 1062960569982378058) (lf 7315693605) (lf 7315693605))) (node (node (lf 9731956875) (lf 3227973) (lf 8117450189224807006246) (lf 9731956875)) (node (lf 8633913991695749628042) (lf 1135043458626453624) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192721) (lf 1080987063388209196) (lf 62128917192721) (lf 62128917192721)) (node (lf 68726792233005) (lf 801715505831755784) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10268876933) (lf 3342701) (lf 990893079265935416) (lf 10268876933)) (node (lf 16443138197) (lf 8265096187314162008080) (lf 16443138197) (lf 16443138197)) (node (lf 7986667591) (lf 8265123242996786741326) (lf 7986667591) (lf 7986667591)) (node (lf 16712114419) (lf 8707610877302113878028) (lf 16712114419) (lf 16712114419))) (node (node (lf 85837127537679366701088780) (lf 963859940656201752) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 103916399583387) (lf 8855392002071987912728) (lf 103916399583387) (lf 103916399583387)) (node (lf 105181121531399715726983244) (lf 990873288258060308) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 139105067049149) (lf 8707601874500905631764) (lf 139105067049149) (lf 139105067049149)))))) (node (node (node (node (node (lf 286725) (lf 139104664527037) (lf 7748380189865518874644) (lf 286725)) (node (lf 103914386186381) (lf 1080971123154092056) (lf 103914386186381) (lf 103914386186381)) (node (lf 1126003273486385306) (lf 8265123213309972791320) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 123709890977949) (lf 891802892548751396) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 9740061028098951421956) (lf 3424531) (lf 7305676355290286866468) (lf 9740061028098951421956)) (node (lf 88255274378863047984037892) (lf 1116999921649516590) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829174317131) (lf 954855485617045544) (lf 58829174317131) (lf 58829174317131)) (node (lf 2007269) (lf 120952655151184) (lf 2007269) (lf 2007269))) (node (node (lf 13892706443) (lf 3211591) (lf 1098969576328790054) (lf 13892706443)) (node (lf 33538124898341) (lf 6715299469142098378768) (lf 33538124898341) (lf 33538124898341)) (node (lf 12396716473473078755344) (lf 1135043453861691436) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 110016824881924623227781164) (lf 7231952413996934955016) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 14295408773) (lf 3195253) (lf 9002956965054864048184) (lf 14295408773)) (node (lf 16443187365) (lf 8265123208911926280208) (lf 16443187365) (lf 16443187365)) (node (lf 135804116164759) (lf 8265105231896812109908) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104933028053) (lf 765688907835981836) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 1597579) (lf 2105567) (lf 7748434233061047418900) (lf 1597579)) (node (lf 270363) (lf 1116982328255512604) (lf 270363) (lf 270363)) (node (lf 16980091037) (lf 1116978477548273692) (lf 16980091037) (lf 16980091037)) (node (lf 778331) (lf 909820589593149482) (lf 778331) (lf 778331))) (node (node (lf 1812045835) (lf 3359007) (lf 828752496758816804) (lf 1812045835)) (node (lf 100617059360903) (lf 1116999922454822970) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928820162635) (lf 8265123222106065813544) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911015) (lf 6051162634893771505672) (lf 16040911015) (lf 16040911015))) (node (node (lf 720655664502898824) (lf 3178833) (lf 990885382684540970) (lf 720655664502898824)) (node (lf 1433647) (lf 756683905188560912) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 8855392014166615818286) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194319) (lf 8707745983091911983112) (lf 16175194319) (lf 16175194319))) (node (node (lf 14429905047) (lf 3441021) (lf 1098981670956695612) (lf 14429905047)) (node (lf 93696104730989123407757334) (lf 756688305382555672) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1549304248956272724) (lf 9298276037806919712880) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16712130775) (lf 7453313345080875483148) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 11074084997) (lf 17249050849) (lf 7748479269057321205780) (lf 11074084997)) (node (lf 1826959) (lf 1135014319756378152) (lf 1826959) (lf 1826959)) (node (lf 1630403) (lf 8265123215508996046876) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 1004423675799896124) (lf 876645) (lf 876645))) (node (node (lf 1155085) (lf 3162411) (lf 7453376408669798318116) (lf 1155085)) (node (lf 31338833158153) (lf 1135020368882270286) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928551661581) (lf 963870381587218476) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712081577) (lf 7231790284410349322248) (lf 16712081577) (lf 16712081577))) (node (node (lf 12013707411) (lf 3440987) (lf 882803388868755506) (lf 12013707411)) (node (lf 3020234769) (lf 927820693310373904) (lf 3020234769) (lf 3020234769)) (node (lf 6241820693) (lf 8265069188806141919290) (lf 6241820693) (lf 6241820693)) (node (lf 140753663541484) (lf 6272559594774731063308) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 720660063086346376) (lf 107212047745040) (lf 945863679390908484) (lf 720660063086346376)) (node (lf 11511308765289750265880) (lf 1080947480969183256) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 120410684874907) (lf 666609717040283660) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315284664) (lf 8707745985290935238668) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 11208302727) (lf 3326211) (lf 1098959680724140052) (lf 11208302727)) (node (lf 1319057) (lf 136347495268387) (lf 1319057) (lf 1319057)) (node (lf 12027736550504384708614) (lf 1116985074618040360) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892515) (lf 945864779774967878) (lf 1892515) (lf 1892515))) (node (node (lf 79174300680324) (lf 3326265) (lf 9002812839971183280166) (lf 79174300680324)) (node (lf 58827831877675) (lf 1080983770423492698) (lf 58827831877675) (lf 58827831877675)) (node (lf 1071978770998018190) (lf 1117005965339246636) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943819) (lf 747672310303211528) (lf 16040943819) (lf 16040943819))) (node (node (lf 10182981046450943836164) (lf 3539297) (lf 8707709980683172020280) (lf 10182981046450943836164)) (node (lf 16308920467) (lf 9150422809263519252496) (lf 16308920467) (lf 16308920467)) (node (lf 134705007206549) (lf 1117012562409111628) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007157) (lf 7231862344203410636812) (lf 2007157) (lf 2007157))) (node (node (lf 14698373275) (lf 878287699444989976) (lf 8707854105766852788298) (lf 14698373275)) (node (lf 16711622809) (lf 954846689524023320) (lf 16711622809) (lf 16711622809)) (node (lf 68725718605853) (lf 747678908379611156) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889558077) (lf 8707854071681992327180) (lf 70926889558077) (lf 70926889558077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445872513900345000124) (lf 6936741465019331723284) (lf 77978150488493595035746308)) (node (lf 103914654638221) (lf 89620667007004) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860077) (lf 9298239960631389061144) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218709) (lf 122606553006116) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 11342520455) (lf 3227925) (lf 9002776810074652622884) (lf 11342520455)) (node (lf 15369314469) (lf 1008906383028650038) (lf 15369314469) (lf 15369314469)) (node (lf 99740291233316286277107722) (lf 1134999473396219944) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906676933) (lf 134148203995216) (lf 15906676933) (lf 15906676933))) (node (node (lf 1187857) (lf 3342663) (lf 6936804527508742930474) (lf 1187857)) (node (lf 59927477723179) (lf 7822104113566684741648) (lf 59927477723179) (lf 59927477723179)) (node (lf 102158438002440724053245970) (lf 8855274920576303972398) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135039063399416036) (lf 7231970428395444469768) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1677910023) (lf 3342709) (lf 8707746011679214305340) (lf 1677910023)) (node (lf 16443220117) (lf 9150666003643397701648) (lf 16443220117) (lf 16443220117)) (node (lf 1108007568553853078) (lf 9150666041026793046100) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114389) (lf 6789203536828359393292) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 872488965) (lf 2023663) (lf 7231952420594004721684) (lf 872488965)) (node (lf 778263) (lf 107213658357800) (lf 778263) (lf 778263)) (node (lf 12685090977) (lf 9150368772665060474908) (lf 12685090977) (lf 12685090977)) (node (lf 1827035) (lf 891810589130145842) (lf 1827035) (lf 1827035))) (node (node (lf 5033517067) (lf 3522847) (lf 7305757420083579682852) (lf 5033517067)) (node (lf 8486285992611741450374) (lf 119859854393420) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 42336231399437) (lf 9150666016837537234984) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712081639) (lf 6936606350433440595976) (lf 16712081639) (lf 16712081639))) (node (node (lf 87970662170760) (lf 3342673) (lf 7231952437086679138354) (lf 87970662170760)) (node (lf 131403384971407) (lf 756683907336044560) (lf 131403384971407) (lf 131403384971407)) (node (lf 1744981) (lf 8265123225404600696878) (lf 1744981) (lf 1744981)) (node (lf 16040911055) (lf 909801896888844296) (lf 16040911055) (lf 16040911055))) (node (node (lf 1677893641) (lf 3383707) (lf 8707854098070271393852) (lf 1677893641)) (node (lf 135802102669479) (lf 8855193843688383250456) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 846751500964691976) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 8707691942095406694412) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221601413) (lf 2105593) (lf 7453367392674450538516) (lf 13221601413)) (node (lf 2214830097) (lf 107214597963820) (lf 2214830097) (lf 2214830097)) (node (lf 11953940565911115702338) (lf 9150593952646429409308) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 942187) (lf 107758515519556) (lf 942187) (lf 942187))) (node (node (lf 42333143965709) (lf 3326257) (lf 909817290051633188) (lf 42333143965709)) (node (lf 11342766245) (lf 1008922877850550356) (lf 11342766245) (lf 11342766245)) (node (lf 61028197556295) (lf 102259682132012) (lf 61028197556295) (lf 61028197556295)) (node (lf 1925227) (lf 8707529810309797806088) (lf 1925227) (lf 1925227))) (node (node (lf 12013756563) (lf 3178845) (lf 9002893911361545863218) (lf 12013756563)) (node (lf 1369155862459154448) (lf 1080943082922672144) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 64327672045637) (lf 1008919572671742028) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255332403) (lf 7231790286609372577804) (lf 8255332403) (lf 8255332403))) (node (node (lf 828750302635262088) (lf 107212048007184) (lf 8117513256112264724548) (lf 828750302635262088)) (node (lf 12416639129) (lf 783709903146827800) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029609626) (lf 909804096918732812) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599027) (lf 8707754992490189996044) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 11208417415) (lf 3227913) (lf 8707854076080038838292) (lf 11208417415)) (node (lf 319523) (lf 138549404860460) (lf 319523) (lf 319523)) (node (lf 13893165191) (lf 7600842277067709333544) (lf 13893165191) (lf 13893165191)) (node (lf 1990851) (lf 1098987168514957382) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 3506491) (lf 9002839861568947552294) (lf 1171471)) (node (lf 129205167055019) (lf 1080987068958376032) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535523155985) (lf 1117009263874179116) (lf 44535523155985) (lf 44535523155985)) (node (lf 15772246187) (lf 6936741458422261956616) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108257235091) (lf 3506535) (lf 8707746009480191049784) (lf 117108257235091)) (node (lf 12416606373) (lf 1008885487811264528) (lf 12416606373) (lf 12416606373)) (node (lf 1098999269653364884) (lf 1135030259721961548) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13724936103172250681444) (lf 7748371178268217606156) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 33537051025421) (lf 783715955561054232) (lf 1098999263142838352) (lf 33537051025421)) (node (lf 136901614182553) (lf 1116976278525280280) (lf 136901614182553) (lf 136901614182553)) (node (lf 68725987057741) (lf 846758100181942292) (lf 68725987057741) (lf 68725987057741)) (node (lf 68726792364093) (lf 6272631656766815633428) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 1335429) (lf 1007727) (lf 8707628896098669903892) (lf 1335429)) (node (lf 121508719730837) (lf 107212853313564) (lf 121508719730837) (lf 121508719730837)) (node (lf 1548475) (lf 9150341751067296202780) (lf 1548475) (lf 1548475)) (node (lf 1135030266232520916) (lf 1098968476817285156) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 11342520453) (lf 3408153) (lf 7305712384087305895972) (lf 11342520453)) (node (lf 30239321546759) (lf 102265520750650) (lf 30239321546759) (lf 30239321546759)) (node (lf 129207314768011) (lf 9150512894450206359592) (lf 129207314768011) (lf 129207314768011)) (node (lf 1892455) (lf 1098993765584617535) (lf 1892455) (lf 1892455))) (node (node (lf 18143082815497) (lf 3260747) (lf 7453331375972059414570) (lf 18143082815497)) (node (lf 7315234853) (lf 9150269686876188377104) (lf 7315234853) (lf 7315234853)) (node (lf 133605092925651) (lf 1080959575597350958) (lf 133605092925651) (lf 133605092925651)) (node (lf 138554573168868) (lf 7748479262460251439112) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 10268893331) (lf 3424633) (lf 7748524327043827548220) (lf 10268893331)) (node (lf 1098981675520901268) (lf 702645107706527768) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 5839167513) (lf 9150593984532266614870) (lf 5839167513) (lf 5839167513)) (node (lf 16443547861) (lf 801717704855011340) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1409392645) (lf 8658067577) (lf 7748461254658811691028) (lf 1409392645)) (node (lf 1319063) (lf 107213658619944) (lf 1319063) (lf 1319063)) (node (lf 17181409440) (lf 1008892084881031196) (lf 17181409440) (lf 17181409440)) (node (lf 6510321745) (lf 882806688410271800) (lf 6510321745) (lf 6510321745))) (node (node (lf 11476770955) (lf 3260709) (lf 8117414159328276348964) (lf 11476770955)) (node (lf 2751782949) (lf 136352529055820) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140421) (lf 837765192095219756) (lf 51132727140421) (lf 51132727140421)) (node (lf 16711999657) (lf 8117197971152999383048) (lf 16711999657) (lf 16711999657))) (node (node (lf 5570207763) (lf 3277139) (lf 7748461271151486107698) (lf 5570207763)) (node (lf 130853629149326) (lf 8264898028930557345808) (lf 130853629149326) (lf 130853629149326)) (node (lf 5704933397) (lf 9298167915131978907694) (lf 5704933397) (lf 5704933397)) (node (lf 1974385) (lf 1062924286098538504) (lf 1974385) (lf 1974385))) (node (node (lf 84122774184073) (lf 3506559) (lf 7748524331441874059332) (lf 84122774184073)) (node (lf 1107986675685179542) (lf 819738698689380376) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 104576584825608357357961242) (lf 1004413776705437704) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2039929) (lf 7748479264659274694668) (lf 2039929) (lf 2039929)))) (node (node (node (lf 7231862348606289805445) (lf 3162371) (lf 8707745989688981749780) (lf 7231862348606289805445)) (node (lf 6509830161) (lf 116561319460908) (lf 6509830161) (lf 6509830161)) (node (lf 97926681115943859833552900) (lf 819747494782402600) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 990899676537126980) (lf 1892581) (lf 1892581))) (node (node (lf 81000834017446539126980612) (lf 3326259) (lf 990882084149657636) (lf 81000834017446539126980612)) (node (lf 101716168319113) (lf 981902379597906006) (lf 101716168319113) (lf 101716168319113)) (node (lf 100949364644900102929432590) (lf 113254932774956) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742763) (lf 6789140484234552836104) (lf 7315742763) (lf 7315742763))) (node (node (lf 1220629) (lf 3342685) (lf 909824986633027634) (lf 1220629)) (node (lf 11289920815357227327522) (lf 8264925050528321617936) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 121510330785989) (lf 1117009263874179148) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443662547) (lf 8117234002149041668108) (lf 16443662547) (lf 16443662547))) (node (node (lf 6107389979) (lf 981891930814890000) (lf 9003002007648207601732) (lf 6107389979)) (node (lf 16711622839) (lf 8264925054926368129048) (lf 16711622839) (lf 16711622839)) (node (lf 53332555817037) (lf 945832893937762316) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846315739) (lf 8707773006888699510796) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1122313) (lf 3440907) (lf 6936723459416915230756) (lf 1122313)) (node (lf 1368227) (lf 837765199141748782) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 9150368779262130241576) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 1004418179181199434) (lf 1876069) (lf 1876069))) (node (node (lf 5301723147) (lf 3547567) (lf 7453367402570055188518) (lf 5301723147)) (node (lf 1053944579064422562) (lf 1117024662070427760) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62128917192781) (lf 1117010363385823276) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727060930637) (lf 6936777487219280986120) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 86321931657349) (lf 3244397) (lf 909828285167910968) (lf 86321931657349)) (node (lf 12685041813) (lf 8265069165716397735952) (lf 12685041813) (lf 12685041813)) (node (lf 5839151175) (lf 8265105228598277226574) (lf 5839151175) (lf 5839151175)) (node (lf 13724936103172250566740) (lf 6936723446222775697420) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 51131384569877) (lf 107212584878104) (lf 9003074078436385194076) (lf 51131384569877)) (node (lf 94905178124558541550665754) (lf 8855364980474223640600) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51132995575837) (lf 1004413777510744084) (lf 51132995575837) (lf 51132995575837)) (node (lf 114852675792889672121417788) (lf 7305649324896429572116) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1335431) (lf 115457138689183988937637950) (lf 7231925398996240449556) (lf 1335431)) (node (lf 8117414157133615939732) (lf 981891931620196380) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16980091067) (lf 963856087935975452) (lf 16980091067) (lf 16980091067)) (node (lf 1135028616763703452) (lf 1004423674323501094) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 11342651529) (lf 3391773) (lf 8707664933691781955620) (lf 11342651529)) (node (lf 100617059377319) (lf 1008908582051905594) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173196812426) (lf 8855392010868080934952) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2023655) (lf 1098999263142862940) (lf 2023655) (lf 2023655))) (node (node (lf 5435957257) (lf 3408207) (lf 882798990822244394) (lf 5435957257)) (node (lf 33538124849165) (lf 6420169578360718196752) (lf 33538124849165) (lf 33538124849165)) (node (lf 133604958691475) (lf 8265069182209072152622) (lf 133604958691475) (lf 133604958691475)) (node (lf 7449927727) (lf 7453367386077380771848) (lf 7449927727) (lf 7449927727))) (node (node (lf 12282159251) (lf 3219847) (lf 8707773033276978577468) (lf 12282159251)) (node (lf 1499191) (lf 8855139800492854706200) (lf 1499191) (lf 1499191)) (node (lf 8120967253) (lf 9150593986731289870426) (lf 8120967253) (lf 8120967253)) (node (lf 7986798647) (lf 9002812825677532119052) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 4630683653) (lf 8658034785) (lf 7231970434992514236436) (lf 4630683653)) (node (lf 1269903) (lf 1008898686447255592) (lf 1269903) (lf 1269903)) (node (lf 581699) (lf 8265069172313467502620) (lf 581699) (lf 581699)) (node (lf 1153045214564941984) (lf 882808887433527356) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 11476885643) (lf 3211559) (lf 882795692287361060) (lf 11476885643)) (node (lf 2751782921) (lf 1008919577168183374) (lf 2751782921) (lf 2751782921)) (node (lf 51132727140365) (lf 1080959575597105196) (lf 51132727140365) (lf 51132727140365)) (node (lf 2040037) (lf 6272559592575707807752) (lf 2040037) (lf 2040037))) (node (node (lf 5570453523) (lf 3211609) (lf 8707709977384637136946) (lf 5570453523)) (node (lf 7583686701) (lf 783705503087034384) (lf 7583686701) (lf 7583686701)) (node (lf 46734814781461) (lf 8265069186607118663734) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584194641) (lf 8707854069482969071624) (lf 7584194641) (lf 7584194641))) (node (node (lf 101715631349909) (lf 878287698908119056) (lf 909834882237677636) (lf 101715631349909)) (node (lf 66524279136297) (lf 954846689523761176) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733439131) (lf 990866691188293640) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130745) (lf 7453367388276404027404) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 2617368583) (lf 3260675) (lf 909808493958610964) (lf 2617368583)) (node (lf 15100813469) (lf 123158389325868) (lf 15100813469) (lf 15100813469)) (node (lf 47834057990151) (lf 954855485616783400) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876131) (lf 909835982755938374) (lf 1876131) (lf 1876131))) (node (node (lf 86321394720907) (lf 3522871) (lf 8707854084876131860516) (lf 86321394720907)) (node (lf 828755251310133384) (lf 1117010368419266646) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131405532684431) (lf 136347495530540) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040960235) (lf 8707601867903835865096) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182728842672787832836) (lf 3440993) (lf 1098976173398556722) (lf 10182728842672787832836)) (node (lf 12282388627) (lf 8264961079325340647440) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 1117010363385823308) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315731) (lf 6272631652368769122316) (lf 16846315731) (lf 16846315731))) (node (node (lf 14698127515) (lf 1116999919636250640) (lf 8117513257211776352326) (lf 14698127515)) (node (lf 1515673) (lf 7600878297068635340824) (lf 1515673) (lf 1515673)) (node (lf 68725718605909) (lf 1062926485121916940) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846119099) (lf 1062926485121794060) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 9739988966106397196292) (lf 3293453) (lf 8707610890496253411364) (lf 9739988966106397196292)) (node (lf 24741763391493) (lf 1008901984982138926) (lf 24741763391493) (lf 24741763391493)) (node (lf 1613961) (lf 8264979106917989695528) (lf 1613961) (lf 1613961)) (node (lf 7852564549) (lf 1062972121162809418) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731956871) (lf 3260741) (lf 8707745999584586399782) (lf 9731956871)) (node (lf 3020251173) (lf 5756068777307456864272) (lf 3020251173) (lf 3020251173)) (node (lf 12396716473473078771788) (lf 1117015860944044076) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 110016824881924623630630956) (lf 7748434226463977652232) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 117108257235077) (lf 3285391) (lf 1062950674377605176) (lf 117108257235077)) (node (lf 12685090981) (lf 8855391997673941401616) (lf 12685090981) (lf 12685090981)) (node (lf 5839052823) (lf 8855446074954330406990) (lf 5839052823) (lf 5839052823)) (node (lf 139104664576213) (lf 6789167508031340363788) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 85837127663781805736280084) (lf 963877532842246168) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001394393259) (lf 8043744270026546003992) (lf 138001394393259) (lf 138001394393259)) (node (lf 105180088500219139439820828) (lf 1004423673115541524) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 141304224719069) (lf 9002749779680795328532) (lf 141304224719069) (lf 141304224719069)))))))
set_option maxRecDepth 524288 in
private def p33404 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d6635186cca6af3b1475781f51e314d56033804501414d4e33a86cd25564a1297bc69525ed4d4682c853723a54d3e83891d70a7e47ca9a6c8231052202a9a5c43d007e059497c8454a693112c2228570a68f18c43d784710b1d44263189213265e1ebc2c75101a016442429f9100a68b09940e4534388921bbc33a53418cca0084158463f8c5a0994423863ea67f08d411e81c4a67b011c03380a0a677099431f533980aa116a99bc1490a554cd600c802101414cce996932ea6630074050532f80ce0ac2292c62f0c621492996c6ab0d4e20ca1acc27306b114a622581490a514cae3ea8404a50b21149425329909210d2993c44b0a514c9634880ec90e72564439532384ee1a8c156532184c6108c21a531f8dde030c17d531d84ba10c27c5cf8b1f020c147dc4f8b86360c047c552098632482298dc33526331cc4396867488a310f4228531784e202a4175464390a2190a98ac1b3035e3d2a989c85508714c4698893131f8a12b47f35313a6224c4c2558fc6a62712c4988cfd71faa130c7df530f897e12ec25491c2a61b047408f8eac9ddb3bb40d7900ca61720e43fa486588821b744329302a61312cc25791d4a60f00ec9805305846a08f40e3530384e202bc17553018cf6115a480c95912014bfe11a823d03994bf609b803d0a8248f497dd23702c9224e4ac8892a5f3240c44ac8f511294bde02a80eca4271ab490952f58d0a1a8c95552f390aa09ac21a52f190aa09ac21b52ef820204b2976c42525d7212421b52e98c4a210427e8638a5cf099c21b52e5887a12e433d8452a5c719e43f58704a5c319f436b82710152492417488c711614b7e39f90bea5bb1d342a6813502ca0d6496dc8d111154b66955884310654b5e1348290a5a3215496852d58f7e1f1441952d3835e15340b248d1933a2342098c1310df21bec6b7413199b61bdc680412b826208e409552d18c5a09ac32152cf820604a283cc2c5057e41e20e7c6750ef21c320e5c1cb046e073a966c1530a590e9621583a4a59700d422992c980fe4b1e43688faa58b1a2c07652c3806a114a960c44700da043423b52bf8756484a95ec68b2577013407652b98172126a95bc1df03b6126a95ac02d03b20922959c4fd09e22da20fec6250c7207f4958c95d113f269444f52af84c64ab60ce81cca5571f443e78674a553099c148c101025d03b613a829081d303a400980ec855f09dc15752a781721272909c27724254a9642783d708714a6695191cb253246fa951d2a3095e12b47ef52a3a3c6131c7e852a18dd6127424c80250fae19d2797cf211e6e12b4797529f8d0e1f0c366529d888e099c097806d020611da94dc1d50b714a6625a84ad1f811396319810d09c94a5e05c849ea52b1f5c28d85cca5273c8479b84c71d694a4694891cb098a3f7a948c4c309923f02947cfdd23da131c8e4528d8d0a1b8c388496392ca258a945c267025d4a26025814300594a1e0cd826307aa0732942c72310654a0e1358438844b040413381268447088c11a8224a4c319549308704a503155409a8166a4ff1a640308466a4fb09840e6527ba40649e60409277916621b64cf886ca4eb1ca43a3527386420a2a938c26910aa489a937c7d5106549b610c80ea851309b4144526ba4061c0c4bb88b4a4d31fa42648704a4cf00bc260811b01ad499642c88f8a4c720240d1526192e626744b4525f8fd2154c3ba524984da00e4924525d8daa1c0292dc2590391496692682130286048c071525781c608141068248a4ab01940318011249a494e1fe8248a4a3114c382924f91fa25de4c88976a49b083c09280e2a4971fac3ba486190c2262c3ba524986460a2a923c7b3034e0ed2488c911133a23e2143c03b04e20c243418286a48b06f40db8248a48719fc01f855508ad49063a28743106548fe2a0813702cd48f6340828aa4771ecc0d3858ca473059c91bc8b7112325fc4485235846625144d288a8a4671ef43e08832a46307d426480dca45f08e411b8339105e0eda916c729067148ae9158317062a3ae2915cea7063a3b7a914c0b701c5489e3168642a44b112491247078d460b4c1d6806f05611c0e38386470e05489637780c3093940b6912904b070e40b2912c38d06fe40f20a2c38d06ea40aa003c007000a48920a1c14502860922272c73309c9204e319873309d120464088821102548963a68358918b18cc272486990d22312911c8c3121b25644864905933a244242cc85912094876222921c918f2674463491390b6244a49bc19d0491239e43488e6920f218449b48d390c2234a42dc85b120d2196246886511994886019802f1ed9487e488899d12e522fe4cf88bea43b1a4c2b4845a923311e47e6486590ca246290dc68b0d123d9a45ec99d117923264c888c89107258438bc98311051c4e0d081a50059068e38b86590e25067e0d1819f005948660cc81970059485e3e981df0b9948563428746a42701cc15852118832483e12e8436812323a44d789a081130224048802ca41b0c5c18a82ff1f15482e870831d1ee5482618e8303223530162d0859f0b263012110c237047a08826afcbef1ada166c6af520783b6077c24f5205a40a45e42639168a40b12d4257916ea40709b4143436984ee198c1b482b2a40320840ee8404a3ff209c8fec06b00de09228fdc04f08b547e621e854b08a1) (ReplayFast.packedGroup 6 0x3929ddc6f7107217ec0ea87c9090a1fdc9dd85b8a79f227c45453cd8fee26ae45289aaa797040c09753c988da19d29e3c067055d4f1608184e708fa04ba9e1c83b0bde1bf49e0d3070c714efe35182aea77b097c9134129847e04a29ddc8f513514ec612893b0a77311ac27153b782ba07fa9dac82f0b1d4ece0808336a733184c9cc53b1a5d24ac410053af833a055c0e353ad82024e529d5c01b05f54ea60e98200a74f010c9d2c0b901d54e8e10092b10c714e864518200a73f0994913539d84d2190244bc89f112d4e6e1349226a733097c320539783aa1f2428485b6a72b1ca419b53938e660cda9c6c6a3265d4e0648388fea6a312bc85f533392fe25b2984c24303994c1e3fb897f12b94c0612e843880cb018c0328248914f218c45352fd8d424bd634286cca5c3098c21c52dd846625aa969c72709cd4b2e07192c380360282950c67f27014a6e235858ea5231f244c5528fa452038c0828332a50b1ca419a528391e2259a940c7f50cf21fda92bc04b24ad073e34681cea4ab006c92a5251887a494292cc04b24b11a9e13b86a6a4d309dc9c6525f84ee4cca926c27325b907f612881fca47b10f4965510984ee4422918d36926a147e601892d2937300dc91849b78cf2497a4dac67924d126ce948928e936312d498449af898e4c1a4d6c7d1250921960578864934b09dc97a49a384da4bf24cfc43d2601267619192e0933310f4961499190a61d1a4c5c6272535260e428928292cb00f491e4959808649324a5c44925410bae01f9280828b0e2c0a2428384da0a0a138c27105d50ba613882e88923110424846398c4a18e2230c43f08c1119e21f8466874f10ac1d3429d84de0a7214dc26f05351236220848c875310ac1d4428584da0a12145c26d05150d6e139835a86af09cc1ab4453887a114a47bc03f23f1113e21e844e88af10f422b450f8886143a231c43f08c5119621f846488d310fc234450b8886142a289c4430a251436221850c8b6b189c2da45b98c4e16e226ac62b09a9222647b888891e323dc47848df91ee237a119c965046505064b281409147259445148f592ca252a44dc9651135003e47a800e919f23d446748bb91ea22ea440c8f5110121d647a887491af23d446b486392b2218a4aac95912a924b64ac892c90ff256443f493992b224e24c0c9831301248e4c18922915b26644564877933221da433c9a510cd25fe4d289a2928b26944a248eb934a23aa457c9af115d22164d78884928726bc4a1491d935e2472474c9af11d123664d788d892e325fc4c5495392fe254a4a0c97f128123ce4bf88f291c725fc471495193222542495c991125524564c8891490f7264443d493f933e24fa494c99f125119564ce865490af267442b4931933a24c240fc9b5103d25be4dc881e92db26c440f496b936e207a4b4c9b3103d22be4d6881e8d3725c434d48ad92da1a6a455c96f0d3519564b48654914f25ac32a4233915a08ca444c8af0465221e4558232910b229c11941419112050243bc8870281219e4428140816321dc058400f90ce003a431c863001d217e42f800e90bb2174007485790ae003a939c26d0cf249ca9c8c0530aca116a1fbc42907ed0fe621483f88b6f189c2db44d38c56134a26bc62b09ad122e220848a891f1104247448988821222288c4430a214dde2229376a6c70b3c9b146438c5a190a99ec2cd26794c4e1359312a67718b499d532f84ee4cba8fdc44523f54ce62229338a68709e49a1533788964cda990c3df26414afe35692bea5d3095c97453038dba4c0a977c26725dd4ade22492b6a573112495c52cd8ec64b3294bc449252d490e21e9242a49319f492452a788924a9a93fc43f24fd4a563179294a42f183490b44e98c6613a217ac27905e90be613c82f885ef09e417b5373889247ea2e4c62f0b91116e222845a89431124250449b8892126a24cc4490931138e31984e289c318cc27044e78c66139a158c27705610ab613b82ac856709dc15942fb84f20bea296c44b0a59149e2258526855709dc15545918c6216422c7c6310b1d1636318858c86d709ec1b542fd84f20bf223bc44708ed1276224849c893f112424f452b889614aa2c4c6310b11162e318858a8ba318bc2e845cd8c5e17322e5c62f0b95173e31785cea40f1124903463d8c5a18f231dc62d0c7519063168640a6db111c9b943db87b64db29a0c691257514962258524a63f09e498f46738ce64d02976c25d25d948ee318923a8e0f09dc383521d80a648729c7c12f00d60aba44cc99911311a9e15582b10d4e0cda9c6c6a305614e2e199810902020282454c8a904654e2601f8454a70f059c9c2d2f908a9236e4cc88daa707098409753818ee64dfe22a937d92022632880c1352695401e8039100a6f7098c21b5379912626329bbc68f08b54dd6384870b0ce90cc6419833104914dce03986ad08ed4dc608481050059115621e8454a6df006432e80eca6db1ea49b5c19b07694ace27b92b2a6d314d42a6854920a543ee2a685492009401e9b490070aaa43ea9b4c5410a7a40129b3c10124594d960ce9346a6c709d435192c500220ac29b0c1d303fd4d7e128896703fe229647b88a4a6bb167c2ca8ca2a6b7168c2cf859518011c9639287230ce94d5e0cd83b0932f26644cb4ecda6ae3b340fb81f91d493b3676681f31d6d)) (q (ReplayFast.packedGroup 6 0x54ce32b86610e2154c60a3836aaa5f1b8c953552d8d1a20143cc51018aaa4402a95c05d010554a6a058288aa4f240422a55258152035aa42c28b1abf22e4480845285fb1bbc06182fc97d3357c6ae948517d1548e36e848caa43004422d4d5f8aea357c2cc859d17d5547e2668b68aa3b119c326850eaa37241c48555198d020a22a8bc01b01cd54562ce85a517012e165c28b170b362e2aa89d277240508ce31580fb046554460d78082aa1f1b8c94b550d80360392a85c04b2a1308549d255078366020aa82c6892721540ea05828aaa0316ec94b54ff815e1b7424754fd83620592a7cc69329f153ee3ab8798a9f3158c8fd54f78b3a143aa7ac1530ec60daaa79c6e30e1953c634491faa9df1f8438654ed835a2c0aa75c2d9257953a605480daa9cf0fcc36b9316a9cb21ec45a54e3816e0bd291bc03d02ca48dc14454e18ea204fc28754df85161dcca6ec971116d536e3a68772a9b31d5c99b54d788521f2c45754d5a7be480a3b0c27904ee0cd23aec7610eb9534e3e587f6a9a300f414154cf819e093c10054cd84ca067432088230b1d532e4129226a9931b9438653fb81f64fea9e4c8c509ce124c9e454c7833a071a113c96311ea18e411385b8a98b098c21854c380660b1c34094c1810649dc14454bf80b600d404192c708a152f60f387df0b9952ee42187870f8d52e642687c6a96f03f407f802c87ef074c3e583f6a96b09ac31e54b39076176431c47178bae121427591e083db093c4ad8961110a1c5c0f68120a3ff20948ff8338a9631e840ca83a6a95f099ca0ac3eb282952b619c93e1104a4842a38c41305c64faa8f3c26702024bbc8f383370666209421b843908420f74a3854ab8be60802a51d0b9058a3c6aa4ec24d293317ec9e651e784ce040497780b7293a525ca5183cb293210dc9548673016e09e40218067265e479c016866103c20beaa4cc26702024bbc05b949d292e5264a5154a991d625b2a4cc421082e0f2ca4c54a384ce040497780b7293a525c13c84390862208c20b82fb0cc219aca5192a8a94f17cc9e654a58d061152a51c04300ce527c99754a187c250564278438a79b10449e651e78ce6209c41091ff04920ac4a0a91e6a93f067c016835f0769527619c8825086e105c9f0436386c61012a4dc7130b1d526617d8661056200440755497813a4aa2944c0b704f24a22a4ac0b701d5524e3ce83c10f75522e78681af207504c6a45813119f952461e081910f3a0e9aa47c31d062e3d8aa46cfaf062a42a2a45c1311b4a1bf46b55489978a168c675541584f20bb4a0a84049843308467d85db185130862ec85f31841521e0d38590998f1f249e041938322064c66351e78cc20bea8e1d3111362470c26391e6a90b16946af414d82a2053412453c38f964f0aa41c6fb0dee341a625c5ef0be2175c625548197961bdc5e35479a8f21bec607547f8a2a1622a3ec175005951ee0c2821aa8f31bf437c8beca8ef4dac0cd8377039151d66b68beb0b463552a39c42325d551c61e586a728df004400d80eaa8db0f7c0e2546b84be184431e4b7ba8d62e2c2758b7aa8d713e42778d80a8d30774124541182161c9ca08546790421f643ee92150ce951960bd81c6a8c7518c6d18b8f09e63612a31d46309fa13d46c05463971613c45bd54618e660434273545f816e2282a2ec10328b7027409748a18dca0be2153c1950f4208cc46e83a482ff0424153833882df05bc0bf802c9133010c07141fb8a2a163208ac1d30852093c08a81fb02260464443889903690456450889d1132221408a81b4a88f1ccca2354598dda0beaa2bc25109ee4fb2a2ac7c90fed50d6a1a81fea8a7248c4b05451834e163aa27c34d0696319aa26c8df12dd4f0641d93c0a8974dc419c5449889611242e55447821a0ce2a22c4e5263e4e4aa21c889124951060ca87a125b950fe0f18248a87b2084412943b8b9e50e611f88c4a8570f4c21c8823104a50aaa1bc9ab040150d645188eea79b074c3e593cd04014f3e9e781fea86726ac3fa5431833a4a6aa17c42911d222141fb818b06a20ed2a16c23f0b9d50ae14f833904860eda9c9c10d272550a606b94279102240a431c86311995096045802ca7cf097c9f35423809e4ddaa10c04500ca00b2a0fc0650141507611f812ea83709a4321541991ea07543e482330af616daa0bc89f040150560a5802ca827211c913541188de139aa07c30b223150364a2895ca8174f7c22a54098472489aa03c239086d4e6642992e6831f211c9cc418d831e06341ac88d310bd4fa60e993e883b307640ed802ca80b07841245403833a163a9f4c41127d14bae13392eaa80322044be53ff8f5620ca9fec48527f71c8426a53f98fb210143aec75d10654fde12e93f590a610da9f9c82506714fc601d80daa7df1f7420353ed8be620ec31c53eb83a64fa63e583f8a7cf214432053e58dca0bda49bc3151f0d05de318893682d705dc0b5802ca7c721549e9530790824c1c97453e186660ce439682faa7bf22ec48153dd848607129edc7cd090a16e29ecc09d02554f5e07d84d6a7ab1f7c2e853d384c60fa421c479f8ba2173c28a86208e3f1f2c0e984290be620ec128862512b62574474889f12fe0fe41fb81ff04021fdc3fa928101521b5c3a68135019e1c044b988c711a2195417483590f3e1c7c45753d18096) (ReplayFast.packedGroup 6 0x59a485e84b51ecd59a626384ad1ed5599e25c84c11ecd599605b80e6acc742b425c90b2acc3010c073565f807e15543a692a0acbb08d421b565b8e9a04d41ad5659acb20c6c18c8f70acb33d9418e90b8aca3196432b9650acaf32c42098c14acab0d2c21b8267167a104c58d5653826a5802b28c32d055e006c17c564f865a0bdab22c23508094bee01c92fa854f18a415354679056519a928c67b24a149660119258abd300fcaf4407d858201f2ab8c03b2ae148e601c9238a47f19e491f557f805e55faaa7c4ad2a9d331e2ec8cc6a9570944a555477879e51dab21d6452c85589e2a4963ca6b71a74b134c05a6b63012b05c5db2c15552e01c954aab7f00f414455b3807656faacbc26d2b2d539e01d95b2846710b4119546d861e539a9fec26328d947fe08491fea7b703ec9fe41d783ae4f6a9cbc5e1272d5926341964885d30c44174564d90a610e2ae9c5f72ba50fde20883f6a7db09449f649af887a26ba4b2c26d12c9587e023961ea9b31584a6c564b82064b4a990c8492641485e3179216ac930104229564786260bfc88c564586820cf4516564393820cec4e25641802e0064392563f809e4e92174c0a90dae0ba2b1ec67f08a958ee2dd849ea4ab02dc031806724aa58e69f082f4ac6f041c27154518f665142b1ac69d0d3e20caab1c2b92ac558be305962eac671e741d256318d160b7aa29c0b701660cda26bc63928a6135ab17c5152c5b077c2e6562b84be18f2a32c25928c958a6417882b0eca1c9210ec23d046e0872b13c6df0d0a19d2b12c06d049103fe12d80ff0491588e1e883e5055958861b8836d043d587e16d92c493ff09dc22386ad255527f64fe89ff0ce958764a88934981718943148d96980b30146058c050b2e365ab0dc6ef0186183424f56198e5619d2b0bc82b1189585607a84f50e36135ab09c7590f31170e06085c3093d584605b82faa87f18bca1f559d909e5672b07c2690259583612e8434ac170754b02560984a207fab03c25709e652cab02c2510401580e25384cd1aa158063a68358abbb577403f55ffab4a3a742608e88abfb15dc6bc55fb9262143aafcc57729c1326664c8599193957de0008454abeb13b464955f38d2647eaaf8c21327a157be21380e8abdb011c07654fd826e53f2af5c5410ee557a629f95beabcf537414455e585a24cbaaf1c8bd10d55786334865b0e29577e05b82f8abbb21d4487558d8a7212acac654c180b65302aedc18501d15766452896eabaf318c630859b17414ce634a9338abab13346bd54278dca0bea6b6d42708a530e661c85db1ad9510ea2184d4a6ef014c9bb4e1f9c3e4db473545258a4a14cc74955d38c5a18bc2f085ed1ac557461c88e12ab9f201cac555cd8c5e18cc95c55cb8c9e123a9f5c7ef1ac135ee030869908c923c62d28d7a90bf241c42f474f82362da202fc74d112a19fc21e82eb026a1dd43b9824d03aa1d3c1ad83590bce16dc2088191128e253446d88f11112524402f93eaab9312b436a8935120e245447f848f0006267aae3c55d0a49218643088feaa73195ca9c55c582ca2244ae1c8ff08a157063479390ab7f12bc22b554986225522adec62f0c6656ee06186ef0941133e26884cf25b956e627584f117d956de5fa8bf797ca13dc5fb55b58c6218bc96655b3898a115aad8c16526f34de43ba55afa5f20582ad6c5a9127e23eaad5c62d0c6218ccad58b8116da13ac5ba55ab8c6218ccad584f309f23532ad5c62d0c6218cc6bb84ef1ab9544ea898086ab530ca414d45258eae1492ad3c1490a4d0a663a6813508aa23e448188ff11a2225414c52cd88964b32ad2c62f0c66568e3718498ab431f7c0f38406ab3f19fc4c2898d11a224040038454aa9f1b5433d954e8e9f1d3c3e5835aab3b098c1f68438aa2b107c995526f908a49ba96dc1350e9a059496d835a825308d40944b85aa2a2e12a7bc893127253daacdc061053553be39b94eeab331a8caba55978646259291cc31f2471565649c88d4ab270c7c145559187f60beaac7c7d30b9156362d88d52ab171b9438a55898dca1c42ac3c8090e2948e60f9923905155616371849c97cf2f9c2d28d54ab071bbc24f558191764922abfc4c102360372abec0ab096a035aabdc61703be1882abcc1df0ba155ce05586d52ae555deabb88d4a47f492c0f9898d112648fa98bc6d706224c5aabbc89323f155d61d582b0aae712d424652fba5f64922ab8c4c708a5521e3d99486aadf008c075556d856e480a45fc8bf116552962dd9336914f0104a52429992e20d6c17584110ee909be13782970532229aab3c13f2acd55ae3418041051555a634195038082540aab3c7510a215596119896aaac70e841e35561801a0d6aaafc6e30e2955764b88978aab7192422a40ad8986267a02fc26f015a017c0075559826a00fc0b292db06b1549ea9388d4a9ef53dc0b25557917a0a6aa7ec53729f9555636b8700aaa7008c00a80e6aaa3005401180e4aa9f115c927870080fb016c0d6807ca6071b5c38284112605492e2a0874b249555362a58454aa970c8c90155498dae26d26afcd5f0511551e10980eaaa8b22e44399543836654aaaa0d2c708a954fe3db8772a8170104a059202aa7b00d422a92c7010154a60209528aa7721d404155398cc21c52443c8db110d54de330870caa6b1a343cc86690e19))) (q (q (ReplayFast.packedGroup 6 0x497c7d7830322215566a4790a8a4bf0c741828f7ea4b325bc41284392d0a5a32599c34b06922cca90dc55507421d34aac4ed3992a486c6544d8f80de0ac2638c2c9057a3b4a4b7c1130fce25bc2178c712d860dfc16e92552ca210bc32c883116520cbc96082490376363c009841705f54956b5b96be9b1f10bc418925f01424b040324c718fce10bc4b782dd0d121a1c089865d0cb2195c4188825105e010c23e86bf244e4954091809b0116479c39a84e3017200b492c814d0b1215c46028d8f067e0d24638525592de1f9c08982dd24aa2ca2b61c6590cae5a1e977968702595a8e05a96a2ad8302e407356bdac22106491456a1ad4243126c7cd8d1b1d3dc68628f71095e4352b50c31d1ecd494e83f831d1eb92ca6929834b067e0d24594567f80861cf292ac42f1062010c92f92c124aa06ec124810501cd497e4158831104a497c03383d50141599eb3390c509763dc2b34d0d9063a3db24b7c96f298f196432b92a90e6a52fe081928aa58f36346068d8f0b42368a06ec0dd21aa431425590dea43713ac645507980e60aba5bfd2c7010d0eb603783ac92df1b0c3f381132cfe486c34494bf0cb2494c59c842f12de2e24a5a8b71218648ac15f8b7f170641e483f84c71eb92e0e4158831104a20bc383833096ff170c105966b1646034c7b8496f8fce044cb3f921b297e494c35f8b8f085e20bc5c185a50b3e2c545bf896f0b325b024b7d2c10cba195c4b7847302ee531c082816e970720bc38396a10b1e16645c1521b8d860d1ca5f865924a61cccb5e94b51916430c068921b1ee259a418292251ebd5af61a392530e66325465484f3082e5af2b60d40317055a8690983d50b4a2c52a5fc349067e0d2c32c86890d7e1b0c59d8b2925a21ccc59b8b3109e23b6c86c96a1217e16942cf86fb297e41eab5fd08d06063dc2b5ed0d925be0c74b088f6cad2b0414b4a4c9f993e0d1c5bf56bb884203a2b5cc3051da95ade18e83051ebd5a8686c92df063a0cb4aef8f6cad232de45c484eb16e14b7e86c8305211536366c68c090b3e2ff26c6c5a50b463632960c23f2d420cca929d25316720cec5ac5253867a0d1c63a4cb5962a0cf45ec496f8e6620c423b92c10036494a089c11312de32d4b488d0292df25bc089882f07c2340c23e92d119fa16942cc8bc725be33d292ac8310086028492a938aad6b105c21184210796334c6828c25199610a40e987cb106e5ace3ce819125b95a26383824892df044c34587e707ba31942178417084610841f083cb07be334c6828c251a06332c5e38429106e1f2c12681d30f3a06444b79689169d25be38c807b068236b465f896f0e66222407a8ce4aa1b0044a8656b1978a5abe2cc8bc0ad5b2d341a68c62ad5716942ce8cf2ad532f2467f859b19ed5a9e62f96a5869a2d22b51c20701c550bea178343069a2cfab4ecbb506862e82b44c6590cae5a22929c07127c2494c19956759186243493f43ad875a0ac2a17cb27068a315296fc1bb0b1d1cf605a820701d5044e34587e70816209439e84170846108498984392d0a092c13186c30225438658183451769427e5da8ff98b4a32f2089c82f2ce25a6434386bf289e3fe439f8113214d3fe685487b921c1044eb4b83c318b230446318b270f96074c31293ed0be64ec44ad8113285d3fb62ce927e996b2094417878d0f8d1cf634587e707060e041b683dd08460f841e583df0e7a2e841a1834d176a479c581473d905620c441287190d121cf492f847d25a232d439f967525be436c7fc909b06860d3401f85550e9a4a842d28cbd1bcb479c5a64cb58cee43148708ffd20fe432c84f803f0aaa115434c80610b3a23e43f1c85908cd1cf632b969d0e7e59d41a1834d2d463b6c1a1834d196a1e74215873d057e524446f81af1ffe37947f6896f055a1f8c8f39670996b32d48f38b40ad4733048f38b50ad3b5a747fe553d823e54f284fd0c521c23ff4b2f909ead430ff405f93e0ad3f0ff417d569d835e3b7ab4dc5a519f95a66581834d17415a5e1e083c318ad5a5605b8332a89f513c5a856938b3a33d2b48c825262610e467e82630b4a2f1ab47c4392d1b0974074568b8486049ab44d2a9025e5a1e0818734ad0b099c21c568396a25a061a28cc0acff0dfc3f350c3843203a23f3c8250fce430c219567b834e0a7c1db50c38d0e430ab39c34d1639598e1a68b03169a166c5a550d39a0e2f2c2d28d00a18720ac412880d0d16598c361967281bb037486184b12179037625684c321a5036606e800301b159ce18d88252ce60c6c412873f2cf61fac86d56638d16598cb3f9658acef00d4b3b567f904a10dc907826701d159ee9739670acc71a24b3d9662acfb13cc6725663acc63372b3dc73f216559e658185a5169959de04092c7133159d663486f718b54eae9d58332ace331a41a68b528fcf209434384330d861f9ab2bc1010665595613392288fcf20ac412880d2ce219643f383010d16596484680b72ca20be483f965506024234b2c80b7241e479c44c8edf057e595ab2ac8250692483cb2a47e790562094406868b21c21f9cb39d2f1086e098c67e8981978e0f844b0c5a51a051f9eb3888250e324bc421b826304ce1f9c1a68b03169a1afc2d28b508fcf31a46318b270fce1fb497484fd0e8325844c08740ace31a2c85c566f820259b612d812eacd7) (ReplayFast.packedGroup 6 0x28bc98c56e38e525b8c2d2944eade7145c2c456a78e525ab4b5387290b425b8eb4c8bc6ad5b5ab467e544fa89e340ab53d6a719d94b7eb7192deade3099432156ef904a5b225add6ef068e0cec5ad56ef98ee0cf459d56ed813604aab69d6d318c55bae1a08b448bd317a42f58ce0a953163ca548588add302ec17c56e78ba208f42c856e3862e5b8ab72c7c903aa1fd44d5c9ab03fd5b8e89482ff21b15b1e5d6833b17ad5136008801b18ff096c0754c79885a324c655862b106e5b541e58417182631e4b638c7e991b169464653c7852a1f2ca26538fa78e4e3ab63c0fb049a5b1ab70c1d32d655b7e66d96dd8b4a2eea92ac2ff1de548369069254a2430ca489053c3acb2577c846498387ba260a44bc897036948469fb921125da102c5e693c317b95b6e2d28d0727da309ab6cc26b0c855b5e0d383b882271af408956d588424fdab69cb4d068232f2b68cb0306822ed2b67cc6716a20d0466056cdad1a32a2b65cbd906762ebab64c3df25c15a76b4e8349067e2e8ab4cd69906920d2c58056c5ad2a4f82b55d6ab18295b0e658834717215ade67f83c119914d7e9af8638ad0713f4b4156b5ad7e340aacdd59b19f9423e84783031ee55aae612834716455a365c4834719f95a0e2788b46aceb2cc41a58c5cace32cdc1a58c62aca3513c1a4968cac63166c65255d9995e0d1c5c75081a1023d8c17f8f7ea1030c541819080ab372e2419e8d32aab32c8c19e8c2caa275a0ca72c33f06962d6aa6ac33f06962d52a65d4cb06960d1465e54cb96ae0cfc5a654b1acea3062a26c42b0f425134a5854c792c233f2a55c5a518c552a60d0852aa94f0644b1953a984a210349d441138d0a044aa2bc3dd2d095156a5680eaa85f010422b53b1828606a2089c65f022533c667885ef19b14e2e2d085a519dd4cf60199512829f053c1245205a40a3ebc7d184ad1f4d44ae2a484ad133d44960d383b6a13f427c1a29678a1cb0f749894eeb8b2e49fa441cddd01d11d06020874082271b0c08941219106048260cc6992b350e8e11b922682270e8c0898c1898b320941f096849833099cb614981ad565aa23a0d4d52c911cd601c952529ca480a089c3a30226195c3a0831705fe1cd415b82c51302306462c933c9833196432b95df278e439239ad2d1104a0e8c133843702261d0417f83170cb2195c60c8ca91916479c39a95df0206531c02191291dd603ac05c912509c6128c23d91229dd74bb410c8cb10bde44aa62cc82504ce10dc06f820718b13066089874105fe0c5c1d18659067e479caef8c7318da13dc8944b4383aa50dca2a49819de659447754741a5a220941d196850e8233f41ef898094c725845e34741874651cc5a1834307461c6453191e71832330c65e8cb910721bdca2b84f70e814cf64128267086e5a1402180eb0e7a026c05b9631271531a6ace8c2698b3099c4129685020258c4a564c5799da167c6814b4387462094b4283a314c6031c608882504ce10dc2058c650e3251cc1f083cb082e31a46338c5718b220e43ce842b03a61f2c5a192d118c52d0e31295d92955298e4128267084210da4cec269299525a63a086388747044c99e83a3056e25a418b920d062a59447be496992d232fc399826d104a2d3c672899d08664c4c21c8cfd04ba13cc612840b169e298c20b842319a6341438f93ec933b25a45a78cbf0e66339407a862b0e324c1c612824f07be0f845e38d032d6a16949788cfc92d30e8c65f8733064e20941a4834d168e4c1c92c896908664c4c21c8b4d049613c4205841708462d0cb3881d30f9617cc9f693c112b62574474889f27d22674a55496986920d345a3862b056e1c644b44b418ba652d24b4c3df07c20f2cb4c944f168220f4215879d0b4a52445a688db25e225a420b842316861f2cb385307904a3776210920e874732fc3998825074610cc9898439049609742058cbf064e105c211942f24b2377418b831506962cb459b8b3d1082529a6eecb272ab2318c62c96710be64fb40e987cb12b64ec498388e9133a4fa21d1d6b72d8a32fc399871907be0f841e5841708460db41d18c65192a30546588caf18f6320417f862b106e4fa4215879d29510e8e65f87330e324964b64831705fe483418a834b2d1a377c6ee96511f3a2cf45968b2b107a3df41d193e929531f2ca5456c9964e3174b388c591742319c62b824f0c5603d441c84292d8f074c3e596b2ad8b1084b5bc82525e210dc13196b707c259cab5bc313062e0c547dc567398c6593e5d085a518cd58c64158831104a20bc1d68330840717cc9f692b10405556659384f518b950be6328c95167232c46408c1519520c5c27993ab8f9617cc9e0533dad76209490780e8a4b349641a49672a4b32c6c1a58c10997f2ca4a178c65169e0d0465f52538002114a6cdcda3181a166c6cd496f87f60e62089c6c302251f9e1829080822749644b781130fce1964412963108725a1411c826316524cf492a95592ca2494c15e86870d7e482c3dc968ca67b011c99e80a1082e4eaab18d25912de1f9c412804308725a1413192c312b149664b781130fce196432b8825105e496421c82372d6e58c43459255065a593c17c83fb00360ed415956bf9a720cf45c756b7904a10e413196850d1648acaac82c92d6e06cc5d756b785920d2c0d98b00ad1b2cec1a58caea4bf)) (q (ReplayFast.packedGroup 6 0x2e0a92cc1930e5231642d2969897072c541a38bae8e7b209492c925f2d0a496492f81132dea4c6400c809d02022094133822528aa10dc39e8b82a4bf1ca40c98113104a16cc9e393192d260f7492f96ab06962a4c1e08a06ad57272c1e089bca4bf006401381930e52209421c825d01c610cc3968113082e108c17d970724bd5a4e57b834b13bd4f1e13c82770666135e11c84d6a4b3479c0898729032631649e393190b4a49629e3c7290326044c412801704f209dc0128275066608e421b84210846038cb83920c9487270c1a58a42a4b3281c1a489e8993f4964b554c59aca25762599d6c306920d2c59e41d19666327a0c9c1930d8a07420c9c19318b207420c9c1d103261b2c65f4de5813e37921ecc09903360f6493e4d07900a1c52673c3df262533460b681c4999309dc13a82de83a35bbc0e84c57add632e2536c2370c851f3631581d70f9a5a4a0e8c1d1262609ac0c9882507ba190c9cd8cbe94bf08dc2c640eda57603b4023812a83a30744a398a5f17922f1441f8625022627b462b8bc713d61c940c98bb5104a074413384372d0a0eec38c8bcb19ce2edc87083dd177a0db49178ba117724f1c5e04a5f83a2297c53694731a0d29b652f8ce7199a33fc312811314da315c6818a690e4a064c660882503a2099c21b968507761c6441d85a119de0f745de836d245e319c66a93c719ed297e0e88c570326044c2d28cfd19ce51cc664872719c618ac52f8a5d0e4a32f44128267086e5a141dd87191a0220dc87083dd177a0db49178c7919a24f1c67953d7848604ba9c5c2b72015339e41292b503a11c7e121812c83a3315c0c98113104a0744b678d0314d6299c5a88bc919fe1c9c67384f307ba10e4219825d0816309c5de842319aa341c38f96da83a3315c0c98113104a1c6441781d119fa2d3465e8a5d14be2f14b69872704a610b43928ce30c560f7421c8433046e09746118bbd0846334468081d3106e1f2c1b08cc903221e74ab245178a2e16320e8c8251bba43842d281d0977b209420b965d0e4620ac202840704f60d9417c80270e49074641f862518ae064c0898bc716062ed44f589ed172e1c9c12b80f30e4a2ef427996af0a2e07444ad86390be22eea0e8c42d0e3220bc48e93d703a21174442818b0b2143868708bc9271633fa870d6ad2df633aa6f2c3e31bc9315e0c98c5721c22094b4283dd07be5a72b0ac7890f8d43868708c5918ad438687088252736315a870c82518ae5a140c9961507ba4382b0ac82518ae5a140c983dd0b4a5852b83c6df0e1d5c1613b827b07655c0637495dead4f535c3e5841113421fd29cbc629272e1f24b49c94512d959ee34e86ccac330fdc20881d32869585663183431979525e36f8710a56b0f2cb4250e199820d0c6334c578326209439b8cbf21c2315c1f5882f0f1e1f1a870d2b521c14b7623596f2a56b064c39b90e5197d43860c99513104a1cdc65f93d3213d32ee397961898af064c4128737197e4f4c8708c5719764ad42d094ca9977064c62b88250e6e32fc9e990e10b46544a62bccbb068a2d220c9c7290326044cb53882518ae4b749e98bc6a5bb1ca496e86cb1a054b7639492dd19fa298453293192d26209441785170746163296ec6cb0e52258262bc729032633b462b81930e525a9ca4b882f0226298453292dca92f1ca40c98825292e4e7c5e354b986ca1012a4bc7290326168c6814c5783265a9c365872918ae33f2a44d06b0a66415aa15c019004e03aa96ed2dd26314ed6418814303114b761f2877d29714ad613594149787146cb1644d5a4324ad220ec41d0809120e04e92d68327064c87296a683a320ac38c822b03a2075426a8bc3090614842e8522f905620bc28b87830ec937960c081ca9243112c22385888773069c1dc923b0e6309ec22587630ce90fd611b93b483275a9c36583f50e665a9c2d9882527a61cc45e28ce3199233fc0c98de5107a1e74215862b104a4f4c5e2871901ea094c1ee84330842108c20b8c231a02334440fc7cb03a64b72398c3f52d4e20949e996a907ea5a9c41293d32d5e0fd4b53882527a626022d9c3d328560a7c91743f5ad4e1b2c1fa882f2d4e20949e981130e622f2467f938b0a2e163411b84d787ba10e21fac7332d4e135c3db83f489af135c67184f5292e2d3226bc4f109fa525c5a343f5ad4e20bcb3d882527a61ccca4484d7178a338c66496b71bca1e740c8842b0c5620f4415871901ea094cb0a8921124a248c46d8889103e58cc0e883f506a2334420b840489af522408996a70e6220bcb3d873323ce189441e882527a61c6441796fb0a2e16340c5823d0b4a2ef45db8b0308561e7412b80f52c2a135c49289230ba6222440f92950b662f0aa44c1132d4e1cc4417882527a61174b8096f329115c0e1ee842308655c06b53845d02261cc441796f32d4e20949e996fbad5a4e2c5df4731904a4f4c39687312dfa5becb7f5455acae027411280b728a95bfe5348a6d0ce95bf652e8a5f0ce95beeb7d93190b4a27aab7dc5a513d959ee1e9967a86c30d841da56f98b3633d2b7bcc6318be16845d056a7a3ce5a9ab7ac27904ee595ab71c3510ec95ab62d1859f17895a9eb7792d12dea209441796a72d5a1dec1f087c6ad5b1ca4b7196acadeb1ca4396873102265bd4b7b834d14c2299498c56f7938e271433a56f5945a) (q (ReplayFast.packedGroup 6 0x40c271486587e62192668c5cf0a3a1882659c03324f5325e39f9602990700cc93c82828e4b01bc3924c7d846e5a2a63cc921293530be11b93d6982f05bc0e34bd18cfa4cf25e7c5fb0bce358a5d9c4ad174b19ecb3b451f905620bc33787650a3e00b2392c82b106220943924b958dce12725c5c0b5016609225b1d4ad01d107b6b7781ec9667495476f499da57604aa477c0bf04911c9699682b287a74864668802c86c305f40bc80ea84074e0c121927c83db064c0f6820306c22cccb4e96ca86c30f4ca0d819303da080c36488ef07a65b1c0c98725107e4e64b6a841728e60d842cf8bd28e4b2094b429399082e51cc1b681932daa044c41f836113de27c4392922f0b322f52477cbdb06762ec21b0c33b172a2e945de8bb284070f4c0f68193104a2674101833b11de2ccc6578267086e343420b9473081609346408cb1106e0d842fd8c8a96672094a2b83d292db08d4a0e48efadaa25b4393819304060f4c41286c90676305c64b9685273251cc20b824d079632cc6418c7d28e2074c0c8823311dd2c2e01181888e47591c859830121150d86a3881d30e4623bc18e93a0840707b4101899d06c24c1c6164361933a07b41018d39161634ec5b18b3306c12d8e101899d03da34e42d18d26961709344ce81ed040634e40c988371616345c37e85fb01a64f346878b2d882e4bc2585c99d03da080c5c58d3884070f4ca39896d03da080cb6a8c2e840725b40f68d3d0326044c1e98d190dfa4e64205882501a6080c9cd8d34840717ec126883b04064f34688496d87a6506c1b04203950e2a1439287271a4213ac66382031a6205741b28d290a361e0cb14471f846e1c7a1e9c193104a0f4c4b6833d06762c04b81896d07a6064c19e833f162a0cec5808b192daa2bfc59683d3032625b419e8b17067e2c5408981ed16c62c2a5dec5f328e21c8c477831d11464ea25b1c5f3106e1bf43918bbd161125b60f683d303262c141a38ba312da43945eb496d960a064c089834717460d2c5ec896d16bf2094b81496d84ae1c9c5e884f3104a2f744b68b9924222f3a4b6c72717a213cc06685f327da257444f93a9177a2f32391c413012351c404894d287a707b44ce872307a65ad40c986c916b523ae302863a8e4707b40c988250e465c0c5ad4723989a0d821e9c19303da0d8498983d30e464bc408988251bba2ef41bf8d430e2a03a490643d387ba32fa1b0c36128e60d840c983d3067a0cec41285a52e062cda38cc3dd08650d860c983d3067607b441287190b4a34dc39383612d0a4e641ee8c7919590d863938193067a0cec2168113104a1c644178b8d13b627645bb8b37106e1c943158ddd07ba2ef4590843916c608dca3887cb06c223ac5af879d12d934de2d2819307a60cec4ce81ed104a566ca2b8ca89a1b3774aac945718290f4e0f68193104a0f4ca39842308660f742d28d4a9a133fbc1828ffc87a720941e98267086e5a144ce81ed02262e2c1b685a514fe2a0439285a31a4a48bc629c59d1a550f4e4ce81ed07a60eec1e08825087208dc0898b8b18a616946844c53905e5c141b087250b4a2a021e9c99d03da20941e98c530b4a5b546154c77a9ae256a629cddd18590f4e1e981130e3209345c58727177a16945ab8d371a3e342468688370f9618ac07a842b2dc10f4e4128c7718a60f4a6a5cb571a8b0d1c6394c53adaa314a63bc1eb1716314e0c98113104a20bc5de83cb1a8610e42199705046e0ed41b083752c821c9401380e321012e2e2d28d3287a730b465f825d07a610e24cec1ed1716064c19f8349104a2674a2b8c76933b314c0f6899d1715350e37482f698a707b45c58193067e0d2441296850b4a0f746394b8b8e6e32fca8985a521ca532a5bec729292d207e089949683db479c40f81ed0e52064c5be8c09162a4c4c1a383dd175d2df640f81ed03260d2cb4c8b2da1ca2c4a40fc72903da207c5968da32626064c8f383dd18b12cb68f381930696207c0f6872917164394b28481f904a37748f38b2d03da1ca4412881f16fa313621192f096fb5c0cb66481f965a07b496887290e66209438c96cd189a35fc6d28b890b660934315883701ea0f746a1843308561e740c88417103e352a5a0c317062a3d62599c60f29692cb68f38193069607b45968b41166643944ec4b41965a16cc41e8193069607b439988250e320f74989843908662ddc5af823504ba102c21184170c561e745908b8d16c6535c37c87cb13421fcc3fb87690ba6179c5be9295170d2cce5968193069607b4089931921ca276a596c83d03260d2c1a481ed0e521ccc38c96752ce218ac978840b18a62cac21184170f3a2ccc59694d70df226845a094d298a70f2c9894bc3809a48a25c9c30521052e0e9048f8a96cf523ca464b25862e0bfc80b473d8be207f2125c60b178507b68f386350c4a1ca43998193104a2e0c125873d2bb2518c6c28b8f181a10e421985b301ea095c12e840b1a8a314c2158191019a108c6d3820327da06bc0f6473d84962e0c39e8729104a20bc2d28439046e18d42cc8d8d0a2e300a125cb830c6a1ca43998193104a0d2c1259463162e10e4219825504ba102c592841708462d9c92c8b928497064c1a58b830e6620942d28b0d087210cc278824b04ba2bfc205841708462c2458c92598df24eaa5c1c3dd0e52064c62c92590b4a) (ReplayFast.packedGroup 6 0x5422b9ac7411cba130425f95c19d46570474f4e238e82397402984450c52189405c8e23042a081474f84bd1d461a3c9bb950f0dc656140b9855f242e1734a35870d105250442c4950b95b200b2711c7411cba014c07547419c46385c3a08dc52a165cce08f93a6aa1712ec25b84a31bc63a7ca858e80a74f18ac31293a6ae6318ac314805900d2118c73747419c46385c31586250e82378c25d811d274f5924b8d85008e83388c70b86830c5618949d396492e3a23ec494850106960d343a053a7896e128c74f8e81042a4e9ab97c92b11695c7631586252e39388e02892c52c3e0ad46e28051006a047cb97808100b6388c16792c4ae5f0144315862510de24ac28084bb096e128c6f18e9f2a123a021acc75106b15cb642484328a4f16fc29585270f56500ab95c6d5091d55b6341956cade700bc040533b909a4ceab54c8410c714b5e3d48832a42b21449d696f324ea485496b94532d52562aac1c0c32b055ca6132863ca11f423c18a82ff1f1947f68fe82b2ae4f1ebc2c7545987fe5162b92c729245a5c7eb8f8334a9bf1a04a6f543583a650d49f45689ad1248b2b91c335066e0424158572180360414158922c8ebf48947f4849c8eb71d7c3ad8832ab1b1eac419875f0b213fa608283369fb33f647f48fc92b1a3f92b8fc10505f55c76b24971b09fd220e4298882ae3724ac47e57198eaa1d4c4195595849e104c0668200982f1d3409f96012b2a143a3d2cadb15b201dc03d8c1718011e8e3d287a30ce94c0642783e126015c5e3d3971588d64a6cb89c24309cd5c464279684ae1f1ad435f92aaae1b1c0ca0080d8acdb040cb36570b8e4e096c9e257098aba116ab81c7a70b1d021e4298727020648543a3955f11890216043800101095bee33f82eb0e9a4de2b79c1012c1d5bbe426863a8d531aa441956eb8ec200b49b8806706715b9e0cd81c4aa6f195ca9b56e18b1e2e12b6ec42107be58320b4c6b10d7a4aaa0b1c169000a058ab6dc6850cc21b8496a86ccada708e491656cf826e04d48a456cd8aaa55a2aa6c0312a9901f6018807caae319ecab8524b8cf2492a91fc037247d523e10a948e8a2f1eac28b56cb90925c0aa53c3c1294d5b1e3d596f2ac4f00d4b13554b8cfa552ab58c84d2735092e3eb824aa24b1ecc89250798d5a41e2a0cc6272831510e3159442a9ef04dca7b5303861e4c0a0c6c19103195aa6021818f01d54f7e26084a71f4d2606b5489812d614a669ef9248a4f34a647ebcfd7097213042538fbe9acf359c93c84b909823e8a93ccfa9098e45aa6b3d17f22de12ec7d7469d8d3a49e261ccc391acd591e02393248d3b591c34e5069862241a25e0cbbf19d6166c6744b5f8b2616845e0469d9056209440f8b5f0d3a4a7c211880cad87335c66d84f119b90c46b618310a38b1b9c24c4fd79fae12a425d91c49faf3f1c2518fd6ad870c9418783211ebd0c461888f6506163e02188c32306215ad60dd8248ad5f32ac651859d17595ab62ce8d80a46348c49b4854b0a6641b2b55d3370c1a34829dac04527695a6614294dda9ba1ddab49c82b105e164411e85ccad1717f44a888fc9fa312ac7e851198bca17c46c44309861244626afc6830082357aafac5411f854dfe7b684a31ed53b4e33f803f0aaa4dfc3bb4c859da6321427b95f4aceb108c9cc4975925225d438156318aae4ce25d5d631176216645d556318b4a58c24b4c84112d159c6345967aacd342a47d7830922210c4618883252105321664484f11909548e0579522aca3099c2119328a1df0b1c15d90eeac8f1b140f65279a4f207b293bd27705055906817903d0a7a40daaecc1370a7e4d2aacdd56b27be5922941c39d25060e52ab7c0352541461e3a592a0a2e345c42aa853f230d45c68b8854122d955663a5874d1dfd3b2eaac8ec71d9614f47685559aab2155429f8f3caab33ca42a08f22a3eb0aec8fa55138e9a1dd2a6bc4b91749526e005934aa91f012c2ad8d20a91b0054ab754558e961dd2a0ec0b501d54f5ea0e945527ae3b6aa2ac2c1058e41eaa0ed0ed214e0aec78553e78e564a5c68653d785723b9a8fac05b23e949e6412882f2c2947d6019927905112dfe4cc803516fd36166c291d90a6a47426c2c5330a9247d20a5c27b02951d8e3b18d84a78f59a418b8fdf062a59a29dbc82f124216242909318a757176c6a953a384ea0a3401653a19f5e12a48bc5311adba337a834cfb922360c2485c5055a0d214f482a53078d0a1c423e6ca911582288c5598aa115ca1e742f287cca5bb1a0c3a05283828e062239ac3090e6926ae223844509011fde4d587f6a4f74fb494193e8a4bf07ec30e4cd183c6334292cc61d0ae5495628d8620a45f12bc8bb5211813e0b7a8e1c257242126c698891c31362132426291c4a423033c2f893a2a4133ea408c8f0aa02f033c2778fb4853b018414e4fef8bf24eda7c5c6f729a5362e2fd85e50bee362a6d2c4ef1afd368e2d289bc8297052c0164121824218e26cdd2190399363623594509b0b054c2954d4b86ca0e4a6a1c61127cd34f641792dd197534b62cd8d2c98a716946294b8583562e1269bc017004a0392693c82b105e5b9a0a7c68d0e19052e418814b029d34860a481889807366c6908c03181134862d2859d1b29300e2cc8c029a3312bc82b4cc78dee331a668ccd10ba1344637b93c09a1b))))) (q (q (q (ReplayFast.packedGroup 6 0x249e37b8e9a91f72e0427d8d9491db040c27348df8cfe3a62456c0c1093d22ae41784d90b2100a600b8029031121de0098b0a8f571a7c3d58674903b12f4260845b009e376237ac04f0172039236ec04d01c5000e315862700051a6e4a985fe8cef042c01645058a9a36aa27fc54d1bf90fe63718674874f12fc6ef4287807602c44888452815f18ac31380af0dba1242136c62b0c4e18a43128d9108d635f2118c01d031101e634480788283181cb1540798cb205cc315862500f2050411886851cb613042538dcd1c96540472a8de3126624c44948985050e1cfc28242318d0a050403c81730c56189472d823104da249c7164287821e1964a808e551c2e03a2136c659120a24c42448e4b2a02378c72a423180f2373403c8e5b0c56189408e8501125e22ec34592491c09050603c81730d0a396c3458e051cae12f43f4862b0c4a1cfc18b897509fd000e4848859122a23e4245800308a502c631586271c9101e60b9865b0cb20a1c342868b1cba23e44818e3f120a22ec03c8dc31b5a12e424480411ab636d46de85bb2a023a7c6d495971b5501e647d892911f2241432c86770c56189401a8e991c2a12e4244850109fe046c03c8dc91c2254047044079816201e46af40b191fe25043148625016215546af807b0b5102c631488f910b218ac231810f120a122433b80351d32240c43a865b10ee22b4a618083056a0aec058874d12ca379c6f48ea3017202dc71340b191da18a442c862b08c622ec939826d11a210f433b881d10362064116822f016255ac18586f507f21954740869b11be0e9a058c62910b218ac23188bb120a122433b8e99087a55ac136881d103608b4117823106161bd4058865510ae05044554877821e21dc456c07b1abd21de31488590c56118c1368905091219dc01a8e99117621d421e865b103a206c116822f2986020c15a82bb115a55ac37a86550e9a21dc00780a31bce3a8c6f4cdd71cda373a6f3cdf31bd637a495f8de69d4708549e84965920622ec4b24e818e9a0d5a72ec6771cba00d44cc8e9925ca3a0272ecdc31b5a01049724e3f91fe254c71f8dc31b7e12e42a78dc49c7f152433b8e5d097238fa72ec677006a3a6470ace151d025cca71fc11f1c7d0a1e0b98677050e152425c862b0c4a39742274e9f8ab64cda736c55b2949397647d89291c5b1cfc27f4dc58c4e18946e24965861655aa143ce5d0cee38540208e991d024e9cb24971d11f2240c48288bb10b21a1474a8e6d050e259470042878cbe197431586270c4601140a4802d0146122c73e80b90182030c05e8ddf1c5a491414382b5014139b6315862900b201a42318e6c92cb0d2c4b24e81896e3a0274cc53d1d3139762a48e5c9d0312ec2518e809cbb043c33b8e3f097612dc25c84a31cba3a0474cc455270239ba740c6590d0a3a6c6ef8e7d2a023a52737c6270c521d2c2854e5d80823856342868b1c2938fe31586250a025c6c2274e17842a08646f8924b1c7d378e3a586270c52378a2fec6270c521d2c29d85fd2c3a142a2fec6270c4a1fa429d85fc9c0702e40164de38a6a142a6adc6270c5214f43a58d5b133d37163f485fc9ab74e0428541739ab605cc70186270c52371472e803f097612dc25c84a31bc63a7c7518e810dc64a9c05c95011d3204dc29f850d120e23fc22a86831c2e0134b0f80e72cda03aa6e2c1731c061a2423f8dc51cde378c9f594bc9cdf11fc6e286890c5618a4312804f08b611e429781af1cde53be2d4805d127a216423154bd9d3250463148625035e14dc2d48741126224f29f5cd5b098212a425f8ea31d023a7c37185572c76004c22d44898c56189c36a84889c7b020443a892e9ab74fac6e2862b0c4a356c484892b023e14026add3eb1b8a38f472e862b0c52356a9f5ce3d08fe397271ec1731c0618ac314862527d6152c47b88f911fe23ec42c8941125216a428081ab035e3714b98810f1c7a0b740508043023a378a9f5c1731c0618a4312854b11ee06c4ad65217928216a2724c0ab0915388e0fa85fe8e83189c31481370a19144e2458905129d05ce3a08e5d1c4605cc7408513124e18ac3128501023e11fc6e24d5b88f2356a289c62b0c4e18a448289310912122c32786d5001a02ac75185131bc63a642af942282e71d0472e95050e82397402981731acb1a2422d436b829200b20b9c1731d461cfc3a08e5d0abe0daca5e8e230c4e18946b18d651c6b214431d436b82e61d0472e855f1d3214bc71186270c5238d4499850b0e920daa71ac7411cba18ac314885b08fe11e46e28d5b9cde30ce02e846286d73a642978ea31d3e189c314850d2ace04cc71a837706d63924408923b27d505ce74f8e230e82397402984450c4e18a434786e308b614bc2af8e9902e6378c90b850b2ace1d2471a827b0cea356ca5e81851865356e31386290932356c23a87af0b1130ce29786271d32559c71a86290a161d24286813306ee0dac724923b03f230ca90bc62b0c4e189449989351252254427f94ef0bf905ce3a08e5d00a61a3c22d855f0dc6388c22286250172543c95380eb02e6485ca35870d156250440164e23aa16388c74055c1830a03aaa85c7411cba129c25295c09c475cd46f187411cba014c22286290c4a02e471197371d3e12f475193772b0a11ac23780eb02e651aca855737ae6a378c3a08e5d00a6) (ReplayFast.packedGroup 6 0x39bc6de8e6700ba118c48589410b5206bc6fd85650b963a4424a84bf2b82375a1b3c6290c4a125c03c826d09fe11e46978d871aba24fc2d385a90f6e0d9c397869f0d62139c6ca8243020613ecb7043678c52189456c8479088a1f6c6d587b708b218a43128ad908f2111424984950cea0d9c08581ed09cd0d9e314862515b2111401681e3252a15941b3851f2e26055227fc76b02e601e4136849709fe111423c84e11a1a138c417896504864a6c24b87270c5218946ef8d949b7f209427049658c5218944ec8b8108d614846ce476b82e601e4136849709fe1dac9c885ca89ff14bc22d80530a8a13fc2dd876b8a9a14d46fd44978c5618945608abf00f218a46bb826d02e625943b58e1b1aea151424b8505272236fa24bc62b0c4a01e413686291aee2afc56089651c3635d40b9854d0a8a125c27f891380a6116a24bc62b0c4a2b0455f80790c5235dc1368965092e386c23c91fb2722371c6f98df5095202c402e891308c5125e4b2862b0c4a2b0455f86291aee09b403c84971aea386e22c84791b5126b60f1802c892f01e44b2852f0c5618945608abf0c5235dc1368173135a148ca9084968a4718a4312862b1aee4d9435a8522935b259423c862b0c4a18a46bb858b0b1206743d385239c5a2fd224bc5230a4216ec33a8497005a014c2a284fe92cb1dac31486250c5635dc136807902e61204350847312ca35d44d68d1f8a92151429a8e570b7639524d6c62b0c4a05cc03c826d0ed6120435086291aee11cc4b28d751a3e160c4d68d830ed236041f08e15909e1f1a649c3e7039526b60b98c930c56189403c826d0ed6120435086291aee11cc4b28d750a8a13fc5608abf1a3e148433a85830b0a148c3118e271a9e071c13089ac992718ac3128ac10ed612043508abf00f218a46bb826d1a3e14842c2852302e611cc4b287db1c2a004c0f285cf1926360c99096aa9c2f18ac311862524fa26b65bb89ad09f635fa649c62b0c4a35d43b48d810d8a1b2c6bf8c931c2e0f9c93e834d16ed385e98081889c2b18ac3128ac10ed612043508abf00f218a46bb826d1a3e148c0b9847312ca35d4016817d030638826e5cc930d96360268fc62b0c4a05cc03c826d0ed6120435086291aee11cc4b28d75157e2b043ed8dcf0b92174411e81e503c6163401687a71b021da46c1817d1c4d2596312862b157e2b043ed86291aee14542b585712c5e18244b285d119a207940c3802c92cb18ac31286091b06174c4b281870c5618945608abf28f92596312862b157e2b043ed86291aee58bc61f81570a2a08a424b86750f561d941a883652c32351a3b5c62b0c4a2b0455f86291aee09b403c8e170ed614542b8804508fa36a23b5c17300f209b470b862b0c4a2b0455f86291aee188c6ba847d1c2a1dac2c585891b9e08f411b81a10f56174424b94208ed718a4312862b1aee09b42918d7502e601e470b8abf0c46514469f8e1512ca024c04a8097008a010c5bb8bf519264e342a290fb077a13fc14a85bb1a3e389c9db8d830ed21dac6c086c525aa35fc71c8e371b9613ec143496582e601e4136862b0c4a35d470a86291aee14845608abf1c3608f40ce871317ea25942e784970cea1ad4716c5a31b013856315862515822afc3e987db1b061ad470a49658c5218943158d7715822afc6ba8e1b0e2606740d28243047a05cc03c826d1c2e514429085230b76389c6c187690ed6360435a86cb0cea363c050896501be353c93c86e501892596315862517ea35d40b98629187e06244b2815d21f637c46fa8df3000649fa713c26d02e618ac312860d1c4325946a74e1b82e601e41368e170c5218943158d770a462b0455f858f2e064d1c4118829105e1eac6c087691b06353c70d85bb0c1a259404d809f0d9a1c247eb92290de1386e315862504da05cc03c8e171b021da46c18d4f0c5235dc290852315822afc407880b084e1b8c9ba92f5013e259270bc62b0c4a2b0455f86291aee11ec0248da908b538563b48d809b531454b63947f0b1620a43d7823d0e2619d424b85d09b3b32ec27084e70926090cb9386749a8308f412196170ba134f60d78da88e4b08fc26d85d084db18ac31386290c4a1c949688d911afa09b4697c58b0b12090c41784e6994f096c9674b87a6ea1d1a392d2d10c4a189c571862b1afa18a46c8844b00f209b4a2894611a8234bc3928d890a3234f427084e70486040c05e810b2e4e2e1c24f802d0566358c27d86e308b236743648ca7052a386c25c8e208e4b1894313862b1afa09b4a308d2f0c523644a288d4100f205cc2978d631c2a367427d8b871a1a040c273882f0dce4f9c2c7849f18fa1c94009809d08b6329c14a85491c353856297826d0c56189c3128d7d0c52364439392d309c25c5c12180bd093e367c94d86eb0dc61da44118da1269a203421386189b9f373c72a85551bf5373e29e8dce9c231384271882f1c13090c2c84e0589c2138c4158de9847e17426f3c6290c4a365431486251a1a378e5c08ddf89f635726e7c5411be1372627084e3105650b22e5c5c90b9620aca1c4dad83ce4f524b2c6250c5630fc2978bf512ca05747258df1095206240258dcc9b57174411f84e29a4f0b8ca1a4b0b9c9612dc73c49758946129472b4965896e14f425d84a30aaa39e46e78df5291e39d2494cd2709c11f6e3eb87db0ce9)) (q (ReplayFast.packedGroup 6 0x13640a783b90d265c6433a45fb8c4a18a46ca8d5d09f62e0408186f70fc2189c6c880791a1a139c249882b029e0ee474d855d0bf658b462247bb8c4a18a43978d5d09f62e0423688ec849719dc14a92d10c4a18a46c38ad915b6189c6c880790d0e1eec622824b03be1ac43ebc7db0cea124c2e747bb8cee4b440f587e10c5218946798d5d010e17ec06980e91bb119de14a92d10c4a18a46c386271b2201e4304860b1b32311433b840b082235240f387df080a0dcc219467780f24b4414a86250c52361c3138d910c12182c33b8783188a35746cc85630ba62b643b38819045a08a440a87f51352228ca678201170212ec26084a92c96396c72586a107f119de96886290c4a0a546c386271b2235743048d9900f2158c2e98ad915b61d9c40c88151b2a1bdc27d87f11702269c081899704da124c3dd8c0b0ef61e2c3d18cbb29e619da3ddc81b102a1eec1dd96848a3f156428d45058b76146a14ad2d10529137e3438078852b137c3db82950a5e01e431386290c4a36443eb851f0a0a31143aa87990d261a341dc8d5c8eab1d543ab962c8a0b18a43128d990a5e188c2fc89270e4e1412493c6290c4a36646ca8d5d2a6a249a28fc7d709be1edc29780790a3e54b4334868d0e29147e03c8687052a18a43128d5d00f214bc3eb84df0f6e1e643ab87550c4e189431482951b22188c31095790a3e4dcc22d8049194e2e0427d8d950e4e5c6228fc6270c4a18a414a8d9100f21d5c3aa95790fae366426f87b70a5e147c3938d950dee0d9a3ebc29509be1edc3eb49d98cea188cb1a481d80f2380426084b91b8e53e46f847d7a64230121d3c81d074e3a6a272c1e70fbe10121f6c3ed13b1137e9688629052a18942728c4509be300460580790f120f9c6cc85f90fae276613184348faf18a431280790f1236643b38819045a205420587f51352268445188e9082e33cc6a4959528e22e048f38d2a89cb4b4414a93011815137e14a92d1181601e4314862509be4c0462244df8c5218943b38819045a08a440a87891b3218142098cf2852b0a5411c824309be139491386270c4a367c3d3929a89cb137c14a82430a5e01e431386250f6e139434385a32536301c3a987a5a6421e62272d4090529137e14a8239244e0a5426f85c50f4a1dac27085bb09261ebc3d3862300f25c6431287d70d0e13923ebc52f00f218944b2852126421f5a4b2c44900f219c46ce47d795e2168c50147a589be0a542e28d2f0ed720a42c187248b8b090c311883308d616442e284e089bf0a54121882f09be163a338c3f90d260ee2290c65f0ce21e621dcc52107711d9659b84fb195119de3118521106617041dcce5709723a6a136c8c504da125c3939707077118162fc94331fdd148625b84bd1cb5147e03c86230a0b5c64343879888eb1cbc23a84e6852b01e414a84ff0a0a1d5c28dc46b1a5d1416417852f08d652a21fcc4490d1a0fe214ac29509ff11ac27344e588921d5c2dd86750c762ac21b3ce5b0a66150c74a85bb1d350a5603c868700f20d9c3ab882f12421cac39782950ce9125e03c868d0d2609b41dcce7d0946396a1b3c82f1a5e163426c8d40852b1c9c395872f105e14bc00b827707720d9c22d82950c764e6c9de92270c0a34dc11b97070b1e136493c429584ee1ccc393872f105e01e43128aed14fe2a3c27d846b286227642408a03013a4a7c51f83bd052a38621b3c62506ce08dc9138ab086cf20bc94d426d894e12e472541e3904a208cb8a41738cc6199c23a8d9c80f34b4413681730c52189424b836709fe347c28d846b00f223140f18d970ed21a746cc41e388d618a431287271b2a347c2728d2b0d960d0c651407980f2125c08386290c4a146c2358ad903c6112c2378149005a137c31184ff0a5e14a43ad817d180214144278c0a8a0b168c27f407980f209b424b81e30896040c4b284ff0a3605cc23e811f0a09146e24b817304da0d9c27f8d1f09c2138c417872704864a6c6f341e382e609b41b384ff1a3e125c702817304da0d9c27f8d1f092e373c03c86290c4a111c235846f08da11f456c87db0e4a174446281e503c61c9c0168d95009604a46f144ff86ce125c13680790c52189427f851b088e11ac237846d15b2361c3ed856b0ae21c942e986090c16055c6cc8c450a3e12540c3947c8a3f18a43128ad9045236b44628d49105e32ecb7196188a3713fc24b826d0c5218946978d870a361254b1b451b84da01e424b8367090218943148d2f15b62b642b8851b0fae357402294611a56147c27392d3105e36543b284fb028e50945c0451f808a18a43128ad915b6040c0858b8102de0d1405086c91b29146e0228cbb09c2139c24984950206042c33a816f0d72028227fc367092e09b403c86230c52189422584ff0902147c56c8d870a3a146c65d84e109ce12542e385bb047250842b944ff88960d9c24b826d00f218a4312846b08de11b456c8d870a3632ec33a849309ca231469582390486040c08389651aba0d146ca847d0d92328c3d28db5094636ca1b3c49704da01e43148625088a13fc1b3852108d611bc56c8d870a3a146c22c802d1976125408388c48a43111431486250a3e2b646c3851d0a3611642ab8cbb1b92139c24a86768a3f148428a8acd1b390d9e3148625092e09b427f817308fe11e46978d871aba116431583671266) (q (ReplayFast.packedGroup 6 0x7945fa819d044216343a987a70f49088631486250c56053c6bb807909be08740da847108f230fc239847d02de07945fa819d15822afc31187570b0619d411087991a9e385c1f19352844318a4312862b029e35dc03c84df043a06d42388479187e11cc23e816f03ca2fd40ce86c50f8635fc93e8b7709f6353a0f2c62b0c4a35d461f8767103208b4114881504420a543c48d8282df18ac31386251afa2b0455f87db0c5235dc0b78bf50f060e9a0b7c51515822afc0ce816f0b9a159c9fe416f83ca05bc98243a78c4a18ac55f8ac10cea18a46bb86271afa145491d8d3f0fb61d9c40c8815074e3604a498993132a23644bf94a706a20ee40f3826d1a8e1e540c38d830ada10442e987f487732b0455f87db0ba217349a185d30c1210246c18d4708221fd21d3c5150c461e9c0fd823d24661b9c2e842958c0a104c67142218c561894110426d83ca26b2117c0431c0506d6312814f0c5618a46bb8079036a1d5c3a98588836b18940a7862b043a137c5608abf0c5235dc3138d7d00f206d4136822f08b618a4312862b1aee0674029804927f908be31586250c4e35f43148d77157e2b041368d7517ea08bc716426d88b236a2117c6250c5618a46bb94511a7e2fd41d38c3f0c4e35f43d3970328fe06846ba815d045e1f0c6f5422f80a606220dac625029e18ac26f8ac1157e18a46bb86271afa01e4240826d036a0674a018095013e5c0c411882f1b521b345c38798836b137c0a7862b0c4e18946be8ac1157e087413687db090201dc3148d7728a234fc03c8767103208a4117881517ea0e9c1dc87a71b02524c4cd89950b46226c4bf8d75036a14546d48157008615b42e986091a9e360c14a87f0877318ac3128bf5187e18a46bb86271afa188c2c7947f046e090c6ba815d0b4636043e19233276a37aa1d3c3c1077a372a136c62b0c4a18a46bb86271afa1ebc9b286b528fe2fd4110cd810b4635d210ec21d0cc60e9a10ec3b9044218ac312814f0c4e35f410e8d4f0c1a182c6ba84df15822afc03c87db0cea1d5cabc92a7052a1c5413643b98cd20e9e3158625029e01e43138d7d043a183426f860b26021e6214ac4c109723732110c4df029e18ac31386251afa0874305845b0092004c03c921d29f2353c3068ac1157e18a46bb822106ce1f6c5fa82952b0a55e43ab87990d8a068a14ac29510390d9e0ce8259038d0a5614a84c11a790a560d78dc2844318ac31285231ae9087611084df0c5618940a78ac1157e18a46bb86271afa0874027845b2c5e36a423887da843b01e4110921d0c5618940a78d4f0c4e35f426f8ac1157e18a46bb821d052a4d1c3ed962f074d0a563aa81df15822afc14a866108e9088603c814f0c56189c3128d7d0eaa077c26f8ac1157e18a46bb83671a9e0ee414a866108ea0e3c110934688eb088c403871486cf01e40a7862b0c4e18946be875503be137c3158625029e2b0455f86271afa01e46a783b912ea0a5433092a716150a563ed83f90b9d05cea1b87f4829f053c0f183670c520a543128ad915b611d40b9814f104a01e46ae849709b2365427d8b8102064f2226cc84b108a1e6224bc36702e6053c14a86290c4a357424b8ad915b611d4a1e84930cea1eec26e8d94892f0d9c31482950c4a2b6456d847502e6053c412882100f2156426c84930cea0a540a788250c52189423684e702061ac447d436780f21e5c14a86290c4a053c03c868d0d2611d46ae83b90ffe366424b8d8706ce1bf467944dd90a6053a26dc267086111d60a786270c52189496881e31b21092e134863c82e74b44312824b0c4e053c411882500f21d5c31481731b21092e03c8757029e208441186290c4a092c2e6962d047a11d426d84dd0b1a361c62285f71d2214dc2998dfd243a395a26ec4db029e208403c87570496173411e88230c5218942c68d5c89b7053c41080790eae092c2e682350c7911d63c18078849701e43c1814f00f21ffc410824b052a214c23a44d989c21c9446244758c5218946ca8d991b0e1d5c32d86691aba55ec38686f704da174214ac855029d09b61b38e95243a14dc700424b829e01e43ab8825104605ce2358e0909cd053e03c814f02e61d5c125846b1c2105ce03c868702e5092e136824b0a0a053a0b9c14f04da11d496882950c4618940b98acd0a2a146a23ac44b0892111c4944173997605cc6ce87db0cea124c462876b106509b6125814f25a20a5403c86270c4a147c6c4424b829e11ac0a7807904961d5c697424b8c4e4b44312824b15ca2b8c0a782951b12137c65d84e7048609b403c8d2f2e4e15741fc83b91ac509b696886250c4e092c5718ae5029e01e423a826d1c2213843ab8cba88eb189c31284971ac509b6235814e8497053c125846b1b91092e0a792d1052a01e43118625049608fc26e84db2e32171441487af0b9a145456689651aa9092e0a7824b105613fa125c14f08ea1124968829500f2188c312824b08d6139cb4985150b8e2b346aa86710fad092e3ab85cd047a22acb8c414f8c4a18a49688adb15b20a546c38079029e36643c8877f0c4e364433b87d3197650ec24989d8829f4b443148625049636543f08677052a361c3138d9100f2357427d8b810206053c2e5855d04d9053e96882950c4a18a46c38677049617ec6ca8d5d0f761f8456c8adb0c4e364403c86230926) (ReplayFast.packedGroup 6 0x176c31c4b818dca58425a1c42b0f3a25aa587c19b1b1d2c2e9c2816295e3102c189965895db1eccb6b4ae388d623b256cc05b15b11496292936c82c314dc0b044438886131c260914695b30b04a834a038ab2280a2e0c6eb0b82127a566d5832726126a55fd21712152ac62bb9142951f14d48a749a385624c8c03583368887110c26084c922ba5414812486790ce22a2221c4c1088611e48a946538e96537a221c9a30a5e130456c855722b62a3c0b0c1af026e110c01b805d0aee2ac4329864d08ce243c44a8875001e0584064807e956306bc09b803700ba15dc2878acd1275268e4d180151ac9268e55f8ab1267213044d1909b22b606bc09b92fa959b225443a8161019e01fa4d1cad91346130425a8acc95b31304264915c957f268c26084b5099214dc55f915d159b27dc8ab4abf8982456a4d1c4c1096a1324334865b08b6004c4d1853722ba455cb1d915a9347196c22d80130cd22ac403b933902ae130425a84c9035e426c33e832322ba455c23c963b093a454c8ad8d2f026e268c2bb8bfb2472457c0e5838322792ac62608a8f88fe3bf2501c75713ef16ec29548878322221ca5349f587d253124ecc1d3082208024d6c5e716850fb642783ec934f0ca4174499b8a9e539a4cbc5bb29b1265631893fe93270f2c158497592ea479c58b497597920d2c1a3897518191c6620b871892eb1b245d849658ac61a4c22d4929895e11421b5c6812b250116022836a924f1b54253870491f710ac0c8888891ef13dc66348ef91de30245f584ed17e923beadc8bf68b73175c2428639281a16e2475c84f11b30f8421947f191b22ff43f88b0f06962efa46cc7f1161e2efc1a386c9175122ae429843291371f64a5c487989f2470a425c2672941207641c8f8a9037214cb424819879610c23f8cbbf0fe22ff419f91e717a5205620b87ff87ba10c23f8cbbf10a6479ca2b8bd306762ea23ddc23d04351e9617a80bb11dd1e461e591248f1745c4b2047558eaa3fac7e484b91fc11dfe4fb89f500591dee25f84bd1f8d0d6609f83588ed71dac9a890ce8ed712a425d90bc8eab1d5425d84c723e11d568ec84c123991d4e35b86c10ce91d3e9d882488e6b19b432f87148e4b1c947d18fa909463e9a392c72522d612a48b44725897648ba33bc5210729137625c84dc8ce312ec26390d88ccf14cc2a48fe48c471a14302870c8c1b520c68186fd1b4d181633086590d9917ee332865d0d99172e333865f0d991716335865d0e19149691d92128a47514483c91248a37027c0e545058232035a27fc03703e6036a26ec44d136612ec25b8fe6892f52242a5853723a10fee36b8704877313fc72c83b91d1212ec2828dda87730ee470984dd09fe396474483fb092e37fc08f851a892f13fc72c84970cfe3a841dc95d08a3700d447b81af2591125e27f8e5907f6146c74e8e890772384c4cc890310ea125c6ed811b2de648f415a81af1bfe147e02892c4892f0fec27f8e591d120ee47099341056a125ca9e451b89fe39641dc8e131d1219ec28d8ddb009a4b14b0f82b51b82125c1fd953c8a373a2427f8e590972031c3798e891062091c413823b0a3513fe7448831048e209c11d84ff2b9a56946ed8e9d0982146e0968747023a1cfc5b844ff9cf613fc74e84791cd63a2441888270c661d1c64b44ff8772384c413823b09fe4d0416c843889ff11e47358e89099a091c11d86331bb612a4096847f0e9e370226ed61f1b8111c627b8ce2877313fc72c84791cd6146c23895cd1cf63a2426e8e9d077218ccb018e8909ba1cfc74e44dd80ee13fc72c84711d120ee4ae68e7b048a18b411d8633284611e473584cd09ba15dc749855f1bfe071c0d795b689bb18b431886331aee353427b8d78877313fc72c82470c6208ec1dc86811d4211fcae384790d923704744812f1d2639ac162811f0aee2cd21dcc3b90a3e3a2426e8dc100660fec90188b910e6047c04044dd89fe137228fc4ff0a3e3962282c62f0c66128c28244ff8c6611c431784ff0a0b4ae473d44ff9d121a0c02083b909465212238cddb00720ee474484711cb212ec341849708aa240c440811d01ae54940558e2b2b7a39ea238c4710a35137623f8e58892f14bc2a485251d4111d6a14899888e3376c01c83b9058a046424b8e7b015611d423880d688eb0fec23a44978c5e18ccade95ff1c561cd433e95a31d3911d643c886d010111c62548e8887f718c4319805b00ba387a1dcc49707f60ee434683132b9e391a1dcc3b907f70bfc71543b987720c546ed43b99d4213741dc847508e202dc27f83fb1c66148c468835b07e21412291c03d0d0222c4144851f858a146e23f8dc087f702dc1fd44ff816e11d472c84ff1c660fee1fd8505a84e125a27fc4dd1d420ee423884970aaa00f4340942707e2549c1ad44dd88ea37fc18a84dc89bf1a04af3945489bb376c05b84d98096551a24bc3171d3911d61898e46877304dc09a83b888e31d343a583b99c6656d474943a7808200fc7f84295852a40ac29e9026852b155429f9160845b08dc21c42298f161dec33a4221871e0e0c0e4421d84ce516a0f2c3dd25e506d61bc9246829f05bc349863d0c7608d4426814f0eae15743cc4079a5a201e20b7c84711d5053e2e688210c7501e63158625029e01e426f821d0c5235dc0da847108f230fc239847d02de)))) (q (q (ReplayFast.packedGroup 6 0x4f4c52c88230b212006224844b03aa074c52d8dad14a119ce46c820103d6009c00c80e30ba619cc0678a528ce728bc9b78e1114aa03d4538824f0cde19743358665069a2994b6c96fd09e620ec090807b057e0b144f68f5d100219ca100c8d91c220804b6c8993137e0d1c52049bf8ba626fc1a38a38937f033412784f3068e11242258a4708264fb44ae889f13b2582c51a8dad1479264e364820191b207ac013801901c6174c70889bf0b660d2c32e866b0e1e0334224844b15862bec54989c3082608045738dad13262a9457787cb1b9a0c1493d4201885603d4315824f03aa080444e889f110a25740c89607140e4f8c57749bf83d6009c00c80e3137d270e2778ab4937f4dbc32e866b0e1e009c224844b241a0bec6d68b2d0ffb07ac30e41e9866223640f581e91cb25b2c42480210cca108c1e58437056208e4521833883d3009c33581e92c9a22ac11c841b05f64e520f4d6cb1092009c3358449089626fc21b841b0ffa0bec0f48de9272926fe3948239047638849168833075e19ca46cc8d913b62154b6c89c31bba26fa4e1d2f11386108c4f149c3804e00640f580e3138e4bc432e866b0fc21c3c20b8993804e19ac87282fb26de483246cc8d913ba214c01080270cd619944e1972505f64e5411c843907ba264a4e1c8d913ba37fc31a80210cca11242258dad082e4fd44558239245a270caba8e270c39270e45583eb1cb6277a46ccdff137e094470889d10ba62104278863912ba227c4e189df109e271c5a189cd13ae102c46c49d7889611246d689d703aa174c72e4b438ba62d0a6d1c6f929a5270e4e389c3139a21042e98dff137e094470889d109e218e44ae889f1687395c9d449c39082174c6ff89bf04a238444e884f10c72258c38d862b138e368c1a489c30b662d0c4e54da3889611246d689d70f92368c4f14e5dac0a395e06989ce9b474c846d14dffa60237fc4ef481984ba108440c43318662395a72dd6d913b6214c9bd8da29caf395ca5a89db2b3a26f42d08e3f13a5395e72b89de9cb3108cb964e57a96a276c6ffc59913aa38146d143319bfe0cc272ace5515e6210457b4e55907a20fc5774e4b95e628142ce8ada9bff37fc724c445089606142b64e018df259a2212c25d084a4ca26ffd2ed1c92380412e80210cca392c15892a51bfd392e12e80270cd6395421c8431104a10647254e55804e52b411f825d0cd637742109621104a4804725c2fb0669290e52181929c93380412e92ed282a37fe337865d0f32009c33584450032112422580e70e2a37fc4d88aaf15722adc52985df0ed247dc18e8fd89c8f12b48f04331804e0064072833095d72bac57a4e3f888a112c3c7856a9c73208421b4aeb8bb62baa715c3e125e5290e1a38a429c43009c335882b0faa387e17d83368663388470f865d0cd638cc71b8711109200843328e2b03d2106c71388ab27ea55d4b6941e980560084013866b0cca5c9417d81e905624e5411c8247048610e41d783309c57009c33587d50ff60bec71593f49c6f1124225958e9c67197433587149c5b1f2c6e64e219c3e111422489b1146e0d1c5294e1f888a112470f8e210cba19acb6587149c5708e49ca4e2193621b2455a4e1f9c3e1cdc32e866b0e223882713c849083659749954e21888a11244d896cb1571387e39b865d0cd6111422487e10e1e26c41a58a529c372b9455084112dc9287e50f85e70be62b9250fca230bb2287a70cce190bf217cc5674e19943617ac5114e1785c249ea303c6071c01384e20894d29c231ccc2238449021a13a2704c7a712413816223844b1c0706742c547278e4e1382700c1df289137fe222844913622aaa6fec5a50b3637f456987a7159137f62cd8921159137ee08688129beb09640bc821e9be70f5c2194deb87ae1ea41da82372549379e12e8421043d25be4b7839c9bc759ac7b8480184c6214c1ea84388ff320043fc88329bbf497c3104ddb90a65b226ecc3d526ad127624e92789baf1e7c30e4dcf9972316c1a18cdc9b9b17cc12893c09937326c7b5803b2179326e01c80411f7d324636f86e11065321e6438c910e2e326a6e5c3df2989328e65184369b9308dc12193f3086d371e341940a9b870caca02942698b33164a274beb879e2fac13188230871370698c86750dca0cda5d4c59f175136f63d494ba9b6b300c1a48baa9b671b7c37293b2975b2eb465585a319392ea65d485a5194136ae2d28c269b4f0854b154d9d969e59f467e4d87a88e2e546c34d99a622336a6cbc239104a0cda6c4c4ad22ed361e91283349b0721349de4d818a962fea3c2c7570a551de63bc87850ce935fe0b681c894c7298c67e4d7dad362f1a6bcc239039135766ae903f0a92412a6aec54b0a9a46426a6d4472449030608280c104912eae5d596ae994b167c2c98ca4991b32246468ba69a93152c2a490729a8f12ec01d84529a8313047bc4d3f8b76187269ec6210c3a34de2dd85709a5f334430e4cc78606331a695c339245a347e0899706998f00ec6634c018dca3002663c11d2a49329e33f9100994708e419c4c97897604745974c0d807e114a605c4212639127608180fd0939301e3a6835a94bf208c52f4c058a6e53da138c3f32ac209c2600d42705ee02ec19c4bfd85862fee341952897ef0b0c6af4beb8796098ca3b94c4977f040419c4b8784a2) (ReplayFast.packedGroup 6 0x1204365933491bb026c24045b993be0fb44de40fb83aa16bc0f58233042e174c30e83a515e62b6c559819515020fb4502824d07c2594407d84ef13b515ee22384490896464c2bb919c874b0754222844b04a20e942bd85b911ba2ada2dcc25103aa13ac2dc83ed01f62b7a46ec787146916e60ca83ed150d15ee337802b00421974013866b0cca00644fe877f09d603ec1d4c19513e103ee242842d27b61c8407d891f288625142bd85b4874b09440ea86270b362b7c55684eb032a29f41f093db01f636f449288fb151908ce10b84470892112c490858b1c1238143cd8823105220bc0c5823d046e090c2e884e90b72221c1d288dd075228245748ac512c628a412681d5046627ce0ca8a8692c73824223844b0b16090c2248921105e13a4562823d105217445748e0514121e6c0c58887074a23744b182371046272c9138af29397168412a8dfd0c2a2adc57e84eb29650ea610b8447089638142c58237047a24744e585a50b3e27ec1d4947b13cd0ea62e981eb0751272e10b891d088e112c702858b046e08f42e98a050b462b3ca3d83a892bf38144e5895f0c22285a4e5c02b0042009c00c877e92bf168c555491d9242208c223844b0746162a443c4470896162c11b892110463814704948713e62a542d28a910c864e6c54989cb068a065453a45b9877610d21d4c3a9088e112c2c582430892248441784e9047a20a42e894870b4a288c5488ae5158209340ea842b0c4e221c07d84d3832a2a021d4c4470896162c1218449124220bc274823d105217440c5879b1c0a3824a438575005600840138019140227cc50489f913ce28143bf84eb04a2075441f84850c7216e44af895b102e236c48e963307524f6c26983bf29612006223844b0b16090c2248921105e13a411e88290ba2208c7028e09005600642d185a115d22b14579818f273606245148ab713be057406784851ea11fde6d68a9a874f28042cd8ae486f3111c22590270aee408210bca41081619bc32e866b088a19942248379074e055c10b8801148e0ddc1c08181142a27f450e87f7149e290c85091591f3e453c2578bf694870de41d382171482291c1c08a150816055c400866b0cca060432e866f13fa28743fb8377088a112c52190951f26452401c874b062a537a521c67f14861d2c3b992a1130a0014afd4a4f888a112c89c912f1f1e44dc01d91868fef09342e984450892169456d86030c1e2ab456b8ae103aa1f2441b87f72dca1bcc3dc9204942b0e9c5208379042e20042e9818107020ddc0ab8445088e112422594871c12293c51489e7142a0f048978f8f226612bc50b4a4f9c12111c225948714a2293c7c79091062a55a2527c0210cca105c21181950566293c3dc90a121ce0ae45fd4a519c121114897914f0f72105c2118a4f94122bf4553824d2c31291e1bb8381149e111c5218577212e44c48aa80410f72461a521c44b148520060158019088e112c0c48a1b06ee0e044008e051592293c523809b13a6294c2bb909d14a23e62529d0971f2a29460669568948f291c527c445088e112c5589148948f111c2258a470aee425c4948efa948f427477f8929858e2fea400c447089644c489b85771c0a2b221d3c3792692290432e80270cd6295c0ca82f9084620021bcca41071e0e0c1bc84450896291c5278577074e42547c9901f225e00e4b6794fd0362222c498850f0c920b0c91b43a7948e0e9c494901b17fa3fc2494c449026e29448488f61213253f497c892894a31a0cab4934b03620c547c74a4f888a111c22491512286425c8108f9522620e9c34195e925f253f2523c44508964524521d09d17fa44da520c44b148214cc2a58a43071e0de48134a43948215242998445089648c41bb9160948311142258a4124620ddc222844b151e4522520c44508960e3c1bc901f0a6e452251ec7a9076528ee1e89358947313346a389112ae528d60c08570946707742004a2f88961114515c1810ad9289642792e6943f065417c4a118d3a4eca506c84f086527a60ca8a7893bb1a0c90149d78e3a1c6c4e8ca791c222aa24e6d26508a9271e41488210f8d270e4219614853b1a6414e49bf888e1124686458192d615e42c092350b6d206622384490e4d164639492148663287c5758a2a832b479c19881950b22206246cc0e3241916461cf80210cca1644b6c96d5144626fc158922d11b208e44f383df2c9926fe4298729004e19ac1ee8719138e593246cc5a50d8a28a22c8c8d9137e270c46c8421260206ac1cf80210cca111c22592f1263a483c1ee8823056237242c88e4b139a169457b49cd869a28ec2cc8a44937f23644e18421137e281c98e83dd069a27a24e1ca250696284240cc1950662236440c84470896270ca4385b3079627344e88a2515ba4c042ce8af693a30d346058a0c939b0f2c013866b0e5222acb268417138f08e470f49c3942a0974210931d07ba28cc1a693f5152520660ca8819142a27cc4dfc42107be4c7240cc3cb0b66065419888d91032279c50682632c9a0d345124993875e0ac2400c715241907a612e9414832b0cc40f481948ce716942cd8ac51c122af2100c447089618a431589f91c062af20cac8d9049e3844337865d0cd61994223844b04022954538862b01ea19cc2d98a4f08564394b7e84f327da256c4b3880111f622144f6818b032a)) (q (ReplayFast.packedGroup 6 0x20dc20585d3088a112422586110c0628745568ad70f92075418889d5049e033c4d681730de61d9c3dc857107024812188caad088a112432842338122108c570840b0ba608cc56d8611109a180c50e8aad15ae13440ea8abd090a4eec9488add129a506c45294cf13a908ce048842315c2174c337865d0cd61994ace89fd04aa065453e840b088a112c20b93010f1e2a7450e857114b2055c693409181222b7c07d83510cde19743358665042e27f42d292d115b5085e0c083df072502463db8217143a213c1198ae10622024411a83e108690c4641d8e2b15b5024610b8a1d0f6e08cc570819514fa03ec1a885d3004e19ac52c82f9082610041888091153908ce2e9860f0c122b6c56b83a51289085e308885715b619bc32e866b0cca1eea07dc66f0cba19ac3328217046603ec1b58a1d124a184456d8a1f0f772b7c2d287bb13f9287e42b8925924a4c0450acac915c219bc32e866b088a19942258adf0f32168c2cf89fd15b65bc44e9cadd0b8a2ab44dec6f71b0926ae2d08d8315b5249630a8ac90cd6199432e866f031e2b6c2d089fd02f2063c56d859f15be11142258789246123d650b8615157123760158021004e0064559859b0efd22be2ca8af2913b1f94567859b13f51f962c985971409123e57a859315a90dae10b80fb03fa123c2c985970b2a0daa247c21701f607f42db87e510ce166c44e848f15a5227610b80fb03fa16dc3f288670b3622743dd8a08913b085c07d81fd10ae16da433caf3159e215e0c2878f26911f962ce8599140a2b3c3ddc17b04b2086c11e83df039116e65698acf0b36123a2dbca230b2616642cd8a1b145204f44f341fd83fa16dc2dc8847031e4e7c4f345b983fa111422485b90b2a286c12f86430afe2aaa36dc26507ce05e43dd93448db31114225817926d116e60fe85b70cde1974222844b0b7228a45698799141205e491845b983fa16dc6c183ed13cd0de6223844908960de22dbc5970b3a286c6c18ad283fb184430781fd13ce1674514857bad6223ea1bcd1e50aee476a0fec5b7142d04f6222844b0f1e28d207dc0fb03fa165410b83790a2204f455541ff8902027c2fd413d81f607f42ca82170b720a9c01d851108a2240c44a81ff0b3a174c0158021004e006430786030efe2ae4557883703aa060409e437983fe03ec0fe859d0b2a085c0f781f306f2033c2bd860f0b6e49c44de45b7888a1124b78857e8af7111422389fb11ba274a1bccaab0056008401380190efe06049a4837906e64bca0ffc0fb03fa16642ce8595042e28140ff851103de033c32989da8a2315ec2dc84af054d07fe2cc8ab2827b1f249a4813d0ece1fd44d4816511ea04dc2db41fd81f608cc10b866f0cba19ac332851115b616942cf883f13fa2b245568adb04a207ac2e98449089607f4570861d1b5a2a74b0c841107ee1f2c0ff41fd83fa199e4ea8653813626aa0fec60915ae07542e980cf09f207f40ab879526911446337865d0cd619942888ae1108e183c56485a3273e27f2288c44508921f84556851113aa1946a0d857f8b8a49e2288c51115ba15e61a2819514f914462bc8511155915e62098a588a23206480b8abc89a338449cd881914fa27541a28adc899f111422586671f8614d47e440fb81f6085c0ca92f310aa09ac1f08a8727ea4b9c57b834513bd04f6223844b208215dc82340fb8466085c07d813d0917122c5698acf1bfa123e1f689fa8917164c2cb836b95e60fb4502413d8cde1974335866515922b7c56d85a107da27f207dc2330ba6112422580fb027a2b6c56b82511b5a182454e8ae10f960fdc41d84112c3207fe474815713424d243b387f4827b03ec2978217124a04f42dc81ef804e19ac222844b03de15dc7b78fc32ad20c1c0ca82f91f1107be013866b088a111c7de8f692ad20c1c50f8f84827b14bc22284470892112c09e81ef06d607fc22fd1c10aee46ca1b5c4470892112c863857721a107be0f9852f088a111c0f7857706d6159c7fb81ff20990dae2bb852f088a111c1b590bb237a0c7c01c865286d702ac223803b095e114447c8905091e191c32792a1219a0c7ca8141ef8a5e1114223844b0a22159c0f790c903fe46da0f7c0ab03e607bc1288629089615f42bf845f1076104c1b5803b095e55a422890dd11f24a8448295ca86d702ac222844b2182394c8e980390fca0daca6f88b10c9e2414267849088bf1114225845f2182474c01c868129ba0daa22fc0ab0c5210ec225803b095e114447c88ff120a25c4247848b0c8e193c328845f09a21db442b8e9710cd14460f984450896414c7fd81ff863e55a209ec2510a5e174c223844b0af602ac153803b095e114447c88ff120a24c44b8848f2e56122c323864f0db21b6c09e9197099a4f043b691ad156e1e1c55c413d84a218a429785d30aee15e42888e41026e04f40ff9041113a159c457919b10761db2153c445088e112c1534925888a111c224844b15ca36b43048aa115662bd4208857b0b7212bc153d18d0aee462a07dc21701f60a9c579892515810a9e07d81d50b5e08cc10b82a692c706044de491f830227e22dcc44708963ecc2bb8fb6854f09440f58195128a166c48f8a09150e2b144df8263085a16e407982a726521872153c3bb07aa0a9c54a491f87da247c4fc494595be2af4492c3ed123f26fc47dc445088e) (q (ReplayFast.packedGroup 6 0x19743358aab2b0e0ea20fec1ef01f619743358a1b031e0e9455541ef81f6003c0f781fd01f616540eb866f06a2194c4ef8ab70752033ca9684ce86a303ec0eb800f07da07be222844b07160e3491840fb81f6381426840fb8af6111c22581ef01f62b220f7c1ef15be282440080f90c2e2ada0f7c66f0cba19ac33284470896168c4fe80fb9242162c41183a281ef2b3c07b8adb1c12381457985a3140903de567800f113a165457980f7071a0fb207bcacf0b2a2bcc44e8445089648c41c583ec801f003c07b83db075207bc07d8acf0b2a2bcc2bf8809091503ee0f7800f01ee111422584d30ae203ec579859d0302281207dc4d3001e0f6c1d480fb06a2160440483e10729160600783db075215fe36285c489a7003c1ed83a9100a13a21d2c715075107be00785990b260f6c1d480f70cba19ac269870d101207bc2db86150b7107be1ed800f0752197433584d30e1a202428888050b3616642c980f70aea174c222844b091618242b883a512c6033c0f743a5937e247c1d28181140113a671983a889a7003c2cd859907b603dc337865d0cd619943628a092dda20644ef8b7b09a60344b7f44d3888e112c7ed85771f99125e21684d288bf1c6c38e8ac11c222a0221dc345032a27c4ace8a8687b703dc00786290aea03ec1a885d30056008401384450032112c55985930b32166c5558ab70efe0f6c54587a108761f843c3860911ea15c4557825102ae075436286cb156a28dc1a689cf137e2aa41d284f1081621049af443b88761b1455a443b95662ae441d89d70876215c30e443b8ba61114224844b1b5a182c54c8a172d4e1d9c51a40f7801e075cb78857f0b8a0ea421d857f001e075cb7885c507522ae407d83510ca6273c55a89d71072125c55787c908be18a42e980f71556184450b824f03aa50642c040f78afe003c0eb96f10b8a0ea455c80fb06a2194c4e78ab513ae20e424b8aaf0f9218a42e9852f0b2a187c07b86d907b61b6c545840b0f424ccc985449788be18a4224844b1b5a180c3038a991556285c21481d30f9616541278ab707b65104545445f81ea03cc4e843a9888a111c22584970752117c25a84e91f85125e223844b092e0de42578fe30aee3f3a2bfc00f03ae15e6132941289d315dc7de445f888a111c224844b08bd0ea626384ad0751125e2228447089647442bb91ba84032aec3088a1883af08042bd81d6887710b44f443a9888e11242258fcb0aee3f4a100c02b0042009c2228019089216542ce89fb0c1e1dfc2bf80f9888a111c07c41d7888a111c504859715a6183c07b80f9a8361204364933481ef2adc22284490afd02460488a090b2e125a048c5950b3a15e2007c0911c12381400780f901ee257c55b40f780560084013801901ee1dfa07cc44712421124225858b047a20a42e881eb01f21874702802b0042009c00c877f110e09342238921105e1124225858b048613a411e88290ba210ac11b88231c122adc5578aa91572189c0ea88370f92190c9cd8ab5139e275c07a96b281f338140158021004e00640eb860f0efe03e455541d79c0a00ac010802700321dfc70480f6831737f456740f79566169455b400f888e0244490882f0892112c2c5824309d208f441485d1110e10ac0c58e051c12521c07d85d30876111407b85b51caa0ea40eb820103d6093430e861915e62ba45628af709ee2e1c242895b1936250c007461983d6112422585d106a216945608aef0e3654543e643a9888e112c2c5823d0892248441485d11c0a38241d446178b8a19bc32e8445089614bc2d1879915fa26f457b45b5923a024207cc4470896162c11e8449124220a42e8852f1002187a07bc4470122112c2c582370c8603ec048861703d6111c490882f0892112c2c5824309d208f441485d1110e10ac0c58e051c12174c21d84450c3214bc100824d01ee2bcc5748ac509d6121464d800f1292248c9fd89f281ef062c22284490b4a2b945608485193603dc277871f13b503de0ea8627049a10ac21d800f128e25244a688db12462224a4893fb01ea0a4c540936713b5003e0ea8273131616d440b813f29c2510c49d80f701f2003a100c273087611142248a05141228044fc8201107e09440ea84eb090a2e1c64d895b128622142da80f701f204fc42f94e08c2f111c225858b047a112449088290ba23814704865103ae0ea6297861710022814113c59f1411075e2238921105e1124225858b048613a411e88290ba2221c215879b1c0a38242e981d7140a279c4fd8a09140227e4100883f0c2a13ac2428a0b0f92089c4b587210751075e223844b0b160d440eb85a514462b3c20ec237047a1084a3d41d7888e248441784490896162c12184e9047a20a42e88e090ba62bcc5148ae9158a272c4ad894303ae10745534651888e112c536858a8af3279c30889fa892f2b4c3088a2886232854321818f15c22ab4337865d0cd61114332844b15ba171437b849702f226ac4fe409186222b6c0488ac90cde197433586650af227f42d1857b15bd15e61888adb09a35bc456e86530af227521b5cdbf273d0c460488ac9046719bc32e866b0cca16842cf89fd2b3a2b7a0b9c40b07d90246337865d0cd61994048840b084608cc56f817315b616944fe831108422872188cadb15c220dc224844b0ffa36b454e8aad03a621e4333417395c2) (ReplayFast.packedGroup 6 0xe8c54186c7103628c44e480e301420ef4066807b1d590f6e2e985f3296a29fa1d4c76707c20e9e13d827507310e96ace8378874720e46d143798ece09ec13a8a850ed229ec1b589ef03020f7c1cc436b950a16949688a7e86a3093444b802683cf09ec13c8417080208d471c8402827b079c09e4331866214cc29b902e866340dc2a5916c86233534b2b42a796762cd42cc8b3684671a0c8fa42278d460b5499742218e9a567c3b94201801e5c3a0ffc40508021bb4aef41fd87ba302a0f7c21501724f420ebd35d1931065601f819483ab13f427b8b44832b56bc22a418f860e21920c5d5591e0a1d4479e417b8a9214d48e741738a8a150c29891d2827b09ec13c87df0811048612885f109f2033c09040fb909e10cc1ba8dea81f34c7426d80e481ef1a745df409192622614a2a402b883228ca013c41126c10086afd898480331c84ab2400f888a111c225800f003224842c58e05104608dc0108027075215ac2b6838f071210d2013c0210032381470482268043111c22580190b1608dc0078921104619047028e09088a281457985a3031615ac010879515e90086007844b088a006470284470b1608dc49088230c8228147048af30b46062c2b5856d06fa055c3b384491052172411e87e1106e39241988a23071e09342028e1a80330064048813d001e0064048933b00560084567802715ea386407d8aef08be03e441c823501ee512457240fb8d8a0242013c02b001e0064048933b159e00845118027088a112c71b8ae50a1217848e785490f1247ca07cc00f0032024499d802b08be2b3c01080270892112c70c817310720f9c07b8ae52892172411e89c704420a9c29991a881ef00ac007801901224cec24b80211446009c223844b0a124e5c2be91de812300640079729003202440158027115e2b3a048c00f145d00ae0138019001e111422585930b3200ac5158ad28057009c2c98021003200ac09e8a1a805700640b9802b001e112c22280f70ad61d9c2b6815701f2176c0ea9609113e2574048825101f61b1457d40fbad524ba427889e3137e2b1a07cc5db04a220ecb7240f78056024412880270b2618d424786c515a223dc5554091a6420062015c02b004e164c00c800f088a1124225856b159617241f389c68057009c2c98019001e04f45659449046a08f411083ec804f006400784450896009c5158ac8804f003c119802680430064010884f2db9008600c802b001e00841d2817901225ca45674091874a003c337865d088a112c2ca923115e618fc3cc402b801e1114225817b0ad9008600c800f0cde1974222844b07462b2456d863f2de22b843cc89d28033003c00c8021004f52d456d4021801e008471f96ef113900860eb800f296900660078351003238fc0c74019801e0d44337865d0cd619944fe85a51c7e2b7a007c09101f2003c00c8aef0042111422381fe8043194c4ed81ab0f6e10ea00cc00f2b3a065407b800f01f217ec6f283a4801f03e4048819501ee00ac01080270032003c2cd818f140e23ec4df80fb0efe07f44f6400f832a03dc04887e5001e009c00c8a050b3a07bc43380e483df024407c8aef0cde19743358665137e03ec0f796fd03fb02440ca80f7113a003c32e80270cd6006437d80eb0e220de43058485074d07be048819511ba03da07cc091032a03dc07c86c5031e075e502859d15e5063e2cc859b141103ee560867313f103e6329800f004e0064072821904224fd2048c0912de203e2048c1fd01f6075c0ca80f7001e19bc32e8027088a00642238449089607bc07281eb042a18440c780910f3217149188ad115aa1bdc1bc848506d608020fec0fb032a03dc0078027003207bc07286110c0e2ba42ca8aca83df11142238481013a17ea0ebc1d701f7360c07d41d783ae2adc0ca80f7001e16740158021004e006407286530efd075e0ca80f70c222adc2ca8aaa832b111c225858b046e2484411800f03ae086421b40f783ae03dc0078211042a08640ca8a7d0cde1974335866515b607bc9a481fd15be16944fe96dd07be214c0e58add01360d144ea41fd909e1f0c21a41ef87460fb41a841d7a856003a07dc00f004e0064b5880e481ef003c1088611031e0c44564400f8cde1974335866501ee03ec0f7800f0b3216946e589fc801f07bc0eb80fb01ee003c0fe8adf0b3628246f28181148a4d241c381cb0136277c455834d15ed07f60fe800e83df248441484490896111c2c5823d0ba203dc07d8823046e075c31a800f088a51ec30e879503de15c20ebc0f703ae0e941d18e050752089e2d08226875337f44fd43a58b26166456943a39592167c56f41d781ee38240eb83518c6a19bc32e866b0cca227456485a113f9075e1f680fb81ee003c222844b071a0e2c9a492311bfa27ec7028351159103de07b80fb15660e8c07b80fb03ae13a456d43a381ee03ec0eb8adb001e11142258ab3075220142b88181140a167457981fd8d964dba0ebc0f701f6003c2228447089624842c58823046e075c57a87950ae20e2c0f7c3850869075e3f080f701f6111c49084490896162c414823d0ba2107430e40fb81f6003c222844b03ae15c41c292f283af03ec007838725e503ee007844508960e341c5857081ef03dc07d81d703de07f41d18aab0a2215e40f5844908962b5430f84110fed0e8e0f780fb06a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x177625e84c91ba90dae316862f06d6310461b85dd188d0dae316862f2ba60dac6aa472f905e2094397872b0efa1f1a0dac38303691e36009801b017e02840e196b48f0f010ca0f42afa71e5134157477d8f1a1df42bd477f8efe2f4c2d28d288eff167c2d08bda8ef32eb45d48ca10b422ec23b4c8530eb51d9e3b386c50ed22fe42cc8bf28ed3166c47847679aee2fd436296ac841f083c91447538aee06bc09b85a9127a2164498951c8ea300fc25584508e431d3433c87eb0dae1dd44c288c711a209c238ec2d925ed134633f854f09861fa4430899e8613157c9bb415d804a0574184842313c10c260ae801f067a1344012415d8612007c0ae8345067a1b24530415d804a10843f089c50e6a057238dc3fb243e53fa389c5150b15165e5e08b5f178a165c679407180e25892386c6bf0d6a15ea37dc8490f2a108c40746db81861bbc17c410b821600b236cc31709724b72354c0b9009e039cb1f868f0dc65c2c38840018002002c0b246a5a54e36b234ec7570aba4c9a33bc6a304ee1a1c3e092332e3219d6376857a8ce700c4a88466f8d4a1aa2234c69900c20ca423492231831003e0078dc08cd7003c3bc4667801e512a022c00f0089199600787528453003c114422f801e08ba32fc00f0fad197600787da8ca7003c6d44651801e1eaa136c00f04d918fe00796ea83b3003c0ec461f801e1e8a0b4c00f02d118660078d9a8297003c0a54617801e4e8a1e9c00f07a518560078cba8c23003cb14460f801e4d6a303c00f296d17ee007949e82d7003c0b545f9801e4a222fbc00f2631178600794668b93003ca1045c5801e4dd22dcc00f263516de00789a48b6b003c96c41cf801e073a2c0c00f2555067e007819e8aff003c90c457d801e1c4a044c00f011100b6007802c8af7003c33a4579a9ca5afa290c52105fe24da290d08b06063db2269c4d324151356007945309aa2262288d225159a47147f445098fd21c0a274c9b90fd221f4440897112fa1dd432789b489af0c5418b8fc689a70c5418b8fea89a3108c537417b8a8a05ea267c67b1471125e25d8cc6850f12bc143448f808255b2245c04113b912164278df288bf19fc4cd444b90a649d2224c0b728b1111e03c8df8888b01e4727443b80f236e221ac0791d0d107603c8e1c881b01e4718440980f238ea200c0791c510fb603c8e0c87b701e46e943b380f23a2a1d8c0791ce10ea603c8e82874f01e474743a580f2398a1d1c00f064e007c9b8405f8c4e017a1c9c25126bd0636139818c86f320ec5de436b8bee44621a9c54b16150b962218f928503040c462421795462a5c27b8a9e804b009400f92eb2d96590a015c0791c890096012802b27320b942e5402b804a099c3ff402586d609d413d839507260b942908185042e4bcc45583530cbe00943368279002e1c3c071837920d2104c140802a86f329a44f585a514b90dae1ee830886a70c244f083dd11562be41a2801e86a30fac5064309ac86007a015c27b04f2104c2078a9f00562882173c26326510b9698082e4842f09ec13a83df2642085c33b42e584f609d41f083ed07260e543c78028850327942d28a2684ff2094a03426f847210e20aec275004a09e400b88d8803f057400f827f04ee09e4b7a8761066609bc4e0427f821e057400f827704f21d849428333104a08e413f843704ea197c012866d04f2005c6ee842301c628b4387920c84ff007c13b82790ec20ccc137c82509ad057600f827704f24a140ae41e7884e37d20aec01f04f209dc1998239056a52842e5411586123ed2066cf650606420a03dc2ff062a3e0200fca4b04de27bc00f8a3100f62a141ee85a5262629fa03dc01f146209fc539807b04f6009413b8017109e0faca5789c9022a583450980e3019a3ddc7d083a11f21045600f8a31295e272413b86c7150609fc539827b0cbe00943368017022a108c9808a890e1e284c07186f9019a3df41d08f9c822b09d400f8a310d8e2a0ca5783eb0cbe00943368279002e108c9808a890e1e038c700401f84de27bc13f8a73032201ec00f81e714ee26ec13b83bd05020b9408a842326022a2450982e702ba0e9c877815707b60d420aec27f14e609bc4f783bd05ce4c045098423151206440f38a7704ee0e3c3c78a7b02ba17e480082bb06a10b9e9808a1304de27bc00f827521560e3c3c78ff302ba29ea172c3e10501045613d827504ee09e4851912d221e0454874428184de0dac4f7427f879609ec13b822d87660ec4411822c84df09ec13b826f1bb229ca137d59d07be09fc50981e714ee4c8454487cb150a098cb268a83107a01ec00f82750cbe19b413b8a4b0e1e1be43f989a111d20fdc137907f074242a2137c07b150a098c1ef964d150620f400f81e714ee4c8454487cb14961be43f989a111d209bc13fc27b04ea05e4210839284df292c0f38a7714260bfc9f4411585ce0b941aa8353050209fc137401f803e01ee0f38a771496103c2068a8925da284a00fc01f14261d9c13d827526021084542839b030a29ec3b492ed1511007e3b3827b04ea0de454483a313de108c1ca839b07760f741e5815714e606449758a3113de079c53b801f002e2724050807b1b6204521d1c37926422a221bcc1eb03ce29dc13d801f004a09dc00b8379074a27bc12683a902ae0f8451e8a7314960f6c01388a31352) (ReplayFast.packedGroup 6 0x33418083191ebd275e0e181bb113927560e181bb0491274e8568301210927461ae83dd165119861ae83dd0cc126ee17f83130e463bbc08f89ba8cc30d744e889d328be5c04aef86610cb21bb441889910d99274e1ae89d1062e0bfc189911b1392099c9cc92eb086e54dc3e292f493a30c5418b831300f63ee445086e50d0a02fc17b89cf29920f749758b28939f1a1401286b110a61d0c4dc49cba5d6068a4e4cb2927ee03a24e2c04316524fd49fb8263259504b6133812c93770c5c17f831322361c8c77790e30066016c040886b10ea216448189b522264a3423c91172baa44524dad64909464a3488b43698d46009445086e50d0a006c05f82f70af60da43ec8404935b010cb32435d89b626ec4d689b5138a0b7c36186c90d724c74218972d046a5324b2c80b724520bd4008835c938b26d44d689bb012e1b0c364931d2e5a48a4a649658936b26b44dd89b5062e0c5436186c9263a5cb4a6480e91f7126ee26d89c5136a420c18189bb1ec927164da84db137601ea4e0c4a31abd26d626d89b4937b227407349b586320c0418989b51ebe26ee98e80e8936b00944da86e505ee26ec4de89bf0faa1c2c30f8826937f1a1438a49bd937626d437282f7114202fc0f680250d0a1c54422885f109a1a7c2e249bb8f7626d2359c0250d661a143a289b9909a15ea4dac9b509b626b24dac4db15e202dc17a95df0cc24c742189229113208d400882df06bb07fc1ae82b2935b22ac59449ab828e00b2071c15d01c626a62bf925a934b15742c549a184da17324cfc7fb10c9266e411882f0e8d262e3f787ed23e125f634095be92d725ac81b8557207125ae2b2855f2305258e39f811d2a965cbc283495f8cfa1a04839494d845220024a4d0a7056e43b24a3c2bd058641ea2e7c65d0b9d25160f0802c92430b1436c41bd835a0b245bf41b7809606dc0de889d12420394102806492870a3c38a493784724f72492c16d02fa0e8a491c5990b4a2ffa490c15d113a012c0b580e4923f150c2d4491d833a072247dc683285d23de037806b049123d611f92b7240e1cac273436b806a12ec1b54359807e115447c88d1044e0e7c1d58359227d23c6349970891bb46c42aa8bfa88e313b4238453b8cfe4e22175c55505d64be4b1e453991ba14e4836854f20a514e629c853b20b1237682a90708bc31a8c11387450bc215ec3d6881891b702fc1244867897a1cfc66e46759bd6219c3ae86748ed31da40d981af1fe51da676b81b11d79079e0f3876880e3079c038478783ce1e1a33bc1e70ced19be0f3866e8f1b079c3c644d583ce1352060c1e7018123660f38dc2915f079c64847f983ce1fe23a7c1e70e9d1e960f387a4914b079cac648a383ce5a2244ec1e717151d6e0f3875a912f079cb8c488783ce47f243ec1e72db5219e0f392d681ff079c07f486583ce58d242fc1e724dd1d760f3875c90af079ca3445f983ce17e20a6c1e7029917260f385c8909b079c9fc406583ce019241ec1e724ad20ce0f3932c9063079c96a45b583ce16d2416c1e72465209e0f392408287079c0a1481983ce20ca124c1e704911db63b68ca0884b0fa421246a981721aa4ac248018c3e1f1a317c4cd00ba38f428140d7801a001406b45db9896176a316c06705aa4efa1dcc6990ca908ee24086a10d99079e11d81e7077218b43178421084618723ffc1af194d1ff632d86cc8fef0b1414447f380660aeca6047e590ea19ca3efc89b0af508ee11d8827086d1f6e19184c725b91f5e2998dc68f9b0b4cacc47ab82322cfa3cdcb131622166458b476d994a32aa37dc7e10ed918ce1d083588c6319fc1d082208bdb06c42f5c03f2b89177e15f953c8bbb15dc2ea951b29c1176601f8b0a8bab15dc93f436b823611d2122c6812a2509062f585d519f5079e2e9882d03ce1bec2ec41e78ba609041b5824503ce17b22ecc5d30482177412281851bcd0916122862d0c5e17646b18d6f0bbe35522f6c2450ba620b4413862d0c62109c407878917d117662ec85eb0baa35a22eccd590bb2354a2eec2450c5a18bc2ed8d6f1ac6179c61b45db8b6230ec2ec8c348b63176c2f98d6886d70914317836b0b6217b49d545b1986a175461842478cd2196c38842458bba091c3e682470bba16c431686310c6611e423f8e611b6e1e6c7398637048a37dc1848e770aee35dc2768d94848f12ac25287ab0bba1e6c25984a51baa16c4123823b025e1f260d192ed01d11eee34295888bbb56942ee4245848a18b411d863302ae06bc0e388ee8f431a3c38845b18f4218cc31785b109321eec3e487cd9c9a12dc73947c99062091c413862d0c6208ec23f8db70d921b143a38e73025e4d0408f8e0b058a0a9a3ddcdd1097e39ca3d0c4ab094a18cc31785b10932091c11d879b0f4204bc3d5c47f1ca11e8625584b3094a091431686311ca23754a1186c90d8a11fc9a08dbb1c1e0b145d5946501d116c61238631047618bc33086690cda1e842e287ab094a12cc2558e511baa11fc23c812f1cca554c2d8852d1d091eae3d086e31ce612fc6e884b71c9a508c12382450c5a08ec31986c508fe04bc6db95ab01d22dec08f863728ca167458947a38022545a3a9c05d0ea516c631686310c5e16c42bb8d930bde36423d0c5dd0f371e6c25e84b11ce51e6e73f84a51d1917763178633257217746f084bf1d19)) (q (ReplayFast.packedGroup 6 0x1ca4a2980430c7e009446c819f044d052e066804303fe00940f09695029603340ff81e12d2a59820f0c1ff23ce0334021966502260c6c180807b0cc24232089c0cd008601ec0ff80252166044c85c8305210602dc0f087290e8e1b2431f847f08fa208c4288133003a42b4a308c790cf611449b38899014207ac0d5816b0919114623e80b700861ca431f80250656089c26a819f024a026ca1f87672b76276a0f0c0cd00f6044c85c8305210602dc02181ff004a1144250814b8202049404596c5067200b40f0882b0295128603d80cd02262772246cff50a960652228c0cd00f6044c85c8305210602dc859873f008607fc012806706560cb4016847d044e1354a3090af28a2067c092943f029a56ec85a89db2bf90c5605b86ef263e1a94250411380f642cc06681ff064e0094342847f08fa42b4a3090af2a5e42c44ed84a3062a41dc3308729022636cc9d685e117010c56aea890f121221a44958c19068e0d2428143138e52044ea299660819b033497781fe819b01ec08983192cb21a1406686e503fe00941898f6708f23da498387290e8a1b24358857b112e1d6c3ae8f731ede3d842bb8535027e57e460b893b073e235cb908c0707e2509a189c07b02260c64b2c8685019a1b940ff8025062a3a9c01a83130e521d14358857b0e92225c3ad875d1ee63dbc7b0867f0a7a04fcb1e88f911fe23444b88c07081e1dd21aec0812cee21ac3229556862b01ecb2c8685019a1b940ff802506261ca43a286c90d62079c2f0857b265e0cac03382fb0eba1eb4009878d26d60282189c07b06ba5962089c07b2cb21a1406686e503fe044c38881e78d0a0094394922d0e8a5c94358823f1371044e03d81e71db20c5403d90b31eca00bc08c80cd03fe42bca30805d062602044358859120a044c32592252162276c05584a90919044e857811308c90c4e03d90af00ba10fc7b2802f0232596406686e50d0a0094351857b03fe0cb415a83490592428c189875d0eb6424c85a922504e604fc85889db015612a4281892b10b90c5603d90b31eca079c76c802f0232596406686e50d0a0094351857b03fe0cb41958479215a12ec18a84df099651144628451216e170c94686b3192d114631b85430a025c6c22844df80f6596406686e50d0a0094351857b03fe0cb49b689bb06b31d14364875b0a490c5615a82c92426428c3d683130eb6206429287d928890c4e34287c50e8a4d620f3c2d508fa089c03d9659019a1b9434280250d4615ec0ff832d00f63d94859811d03fe518485780cd28a248944ed8b3106922de45ba857703ce42d2089d22513b501ee0ff802506260bfc18b831500f63ee488d84df02020d6487a8339056e044c2db85f68297052c20245b7820202dcb1c85b7231e11fc4b6889a8b6f02dc87a9447021e0c9c34185b71e36016cb3b8d87233e128c8d245b788fa46948cc8c1911862434aea867686b307fc26f8101062e0c4c17f807b22360c547dc80b706b2463c027847f11b90d661ac94a3020204bc12d80b70b6d19de912919e86b31a0c1968101016e010c03381250c7e17e40a690492356203c29f82c306b2459a26fc31706260bfc03d911b062a3ee40ff84df234a19dc87a82b7016e1a0c4d68f1b00b6047cb3b84a31b0e467a26fc025016e0cac19684d52946469426f867793be463a26fcd5f016e128c25b80e9233e46bc1b486ef252e4c7c90385c12c36137c30584050cee1a1cb0944d580860b54033889909aa028246ecc7f025d16de075804b0b6d203e29f8bfa89ab096426a45b79b02412226fc8dd20910da605b883d041a01bc2fc41a98352092203dc1ff004a01ec37289b50e52137c5c086850e8a16dc916823f06d116de3a2868517021ca437280250d4617842bd884d12da077407445418d1a341a26fc1ff136a137c916823927e9137e0ff89b50e5201ec37283150626009434287450d4615ec44b875b1f763edc38a87e10b6e209c40787ad044e3abc01982c509be14f42a08fb12a0a3d322dac61f0b6926ee38789ff0af621244ca49b58f7601ea42fc4312e5a08e4695407b85fe0c4c03d81ff272654bc88b885f0e524eb4a2987230c5e444cb308eef058a270242fc68503fe217c6d9871090bf1a14189807b03fe0bfc4da885f222526d6317949728a5217e39182ff062601ec0ff93932a5e445c34189b5094623e442c885f1dde0b1408f89bb2cee2dfc351805900ba44540d9910f05a655d497a8deb2425217e17f831308fa4454aea90e30cc3089c16a86a3090a4bd2317c04f01cd0da6426857b0d3e217c38a435d8d0a562406641ff86d24e641b4866106ba099c21b87c5139259640ff830106364234aef83dd0c0907fe33089c92cb20d741b48267086e1f144e28ed921720c1484186db2bbe02dc17a90b10c0a0ad4169907700b63b64087896d216607fc39f84a706e22e947fa90ad006211e431790ae9393272c1b4c66113a21b241b489c92cb10da64e886c503da1b243308369139203321b4d3f5046a1b941b489cf180127862d28bd893bf013cb3249c58cc20d7416e89df06020c6c4e2826725d64e6421b87c50c0a188c9e149df86ba0b7433089c504ce4bac9cc84370f8a188c30296592172577c5c949c586ba0b743308cbf138a4fd4b2c80cd04721e3445049dda1720c144d6908293b742c426690ae819b) (ReplayFast.packedGroup 6 0x2d8419e8d0a8ff30fa40e5476d9a66278469c41d783ae1db23efd69d175d1f762768c6e860b3bb4182948a8fb32ccc18b96b88f9b2eac1a384a08f6301d43d888490ff61e6e19a833700d61e6a3d8d5371a3e5c8a158c06b05611e363c683492d190486090834706922c520a5c01b02950d4e01f83528f5f51446da412196020d2c5d740f581ea04823d6cae32a5e1e7a3cdc83305611e3659b834b195114e629c8555269d1c8e0aa802c8dd7047408f8ea705fe3aa20e2c3e30389052e008814a8d6726543d7857a845708ac09046a5870201d233bd3b3104a5a12330c1190109192e0d981b11d9d18fe98a81b11d49184e29f85551fc917860a693268b873d3c7ad853d1ea917062e0831d2915170698a8eac8b6f346483045259e9e3d642568f508607149477681af06063ab2292cf4b06064032281c7b10f5a15ea26bcc03069612865c2879a890b30241a58b1288a32c946844407a566101a209c6eb1031101e27c969087fb0bbc2bd43b789ae5a821b1c6592c210c6e5a08f45063a3ff218cc7b510310c4e600833486231b942bd430187fa02fca1342f987fa0922179c75b0af5071611c8243124a0712069d37902cd01ee38a87cf0af501d603a807b05e60c44962801301a62e0c17c82f50dda0c0445593f506de5912180ccbf144a1812069c07b00ea0c4496280510026587c17992f7090a2284189939911564fdc1c383010a06149415f805b01a63eec7d88f4d1f6a19fc18d40d380f601d497b8303023244748898b1b0cfe034cb3b430186020c647ba8f8d1d523e1c7c18f470cfe016c18dc5550bbd0c4e65f84db25d60f84311431185e601d4242807b06222e0c18a83e1062607b44298ca2862b10c4219823927e50c4e962801306de0f840f686050672328c17d823f09410c4642f836f07c207b419c8335194608fc2508c0085e701d495e807a80eb01d498e82d900f5077645787f90e2901d636486cb00f60b6426d848503da10c411c83390af25cb418a82370866208c1db8821046a587c4fa92f101d201d45c183110a06101c37982f3067a0d2c08f8d3b185a343c7168d3280eb4bc44fa807b2c3e0b6436484db2e5a10c411a84331042121436581ed04720ce411b8823076e15e4074831508a20c4c2db807505e60c6c08f8fb480eb1b2c0f683390db61ae4b0f81dd06c601d4239847924f22fa2179c413067e2c141e08b5483bb0bcc0ee43638c2e0d8c17a441396462d945c48b9106f22d6218ac3150b820cf469d8413185917065918413172116e620387dd03b916de78d831d1d5d16d6026928e891b12347da4591a83a04a2292d0e306063dda281ceef06063aba26fc7b5115d121603d868b059e4d8c1e5848511564d6226ac025108a05a440644a190421012246c11d02323c52228c69129910da6355899286370c7408c8f1a86270c4c18d83191f5d0d762da870e86230c4418083191efd0c561a5833f163e104c5ae43139f420c748b343119f420c0c887419f8492067c443421f8f12210c40641ff85de07720f3c04d29290776012828f0fbd052e00e863e8227525c19a40cd8472087a03dc0cd03fe052c394945303ba4d9c31780cd03fe052c394945303ba079c6c3811300f60c9c1b4831b1db242b483b90b306ba42c20f3c1dd03fe052c94286e503cd07760a58113019a07fc0ee804f0e52514c18841e18422082412441dd829607fc22580cd03fe052c3949453022601ec01286850d461b243a2831100220ac40f080e903ba0434195952f0e46274c189835926da15ec3d988ae862701ec189830121123b5484384a3023e547a189ced92162276c08f84a316d107763948025272a003c5c081dd109907860128101001e1ca49d6896d109a2e020a5c113019a07fc0a5969503c2013c188c0e72cde03aa0f0c0cd03fe052cb4a811300f60c5418880e901ce07ac02581e108a23b6483b82bf0625114606681ff02965a5418a8d87022601ec193831b06d3431476f907f21aa43641aec2bf0946047c01a805b06b90c4618a81ff0296511c089807b021e040419c81ed2d620c441b4831b1db242b483b90b100b60afc5d943699dbe41fc15f86cb190a436218ac14b03fe009412386850e221b942dc414b822607fc954814a86273b6485c90ad0cf6152c0d7954d032a240c00587e483c301ec7fe831b1fe906f605b836927a1052e06681ff01d2052c02780e728a62094907414b819a03a40a5811300f606f4180831b21b2423476f90c5016e599408f801103c2128c25b90d521be1bbc98f92070b8210143e6931c83c32dc41a48b2f05a64c720dec0cd01d2052c03d90b3217206f425c90ac837b01ec0898ed903fe03340a590b9060a420c19583691fea02dc859811f215a19ec0de90a305a61c1c12e920f10ae213c30282fa82971eec06681ff103e514c39180e703fe033440f8337047208fc9c9952f00f6514c31789d30226012c0a5830121123b54251811f01d2068c5b892b303c2087a0a5d52f1db2420c8588ff5023e128c0a590b701d2068c5b892b303c3184c5b7414ba162128c2a8875111f223fc48289412a46276c9b68575035e18dc48f4113819a01ec0ff804302260c6c0a581e1250a4d9cb3241e18e52514c021863f004a0c4c08093ad024a026c2c8814d08fa518418a81e121b21d1c86590d51046133463c876683c3))) (q (q (ReplayFast.packedGroup 6 0xbdca2995f1063a0c5c0f48120863b25643ef42f7820a006465f81e990a65a3a082c6cb0209067eb0f8768820b43941ee81ed03d21b2400c815d033e0b5419c8239020a11f421c8097013e208c63c84d6833f0bdc131819f05fe48340f482df06562d9c364801900ea105c98f831d08f2204c0e593c728c60d2e1c787b909a50c7636181e905be0a8435183b724562d9c906801902ba01d40e5838f07a6134c17887b90a9215ec3a4956e85ef1b0c0cf82ff241a01d4364801916ce07a420b931f05be0a84351922b056a057426b81b312ea0bdc3dc859f09a61fc41c787830af60bc418e847908b215f44d2431d863600640ae83b700ae2fec0168de3026617b2182c41901d10bfe03a80192d750bde00c8484833f01d400c81e92c3e0b3c17b81ed067208e421c8849020a0cd4170838b126e042412192c1288e1b242108375082e185c0aa819f00320bfc1a5889685ff2c6457f8b13161a2c2458a84f124f50bde21085b483d3439436581e905ba0b54b0f86c905fe0bdc5b342ff80321b240f482dd05aa587c03a804310660bfc17bc09f056700642bc880f078220343c884d683d30064364830507d6567440781e905ee07a43648019060a567440783eb063907a63648019060a567440786c107d607a435b807507fe0b7c18b95f106ee006c6f582b287ff0064427815d00ea0e3436e8bc301721f1c4e3882f0de2187a182c3dd060a0ffc311c2df0b83098c94392ff10bd0ffe182876900e90c1618280190d92203c17b86c90032203c182831d80ea0e2c0cf430587ba0064364857900321b2403a8305101e098c0e5928725fe0e2c04c4305803201d418282cf062e57c405b87d903660bfa182c01900ea0b7c182804d10650c1600c86c900ea0b7c1c58375060a08b41e0880c85ef48ac0d98b66833f0c742e04087adaa021a04cc85f05bd021e074801980ea02640cf801900f25c4442787bf010d01e6311880300f1006600c92ef003218fcb0f920d07fe067c03a82f704ce5c44427886510621ba4b4343ff833e006404c86050c96098404d812702020ffa325c19f013218140f680190c7e587c23e920d0c96040419c960f0d461ebc997464b80325ba4096463f803204aa0cfc19f00324bba0cfd6d50d8a0064b768099003204ac23e871f00ea024ca0d812d0846067c31f833b003e2f5c69a860718a6168c2c88d248c7f28fc31f8606833f14e400c80990256506c342812d01fa024c23e964b0e3e1c54ac287350dc2181c6978cd10c7e0cec3bf85910ece067c5f4463f97561de42c8c5190b1514e636282f887ff098400c8075024e5ba4906837f071624da17cc1ed132101e603c8622803300641ef82f887b30b1415f907c869330bc0e34019a3ce006219fd2550c39021e457930680f3267c97a40198132021c13382f9257a031c03a83e10796108420b842303da538c31193c500f2006496f407986920cec687881f1a762f646168d39106e1bf4a4e401980f220ac00c833f0fb9021e36296d5010d0de65eb8c531a69067e38b89231a61021e13383d90e861d14a2f868505f2026403a967507060e041e58087264654bc1bc95390e2a19a437088af0f6a15d432187ad0c3a067c021847d08fe0ffc2b985870a7248c419d8d131a46349438b8d1c833f59d403a809907b21d1413395390d0a1c5433482f9079622bc3da86430e861b841bc87ad0c3a52341c08383185e0ffc027819e8a73187429c8c89193a31cc6098d8b0b2114e62ed8c87200e14e42c894b12371164680385392241067e2b9852b24621de419d819e87b3264442581ec85f3026403a826710365a14b8888250c0a0f642c881010cee0ce4a2982fb0d462c3c17c459181320f6404d8267255a206cb8886052ca2188c98992bd2bbe0bfc3ec82c90396075e0c081d687b3479cb8880991036594431186052bbe4af496f82672d0a20949e293130eda32121bcd67f12d9089695e845103620bfa081c6072705026604c86a502050266b2882672c9a52bc0f68099044a040c04e8c7d034601d41c584170f4a483204cc10300ea0e2c1bc809907d20b7c35191e707b10de603a81030702040c02580750426479c1bb838b018e099cb2696852ca24c4c41a8823013a164416f88f710be0ed412185f90346105c17f87d903660de2081c10327b10c7631f831d0c95089611282d5177d040e08180990ff1067e3bf8d2482070f748f3809d26265944133964d00ea332446182df0d4621a406f8207083203840d194e3033e215c08188ef25bd21a64619685106a4c4cb2882672c9a031c03a81a3062e105c1bcc37910d20cfc5eb8bdd179a09442f986f92799230e03a8421009a226e1338c2f07fd225e9638519180521a61bc833f1731217e351888687a705f41e9485d912e1d6c2b843d987b2098404c92ff110e0b7a3b4c38b03950c5e3b483170c96522a42bc7d905fe06b42284851905e20943e347e782ea00b2387c4a31fa91bb6457870e86f32e7c5f18bd918120de460742f78dda0bda17fc7e722220bfc85447e7862e1f9a419d229016e106417a47df80865a8c3c3476d86920cec3b640198fbe32bc6588c8118ea31ec60a8c95106e10a40e987cb03221e74126801887ff227407542f787fe0bda406d4d51019207e40f8c8a905731b419f8c8a903f0cec68b480f996a0d2c19f8b04901b) (ReplayFast.packedGroup 6 0xbdc00c82f90e2a1b94457814b0c5a4384297956906d20adcb394369a1f243dc2548f788297052c1b4928485f3006403a86b10d8a1d0c0ae83b5130103d63a184e125a61b8c11c89bf08464fd2007c07509ae598403a847d0a721d1421c823925a6097411b92d108fe1ac436287430d0a591c26b807702ba561407a82f90cd2003c64684f18032315a17cc2f917d103d639282f700320b0c6338b2718c63174608883f01e90aa692382a90e61135e00992c289a7010ca8b80a0890b121425c8d88890b45e4251917e88a315c41cb94f52b424b32224c85325c1038e49280e2862706248f08fdd095e47220c4c1890625106eaae86fe88333c2c16290a687ff1d6c2c643d9aafa500492e43d58afa1632105c20b1bae15ca1e9c3d31d6612b475c43d3898e12bc79843c18c4216f42b8431386264c3c38743b78f66500a1dac70b108a17142c0899486c31acc40c434b86b23b5c15f907480eb0d2c617807504c25bb444e826106c2071a1acc2b7058a0b0c771434b813601d21a3d0a5056e43aa17fc9471291064e00c819281c3037c070802c80eb0bfc03a431b87b23ba415b8edc860b0c5c6754075a8364e6421180190d8a0c146178267025622744b688532d0a4e641c08421070607b44c886bd0636438403a80eb0f5a013c92c430580321b14429968527320e04210838303da264435e847f012611f438a87352bc222bc03c830521c10cf66c7899b0b1d0cee2d28bb4865f2f2c2f78bba82e305c40c1802c865b0cb41978cff0b2a33ca197c32f0b2633da196ccef065a33aa197c59f065b1664674431d9776336c2d08cd886370064a0d8980862f17a46784313a3924c3c7e2430383b21d3a180c26d11590bde3b582f71ecd062625f84a5096e3efa0a1c1430311082e2b98571041616fc30e41a980ca06a217fc85325690be645297270af506860d0859085ef1dac9bf42b39e3a3c3c762965f1ded094e0a1814d0ae108965f38d56841f51445f441e99fbe436418f91a483a33db41908fb4824344a418391a48227422c18790b2820b11cc01640bf80ba016c8794087a7be4e8203cc69f0f6901d63fd86e10e29006603a8019017e1a140438113165201e4082812107ae525c3d84121820a044c00c808700ea02fc03c8b29109e10e411c8337105e347c40387c6822702fc043812103a20b54342810502250746090809f0d96021c09082dd262601d405f868503360b54b0f82b305fe42020e2c2531641048636581d1020a04840f681c5066d074609083e90c460744090c087017e1a1403a86cb03da04840f482d3066a0c4c20d94c883d3048436581ed020a0cdc11c84391092021c0d180be82430f7403a8019017e1a14043819b0d9615e4407812126260bfc84083c1101a135c3dc81b5211d066ea64841b27c90486043801900ea0dfc167838b020a1b2c0f68335101e4c4c15982ff0605041605f87bb010f376c043810500321b2496886c505ee083c942822516b6066c2d2833d1a89021e6ed86c902420414043807506fe148437586b10d8a01d42178105017e1d0c3a286850032057432182f703364e4c9ca9285063604241b488af0b1e0d642bd419b803208945ad85a5033504863648105017e1d1421c8239272a0484112419b96ae0cec59b4121820a02fc3a2843904724e5400c86c516b64c4c04381210a421bac8408b8507860f042918b2a8243041405f8745087208e49ca80190d8a2d6c043807525ee0e2c240830306ea41e41e183c1045a31ac19e8b2a820b02fc342807503360484180842f114602ec08294268337048405f86e50e861d14342801902ba593411b8239245a1a8c2bd875d0336140c1da419b824201d405f86850dca1b2408282f8824302fc03a868527ca041620d958a81f7140c9b540e3848635e205fc0fb07be02fc07181e9062e041400c80fb2b3a316403a834b16cd02fe03a8317020a03ec00c959d0c0a07a4071920d017e07b4594815d07be098c21c81cb039247fc04a819703360482071c317020a03ec00c959d0c0a07b4594807528a657c413180e307aa0c6c0e38043044e5af419a431b84861c1c19c40bf817e5a7a107c47d28a2089a071c0e30086072a0f4c0fb03a301d40cfc37f033d03ee19683e101f50486934866681f70cb442784390472041418b9313063a01d410780fb03d22d9c00c812102ba06cc0d885a124560c6c0e893550d7e1ad44a6872d067103ee427837f258a10e420b80fb002608e49b193e0865b041400c8317024231642d292d1063b00643c643178896083a182c5730ca6187217cc2fb2e4a1a8cb9042f780321f32107c105003232fc362820e844b006417b834706762c12107c019020a0be465f41e9820a006403a92bd03d20c141078381044a114421783d70fbe1f640d78121272a4a140849268844b01d400c80b7089220c4196832f16c5083e18b8105003201d40f48305109e10e410781210472006c05b9695044a1a9c1bb8dea862f041400c807503d20c144278439041e048495e95f1063a0c5a107c239109e057435d86af0e524e549168675041e0044934430583d2041400c86c5197d0bde00c8ba3067a2c020f4c1ed020a4af400c807503d210bc3ef82f728a657c40438121060a1f640d78450860b181400c8075060a584217bc1050032220c65f41e983da041495e801900ea)) (q (ReplayFast.packedGroup 6 0x4c22096c0ed04c607340cc92870396147c934834a81db052c342812d01da04b400c814b00ea127435a86850af204ac0d493b305560abc1a5412d829600640ae817f030e04b497b851f0552165c3c786dd0352498c0d18dbd08a104b60ae812c8557575c154c7a71386068a096c17f030e052c3428019025a396442781a92e0e1bb42e387a70696575a0c3c49d029505fe0a5868500321b1435887430e8a2604870967302fe0d2c97b851f090221742bd88af0b0619ac2b8417f8d0a0aac179835c8297052c17d817f0d7e1b1407685c482ff052c17d817f0f4e006470a92bd25ee09d435a87c10efa104c93c831c82ff0cf417d414b85f60aa400c85972bae0d2c0c3878f10a21ad4362848108b20d643d483bd055e05fca29814a855f4efc15787a286b30d641dec12b0b890d669919269078659bca3741878f1e1ad4039847720f2484c9c994450f520bb40c3896e85530bec3d386bf0d6a0d6413b82ab08060d7492382a90e5a0cf43b1865d109e20621acc01906965bdc19ec78f077d0bee00c8981067a17ec2e582fb257a1a2c9ac86cd268e090c63e85df197d0bee19e8605003259cc8708981069619bc351935905560d74343851506b251449348d8f0022006c2c78823105220bc3cd82fb12de06142ad8d99159a03ac4d8435994c626042358d990a2211c479782c908310cf600c967313021ac41ac92f708f20d2ca28833c86b30ef4240434b86960d6463843bd80321af43589673130211ac4cd83bd257a4b14009844a8adf4c3490444d389a62d32225cd9924f2214c35343bd88d601d400c83bd089641e21ded125077a0d2a1dfc7a71c29061e0c3814a877b4f5c1de83bf179106a62b7885104f21b940d4466f8d124d62335c38d115518be9f7857a8c2b15c42b985831bbd171e35189a28787484c9348481003618ba1dfc3c3077e2f8458384f317bd0bce394807502ba1d1417987290e8a1b8437288af0f661e6a2dbc8190cde1ed22cac41723ce538a000c00100fd164601a807e8adf1a1c3de87c10f121bb2202c40517d9148e3bb86490ee113862f58903001654ea26ec1870fcd134e5a884858b4a2c0a140c6150501101637c8bf08807484c6c7970286bb48ec90985890b161aac6c742ab8a460aac83c82ad034a5c9a1a3c61509c10c8e201840505da2512189c5c70add094e5f280cf173508b64d9818989ba06220f4c4fb1b4906263bd91d509823f12050c1890626028433a41d183d207441918325216506a634286b506b90376b33866a814313147e84093847a1652045c025042600a2007c09301165284049800f01170494269400f801e006496890e0801f024c2db81230142003c2e585fb0c0a4af423e847f260e022c34386cd0bbe17a434f92a725a200642fb9673003214bc06e85590b12260206ec01901ba0adcab490ff21f2164487e408b812616dc091800f0b96022c23f8253045e0284021802d2d2a03843029307257a1b7c96880190d6e17dc0d484db06ee08b4b3983bd090a0d1a0d4c093001e028402185cb0b6e022c23f812304a600b4b4a847d257a1814983822f01c21b7c96885f7003251cc05a852f07020f2c21b96730352208ca3f861d01ba0adcab48a6321fe1cfc87c46df8ae615c496894730c3a14542d840a18126010c033862d23ce02822e6c65d0b991b763c785728d830064b3943bdad2e0ef466646bb807e4e1a35bc0192d3a2f1a359c4eb19c91abe03a81a28b6f134c04945258a4a16dc25a84c7209d171600c95d72cc600642e2968c8ce358ec33489f68cd742fc3388f6c8c3708a4335861a8ccf34dc2b944138dce104a31fc63f0ccd1a9e5ca86a689d3154c27446759f8212cc8df463fa5662dc42798d508c2f1d9427c84f7167117de00c8dce867f0cfc2b843d78032185a096c7a9109e0f5c6f5812d0f8e1d64386449d8c0a4c1a096c7a9115d024e23f849d012618fc00785f72e22181409645f788fa064c0ae8cbf0cea49e465f819328c218143af449d812617da096c49d025918ee6c382fc812711f400c83e1001e1abc04992d10c7604b2357c6af0796003c26b8cbf0d66089c6c346b3a4f218fa357c00f041d1a9e4a588188d4b4e4c98f8dfa8cef1fbc0fc970c8c7f064c31f93130cee5c4407a467782ba003c31f9313197e03d433ac6b50d7e213ca50823906720cdc33a82268c7f0f8431f466796de353c27a8d6a8c9714bc99c44e599ba075466d42fdab06139417e463f80324b446cc463b8b96181c311c9810342438230fc6db2419185e5a28c5b069a33722fdc6630ff917de00785ed9cb2068a2f4c61509cd177e2fb83388b8b5be45e345c199162cbc27e8c88841f083c98345bf908e201431d45b5802a4cc22d8c0191301165611b821a8b2718b42e045918032219a2c0c05b0bbd15e603a949685d700fc175452b8be216c2293c5510ea114863b086668a071554b7d434f80320d3a247c019091d11d6b7a815c887316ec2ab8659093e008c32d852a86d31c2c384807502ba15ea02fc8d700bd0be6314944085ef00d423a415182a2149a107c6df10f9052eb8285fa81eb00646cc400f80ea135cb30807508fa1ac436285390e861d14968800f041e323407a86e10dca1e6c27840f58e8601d40ae89bf076a2fa2007c07509ae14e423e964708fe003c07a958525a21b143a186850e8a) (q (ReplayFast.packedGroup 6 0x9545cb8c69183a09545cb843719ce308a12ac531184a4b44611851d185209541f58c1c84ab0f4c613851d18524b446118255183914c61e986c5184d0f4e96883d28a3b4b446118193141e16942cd8c27183e210c10087a71031034e3a6813501a5139e365840483c711ac0f1940909cd0fd6235882507e9146636580ec886f10dc04d83eb264230a221bcc251bb61712202c00f01d90fae2f7883b0a322c7412b863912ba25fc21b87370c6a327c4fa8b9707d6213c6d543eb93ea10cc1f58404886f102c40e8417183509562f7884f0a3201d404d8267184a2e5c37b8255086e102c9e0881712d1146627b84f9184a01d458e450181364f64007812a89e3026c007812e89d31cbc27344dfa1f2350487f44b1807635b49f8448d8d020a1445b89710ee6536c3a5915a88e75adc5e24471a39646fc25891c888df130c72341b9a91e026c0dc42d185a2070218ec2db063906f619581bc824f508c02b410198fa049c08087a488db026c4c0426984d24f2a203c4cb0a0110166138b9707a7169461143498aae116a098c5a502610c163068d730df235c2180c09b00ea51e404d807508090986180840684834e6c30e420383e63f1a0e4ceab08863c0a0cbc16b039105a60b483050482336a0b6c5310a8a47aa081c1971afd026e04d820304c2009409583d3009605b4081426184c20e041a443d384c20d220b4c16906090546a6681511c050abe1e982ae885f02acb95407384ee01cc01643f9adce4cfc44343e58cf21c14927924287ab164401a9540879f19fc43043c18cf213a21d7c4c918750e0e0fa860086e75b0c1b6c4710d6633f21b0cc210b9d0c0631a830118710d6612683588633145432e8318865f015c29c431789723ae2153c11f054d0c4601d8ea485f7468c8f791ed22ba175c89342af9e4e3c7c25a8eb0844b008c28c83d483bb2d4400c96811a0505ce235834680af015c0b983e509c906fe1978bc482e71b2402b4169862e17d4680405780ae1b141074093a72a0ac419a405783ba12340b480570f021ac41b4405783ba05740b486b10e8a0e0c1b98389070e1a34af0879907f21204af083110e2a05746ee92f108de22bc07484730b06015c049856c82d31d0c0b9815d108a1c2c384816906c205cc42287430d621c2c11296f1037e0f02112d2d10b6107060e0800e82e705cc0eec3df001d05ce1ef8172837f0f3c0c0857310ba1ed40ee41738e861d14358815d02e60e041b684df055e2bb46ee842f0c8626fc07486e309020bec0df822482e7137c24089bf0dc21b8c3a292d11bba4fd445780e9046a160c3cf861d03b615ac0b980a108da2daa157c685075a0ebc15744df8e8a1ac4237c9bf2bc20f2c26f43af8dca22bc1d785c687830064196433fad4a33b2179c4f118b50076008801d08dd08ae02e8c8284171894314862b1aed07661158878837f18743108d3d037e0f0410585b6818b3ce408c8fe08127165c30e8093018a076439141db83b6176c61b8c510bc6311a0dfc33f0c4106e60df804b037205e4179446d8a3a156a10dc46d0bd105ee0bd858a810721cc0058082818b086c06245878a6e1d4a295d50d0b0d076e29581da8bbf11d42ef45d7861e1c82228c3cd08a1174613d89aa862309e418845b982ba01d4530405f807e017a1e0c7d3078110ae260896283ff07fc2dc42f988560be2110c67f04410d9603a95ee86470d9419145cf9a0233e42f38c22822b045487045cb8d7215ea2e2c5a5172d077e0ef865b0a5111be23785a08b8710cc6cb843089eb3674b418b4d09ea338a2e0c01919862d4c1a28d0482f708f4121817a8a3b047c08e8eb689cb1274b6581a289bb137487041d583aa139219ec1b103663b22173c3e905cd0c3612a833c822b0c3428e81148a7b353436d41d58a7a075427c8b4e8a7b2d3427d8cfc853f0a7c892451d863e0c1c7c3430d9eda422c18690b2880f313c2f28d9e86974d641a543018be2175c62441db979e14f2062c1db0189055601181550a3a127a11fc23f0602138a0efd5a703be101a2d0c10b09cd165e1368418844b028411244a190ee34841ea437986f212841a28c028b1f042c11784e28b0f0574aa8822e813b02742bfc09b001d15f62ac94fa8af319143f1886a84ff0ccc13f83348a7b35bc2f28da086f30de42bc853d17b515e61bc8c531a59033627388f501990e8e79481191f910c0e1d183328307060c181455b9fba046479a453d8b3216945ea43f587ea489a28fc1191ee5101e29495a70cc6173a0f4c63f080e07a210dc23f0472086a288c3a3066d07a60f48b7709da5a42085c107021513ce8ac84af1f3d123697e848082f703142be417382e605ec8eb853323e511de8f491ef0a7a4722118c011046111461e7800e889703a40c1820d13790ef61de8700883319742e844138b86184cafa8fc88807123408e811f1d5d0ffe05d88da8787213431743bf818618ea1ded24f08a50d7666d8cd709e62d121acc24f16250cf612b825115fd0c7636480ec844b0894a3a85a10b3e2fba17dc5710b0a1852179c89d01c90abe9a3857b0ca20ffa155c3952a620e72154c4c91f51075e40281a280a3014499241a9896a45da0cccf0b035e40d2076d31301d904b62c385e081db03b4ace812c830f185c2e0417f84f2012c05b857f107904b607681cb025a4abc0eb414b8472) (ReplayFast.packedGroup 6 0x11e48aa4067828a058c8aa405180a2428403390e7032a08cc782414580ce439c0ca8f0500b6014485082bb006605148af81b7229e1a240dc808110d621b442c88b32baa17548ac91610abe4ddc9b991652a963e7a0dcc1951e0a047c8af41b7832a3c148af806721ce016c02890a105761a0c07d416380ce439c0ca8f0500b6014485082bb028a457c23c914f0d06058c08f9676832b14c40a2809d00ce439c02890a102c6592448188bb091d058e8af84b7094612ec8b1915903de3e7a0a2d02b028a058c782847f0a96453a0b1c1450a5e40ac0b19159032a453c344845b002600542a3853722c619c48b0419580ce439c02890a1057640ac8af82950aa2357c8b184b9097616ec8b2950f1f3d058e03390e700a2428415d915f02c627048a7416380ce439c02d805121420aec815915f08f24554aea87e5121d051603390e700a2428400c82b7028a371c8a7414588f20144850915f00ce439c8aa806100320adc6e3914f08fe3c1408f8c8281f7006408f8cb280cf006402890a1028a3e7c01c80671e0a0b1407d88b9050503ee0a28f9f00ce3c1408c805121420b14439816301f645520b1c16308f2453a0b1c1451f3e019c782805121420b1400c8683091622e44808d4722bd03ee02e96f280cf019c23f914f05aa003c11381451f3e006413b805121421f6c96e916509e61a1428e86e301f5019e16a847d001e1a8c587862d064e11fc8a78067028a3e7c13b805121420b0c89c851d03864594ab888f9118e0ba4886832b0492455404a915f28c209b426795bb22b1051600c827700a242840a28f0505aa11fc033809d001e010c8a781ab0d06058c161913905a20b5c815802d0a9604cc0ca81eb1131058e02890a11b8e152c0db902a828b05140dc915500ba014485082c5006600640b1914f22be047c65980810c8a19f4435916510b21aa423284cd22b1058e02890a1058a0064341848b196622e4087890101d2058c109902a8373014485082c5028a006423c915f229e1b6496e9165096e0fe48b1414580a205141cd416380a24284341954c828b051478282d5013a06dc0074145828a45940b1914f22be01448508019058a122c45c89010096592425b84a322c654248ac416380a24284162803300320c248af847922c2047c8aa857700ba32cc2bc8080828b450400c8051214219f40a2914f08fe1a249c8915f1e0a458c39f8033058a1fbc25e926a828b01440a28f0505a20e520a2c01900a2428416292dd0fae130c8b083950372458a06dc87f24cd01f622980db11f9014603e81452c3e3c140289165037e3e7c2218163227204641648b2e828b587c7828163227206cc0b1961f1e0a01f40289165037e3e7c22191390592026c5d341018cf60ef203ec1630326587c16790e700fa2efc26d809b1e0a00640df8163227205140d68bb504ce105c1948101221901f60df8f9f2c3e3c1408c802f059e439c0c9801900a245940b1913903820e2c0a2807d0a7221ac4378937118e21ec19c89a72afa14420e0c01925e62834a6284d281c7038c19c41bf837e0b3c95e41bf848e051487381bf02c644e40c98bbf0362006404d8bb50b2a0702123c56d037f03a40b18c0a80a3058c02888ab02c617b2028c0511f3e4d040b19139028a06fc78282cd01ee439c00c945f221a0ca412381b11769091e0288f9f268206fc04f8f04837f05140288f9f26821a440b1913904ea06b4270914f28461aa46f281bf0346091c213880301d20a049cd88ef22bd06fe0288f9f09c2453c9a094231bca05140b19139035a0fe48b1807506ca03a46a18019037d13860a28163227206b40288f9f07f2458c9a082b5009a149c0d180752d821382293c14502c644e40d680511f3e0fe48b19341056a013421393a509c3456425585510062138429343f9a18620243574051803215ac0b18051141a1392028c56b032615cc028910d02c644e41c581452c3e3c1408c8539126e0cdc59f842304c60ca4a9b83f921cd15ce2b5856d0716051404e80c70252498c8b18de703ea09522b6c16309b515ae03a81632272112445581450a72587c7824539823253b2028c1630dca01444a181631cb10146992805100260e5c20b942682c7058c16c85390ab701d4107453982c61c7402b41c1865244320b1c1c11e0a45941c2837f20564504a758f9f0a72453c32581af03e60c942218163111e21ec08c80d88a730e14815837f228253ac7cf81f322ca0704782867b06a5135e2dd958286a706bc1a942d793ae135a0e0c2d722ca09d400781c1003206ac815808d08fe0dfc8af914f22821cfc33d854b007e553c2ec934b22b207cc099822f1f3d14c623f914e8a3b027423f80568a23456436d910c81b702a4464887b12ee4c5c06d841107f511d604d8404882b1f2c2088dcc862351b41f988cb11e61052112c45313320c4210fc03f00763d6a082cc79044a0412066c0cd254d08060128201043d10de79382bf21fd0c7616c831c883f32e466e834516890fd640587d10f9e19921f5d4e928020fea1e9cf031dee1fac782412d825a0922130c26118710cbe943921283c70fd40f1432380ea0cba07bc69108ea4d0402683eb07a62e0437280b70faa107c19180f701cd0c8e15082a3064615ea1f5c04d0d220faca2981a300ea039a1f5c7292e0d0f4e02686911422554c5be851084ab))))) (q (q (q (ReplayFast.packedGroup 6 0x6433c836f1e92110c81186d50e0a25ec43f831c865700bc282431d815611fc7609267204909c63f586790dae0fec4b988c711a21d34138431b87ba4aea17bc343069a346c8f38b728277152404041398cf2106c3ba4111a9d60e1c1c280810cf20dfc09c903f1e9a00ec263845311f22164088845106de40743a68273208a089c23e90032082045c6bd84cf0dae132c8219225201d04e623f8110822f10fc1dc4111870a0dfc09c837f070a3d34088900f01523b141c38081003219e4263811905ed0446088837f070a3d34762802f00320e1c0408119022e4c7c82141178cf212d408b411186fe0e141f8811102731c7481f411787b21cfc822411186fe0e147a68ec5005e0e1c040836f203a1d346f68def0032113426384d1022235744d7411191f2240c468888106b6003409c80d702764fc40888117279d0bae7678f031e860bac7934121824243620ddc02f02be223443681bb010901ee33c807b2b2d0c6621c855708b6004c00a8670851719f449d89311176261418c828a84070dcc03a8202810702dc936403d807a25f491b808311710c6637e9454861304d43a695b080f722dc4b888b9007a1d2c602807a86030c0404d807529010b5e01a8ad885a312e4237417f813605fa156c25106b1017e2aa805e854f0ad41a5402980521282137c0430b1d089601283c2841f152c33d949b07a9070e7b192dd1f45066e03c874682c71b0c2e540fb8d0a01e4a4b95892ca200645a28cdd068a32e419b884904dd0366347955e8183511c3569460810303640608ed101020b2481e819b1ffe0ad415f8163201502060608ed10032020482c80fb20e619ec0e18f5b098e046411241c381f641cc0608ed103363ffc345808120b2070c33d82a708a6240c43a92bb01823b440cd8fff0386083a153c08120b203ec83984b920cd083e16782d9041d065616c8194833703ec839808103364162107d00b15b240f20e1c08120b200d40608ed081f703ec06c83dd041d03ee06c85ec81030ab415381c301823b4423c905d00ba419c06c811f0e3a3ffc01980fb01021914435885908ca13349469062855b0a9c0e1847920ba419c0608ed10d120364839811f0e7e0ab47ff82d9133a2ce2156c05d12be03ea153c0c11da240f40d981cb20ce036400c82a700de41cc39f8bc6854f419c0608ed1023e006481e81b303962c0a0e1c0c11da206ec1628ffe83770ad497b40d981823b440dd8f5b00f241cc0e1905901b23ffc16287da81b301e4839801903763d6c0608ed10232070c82c84c70cf60364112d677043f002417b40d983860c740608ed120b20afc164900b207a1a8c1bf904b03763d6c03c9073098e19ec0608ed1023200bc00c8737044a0ef417b88f9120623f4327800d11a22204467897701b21c0c208835b069e014419383ab0559070e03c81bb1eb6030476881c31ffe257c08c847920ba01740db41c388f2419c0608ed120ba017402a81bb1eb60464017801900f241cc39b84c11336070c8388677043e0204437892b10f625dc283957f0be61c0a10fc2c92059070e82e868901823b440dd8f5b023201d41a4906d0b1215dc5b641bb8032030476880750376418c833811f0386417439384cd168d070e23c807920e606ec83186d500320304768873720b200d433d84ad077906ee0dd8fff009a01d4b6041bb80f20304768807502ba0b140dd9059009e070c83180b90dea1a2423c86c50d92116c833899b18f251ac15341c381823b44162801900f2257c0199203116a25dc839873724ba129c83341bb80f241cc0608ed103372484833407d843e131c03e40c18182587c7ff40c188fe4164833809d018212ec2518f5b059a418a060c019018211fc82c847d28c218b49c592dc818311fc82c90670182418c25180192b350306833847f20b2066c04e800f05ae0b0c15b903d2016070c0dd862d0182015c82c80410d06419c184845311fa25dc00c90730e7e555416843098972561483942d780324b7436c84bb20e654bc7ad419b88fe416483382b505aa402c24788b110b222f40cd847d20ba018434c95d52b52418c168d2252031066e23f905905aa402c24788b1117a0ad4a2382d120e6066c7ad945f20320ca460c847d20b9066e168907300f21a1416a944708fe4164805848f117221fc16e827d20ce125c80c819b07390b4616a847f20b2402c24788b9120201049729066859b010cb60406f8352068a035d50d00d601bc0f042958862297c219428381d20e2c1c2931c85030854408424785ba003a0b3c551007e059c97c84568467013cb60420386ba080c5a684eb168d080e27784f919c507be04d815d0b9218620d4c1a907ba59420e3c01908d906fe33f8774835311d41ee855a8307080c82b41438306050a0bdc6e30f41021e043917f03523ea203dc74b2bd501e636480790796070203cc1c100ea015c23c847f0d8a4b4438e81bf00321ac43a287430d0a057403d87152bc2209c37186e500f2171c0e38ddd01d21b040f790e108b205ea0f7c01921c2155c18c81db0635071e701819d04c60c240e341bfa5a206fa0e0c0ed0892003a0dfc7430d6201d40ae83b500321b14990898080f71b8403d41b98aaa14ea0dbc019058a32ca0cac6a30d16588c9ac41638d1628ec9b141458d0200cc163828880cf1144af2405180ce043c028914f028a) (ReplayFast.packedGroup 6 0x224c4398000822f045c1b7838700a2028c1bf913b001a53ac00c87eb006219e47c982e503e648fc08c83eb018245241e0910b228a135c8a54117801a00c41b7838700a2028c33c868b05b2587c226855508aa23fc4a08117023a1a840d785ad0f6e04de19186cc823b1134240411786de0e1c028800d0aaa00c4051867908aa240c44a837f035e0d4c8fc95d90266045c08e94eb1f21047600680a3035e046410741178aea0dbc1c38051001a1554051844d005e0e143f581f703e63b4c03585990e9253ac7cc8f9b0a5a4c9c30186670c1249e46b740a3805e0dbc051871d2299028e1b7838700a219fc006961f005e0dbc78182d906fe0d4c95e80a2804304dc9258577004101ce2aa87eb00e63aac0e4806e822307dc25e8637187651ac6b740d7809a4ae405c826901c903362a681af00620c22060c3250daa02ac971940109fd029e1659212814b3c6477b87e90e9a006409c40a3a27e07cc7ce407d8cf601f2039ceab064a3c0a037c0730c9e0f92035c3cf2c79019e03a806e80c301d4388400d801a00be1f0801b85b21a2c03c8066801b0e1c1c28081005e0dbc814874d06fe412400d905b08f211f482b8ecf20ca19fc6a4962711f223fc4688971037e01841cf83572c02103c00694eb06d63d62030d06508fa3b3c16c847920ae484c2c09008803700bc1c2836f20520e1c040801b20d614d42bb85dd182e40241cf936280370e1c1bf801b09aa00bc1c2904901020c8c03a868b00aa11fc7679065069241bc71a87ed0c6e047c5c6401b870e0e14040802f06de40a43a6837f20920b6403087b707a20f9c100800f1d9e029482b847920b6017400d806b20d658c4832906f2dde1fb431b8d6e80d714d4afc8577126624c442d898508ce1914a6d401b88f2416c83280550d6a1f143df868b05b209d40519009032a1c1c93482b128c2006c3539061095212947ac906f069201ac0f0896d08320902052cd492add028e22e8ecf09024ce429785dd20d658c483796ef0fda18dc15f8cac80c30e14017836f20521a2c16c838701020dfc9ac86050d9a402434b86a120b60294767847f20ae419433f8d490bba41ac030844f1a8e128c25b8f5920c254048374061a0521774835806101021d3482488f911fe21644b895d501461192052c02f070a0b64345935920121b34350905b00c21a5c302967b070e02041b790290e9a0dfc05280a720ae3524b1380352ade23e4481885910ea119c2ce82bf2a55029e017838520ca40241bf904906de40a41c38081267214bc2ee906b2c6241bc40887ed0c6e52d46b740a5a0b64124052905700aa4ce4832852f0bba41acb18906f097e12947ac90610172033495388ed01c90296030843f01021d34139867f1a92589c2ee88f911fe41ac42c865512e2119424380a38eea132c83087ed093216ec8374067aa661b32017c387070a020408887eb022e00bc033854900e719e43ba937d135d019e1c2836f29d63d240178387010204440338f470a92175a033c38506de53ac7a4802f089a045c0338387010204443f5801906fe560c1df82cb00e6104c2a785bb1ead01ce2d780810cf21bcc3ba8985131224c44bb95671eaa16ec7ab88110986142417b8c8e805f00bc1c294eb1e9e0e1c040811106de3d241a580731e8d00be0338387070a0204088801906fe0dbc017845108fe089c05183bf04e1028e2609050805f0e140178ec7070a0e1c040811106de3b041a58ebf00e70074033402f822e019c1c38385010204443f580190cf20dbc08e807320a2046c260827101461dd43b785a30b3e00bc912892f080d00be08d802f10ea220403f800924cd028e260898912ee1cfc3814073870e0e1404081110696019c03984c120260076377801c80e70e1c1c28081003204441a5869500aa045c03387eb0cf209d499c852f0eea26144c6898911a221fc4bb87050e061b3c36886d3003a404c08d92672afe1cec06b80a3014a029c0f881f92c02127c80a847905f2194c3048d60803b4ce402a837f06de0e1413a80c3244a560c17e83bf01821ccc00e946104da0b2c03983ad02a90476a75838500320dbc2219025023604ac5a24117a9d60e1c1c2808102221fac00c867906de193c326874d1e92110c382897312f625e442c8873120225c408b8523135e407c23f84791d824084017805d08ce167408c807e822f0e1c1c2808106de1d34297813b2672407a033d4eb070e0e1404081110fd6006433c86f306de047429280670c9e1d343828f492046407c4bd803b120244aa033c3850de653ac08e8525070e020408887eb003219e40338775131a262448089770e0a1b547a889af209d019e1c2811d070e02040338549209d019e1c286f329d604742928387010204443f580190cf20dbc22086d50e0a25cc4bd887f02763d3c80f80ab04e60cac9308ec70d2e11f4033904d022e401209dc387070a04ea138d01f04e2404208ed4eb070e0e1404081110fd6006418e874d08fe0d3c36a80810cf2047499c852f0eea26244bb8705096a3d4a08ec679094e249c4bd8979125a25c43ba876f023a3a9439f811f06b10476493897b125a129c08e873f06b3167c283434f870e0e14040801902220c743a694eb0fd63d441a78679267214bc3ba898912ee1c0c39f905e869f130482f434b8c96175a18ed4eb070e0e1404081110fd6)) (q (ReplayFast.packedGroup 6 0x526205fc2a3017d03ae07584bb098e4412075cf7d09723dea066c20502e2083403840c18be609449f692b113b102feb8f85de814f1ca442686bd0d620ff411240a581d6029436580a6814b02fc05380a501ea033406040f58d92029a075c3dd014d03563c087930af5033624180f481834c4c05380a5017e0064b6581fd03262eec0ea8cdb19c209542d28cdf282a213c11c8719066e385c66740bf814e1b2404d80a7014a00642d993d32b3a4f8c4fa8835109207f420b8cdf19ba075466d8cc519c2333c12a879d0c4a10549f6873918ed029e05f8ddb2db2029c00c96de814f029c36280bf87ae479c05240a78032337a052c0a50032029c05f898319b5029e05380bf814a01d400c82f2814f18d405386c70149029e0528ddb01e902960528019083d02962fb94af01360064a2b88551b3101be26387eb00dd028e19292e2812701e40eb407f85a2478c25591ec80fb0e6c000839680e70b3c9ac406b858a4b7202fd2ed0345016603c817a80ab0dfc01ec04d01fa302c075402fabc60a72010c6810079007636b8100801b042c2714001801a008409a801d0002015403e802f082255dcb2d402f80e601ac02a800d003a00c40108135005e024c02c91bb035e15348fc924d25b622341cf805f10da029c7e390ff00b6472c08d807e80b3024c035801d001a008409a802f08f206bca7580591f9d024e00e805d001a06bc006801d0062008409a815f111a21b403f806b003a00bc08c811f29d63f7a03ec71d012600bc039806b05b200041c2807c812700bc039806b06461a2c16c801d2c3e0dfca758fc7023204ac049820125da4d6421b8b1a81272cf421b83e126b101f695e818280e7000402a800d0042007401885550cfe0a62035c00d0042007402a867900021fac066405f8002008401783f107e601cc8914059823206ea02ac00d003a015400080212c3e0e1c16c871d035e04d495e801900623f241d181f302be223c446887b10da0354004807e80ab003400e8021026a00bc1c38385089a01546a481af0bd653ac3aa40558cf600740068021026a06bc2a5934a8003003400e81af06fe00bc1c38001236201548c8867b001a008409a83851aba4d2a02ac479267214bc1bf83870002003400e8031004204d48cd805d035e0594446886d00fe047c8d3400186fe00040068021003a01543ff8031026a0e1c1c2806b05b201f4468965323f200c4446886d02320e7c042807f052e016493490f080030154006801d004200bc1bf82d9012619e423c93390a5e00c409a81af23f20004184888b02361fa4498919500be468a049d1a5035e046c0004055803a0084017800d06fe015404982d9234a06bc08f800081270dfc0178055231e007401087ff001901f64458d5d02c901ae00e81af001901561bf805503d6003400e802100d6043c0d78ca70e3a03a47d8406b801a00740d7837f001a008409a801d05b20e1c34586790062587c1c280011aba0594449898d29b61edc191823a800300c409a933908f214bc0b28001111a2354436965300fe0e7c02c9269017d015638e805480bf58c4afc91a080ab0b6402a837f257a3ec202ac679001a0d4c00ec0212c3e00bc006837f070e00747a18f1b00be015477983f32cb6235449c890103723c9c99c96310a5e3cecafc84791e5901561bf802f2c3e007478d800d06de0e1c1c2805503d607cc0f38eb880bf0dfc017961f003a3c6c1c3800d06de0e1479f81f700ab1c74175401d8042587c006837f06de0e1c1c280551e3a1d3433c805f267214bc00e8f190fd226dc4c288d12cb60fc403580731dde1b5c052873f1e2901ae7578ecd006e034a00ec05f0d2a0e1cb0f837f00aa3c7433c800d00d60c6c757803700323c5400e840309821cfc1ec8f1280d701541bf961f00be58c478b93390a5e1a541c38f1d0cf200841b7827505b211e478895f90bba15dc4988ee5182e2614351839f29b64c8c3db93590c22024a02fc3872c3e0dfc02a8f1d0cf200843a68daf04e600341b783851e1e0acc21e85550372329c3db88f9120623fc482893112e20b64345859d29c23c5c02f806b1dde1b5c32a8697026d01aeb0f837f00420e1c78e874d001a3c3c01f84d11e3200bca7584d71d5e0abc2178f1280ab0084b0f802f001a0dfc1c3838500aa01f43a686790fd601aca7581111d6207cc19280a30622154c7788f2509ae0abc0608f1e82231fac33c93392c6214bc4088ecd0446028c61d8eb7097a3ad2035c03f0aaa01aa03ec055001a008409a961f005e0dfc1c3838500fa044434a831a82230134794803f0cf604440f581f71e82045c0f38ef50dae0474606925111f223f43f088c712ee4c0c79985bb01ae34fa08ec4b91e71045e18780eb016e3bd2088cf290cf604d42a586ba80fb3aec0f98325022e58c4794807d02223bd208bcebb10223d0411187ef075d044633d84c702ce12c47a080ab09ae3cca051c03703e6034a039c363063501561c3961f06de062c006838505b21c7476580730fd60152039c00d004204d4b0f83871e5219ec35d81f329d63aea02ac6790eea263448081b91e4648fc95e8eb08043587c017800d06fe0dbc1c3805105b21a2c05181171dee01cc02a933908f214bc77d811106923bfc0c5802082233bf41e98ef710220444780407380a23be495e8072822f1c7408b40018062) (q (ReplayFast.packedGroup 6 0x1600280350a5e14dc015800a806b0014222802b088e00d423f843a80570014032400b802a006caf98df0800b18ac31386290a6600ac286850b000a002a015c62b0c5224cc483885b11fe118423186452bed002e0058649139a118a00ac3db002a00ac1d984c7014900ae00d803b088e00541ed86270c520df42068083005601bc1d4813f0122143449d88bb011101be01d807b0106009400d88050d1a111c2b3875729b253ec2de806e812314cc00a408987220fb418f956a8107006c1c7844680f700542268155014900ee1ed80150076189c31280830766131c03d84350aa205ac056407b802a152c00d807b075215641ed801501060ecc263867b0c4e057c1d885bb1aa5020e00d807b07521d5c00a83db0c5218940448559010654b41d887b70f8612bc0588409122e152c0b8408987b6005401d844d0c4e18940aa84350aa207d42ff89532b85020e371963b0046280a03dc3db002a006c29f8741120e23fc4d783b30d1a01ec40280a5095e557c1d8407b802a14fc3a0893512a211341ed86270c4a0554711843480df183c416404981a2095200ac06507b61114223806f002a0f6c21a81f5003618ac313804900f6053c61e407b87b610d40fa801b0c4e18a40f1814f188501260fa801b0d2618ac31386290c4a30dc61f8a21188e311425984c908d60ec41d986e30ca250c45ce807b009206bc21d407b8ca6116a00ac01b0ac61a4c223862b12ca005400b8049087606bca0883a90eae0c643c2869d076205cc03d816f29f65ac46498253161901ee00d862b0c4a18846a78805096a0eca037c01b0d26111c315862500de158c4b28015002e012421d81af28220ea43ab83190f0a1a740a0817306ce2fd2037c3db086a088c21380a5096613241d880d90765019600d921d088900de1c8801a806b18a431281af157e04da00dc3a7003600d42a48444806b00dc1ed801b0a5e53c200dc06f006e0f6c00d83b3074e00d4222804f00ca0ea47378935126224544c294f10aca111c925802b0106086420080af2c7e0ec2032c035088a01bc01b83db009e1a241a4403580de0e9c00d83b3006e0f6c01a83ed014a01941d484ad076216ec26b9501080219a41858e9f2d9a111a032c0411cde0a2c6ad403580de00dc1ed801b07660e9c032843b006a01ec46f83a880f710ec01a86790c4e189403d808908ae23e4482811d076216ec06b8d628113013425683b1017216ec07294bf257101ee33c81eb042a0d4c2234065806e0f6c026827500de0e9c00d83b30cf2189c03d844701220ea404481eb0422082410c806500561fac281840d02a600b411780b707621004256830f0e35022613a80a5095a0ec405c852b024604942bf814d0111024602686271cde24c4ae489850762492c05c926d005501ee01b83db013a0a0a037c3a700360ecc33c803707b610d40bd806f088a130c2fe8dc50752253c4a9890511fe047422b88fb24860ec401a83ed088e02e421d827505060524044857e80df10d40bd806f088e18ac314862508fe11e421d83a5035e53ba037c03707b610d40bd801b07660e9c3f4867929e2157c1d480911cdd00de1d3801b076601ec1d4806f086a1fa40b38445006e111c2af811b07da1a5448940378aa602ac1d887e9099218941c1895312f2552420080c30dde25544c681f5006e19e44db80d30c9e103405195910055046e2a2811a80df0e9c00d83b30cf218a43128183088a00ec263854908ae23fc4a0819707da062c2d3802b0f720c940378409070a111a0cbc183088a152401d8679098e4a6422b418b8a9218a431285a70f720dfc204418380f60ea431586290c4a0c641d886d5096a55cc48b8905128225cc0c583ed014600ac1c584470a9a06a203dc6290c4a060c2228197086a14d47378933127e066c2b2844700f60fb40d4c5a70f720004204419b8306111429a8e6f127622ec99c924907d9065e26485fc830700ec0c1411b823656044ab41958c56189410585151ae9062e31595732b02246a0c1c4c71ab505ee2a283a6815702ac31586270966144c0bd411b8992371200dc3a70276006c22283db0cfe0a1c1d886e30076237c1d49307137e1ac442283690e861d6a00dc13b07b61a3c1d38059076202ac0c1818b0f6e1ee4204807908f2127400d9589074a0b4c1f68401023610720c5c62b0c4e18a431285a7127a24fc4828987015e124420086470c9e1becac541838a5e15349bb844682f7189c31284b31c4505c60d889410b5505ae47f81f50d35059e313862508be13142a7968a82bf12bc05889112b6505561ed8435098a111209dc079034606a403c87c88273064c0cd41378c5618a4619411d895a122208dc62b0c520adc2344111ac3e0ad4007810104b204440ae83bb023a04dc103847d00ca046c17f802304de376c0f44137814a11fc08fc0dd057203ae07584de823b0eec98e411b812a02340b589a882230ad404d800f077603b206dc7e90a8a0912004cb67025615bc0888479014a036c00481179e1a3c2c2608eac81b7429c7b184c121510026004822b22e90026019867d036e480c004805d117245cc06d8fa48223359c0e18111022e4b748b7916b0cfa1cfc215933d0b4a2e3a08bd0a7214a42a433d821f29ad044678392dd1dad040621092f080c7096404d815d0486018c083819681fb0f8472c40f59072) (ReplayFast.packedGroup 6 0x217c9df80e1079a0d7c1cc407d80b211fc12d8c2f12da03fcb37818501be013c012807d01c20d7c42f806f000203e2037c061000501ae6f2800280b3000ca7895db2d7601640008c0b01d101661ee839c808305b48f4853523dd007e3f491a2803b1b246ed800e800b40d4002902f003a3d2c020903308f240c423f8ec300ba0204035805900de09e413b8275003e057409e900d20023fcc0878075042e0aec1718c8280df0014817801d1e960104819808100d601640418493207211e423f81cb0d124dcc027865300de2fa425e903b00f24c1a037c4930d6a01bc114831280d7020481c801d1e960104819950f00d640ea040c083099600747a58005205e01048198479206211fc761805d0d124dcc297804f0ba653e44b580810aee1d2c231890b120e57e4285850f203616bc099827b252e1b9c2d04083803a3d2c002902f008240cc23c903108fe3b0c02e81cb0d124dcc29780b9009e54bc953849b207619b42d786530106174ca7c86030c1625ac04086f50aee1d2c33c80750a1624cc498885b130a118ca9f8be909da300a041c01d1e960104819952f207640e4035c4bd0149016612581410de90106052801d1e96129c09d903a803b0014817801d00b240ec26080a4803b40cc25480a4800b020c761844d000a3fcc00e8f4b097601aa00ec0051fe6007481d80831d86113400c8040803b1cfc00e903b0972029200ec019003a40340448f4b0106517c76180f701223fcc04592dc803b006400e408b9fe6113425184b7206640e437195010a821e2cab4401d800a3fcc0448f4b089a007481d80831d86010604892dd1b8e128c25b903320721b8ca808330803b00147f9804109720072002c0891e96029402684b9094640ec81986910009022625d80a48107020c23f902e8107000c15a8019013a587c7f992dd206a12ec2519033059a3d2a035c01900d640ba001c08325a200640458c6300061cdc0448c59197e064c2cc85a50b3e31845d080a718bd022e0018737011232fc62c92d1032600641a68b4d0b3216942cf8b4b1606022c053c19d17d6060405793fc8113026c00191e72d3a4b4400c808918ce0064a5540898136000cb4e92d100320d0c65e85a51981000e044826b000600643218c648113029c1f08088814f000c00c8c6318ca376cb2740898032000c0e08c648007000c20b8089003216e400180a71a064bc405594c5003235f2055c3df003216e400180a701124bc453140a7965a214c6ed8075014e02b405540a790a601d4044801901622d441a08417014e3302058cddb00ea0064b3c801906823fe442980ad882e029e9fa8235014d000e00c800304aa5b5400c800304aa02b400c80891a060f7c5e38ddd10aa5a6a056c0190006302c12a40038146000a055c0192da1028e42981388007000c0448193003232fc62c8cd3169e074c0518bc704c6339c67e883f015613d42cf859919da33d405280ad019e02bc9d7873c815f067423e9109012a068429040ada50e11f41db40aba88e1a9423e832e8147006404492d1298d000e04d800f0256006403a80a319fa031c978840b2626215400c807501362f1c1268cd303a610a413384f1273a03bc2e9800303220f2c66540a3803201d404d8bc701122582048c2c505923fca045c019067d022615a8083ab3a003c1f080ec80ff2284009932480f747b43f591ee80df4a5435f86b50cbd000ea0b800280db0fbc04f851880d3587c076406585865342030c3dd05bd00ee03f8470806f012c15281a7248e22742e84003800622a201ac003110900ae00188888053210c1fa401ba4f2029200ac2130501002e00c8202800b1b8c03096c08007000c00d838700160fb2001c00b07da00ec0018005007e152c3148625035e16a44a088ff08aa19ec00a801b071a055c01a81cb00320ecc9a081e51789002e01a843b000a000c2a581af006d000e00183a5088a001400a801b0d26013c23d843b28225c241d44005888e01940018015003600143ab84470096158429480290056002c44e806d033a161472182131a41002e00a804b0036158401587570a52002c0ae8149005a0e2403792ad03de01a40a8406f80160574025802b291e348432080cd104631e2036c015003615843ab852900160a0c001862b016602e405a80b706fa22740bb8585291e381c7178e691c4a397c255818e8057099412f8d208053005400d85610eae14a4005802b005208dc225402b802a006c2b087570a52002c0ae814929b2012c00180b3021600b40ca806d0a8600ac7344029802a006c2b087570a52002c0258029016a08140724029802a006c2b087570a52002c141804b00061894124812d02ee06942c28029291e17e47038e69042638942a18e43060e33aa005c1490096026c690808b040a08340708607034a0922002c4470076006c00581b3000900ee21d8035800611f41d2400b8016010401a83a8806f18a431295ad114d00d631486250a6616a43138629127a250449888ff2ab6142a005c03707d900161c484088007002c22e801500060ecc03c8481013a1f22001c0050016111400183b1002a027416640058016001400d8445075210ec33d80030eae04dc1d8885911f22664aa684c3088e39b421a402ba91e026c75140038c5618a433d84ad023a000c482846311f2494a005c015009e006c00288f10751)))) (q (q (ReplayFast.packedGroup 6 0x1348769543220501363408289116e238c4b888b910e622c442c804d0366550cab19152809b1a0489a917329b63bac3f940478f7243b47859173214e4884a8c868111621fcc42c8fec805f11fc8c08f39220e014491083a108f247740179542808b02a443182e8807725b414880988067011400180190d920b4c02c803300fa472c05286f70076011c97685c10a02086426d404780fa472c00c80030d92016405286f70066011c28096cb0b81011e052807d2396000c02282d322d60b540748c2f2ca20c0426d8267008e227426c403b80fa000c02282d3014e00ec976965101d100ee03e80a7007602e48e5801900061b2402c80a50dee00cc02282d322d60b542e0830109b6136402340338006011416790bf05a645ac16a8f210066035c0a2867d239a00b48e54033808a000c16a8f21009a46d416790bf00660b4c8b582b52a8901360268263009a011400182d51e420b4c8b581b3032608e419b82e123ce011400182d51e420b4c167827700322c0c989825d02322f1412a8fc1037a5b2c5e5927b17720bbc20b8d4b02c501360228003059e42fc16a8f2100660ad400c806324ee0132031c003102a5112026c04500060b5479082d322d60ad400c936d255a06cc9898c0b2d9620545e2866104aa2f2c0608bb8808b000c0c9804d00c60cd419c82390486042405d8091064e01840ae90bf21f20ad48b582df08fa46d460c88c1117a234c458806520a200440368045228e18cc8e340638006013403080190d92024416f93130d96027c0114061813a0182026c6c905b20b6c3458063009a56248e540639e4245ac87c81930032447c19a83290116025404d8bb5008e0e2c0314095818e45ac00c80590506011c9898e5918162ed4a6585c104aa53140608417196d022e00c8fc10a021eaa026c2cf0de6022c16782d9009a02dc04a82f51816595440a409583262efc0fe8bc2811714f400d4087810e045c05091731f52022c04b917d12260c6404a40a181560c6405093910009028601881af01423eac7d285870aee017427584f92bba118a055c0ab098212fc8c440ab9f5e12f47d640a1898245d40b09184812f45cc7d4808b22fa4e442ab8095800a05848bd4009854e0022049c2b50005023e00c808d81460162039c301014901c61ce8399082e53d2036c1470ba20ffc181406380024bcc4758073298a136c18a80190045017e0d7800480af043446240479e4206b48284043855a0c340e2402d8d92019c3e486c907ba1ae4049801300ce05740d180d50dc601b2009c6c900ce057435c86cb07ba1a1c0d18479100e03543ca85bf00e21b948fd9339122607a428d8114801b4b4404e802d01d2017c016800d0006010c23f809d05ba039c05c803b0026086498e402d80061b2c272800305ba0b54052809d08fe01dc93c80e5005a361c116927900320de40fe96cb04aa34fc2e08059015a532c24282951076102c0ec402da4f2006404e80bd01860ccc011c059213e02b2006c0a5013a057423f81e908fa5184316800d004600b4050806301d6015c0c385b505720374345804702161684274967a80af02740f4847d00c600b400680a502ba11fc04b86cb05b6015c0f685a080c70574038930680af07a4a308fd70c3e188a016c00d013a07a423e815d001e023c0584023848e003604e81e908fa518431680a508fe027c0c3800d00ae000401180eb056e0372011c09d02ba07a404a800d011a11f404f959d0c0a08fc4ea8107015d003604e808d08fa07a40ae8023015600341318102801b027423f80a50142008c04f8187011a02540f4847d28c218b40ae810b0b42003401680d3104a1cac24a80630d7e20040e7861b0311018eb3892f5023d008e04e809f030e023404a81e908fa518431680a502ba11fc0bc89a92b3a018c01185fb0bd209bc3428111014102be04a80e68157554413740a180fa359a038c6590cd21b8c1a3403b8076029202bc06700ad01b605080fa80d73ac418b929280b3024402c931319f9016602c8d030b3e33b431a806b14c50166001806d0c6a0164531404b8c1a034200bc24f019e005a012c981020a438200ac18502f2084c0128215040a083400a8389009602e444e81df0b0a0f7406c80ee809700541c4814904260094102820d019a17240774015809605e41098025042a02ac06f820d040a05e41ee80d907960e2400080f500960dc46d38213004a085409380ef002a033403880b3017202dc0a193b9009e02ba06fc20d040a05e41ee80d90712084c01280df019a03ba055c0ab1042483a07ac213041a4fd2077c04f090102be0f480af02d211dc17d40e5813e000a070c02d05421482031c0630295034e32b80d281b315fc3c34069800201a2032c01900c9035e01987f680e71a2c03940d38cc6086a068c30519bd02d62f78d108163554c13740af8242044c190940e802f1bdc07a4013813a03a2008c17d00061b2c04893130026006400b801109b902b600c81dc815758b411889a0814f08b4052409187ba000a044c0892c4d022e154917e800f0b040d987b907420f1c47088e511a221cc0038ad88113240c43a82d681070cf40cc4049819e0122034c2cf00d1020616a800e80fb01e4037c4e500b31b2c001404f8d1247ec02c804f00de11fc44d406f88fe0164617896d04b60614b3780ff025e01f402a806f04ee) (ReplayFast.packedGroup 6 0x24413e801d003e1b0c004801b036600c2014c091003a072c0208048804b011c94940178092567400b8043003237941964017814a0064006808d00624f8c1a28038801b024c01e800d002e105c0f24021835e00d2006c017082e024c01e8351001a013a00bc02100322ed4ace805300420064012800d197a023466180290202095400b8cb8804b2ed46268093007a10941738255081632f4046802903a6210443c8cb8804300840268025189a013a012c1ab00a2008407e804c8043006402a8021197a0974049803d282a0032010c05300aa023c3e58093007a00940108c2b001a0d44205804b014900860298055011e015c01080171a29015e2088a4d149200ac01440558126439401e4053803232da028c05100323302006c00d012607f401e405180320cea006c0a50032023c66085a500360032027c0191979013600c8cc2807b006462a401f803a1462003c09100364b4401e847f000e020c024400788fe03b436592d1089a007c00380192e5a434a020c1b300bd008e0c9801b00320104011402b83a620e427e85f30055005601d8015181501260528031811e00340488c0a801b003400c8030805700ac0ac8392804f4ba44ae897f113e256c474825710821f2c4ec8e13004e49ec1fb841125024c2c065813505d20d5446688cb112625c40b285a50ee500ae974895d113e095c015815b004d011603b8034807b006401e40238146008a004c0a3001100fe13f82cb0b8500d600e8f0b014a00d4783807d1e1a129c08b803f1e1100d601a807d1e1900d605284b91e1500ae2f992e912ba25fc44f895b11d2259c27e883b0852384c1fb81d313b21f2c93d80c90fea1d340c6802b008a00d2006c049007613ec006403d814600f2022c0f1008900960d58024805b02fc016404b89ee02d200dc00307c6000ca62819f0036164c908401b84c6064c001801b039a0b54071401b8096000c0c98243066e0ce498f82d5039605fc00d404b84c62054001401b80ae000c364807d0a36006400d844d25a253141b98006805710b4079802a808f011c03584c11e4d011e03584bb2525010e13183e9013e4ab2005c00b09a5008e0058022804b002c021400f801e0092020c00f01c100fe0058232807b002c0ea403b801603a201cc00b164d00de0058b488067002c5a6403180162c0a017c00b16a100b6007857a8053002c59f402180162d5a009c00b1695003e0ae800b80060f7404e8501001e004c0058d0d2c7e1202007c00b08d65c4498981c680174c4c005800e8027096c05284752626003c03a801928ba0db2007c0910042004c0d9800e8043004c04e810f000604ac15a826709b60874007808500aa21c401d88e3073e0f12009c09d0256004c01e809d2515004e00190a700421a0c33e8681006645fc00991808043027478590a700060ad4087802121da006499e8cb300ba45cc356812b04ce4a7401d803701050086001829300c1003e04e8003295e019c79b83dd25a25944014400d801a003c7b6809100410036017800d00f200b2017c00d00f200ba010c2c31f5100360108091001a00c42a48fe10a863f747d4800f1eda3ad41638d811ea614cc7ed8997089a357c0eb927880633ea4010800f1eda24a475a402f8042003c7b6844d1b8e4b743eb85490a964a8c1168fdb1fc2265c7a9402da78e003e000806900623d4c7d4868b1ef6003c7f082bd005a3ad416d95ec805b00842a5803f00b619cc4358875117a240c22a86450cf656a414d8fdf1f0e0c9c016807e801f00840078fa900623d4c7bd921b1f2e02243dc8eb506ea3ed40068ed300f200ba018cfa900620e447f0403180623ad4010867f2c4e15243dc88ff12e2536c025403180420e447f0837b1f2e15243dc82210c620e7c1138f7a805f1fac7ef400f835602447d481b31d6a003c364800c80433f0401c8f53004206bc017402180823db401c8f5300623f842a680931f8211fc0108eb4808300c47f080011f521ee47e0847f0072072c7a98eb5035e00642738bc880633f0401c804101223ea423f8eb501263d4c01889192a8621c444894fd1fb6157499c40419f8200e47a9803101263db40488fa900ca22e4439847f1d6a550c48c40399f82487400f8fc1012600e47ef8fe10cf201047d487b9008e11fc75a81b3009a1dbc4c788e7079101363a6804b86f63e5a023c00700823ea43dc801f1f82024c01c8fdf0cf2014c7b681d12d3214bc6b240419f82024c00380391fbe19e40008f6d03a20a1445b897106e23e5c06d95051fb900c6018802f88fe3ad200ec01d001900a603a80730262012a00fc02f0066001c0238041243a00a400f91a6808f1f8403c81a28083469490e8028805f54140194029931601ea003c0330126001c90e83810052013c23f838b014a01f400c84790d12021c3dc8f3921b603148f881b317a100a60148689122500a623c81850d460e2c34481810abe15942b4803908fe09dc02983770052173411a823d04da18f4389804f0252000c36482a10d960de2014c5690abe159413b8003003200bc96881db00520982017d1ef005e435a01cc09108fe03b4364806e800f024c0038032805f0104246400787160e041c78377009e11fc0178479000e3c2c7738efd1e563b6c75a83a100720a7445f9518800f011c910804d214e41ec003909a809b1a0414488b910e6)) (q (ReplayFast.packedGroup 4 0x2094008800d007a00a401d898121c2003c28b80310059001600c8007000600046058255082e0e2c0048011007200148704011868a023a004c0190056104466a400780060004b0f8518800702440038019000610cc4118431046e28346058e59130243842c681fb25361e5c2be836104060072003c08f0032000c2028433104a10c411c8237141a302c1ce834500224a0c0ba8981007200840118517006a0aaa001c0190846000c00383e121a5001e00c84230006139c86940038122006420584170842095401f802b080a000c1c7898121c206d4002c52f000e00142d28472800f006404782b50842095420b8bc517722edc00b84fd0be6009a001c019080a102c20b842104aa00fc015807d000e1b0c4c090e10082007c021801500121ee40018024808701c42b8401f8032023c02287b908e613f400f40418032101415a91251b1a010492380810406005c1bb8082807f0f84273402b8032023c5338a6b19aa33fc0158bc8802f0c9c00b400d807e0032001c0030a3d00b6016800c80830a7c006403d862a003201dc1ff001900e62d9800c806b0bb4006403185e20032014c2a3001900960018ee080430cdc006401f8006436a00ec00321ad001601080048007000c00e81fd0075007603e801d000e007c01280a4803f01f40148015014a) (q (ReplayFast.packedGroup 1 0x60448e85990025000e00c8001007e002a000c01b000600042028019000e000c0008e5921a60064001828d051e001c0008005086210cc11a82371046) (ReplayFast.packedGroup 0 0x24498980190002000cace802f04c600cc1ef859f006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33404 : (runProg 6 (evenMask 217) (s33404,get4 s33404 0) p33404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h86 h88 h90 h96 h100 h102 h104 h108 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s33404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3217,Z7056,(R u1 Z3 1)⟩,⟨Z695,Z4104,Z695,Z695⟩,⟨(R Z1494 u95 95),Z5043,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2374,Z6163,Z2374,Z2374⟩⟩,⟨⟨(R Z164 u36 36),Z3380,Z7190,(R Z164 u36 36)⟩,⟨Z877,Z4356,Z877,Z877⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5255,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u49 Z2550 49),Z6627,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3639,Z7361,(R u79 Z334 79)⟩,⟨(R u24 Z1078 24),Z4734,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2052 u36 36),(R Z5414 u86 86),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2776,Z6814,Z2776,Z2776⟩⟩,⟨⟨(R u90 Z501 90),Z3829,(R Z7672 u104 104),(R u90 Z501 90)⟩,⟨(R u90 Z1326 90),Z4890,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u44 Z2199 44),Z5833,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u90 Z2998 90),Z6935,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z3248 127),Z7098,(R u65 Z27 65)⟩,⟨Z721,Z4174,Z721,Z721⟩,⟨(R u96 (R u90 Z1538 90) 96),(R Z5083 u86 86),(R u96 (R u90 Z1538 90) 96),(R u96 (R u90 Z1538 90) 96)⟩,⟨(R Z2400 u102 102),Z6287,(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨Z188,Z3454,Z7226,Z188⟩,⟨Z949,Z4500,Z949,Z949⟩,⟨Z1923,Z5296,Z1923,Z1923⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6700,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨Z375,Z3683,Z7449,Z375⟩,⟨Z1094,Z4764,Z1094,Z1094⟩,⟨Z2121,Z5486,Z2121,Z2121⟩,⟨(R u63 Z2826 63),(R Z6841 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z551 79),Z3873,(R Z7712 u104 104),(R u79 Z551 79)⟩,⟨Z1343,(R Z4921 u86 86),Z1343,Z1343⟩,⟨(R u44 Z2255 44),Z5865,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3037 63),Z6971,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u63 Z3272 63),Z7119,(R u1 Z45 1)⟩,⟨(R u79 Z750 79),Z4240,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5174,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2504 u104 104),Z6497,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u65 Z238 65),Z3503,Z7251,(R u65 Z238 65)⟩,⟨Z978,Z4636,Z978,Z978⟩,⟨Z1940,(R Z5325 u86 86),Z1940,Z1940⟩,⟨(R u116 Z2688 116),Z6735,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z429,Z3729,Z7587,Z429⟩,⟨(R u24 Z1188 24),(R Z4786 u86 86),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2146,Z5643,Z2146,Z2146⟩,⟨(R Z2880 u52 52),Z6880,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z605,Z3982,Z7742,Z605⟩,⟨Z1404,(R Z4946 u86 86),Z1404,Z1404⟩,⟨Z2329,Z6016,Z2329,Z2329⟩,⟨(R u116 Z3108 116),(R Z6994 u104 104),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3324,Z7150,(R u1 Z104 1)⟩,⟨(R u79 Z789 79),(R Z4302 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1786 u36 36),(R Z5202 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2530 113),Z6572,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z284,Z3581,Z7292,Z284⟩,⟨Z1023,Z4692,Z1023,Z1023⟩,⟨(R Z2024 u104 104),(R (R Z5389 u86 86) u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2731 113),Z6763,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z481,Z3761,Z7622,Z481⟩,⟨(R u90 Z1265 90),Z4835,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2172,(R Z5806 u102 102),Z2172,Z2172⟩,⟨(R u113 Z2956 113),Z6904,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z656 79),Z4046,(R Z7799 u104 104),(R u79 Z656 79)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z4987,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2355,Z6096,Z2355,Z2355⟩,⟨Z3177,(R Z7021 u104 104),Z3177,Z3177⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3223,Z7066,(R u1 Z8 1)⟩,⟨Z706,Z4116,Z706,Z706⟩,⟨(R Z1499 u95 95),Z5051,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2380,Z6203,Z2380,Z2380⟩⟩,⟨⟨Z173,Z3408,Z7194,Z173⟩,⟨(R Z888 u26 26),Z4366,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1892,(R Z5281 u102 102),Z1892,Z1892⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6640 u104 104),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R u79 Z343 79),Z3645,Z7387,(R u79 Z343 79)⟩,⟨Z1082,Z4739,Z1082,Z1082⟩,⟨Z2084,Z5439,Z2084,Z2084⟩,⟨Z2781,Z6821,Z2781,Z2781⟩⟩,⟨⟨Z507,Z3845,Z7683,Z507⟩,⟨(R u90 Z1330 90),Z4898,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2236 u108 108),Z5843,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u90 Z3004 90),Z6940,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3253 127),Z7105,(R u65 Z31 65)⟩,⟨(R u15 Z730 15),Z4184,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5087 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6323 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3462,Z7236,(R u1 Z200 1)⟩,⟨Z961,(R Z4592 u102 102),Z961,Z961⟩,⟨Z1928,Z5307,Z1928,Z1928⟩,⟨(R u113 Z2634 113),Z6716,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3690,(R Z7472 u104 104),(R Z401 u104 104)⟩,⟨(R u24 Z1130 24),Z4769,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2133,Z5492,Z2133,Z2133⟩,⟨(R u127 Z2841 127),Z6847,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z562,Z3878,Z7719,Z562⟩,⟨Z1367,Z4930,Z1367,Z1367⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5955,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3051 127),(R Z6975 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 (R u96 Z3294 96) 127),Z7126,(R u65 Z65 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R Z4253 u86 86),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5185,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2511 49),Z6531,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z249,Z3521,Z7259,Z249⟩,⟨(R u24 Z987 24),Z4652,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1944,(R Z5348 u86 86),Z1944,Z1944⟩,⟨(R u116 (R u100 Z2692 100) 116),(R Z6741 u104 104),(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3738,Z7591,(R u65 Z441 65)⟩,⟨(R u24 Z1195 24),(R Z4792 u86 86),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u44 Z2150 44),Z5694,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2912,Z6888,Z2912,Z2912⟩⟩,⟨⟨(R Z614 u108 108),Z3990,(R Z7750 u104 104),(R Z614 u108 108)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z4950 u86 86),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2342,Z6035,Z2342,Z2342⟩,⟨(R u63 Z3127 63),Z7000,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3328,Z7159,(R u65 Z118 65)⟩,⟨(R u79 Z793 79),(R Z4306 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1791,(R Z5207 u86 86),Z1791,Z1791⟩,⟨(R u113 Z2534 113),Z6587,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3589,Z7332,(R (R Z297 u86 86) u102 102)⟩,⟨Z1046,Z4704,Z1046,Z1046⟩,⟨Z2029,(R Z5397 u86 86),Z2029,Z2029⟩,⟨(R u113 Z2739 113),Z6775,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z485 u26 26),Z3765,Z7644,(R Z485 u26 26)⟩,⟨Z1274,(R Z4868 u102 102),Z1274,Z1274⟩,⟨Z2182,(R Z5810 u102 102),Z2182,Z2182⟩,⟨Z2977,Z6908,Z2977,Z2977⟩⟩,⟨⟨Z669,Z4056,(R Z7819 u104 104),Z669⟩,⟨(R u96 Z1437 96),(R Z5023 u102 102),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨Z2359,Z6119,Z2359,Z2359⟩,⟨Z3194,Z7033,Z3194,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3228,Z7072,(R u65 Z19 65)⟩,⟨Z712,(R Z4128 u86 86),Z712,Z712⟩,⟨Z1510,(R Z5057 u86 86),Z1510,Z1510⟩,⟨Z2387,Z6211,Z2387,Z2387⟩⟩,⟨⟨Z179,Z3417,Z7215,Z179⟩,⟨(R Z913 u86 86),Z4456,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1897,Z5285,Z1897,Z1897⟩,⟨(R u113 Z2574 113),Z6659,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z354,Z3661,Z7432,Z354⟩,⟨Z1086,Z4745,Z1086,Z1086⟩,⟨Z2108,Z5452,Z2108,Z2108⟩,⟨(R (R Z2802 u86 86) u102 102),Z6830,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z518 15),Z3854,Z7696,(R u15 Z518 15)⟩,⟨(R u90 Z1334 90),Z4902,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2241,Z5853,Z2241,Z2241⟩,⟨Z3008,Z6960,Z3008,Z3008⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3260 127),Z7109,(R u1 Z37 1)⟩,⟨(R u15 Z739 15),Z4194,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R Z5158 u102 102),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6423 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨Z218,Z3488,Z7240,Z218⟩,⟨Z967,(R Z4606 u102 102),Z967,Z967⟩,⟨Z1932,Z5311,Z1932,Z1932⟩,⟨(R u116 (R u100 Z2679 100) 116),Z6721,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3697,Z7569,(R (R Z405 u88 88) u104 104)⟩,⟨Z1174,Z4776,Z1174,Z1174⟩,⟨(R u44 Z2137 44),Z5501,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z2850 127),Z6861,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u44 Z581 44),Z3882,Z7732,(R u44 Z581 44)⟩,⟨(R Z1388 u95 95),Z4935,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2300,Z5987,Z2300,Z2300⟩,⟨(R u127 Z3062 127),Z6982,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 Z3298 127),(R Z7130 u104 104),(R u65 Z69 65)⟩,⟨(R u15 Z762 15),(R Z4268 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1734 u36 36),Z5189,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2520 49),(R Z6544 u104 104),(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨Z263,Z3553,Z7266,Z263⟩,⟨Z1004,Z4664,Z1004,Z1004⟩,⟨Z1990,(R Z5359 u86 86),Z1990,Z1990⟩,⟨(R u49 Z2701 49),Z6747,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3745,Z7597,(R u65 Z450 65)⟩,⟨Z1235,(R Z4797 u86 86),Z1235,Z1235⟩,⟨Z2154,(R Z5793 u102 102),Z2154,Z2154⟩,⟨(R u49 Z2932 49),Z6893,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z618,Z4020,Z7757,Z618⟩,⟨(R u90 Z1424 90),Z4958,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2347,Z6072,Z2347,Z2347⟩,⟨(R u127 Z3152 127),(R Z7009 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3355,Z7169,(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4312 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1799 100),Z5215,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2538 113),(R Z6603 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3596,Z7343,(R u15 Z305 15)⟩,⟨Z1065,Z4714,Z1065,Z1065⟩,⟨Z2038,(R Z5402 u86 86),Z2038,Z2038⟩,⟨Z2750,Z6783,Z2750,Z2750⟩⟩,⟨⟨(R u90 Z491 90),Z3792,Z7651,(R u90 Z491 90)⟩,⟨(R u90 Z1317 90),(R Z4873 u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2186 u108 108),(R Z5814 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2988 u26 26),Z6915,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z685,Z4064,(R Z7832 u104 104),Z685⟩,⟨Z1447,(R Z5028 u102 102),Z1447,Z1447⟩,⟨Z2363,Z6131,Z2363,Z2363⟩,⟨Z3198,Z7040,Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3239 63),Z7081,(R u65 Z23 65)⟩,⟨Z717,Z4160,Z717,Z717⟩,⟨(R u96 Z1529 96),(R Z5073 u86 86),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R Z2396 u102 102),Z6247,(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨Z184,Z3434,Z7219,Z184⟩,⟨Z926,(R Z4480 u102 102),Z926,Z926⟩,⟨(R Z1918 u102 102),Z5292,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2610 49),Z6671,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3668,(R Z7437 u104 104),(R u24 Z365 24)⟩,⟨(R u24 Z1090 24),Z4750,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2113,(R Z5479 u102 102),Z2113,Z2113⟩,⟨Z2806,Z6835,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z543 79),Z3861,Z7703,(R u79 Z543 79)⟩,⟨(R u90 Z1338 90),Z4906,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u44 Z2248 44),Z5859,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3012,Z6965,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u63 Z3266 63),Z7114,(R u1 Z41 1)⟩,⟨(R u79 Z744 79),Z4224,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5163 u102 102),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨Z2478,Z6463,Z2478,Z2478⟩⟩,⟨⟨(R u65 Z227 65),Z3495,Z7246,(R u65 Z227 65)⟩,⟨Z972,(R Z4620 u102 102),Z972,Z972⟩,⟨Z1936,(R (R Z5318 u86 86) u102 102),Z1936,Z1936⟩,⟨(R u116 (R u100 Z2683 100) 116),Z6729,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩⟩,⟨⟨(R u1 Z420 1),Z3704,Z7577,(R u1 Z420 1)⟩,⟨(R (R Z1180 u88 88) u95 95),Z4781,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2141,Z5506,Z2141,Z2141⟩,⟨(R u24 Z2863 24),(R Z6868 u104 104),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z594,Z3886,Z7737,Z594⟩,⟨(R Z1393 u95 95),(R Z4940 u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2319,(R Z6003 u104 104),Z2319,Z2319⟩,⟨(R u44 Z3087 44),Z6990,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩⟩,⟨⟨⟨Z88,Z3318,Z7136,Z88⟩,⟨(R u79 Z785 79),(R Z4292 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1753 100),(R Z5196 u86 86),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2526 113),Z6556,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z271,Z3572,(R Z7276 u104 104),Z271⟩,⟨(R u116 Z1011 116),Z4678,(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z2015,(R (R Z5383 u86 86) u102 102),Z2015,Z2015⟩,⟨(R u49 Z2712 49),Z6753,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z460,Z3756,Z7611,Z460⟩,⟨(R Z1259 u26 26),Z4810,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2168,(R Z5801 u102 102),Z2168,Z2168⟩,⟨(R u113 Z2947 113),Z6899,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z645 79),Z4034,Z7768,(R u79 Z645 79)⟩,⟨Z1428,Z4963,Z1428,Z1428⟩,⟨Z2351,Z6087,Z2351,Z2351⟩,⟨(R u127 Z3163 127),Z7015,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z147,Z3373,Z7178,Z147⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4336 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5243,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u49 Z2546 49),Z6615,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3632,(R Z7355 u104 104),(R u15 Z318 15)⟩,⟨(R Z1072 u86 86),Z4726,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2045,(R Z5408 u86 86),Z2045,Z2045⟩,⟨Z2768,Z6808,Z2768,Z2768⟩⟩,⟨⟨(R u90 Z497 90),Z3814,Z7665,(R u90 Z497 90)⟩,⟨(R u90 Z1321 90),Z4880,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u44 Z2192 44),Z5825,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z2992,Z6922,Z2992,Z2992⟩⟩,⟨⟨Z691,Z4092,Z691,Z691⟩,⟨Z1471,Z5034,Z1471,Z1471⟩,⟨Z2367,(R Z6143 u104 104),Z2367,Z2367⟩,⟨Z3211,(R Z7046 u104 104),Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3218,Z7057,(R u1 Z4 1)⟩,⟨Z697,Z4106,Z697,Z697⟩,⟨(R Z1495 u95 95),Z5044,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2375,Z6167,Z2375,Z2375⟩⟩,⟨⟨(R Z165 u36 36),Z3395,Z7191,(R Z165 u36 36)⟩,⟨(R Z885 u26 26),Z4358,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1871,Z5256,Z1871,Z1871⟩,⟨(R u49 Z2551 49),(R Z6631 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3641,(R Z7363 u104 104),(R u79 Z335 79)⟩,⟨(R u24 Z1079 24),(R Z4735 u86 86),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2053 u36 36),(R Z5415 u86 86),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2777,Z6816,Z2777,Z2777⟩⟩,⟨⟨(R u90 Z502 90),Z3830,Z7674,(R u90 Z502 90)⟩,⟨(R u90 Z1327 90),Z4891,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2229,Z5834,Z2229,Z2229⟩,⟨(R u90 Z3001 90),Z6936,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3249 127),Z7099,(R u65 Z28 65)⟩,⟨Z722,Z4176,Z722,Z722⟩,⟨(R u96 (R u90 Z1539 90) 96),(R Z5084 u86 86),(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2401,Z6291,Z2401,Z2401⟩⟩,⟨⟨Z194,Z3456,Z7227,Z194⟩,⟨Z950,Z4502,Z950,Z950⟩,⟨Z1925,Z5299,Z1925,Z1925⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6711,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨Z380,Z3684,Z7451,Z380⟩,⟨Z1095,Z4765,Z1095,Z1095⟩,⟨Z2122,Z5489,Z2122,Z2122⟩,⟨(R u127 Z2834 127),Z6842,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z555 79),Z3874,(R Z7714 u104 104),(R u79 Z555 79)⟩,⟨Z1356,Z4922,Z1356,Z1356⟩,⟨(R u44 Z2258 44),Z5869,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3045 127),Z6972,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3291 127),Z7120,(R u65 Z62 65)⟩,⟨(R u79 Z751 79),Z4244,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5178,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6499,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z239 65),Z3505,Z7253,(R u65 Z239 65)⟩,⟨(R u24 Z981 24),Z4640,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1941,(R Z5326 u86 86),Z1941,Z1941⟩,⟨(R u116 (R u100 Z2689 100) 116),Z6736,(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3733,Z7588,(R u65 Z434 65)⟩,⟨(R u24 Z1189 24),(R Z4787 u86 86),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u44 Z2147 44),Z5647,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u116 Z2886 116),Z6883,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z608,Z3984,Z7744,Z608⟩,⟨Z1414,(R Z4947 u86 86),Z1414,Z1414⟩,⟨Z2330,Z6023,Z2330,Z2330⟩,⟨(R u116 Z3112 116),Z6995,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3325,Z7151,(R u65 Z115 65)⟩,⟨(R u96 (R u79 Z790 79) 96),(R Z4303 u86 86),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1787 u36 36),(R Z5204 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2531 113),(R Z6575 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3585,Z7296,(R Z294 u86 86)⟩,⟨Z1025,Z4694,Z1025,Z1025⟩,⟨(R Z2025 u104 104),(R Z5393 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2732 113),Z6767,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z482 u26 26),Z3762,Z7629,(R Z482 u26 26)⟩,⟨(R u90 Z1267 90),Z4845,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2179,(R Z5807 u102 102),Z2179,Z2179⟩,⟨(R u113 Z2958 113),Z6905,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z657 79),Z4048,(R Z7801 u104 104),(R u79 Z657 79)⟩,⟨(R u90 Z1434 90),Z4999,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2356,Z6099,Z2356,Z2356⟩,⟨Z3182,Z7025,Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3224,Z7067,(R u1 Z9 1)⟩,⟨Z707,Z4120,Z707,Z707⟩,⟨Z1500,Z5052,Z1500,Z1500⟩,⟨Z2381,Z6204,Z2381,Z2381⟩⟩,⟨⟨(R u100 Z174 100),Z3412,(R Z7195 u104 104),(R u100 Z174 100)⟩,⟨(R Z889 u26 26),(R Z4436 u102 102),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1893,(R Z5282 u102 102),Z1893,Z1893⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z6647 u104 104),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R u79 Z344 79),Z3647,Z7413,(R u79 Z344 79)⟩,⟨Z1083,(R Z4742 u102 102),Z1083,Z1083⟩,⟨Z2104,Z5440,Z2104,Z2104⟩,⟨Z2790,(R Z6822 u104 104),Z2790,Z2790⟩⟩,⟨⟨Z512,Z3847,Z7688,Z512⟩,⟨(R u90 Z1331 90),Z4899,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2237 u108 108),Z5846,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3005,Z6944,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3254 127),Z7106,(R u65 Z32 65)⟩,⟨(R u15 Z732 15),Z4188,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5098,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6336,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3463,Z7237,(R u1 Z201 1)⟩,⟨Z964,(R Z4596 u102 102),Z964,Z964⟩,⟨Z1929,Z5308,Z1929,Z1929⟩,⟨(R u113 Z2635 113),Z6718,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3691,Z7484,(R (R Z402 u88 88) u104 104)⟩,⟨Z1167,Z4771,Z1167,Z1167⟩,⟨Z2134,Z5495,Z2134,Z2134⟩,⟨(R u127 Z2846 127),(R Z6849 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z565,Z3879,Z7721,Z565⟩,⟨Z1369,Z4931,Z1369,Z1369⟩,⟨(R u44 Z2265 44),Z5959,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R u127 Z3056 127),Z6976,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3295 127),Z7127,(R u65 Z66 65)⟩,⟨Z758,(R Z4254 u86 86),Z758,Z758⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5186,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2514 49),Z6539,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z258,Z3522,Z7263,Z258⟩,⟨Z998,Z4656,Z998,Z998⟩,⟨Z1977,(R Z5349 u86 86),Z1977,Z1977⟩,⟨(R u116 (R u100 Z2693 100) 116),Z6742,(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩⟩,⟨⟨(R u65 Z446 65),Z3739,Z7593,(R u65 Z446 65)⟩,⟨(R u24 Z1198 24),(R Z4793 u86 86),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u44 Z2151 44),Z5702,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u49 Z2920 49),Z6889,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z615 u108 108),Z4000,(R Z7752 u104 104),(R Z615 u108 108)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z4951 u86 86),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2343,Z6055,Z2343,Z2343⟩,⟨(R u63 Z3128 63),Z7001,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3351,Z7161,(R u65 Z126 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z4307 u86 86),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u100 Z1796 100),Z5209,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2535 113),Z6588,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3591,Z7333,(R (R Z298 u86 86) u102 102)⟩,⟨Z1048,Z4708,Z1048,Z1048⟩,⟨Z2032,(R Z5399 u86 86),Z2032,Z2032⟩,⟨(R u113 Z2743 113),Z6777,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z486,Z3773,(R Z7645 u104 104),Z486⟩,⟨Z1287,(R Z4869 u102 102),Z1287,Z1287⟩,⟨(R Z2183 u108 108),(R Z5811 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2982,Z6909,Z2982,Z2982⟩⟩,⟨⟨Z671,(R Z4058 u86 86),(R Z7822 u104 104),Z671⟩,⟨(R u96 Z1438 96),(R Z5025 u102 102),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2360,Z6123,Z2360,Z2360⟩,⟨Z3195,Z7036,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3229,(R Z7075 u104 104),(R u65 Z20 65)⟩,⟨Z714,Z4130,Z714,Z714⟩,⟨Z1520,Z5069,Z1520,Z1520⟩,⟨Z2390,Z6220,Z2390,Z2390⟩⟩,⟨⟨(R u100 Z180 100),Z3418,Z7216,(R u100 Z180 100)⟩,⟨Z917,Z4460,Z917,Z917⟩,⟨Z1911,Z5288,Z1911,Z1911⟩,⟨(R u113 Z2575 113),Z6660,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3663,Z7434,(R u24 Z356 24)⟩,⟨(R u24 Z1087 24),Z4747,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2109,(R Z5474 u102 102),Z2109,Z2109⟩,⟨(R (R Z2803 u86 86) u102 102),Z6831,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z519 15),Z3858,Z7697,(R u15 Z519 15)⟩,⟨(R u90 Z1335 90),Z4903,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u44 Z2243 44),Z5856,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u90 Z3009 90),Z6961,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 (R Z3263 u95 95) 127),Z7110,(R u1 Z38 1)⟩,⟨(R u15 Z741 15),Z4204,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R Z5159 u102 102),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6436,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3489,(R Z7241 u104 104),(R u65 Z221 65)⟩,⟨Z969,(R Z4608 u102 102),Z969,Z969⟩,⟨Z1933,Z5312,Z1933,Z1933⟩,⟨(R u116 Z2680 116),Z6723,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z406,Z3699,Z7570,Z406⟩,⟨(R (R Z1176 u88 88) u95 95),Z4777,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u44 Z2138 44),Z5503,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z2852 127),Z6862,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u44 Z585 44),Z3883,Z7733,(R u44 Z585 44)⟩,⟨(R Z1389 u95 95),Z4936,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2305,Z5991,Z2305,Z2305⟩,⟨(R u127 Z3063 127),Z6983,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 (R u96 Z3299 96) 127),Z7131,(R u65 Z70 65)⟩,⟨(R u15 Z763 15),(R (R Z4280 u86 86) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1735 u36 36),Z5190,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2522 49),Z6545,(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨Z267,Z3559,Z7268,Z267⟩,⟨(R u116 Z1005 116),Z4668,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z1998,(R Z5360 u86 86),Z1998,Z1998⟩,⟨(R u49 Z2705 49),Z6748,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3746,(R Z7598 u104 104),(R u65 Z452 65)⟩,⟨Z1247,(R Z4798 u86 86),Z1247,Z1247⟩,⟨Z2155,(R Z5797 u102 102),Z2155,Z2155⟩,⟨(R u113 Z2940 113),(R Z6894 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z621 15),Z4024,Z7758,(R u15 Z621 15)⟩,⟨(R u96 Z1425 96),Z4959,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2348,(R Z6075 u104 104),Z2348,Z2348⟩,⟨(R u127 Z3153 127),Z7010,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3357,Z7172,(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4318,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1800 100),Z5218,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2539 113),(R Z6604 u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3602,Z7344,(R u15 Z308 15)⟩,⟨Z1069,Z4716,Z1069,Z1069⟩,⟨Z2039,(R Z5404 u86 86),Z2039,Z2039⟩,⟨Z2753,Z6791,Z2753,Z2753⟩⟩,⟨⟨Z492,Z3810,(R Z7653 u104 104),Z492⟩,⟨(R u90 Z1318 90),(R Z4875 u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2188 u108 108),(R Z5816 u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2989 u26 26),Z6916,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z688,Z4072,Z7839,Z688⟩,⟨Z1452,Z5030,Z1452,Z1452⟩,⟨Z2364,Z6135,Z2364,Z2364⟩,⟨Z3199,Z7041,Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3242 63),Z7095,(R u65 Z24 65)⟩,⟨Z718,Z4164,Z718,Z718⟩,⟨(R u96 Z1530 96),(R Z5076 u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2397,Z6255,Z2397,Z2397⟩⟩,⟨⟨(R u100 Z185 100),Z3437,(R Z7220 u104 104),(R u100 Z185 100)⟩,⟨Z940,Z4488,Z940,Z940⟩,⟨(R Z1919 u102 102),Z5293,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2619 u52 52),Z6695,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨Z366,Z3670,Z7442,Z366⟩,⟨(R u24 Z1091 24),Z4751,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2115,(R Z5480 u102 102),Z2115,Z2115⟩,⟨(R u63 Z2814 63),Z6837,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z544 79),Z3863,Z7704,(R u79 Z544 79)⟩,⟨(R u90 Z1339 90),Z4913,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u44 Z2249 44),Z5860,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3018,Z6967,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u63 Z3267 63),Z7116,(R u1 Z42 1)⟩,⟨(R u79 Z746 79),Z4232,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1659,(R Z5164 u102 102),Z1659,Z1659⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6467 u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3496,Z7248,(R u65 Z232 65)⟩,⟨Z973,Z4624,Z973,Z973⟩,⟨Z1937,(R Z5320 u86 86),Z1937,Z1937⟩,⟨(R u116 Z2684 116),Z6730,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u1 Z423 1),Z3706,Z7578,(R u1 Z423 1)⟩,⟨(R u24 Z1183 24),Z4782,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2142,Z5507,Z2142,Z2142⟩,⟨Z2873,Z6872,Z2873,Z2873⟩⟩,⟨⟨Z599,Z3915,Z7739,Z599⟩,⟨Z1394,(R (R Z4943 u86 86) u102 102),Z1394,Z1394⟩,⟨Z2326,(R Z6004 u104 104),Z2326,Z2326⟩,⟨(R Z3093 u52 52),Z6991,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3320,Z7143,(R u1 Z91 1)⟩,⟨(R u79 Z786 79),(R Z4296 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1763 u102 102),(R (R Z5199 u86 86) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2527 113),Z6563,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z272,Z3575,(R Z7277 u104 104),Z272⟩,⟨(R u116 Z1012 116),Z4680,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2016,(R (R Z5386 u86 86) u102 102),Z2016,Z2016⟩,⟨(R u49 Z2717 49),(R Z6757 u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z470,Z3758,(R Z7612 u104 104),Z470⟩,⟨(R Z1260 u26 26),Z4811,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2169,(R Z5802 u102 102),Z2169,Z2169⟩,⟨(R u113 Z2952 113),Z6900,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z646 79),Z4036,Z7774,(R u79 Z646 79)⟩,⟨Z1430,Z4964,Z1430,Z1430⟩,⟨Z2352,Z6088,Z2352,Z2352⟩,⟨(R u127 Z3164 127),(R Z7016 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨Z158,Z3375,(R Z7181 u104 104),Z158⟩,⟨(R u113 (R u65 Z857 65) 113),Z4342,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1848 100),Z5244,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2547 49),Z6616,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3633,Z7356,(R u15 Z320 15)⟩,⟨(R Z1074 u86 86),Z4728,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2046,(R Z5411 u86 86),Z2046,Z2046⟩,⟨Z2769,Z6809,Z2769,Z2769⟩⟩,⟨⟨Z498,Z3816,(R Z7667 u104 104),Z498⟩,⟨(R u90 Z1322 90),Z4881,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u44 Z2193 44),Z5826,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2994,(R Z6925 u104 104),Z2994,Z2994⟩⟩,⟨⟨Z692,Z4096,Z692,Z692⟩,⟨Z1478,Z5036,Z1478,Z1478⟩,⟨Z2368,Z6147,Z2368,Z2368⟩,⟨Z3212,Z7047,Z3212,Z3212⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3220,Z7058,(R u1 Z5 1)⟩,⟨Z702,Z4108,Z702,Z702⟩,⟨(R Z1496 u95 95),Z5045,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2377,Z6195,Z2377,Z2377⟩⟩,⟨⟨(R Z166 u36 36),Z3403,Z7192,(R Z166 u36 36)⟩,⟨(R Z886 u26 26),Z4362,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1873,(R Z5277 u102 102),Z1873,Z1873⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6632 u104 104),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨(R u79 Z340 79),Z3642,(R Z7381 u104 104),(R u79 Z340 79)⟩,⟨(R u24 Z1080 24),Z4736,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R Z2055 u36 36),(R Z5416 u86 86),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2778,Z6817,Z2778,Z2778⟩⟩,⟨⟨(R u90 Z504 90),Z3842,Z7676,(R u90 Z504 90)⟩,⟨(R u90 Z1328 90),Z4892,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2230,Z5835,Z2230,Z2230⟩,⟨Z3002,Z6937,Z3002,Z3002⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3250 127),(R Z7100 u104 104),(R u65 Z29 65)⟩,⟨Z723,Z4180,Z723,Z723⟩,⟨(R u96 Z1542 96),(R Z5085 u86 86),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6315,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R u1 Z195 1),Z3458,Z7228,(R u1 Z195 1)⟩,⟨Z951,Z4504,Z951,Z951⟩,⟨Z1926,Z5301,Z1926,Z1926⟩,⟨(R u113 Z2632 113),Z6713,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z390,Z3688,Z7466,Z390⟩,⟨Z1096,Z4766,Z1096,Z1096⟩,⟨Z2130,Z5490,Z2130,Z2130⟩,⟨(R u127 Z2837 127),Z6844,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z556 79),Z3875,(R Z7716 u104 104),(R u79 Z556 79)⟩,⟨Z1364,Z4925,Z1364,Z1364⟩,⟨(R u44 Z2261 44),Z5870,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3049 127),Z6973,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3292 127),(R Z7121 u104 104),(R u65 Z63 65)⟩,⟨(R u79 Z753 79),Z4248,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5179,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2509 49),(R Z6507 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z244,Z3506,Z7255,Z244⟩,⟨(R u24 Z982 24),Z4644,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1942,(R (R Z5343 u86 86) u102 102),Z1942,Z1942⟩,⟨(R u116 (R u100 Z2690 100) 116),Z6737,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3735,Z7589,(R u65 Z437 65)⟩,⟨(R u24 Z1192 24),(R (R Z4790 u86 86) u102 102),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u44 Z2148 44),Z5650,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u116 Z2896 116),Z6884,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z612,(R Z3986 u86 86),Z7746,Z612⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z4948 u86 86),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2338,Z6027,Z2338,Z2338⟩,⟨(R u116 Z3115 116),Z6997,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3326,(R Z7156 u104 104),(R u65 Z116 65)⟩,⟨(R u79 Z791 79),(R Z4304 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1788 u36 36),(R Z5205 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2532 113),(R Z6576 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3586,Z7305,(R Z295 u102 102)⟩,⟨Z1031,Z4696,Z1031,Z1031⟩,⟨(R Z2027 u104 104),(R Z5394 u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2733 113),Z6768,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3763,Z7632,(R Z483 u26 26)⟩,⟨(R u90 Z1268 90),Z4846,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2180,(R Z5808 u102 102),Z2180,Z2180⟩,⟨Z2961,Z6906,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z659 79),Z4050,Z7806,(R u79 Z659 79)⟩,⟨(R u90 Z1435 90),(R Z5021 u102 102),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2357,Z6103,Z2357,Z2357⟩,⟨Z3184,Z7026,Z3184,Z3184⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3225,Z7070,(R u1 Z12 1)⟩,⟨Z708,Z4124,Z708,Z708⟩,⟨Z1508,Z5054,Z1508,Z1508⟩,⟨Z2384,(R Z6207 u104 104),Z2384,Z2384⟩⟩,⟨⟨(R u100 Z176 100),Z3413,Z7200,(R u100 Z176 100)⟩,⟨(R u90 Z904 90),Z4448,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1894,(R Z5283 u102 102),Z1894,Z1894⟩,⟨(R u113 Z2572 113),(R Z6648 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3649,Z7422,(R u79 Z346 79)⟩,⟨Z1084,Z4743,Z1084,Z1084⟩,⟨Z2105,Z5450,Z2105,Z2105⟩,⟨(R Z2800 u102 102),Z6827,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u15 Z513 15),Z3848,Z7691,(R u15 Z513 15)⟩,⟨(R u90 Z1332 90),Z4900,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R Z2238 u108 108),Z5847,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u90 Z3006 90),Z6945,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3255 127),Z7107,(R u65 Z34 65)⟩,⟨(R u15 Z734 15),(R Z4190 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5099,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6343,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3465,Z7238,(R u1 Z206 1)⟩,⟨Z965,(R Z4600 u102 102),Z965,Z965⟩,⟨Z1930,Z5309,Z1930,Z1930⟩,⟨(R u113 Z2636 113),Z6719,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3694,Z7567,(R (R Z403 u88 88) u104 104)⟩,⟨Z1168,Z4772,Z1168,Z1168⟩,⟨Z2135,Z5497,Z2135,Z2135⟩,⟨(R u127 Z2847 127),Z6854,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z579,Z3880,Z7722,Z579⟩,⟨Z1375,Z4933,Z1375,Z1375⟩,⟨(R u44 (R Z2266 u36 36) 44),Z5963,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3057 127),Z6978,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 Z3296 127),Z7128,(R u65 Z67 65)⟩,⟨(R u15 Z759 15),(R Z4255 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1712,Z5187,Z1712,Z1712⟩,⟨(R u49 Z2515 49),Z6540,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z261,Z3524,Z7264,Z261⟩,⟨Z999,Z4658,Z999,Z999⟩,⟨Z1978,(R Z5350 u86 86),Z1978,Z1978⟩,⟨(R u116 Z2695 116),Z6744,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3741,Z7595,(R u65 Z447 65)⟩,⟨(R u24 Z1201 24),(R Z4795 u86 86),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u44 Z2152 44),(R Z5790 u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u49 Z2921 49),Z6890,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z616 u108 108),Z4004,(R Z7753 u104 104),(R Z616 u108 108)⟩,⟨(R u90 Z1422 90),Z4954,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2344,Z6063,Z2344,Z2344⟩,⟨(R u63 Z3140 63),(R Z7002 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3352,Z7162,(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4308 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1797 100),(R Z5213 u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2536 113),Z6595,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3593,(R Z7336 u104 104),(R (R Z299 u86 86) u102 102)⟩,⟨Z1063,Z4710,Z1063,Z1063⟩,⟨Z2033,(R Z5400 u86 86),Z2033,Z2033⟩,⟨(R u113 Z2744 113),Z6781,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3787,Z7646,(R u90 Z488 90)⟩,⟨(R u90 Z1315 90),(R Z4870 u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2184 u108 108),(R Z5812 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2986,(R Z6910 u104 104),Z2986,Z2986⟩⟩,⟨⟨Z676,(R Z4060 u86 86),(R Z7828 u104 104),Z676⟩,⟨(R u96 Z1439 96),(R Z5026 u102 102),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2361,Z6125,Z2361,Z2361⟩,⟨Z3196,Z7037,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3235 63),Z7078,(R u65 Z21 65)⟩,⟨Z715,Z4140,Z715,Z715⟩,⟨(R Z1525 u26 26),Z5070,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2393,Z6227,Z2393,Z2393⟩⟩,⟨⟨(R u100 Z182 100),Z3420,Z7217,(R u100 Z182 100)⟩,⟨Z922,Z4464,Z922,Z922⟩,⟨Z1912,Z5289,Z1912,Z1912⟩,⟨(R u113 Z2577 113),Z6667,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3665,Z7435,(R u24 Z359 24)⟩,⟨(R u24 Z1088 24),Z4748,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2110,(R Z5477 u102 102),Z2110,Z2110⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6832 u104 104),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z531 15),Z3859,(R Z7698 u104 104),(R u15 Z531 15)⟩,⟨(R u90 Z1336 90),Z4904,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u44 Z2245 44),Z5857,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u90 Z3010 90),Z6962,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3264,(R Z7111 u104 104),(R u1 Z39 1)⟩,⟨(R u79 Z742 79),Z4208,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z5160 u102 102),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨Z2454,Z6447,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z225 65),Z3491,Z7242,(R u65 Z225 65)⟩,⟨Z970,(R Z4612 u102 102),Z970,Z970⟩,⟨Z1934,(R Z5314 u86 86),Z1934,Z1934⟩,⟨(R u116 (R u100 Z2681 100) 116),(R Z6724 u104 104),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩⟩,⟨⟨(R u1 Z414 1),Z3701,(R Z7571 u104 104),(R u1 Z414 1)⟩,⟨(R (R Z1177 u88 88) u95 95),Z4778,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u44 Z2139 44),Z5504,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2855,(R Z6865 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z586,Z3884,(R Z7734 u104 104),Z586⟩,⟨(R Z1390 u95 95),(R Z4937 u86 86),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2317,Z5999,Z2317,Z2317⟩,⟨Z3068,(R Z6985 u104 104),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u127 (R u96 Z3300 96) 127),Z7133,(R u65 Z71 65)⟩,⟨(R u15 Z765 15),(R Z4284 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1736 u36 36),(R Z5193 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2524 49),Z6547,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z268,Z3560,Z7270,Z268⟩,⟨(R u116 Z1006 116),Z4672,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2001,(R Z5361 u86 86),Z2001,Z2001⟩,⟨(R u49 Z2706 49),Z6749,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z455,Z3747,Z7604,Z455⟩,⟨Z1248,Z4800,Z1248,Z1248⟩,⟨Z2156,(R Z5798 u102 102),Z2156,Z2156⟩,⟨(R u113 Z2943 113),Z6895,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z622 15),Z4028,Z7764,(R u15 Z622 15)⟩,⟨(R u96 Z1426 96),Z4960,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2349,(R Z6076 u104 104),Z2349,Z2349⟩,⟨(R u127 Z3154 127),Z7012,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨Z139,Z3359,Z7176,Z139⟩,⟨(R u113 (R u65 Z847 65) 113),Z4320,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1808,Z5219,Z1808,Z1808⟩,⟨(R u113 Z2540 113),Z6607,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3613,Z7351,(R u15 Z309 15)⟩,⟨(R Z1070 u86 86),Z4720,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2040,(R Z5405 u86 86),Z2040,Z2040⟩,⟨Z2757,Z6792,Z2757,Z2757⟩⟩,⟨⟨(R u90 Z495 90),Z3811,Z7658,(R u90 Z495 90)⟩,⟨(R u90 Z1319 90),Z4877,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2189,Z5819,Z2189,Z2189⟩,⟨(R Z2990 u26 26),Z6917,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z689,(R Z4086 u102 102),Z7842,Z689⟩,⟨Z1466,Z5032,Z1466,Z1466⟩,⟨Z2365,Z6139,Z2365,Z2365⟩,⟨Z3200,Z7042,Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3244 63),Z7096,(R u65 Z25 65)⟩,⟨Z719,Z4168,Z719,Z719⟩,⟨(R u90 Z1532 90),(R (R Z5079 u86 86) u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2398 u102 102),(R Z6267 u104 104),(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨(R u100 Z186 100),Z3451,Z7221,(R u100 Z186 100)⟩,⟨Z941,Z4492,Z941,Z941⟩,⟨(R Z1920 u102 102),Z5294,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6696,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u24 Z369 24),Z3680,Z7443,(R u24 Z369 24)⟩,⟨(R u24 Z1092 24),(R Z4752 u86 86),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2116,Z5481,Z2116,Z2116⟩,⟨(R u63 Z2815 63),Z6838,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z545 79),Z3866,Z7706,(R u79 Z545 79)⟩,⟨(R u90 Z1340 90),Z4917,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u44 Z2252 44),Z5863,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3025 63),Z6969,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u63 Z3269 63),Z7117,(R u1 Z43 1)⟩,⟨(R u79 Z747 79),Z4236,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5167,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6491,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3498,Z7249,(R u65 Z233 65)⟩,⟨(R u24 Z975 24),Z4628,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1938,(R Z5323 u86 86),Z1938,Z1938⟩,⟨(R u116 (R u100 Z2685 100) 116),Z6731,(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3725,(R Z7581 u104 104),(R u1 Z424 1)⟩,⟨(R u24 Z1185 24),Z4783,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2144,Z5508,Z2144,Z2144⟩,⟨(R u24 Z2874 24),Z6873,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z602,Z3976,Z7740,Z602⟩,⟨Z1402,(R Z4944 u86 86),Z1402,Z1402⟩,⟨Z2327,Z6007,Z2327,Z2327⟩,⟨(R u116 Z3099 116),Z6992,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3321,Z7144,(R u1 Z92 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4298 u86 86),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1765,(R Z5200 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2528 113),Z6567,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z273,Z3578,Z7282,Z273⟩,⟨(R u116 Z1016 116),Z4684,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2019,(R (R Z5387 u86 86) u102 102),Z2019,Z2019⟩,⟨(R u49 Z2719 49),Z6760,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z472,Z3759,(R Z7614 u104 104),Z472⟩,⟨(R u90 Z1262 90),Z4812,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2170,(R Z5803 u102 102),Z2170,Z2170⟩,⟨(R u113 Z2953 113),Z6901,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z647 79),Z4040,(R Z7781 u104 104),(R u79 Z647 79)⟩,⟨(R u96 (R u90 Z1431 90) 96),Z4965,(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨Z2353,Z6093,Z2353,Z2353⟩,⟨(R u127 Z3165 127),(R Z7018 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨Z162,Z3376,Z7184,Z162⟩,⟨Z864,Z4348,Z864,Z864⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5245,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u49 Z2548 49),Z6623,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3635,Z7358,(R u79 Z328 79)⟩,⟨Z1075,Z4732,Z1075,Z1075⟩,⟨Z2050,(R Z5412 u86 86),Z2050,Z2050⟩,⟨Z2773,(R Z6811 u104 104),Z2773,Z2773⟩⟩,⟨⟨(R u90 Z499 90),Z3817,(R Z7669 u104 104),(R u90 Z499 90)⟩,⟨(R u90 Z1324 90),Z4885,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u44 Z2197 44),Z5828,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u90 Z2995 90),Z6930,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z693,Z4098,Z693,Z693⟩,⟨Z1481,Z5039,Z1481,Z1481⟩,⟨Z2369,Z6155,Z2369,Z2369⟩,⟨Z3213,Z7051,Z3213,Z3213⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3221,Z7062,(R u1 Z6 1)⟩,⟨Z705,Z4112,Z705,Z705⟩,⟨(R Z1497 u95 95),Z5047,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2378,Z6199,Z2378,Z2378⟩⟩,⟨⟨(R Z167 u36 36),Z3405,Z7193,(R Z167 u36 36)⟩,⟨Z887,Z4364,Z887,Z887⟩,⟨Z1874,(R Z5278 u102 102),Z1874,Z1874⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6639 u104 104),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R u79 Z341 79),Z3644,(R Z7382 u104 104),(R u79 Z341 79)⟩,⟨Z1081,Z4738,Z1081,Z1081⟩,⟨(R Z2056 u36 36),(R Z5417 u86 86),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2779,Z6819,Z2779,Z2779⟩⟩,⟨⟨(R u90 Z505 90),Z3843,Z7677,(R u90 Z505 90)⟩,⟨(R u90 Z1329 90),Z4894,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2231,Z5839,Z2231,Z2231⟩,⟨Z3003,(R Z6939 u104 104),Z3003,Z3003⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3251 127),Z7101,(R u65 Z30 65)⟩,⟨(R u15 Z726 15),Z4182,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u90 Z1545 90),(R Z5086 u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6319,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3460,(R Z7231 u104 104),(R u1 Z199 1)⟩,⟨Z960,Z4508,Z960,Z960⟩,⟨Z1927,Z5303,Z1927,Z1927⟩,⟨(R u113 Z2633 113),Z6714,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3689,(R Z7470 u104 104),(R Z400 u88 88)⟩,⟨Z1129,(R Z4768 u86 86),Z1129,Z1129⟩,⟨Z2131,Z5491,Z2131,Z2131⟩,⟨(R u127 Z2840 127),Z6846,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z557 79),Z3876,(R Z7717 u104 104),(R u79 Z557 79)⟩,⟨Z1366,(R Z4928 u102 102),Z1366,Z1366⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5872,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3050 127),Z6974,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z3293 127),Z7122,(R u65 Z64 65)⟩,⟨(R u79 Z755 79),Z4252,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5183,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2510 49),Z6520,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z247,Z3517,Z7257,Z247⟩,⟨Z984,Z4648,Z984,Z984⟩,⟨Z1943,(R Z5346 u86 86),Z1943,Z1943⟩,⟨(R u116 Z2691 116),Z6738,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u65 Z440 65),Z3737,(R Z7590 u104 104),(R u65 Z440 65)⟩,⟨(R u24 Z1194 24),(R Z4791 u86 86),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u44 Z2149 44),Z5683,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6886,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z613 u108 108),(R Z3988 u86 86),(R Z7748 u104 104),(R Z613 u108 108)⟩,⟨(R Z1418 u26 26),(R Z4949 u86 86),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2339,Z6031,Z2339,Z2339⟩,⟨(R Z3120 u108 108),Z6999,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3327,(R Z7157 u104 104),(R u65 Z117 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4305 u86 86),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1789 u36 36),(R Z5206 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2533 113),Z6579,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3587,Z7331,(R (R Z296 u86 86) u102 102)⟩,⟨Z1032,Z4700,Z1032,Z1032⟩,⟨(R Z2028 u104 104),(R Z5395 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2738 113),(R Z6772 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3764,Z7641,(R Z484 u26 26)⟩,⟨(R u90 Z1271 90),Z4847,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2181,(R Z5809 u102 102),Z2181,Z2181⟩,⟨Z2965,Z6907,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z660 79),Z4052,Z7813,(R u79 Z660 79)⟩,⟨(R u90 Z1436 90),(R Z5022 u102 102),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2358,Z6107,Z2358,Z2358⟩,⟨Z3190,Z7032,Z3190,Z3190⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3226,Z7071,(R u1 Z18 1)⟩,⟨Z711,(R Z4126 u86 86),Z711,Z711⟩,⟨Z1509,Z5055,Z1509,Z1509⟩,⟨Z2386,(R Z6208 u104 104),Z2386,Z2386⟩⟩,⟨⟨(R u100 Z177 100),Z3415,Z7201,(R u100 Z177 100)⟩,⟨(R u90 Z905 90),Z4454,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1896,(R Z5284 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2573 113),(R Z6651 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z353,Z3651,Z7423,Z353⟩,⟨Z1085,Z4744,Z1085,Z1085⟩,⟨Z2107,Z5451,Z2107,Z2107⟩,⟨(R Z2801 u86 86),Z6829,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z517 15),Z3849,Z7695,(R u15 Z517 15)⟩,⟨(R u90 Z1333 90),Z4901,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2240 u108 108),Z5850,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u90 Z3007 90),Z6959,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3257 127),Z7108,(R u1 Z36 1)⟩,⟨(R u15 Z737 15),(R Z4192 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u96 Z1644 96),Z5100,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6415,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3467,Z7239,(R u1 Z213 1)⟩,⟨Z966,(R Z4604 u102 102),Z966,Z966⟩,⟨Z1931,Z5310,Z1931,Z1931⟩,⟨(R u116 Z2678 116),Z6720,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3696,Z7568,(R (R Z404 u88 88) u104 104)⟩,⟨Z1171,(R Z4775 u102 102),Z1171,Z1171⟩,⟨Z2136,Z5499,Z2136,Z2136⟩,⟨(R u127 Z2849 127),(R Z6856 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u44 Z580 44),Z3881,Z7728,(R u44 Z580 44)⟩,⟨Z1376,Z4934,Z1376,Z1376⟩,⟨Z2295,Z5985,Z2295,Z2295⟩,⟨(R u127 Z3061 127),Z6980,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 (R u96 Z3297 96) 127),Z7129,(R u65 Z68 65)⟩,⟨(R u15 Z760 15),(R Z4264 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1733 u36 36),Z5188,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2518 49),(R Z6543 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z262,Z3551,(R Z7265 u104 104),Z262⟩,⟨(R u116 Z1000 116),Z4660,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1989,(R (R Z5354 u86 86) u102 102),Z1989,Z1989⟩,⟨Z2700,Z6746,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z449 65),Z3742,Z7596,(R u65 Z449 65)⟩,⟨(R (R u24 Z1206 24) u32 32),(R Z4796 u86 86),(R (R u24 Z1206 24) u32 32),(R (R u24 Z1206 24) u32 32)⟩,⟨Z2153,(R Z5792 u102 102),Z2153,Z2153⟩,⟨(R u49 Z2930 49),Z6891,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4016 u102 102),Z7755,(R Z617 u108 108)⟩,⟨(R u90 Z1423 90),(R Z4957 u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2345,Z6071,Z2345,Z2345⟩,⟨(R u127 Z3151 127),Z7007,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3353,Z7168,(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4310 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1798 100),Z5214,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2537 113),Z6599,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z300,Z3595,Z7342,Z300⟩,⟨Z1064,Z4712,Z1064,Z1064⟩,⟨Z2034,(R Z5401 u86 86),Z2034,Z2034⟩,⟨(R u113 Z2745 113),Z6782,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z489,Z3791,Z7650,Z489⟩,⟨(R u90 Z1316 90),(R Z4872 u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2185 u108 108),(R Z5813 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2987 u26 26),Z6911,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z679,Z4062,(R Z7829 u104 104),Z679⟩,⟨Z1440,(R Z5027 u102 102),Z1440,Z1440⟩,⟨Z2362,Z6127,Z2362,Z2362⟩,⟨Z3197,Z7038,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3238 63),Z7080,(R u65 Z22 65)⟩,⟨Z716,(R Z4156 u102 102),Z716,Z716⟩,⟨(R u96 (R u90 Z1527 90) 96),Z5071,(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R Z2395 u102 102),Z6231,(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨(R u100 Z183 100),Z3433,Z7218,(R u100 Z183 100)⟩,⟨Z925,(R Z4478 u102 102),Z925,Z925⟩,⟨Z1917,Z5290,Z1917,Z1917⟩,⟨Z2594,Z6669,Z2594,Z2594⟩⟩,⟨⟨Z364,Z3666,Z7436,Z364⟩,⟨(R u24 Z1089 24),Z4749,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2112,(R Z5478 u102 102),Z2112,Z2112⟩,⟨(R (R Z2805 u86 86) u102 102),Z6833,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z539 79),Z3860,Z7699,(R u79 Z539 79)⟩,⟨(R u90 Z1337 90),(R Z4905 u86 86),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u44 Z2246 44),Z5858,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u90 Z3011 90),(R Z6964 u104 104),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u63 Z3265 63),Z7112,(R u1 Z40 1)⟩,⟨(R u79 Z743 79),(R Z4220 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),(R Z5161 u102 102),(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u44 Z2465 44),Z6455,(R u44 Z2465 44),(R u44 Z2465 44)⟩⟩,⟨⟨(R u65 Z226 65),Z3493,Z7244,(R u65 Z226 65)⟩,⟨(R u24 Z971 24),(R Z4616 u102 102),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1935,(R Z5315 u86 86),Z1935,Z1935⟩,⟨(R u116 Z2682 116),Z6727,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3703,Z7572,(R u1 Z415 1)⟩,⟨(R (R Z1179 u88 88) u95 95),Z4780,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u44 Z2140 44),Z5505,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2859,(R Z6867 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z593,Z3885,Z7735,Z593⟩,⟨(R Z1392 u95 95),(R Z4939 u86 86),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2318,Z6000,Z2318,Z2318⟩,⟨Z3071,Z6986,Z3071,Z3071⟩⟩⟩,⟨⟨⟨Z87,Z3317,Z7135,Z87⟩,⟨(R u15 Z767 15),(R Z4288 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1737,(R Z5195 u86 86),Z1737,Z1737⟩,⟨(R u113 Z2525 113),Z6555,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z270,Z3561,(R Z7274 u104 104),Z270⟩,⟨Z1010,Z4676,Z1010,Z1010⟩,⟨Z2002,(R (R Z5382 u86 86) u102 102),Z2002,Z2002⟩,⟨(R u49 Z2707 49),Z6752,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z459,Z3749,(R Z7605 u104 104),Z459⟩,⟨(R Z1257 u26 26),Z4809,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2167,(R Z5800 u102 102),Z2167,Z2167⟩,⟨(R u113 Z2946 113),Z6897,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z634 15),Z4032,Z7765,(R u15 Z634 15)⟩,⟨(R u96 Z1427 96),Z4962,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2350,Z6079,Z2350,Z2350⟩,⟨(R u127 Z3162 127),Z7014,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨Z141,Z3365,Z7177,Z141⟩,⟨(R u113 (R u65 Z853 65) 113),Z4322,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,Z5220,Z1817,Z1817⟩,⟨Z2541,Z6608,Z2541,Z2541⟩⟩,⟨⟨(R u15 Z315 15),Z3620,Z7354,(R u15 Z315 15)⟩,⟨(R Z1071 u86 86),Z4724,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2044,(R Z5406 u86 86),Z2044,Z2044⟩,⟨Z2767,Z6807,Z2767,Z2767⟩⟩,⟨⟨Z496,Z3813,(R Z7660 u104 104),Z496⟩,⟨(R u90 Z1320 90),Z4879,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u44 Z2191 44),Z5824,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z2991 u26 26),Z6921,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z690,(R Z4088 u102 102),Z7851,Z690⟩,⟨Z1470,Z5033,Z1470,Z1470⟩,⟨Z2366,Z6140,Z2366,Z2366⟩,⟨Z3201,Z7044,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3247 63),Z7097,(R u65 Z26 65)⟩,⟨Z720,Z4172,Z720,Z720⟩,⟨(R u90 Z1533 90),(R Z5082 u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2399 u102 102),Z6280,(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨(R u100 Z187 100),Z3452,Z7225,(R u100 Z187 100)⟩,⟨Z948,Z4498,Z948,Z948⟩,⟨(R Z1922 u102 102),Z5295,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6699,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u24 Z372 24),Z3682,(R Z7446 u104 104),(R u24 Z372 24)⟩,⟨Z1093,Z4753,Z1093,Z1093⟩,⟨Z2119,Z5484,Z2119,Z2119⟩,⟨(R u63 Z2824 63),Z6840,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z550 79),Z3868,Z7710,(R u79 Z550 79)⟩,⟨Z1341,Z4918,Z1341,Z1341⟩,⟨(R u44 Z2254 44),Z5864,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3036 63),Z6970,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u63 Z3270 63),Z7118,(R u1 Z44 1)⟩,⟨(R u79 Z748 79),Z4238,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5168,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2503 u108 108),Z6495,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u65 Z237 65),Z3500,(R Z7250 u104 104),(R u65 Z237 65)⟩,⟨(R u24 Z976 24),Z4634,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1939,(R Z5324 u86 86),Z1939,Z1939⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6733,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩⟩,⟨⟨(R u1 Z426 1),Z3726,Z7586,(R u1 Z426 1)⟩,⟨(R u24 Z1186 24),(R Z4784 u86 86),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2145,Z5628,Z2145,Z2145⟩,⟨(R u24 Z2875 24),Z6879,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z603,Z3980,(R Z7741 u104 104),Z603⟩,⟨Z1403,(R Z4945 u86 86),Z1403,Z1403⟩,⟨Z2328,Z6015,Z2328,Z2328⟩,⟨(R u116 Z3106 116),Z6993,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3323,(R Z7145 u104 104),(R u1 Z100 1)⟩,⟨(R u79 Z788 79),(R Z4300 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1783,(R Z5201 u86 86),Z1783,Z1783⟩,⟨(R u113 Z2529 113),Z6571,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z275,Z3579,Z7288,Z275⟩,⟨(R Z1017 u88 88),Z4688,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2022,(R (R Z5388 u86 86) u102 102),Z2022,Z2022⟩,⟨(R u113 Z2727 113),Z6762,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3760,(R Z7617 u104 104),(R Z480 u26 26)⟩,⟨(R u90 Z1264 90),Z4834,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2171,(R Z5805 u102 102),Z2171,Z2171⟩,⟨(R u113 Z2955 113),Z6902,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z648 79),Z4044,Z7783,(R u79 Z648 79)⟩,⟨(R u96 (R u90 Z1432 90) 96),Z4983,(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨Z2354,Z6095,Z2354,Z2354⟩,⟨(R u127 Z3166 127),(R Z7020 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3378,Z7186,(R Z163 u36 36)⟩,⟨Z876,Z4354,Z876,Z876⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5254,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u49 Z2549 49),Z6624,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3637,Z7360,(R u79 Z331 79)⟩,⟨(R u24 Z1077 24),Z4733,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2051 u36 36),(R Z5413 u86 86),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2775,Z6812,Z2775,Z2775⟩⟩,⟨⟨Z500,Z3823,(R Z7671 u104 104),Z500⟩,⟨(R u90 Z1325 90),Z4886,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u44 Z2198 44),Z5832,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2997,Z6934,Z2997,Z2997⟩⟩,⟨⟨Z694,Z4100,Z694,Z694⟩,⟨Z1482,Z5042,Z1482,Z1482⟩,⟨Z2370,Z6156,Z2370,Z2370⟩,⟨Z3215,Z7052,Z3215,Z3215⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33404 ok33404)
