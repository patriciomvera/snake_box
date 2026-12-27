import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s30635 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12483584058) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 666607518017028104) (lf 1368227) (lf 1368227)) (node (lf 14094467220) (lf 8560181037701221892104) (lf 14094467220) (lf 14094467220)) (node (lf 16846315739) (lf 8707709980683172020280) (lf 16846315739) (lf 16846315739))) (node (node (lf 13490004101) (lf 7895909108658213191704) (lf 13490004101) (lf 13490004101)) (node (lf 64324987412501) (lf 105013293285396) (lf 64324987412501) (lf 64324987412501)) (node (lf 140752589668512) (lf 846753701665669132) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304157634784) (lf 8707908141265799938108) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 86321931657363) (lf 136349911810076) (lf 86321931657363) (lf 86321931657363)) (node (lf 516143) (lf 105015977672764) (lf 516143) (lf 516143)) (node (lf 16712016101) (lf 891794096254402580) (lf 16712016101) (lf 16712016101)) (node (lf 3506485) (lf 1099008059235991640) (lf 3506485) (lf 3506485))) (node (node (lf 33537050976269) (lf 138550679928886) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663051) (lf 129757338239068) (lf 1663051) (lf 1663051)) (node (lf 66528306044981) (lf 108864805060676) (lf 66528306044981) (lf 66528306044981)) (lf 3178857))) (node (node (node (lf 1597575) (lf 16644333688) (lf 1597575) (lf 1597575)) (node (lf 1515657) (lf 105012488011784) (lf 1515657) (lf 1515657)) (node (lf 66526963769431) (lf 8707908112678497615880) (lf 66526963769431) (lf 66526963769431)) (node (lf 114852675792889672121417788) (lf 909828285973217336) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13624369291) (lf 83570400329752) (lf 13624369291) (lf 13624369291)) (node (lf 135802102669479) (lf 12819333180) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892547) (lf 8707754992490189996044) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 1044942872669519940) (lf 3211529) (lf 3211529))) (node (node (lf 14429659287) (lf 426030) (lf 14429659287) (lf 14429659287)) (node (lf 1026930679425286276) (lf 108858027245638) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846250187) (lf 11140825126) (lf 16846250187) (lf 16846250187)) (lf 3342661)) (node (node (lf 103914386137229) (lf 138551887888456) (lf 103914386137229) (lf 103914386137229)) (node (lf 6241738765) (lf 630578720528236552) (lf 6241738765) (lf 6241738765)) (node (lf 7986896951) (lf 13556711498) (lf 7986896951) (lf 7986896951)) (lf 3277173))) (node (node (node (lf 10000375941) (lf 10469212176) (lf 10000375941) (lf 10000375941)) (node (lf 1941675) (lf 114358605307916) (lf 1941675) (lf 1941675)) (node (lf 1126021967331868874) (lf 107761535320076) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1056891) (lf 8707908139066776682552) (lf 1056891) (lf 1056891))) (node (node (lf 5301985295) (lf 8265069170114444247064) (lf 5301985295) (lf 5301985295)) (node (lf 136901614297241) (lf 778332) (lf 136901614297241) (lf 136901614297241)) (node (lf 16443580645) (lf 1044912086343942156) (lf 16443580645) (lf 16443580645)) (node (lf 3424537) (lf 1062958370959097926) (lf 3424537) (lf 3424537))) (node (node (lf 84628054252196339615170568) (lf 1117010363385823278) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 7896134315035445444742) (lf 1099000918181838922) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584210991) (lf 101167015591986) (lf 7584210991) (lf 7584210991)) (lf 3408207)) (node (node (lf 516111) (lf 8265069196502723313736) (lf 516111) (lf 516111)) (node (lf 114912858300559) (lf 115457848393736) (lf 114912858300559) (lf 114912858300559)) (node (lf 70926621122665) (lf 15570108504) (lf 70926621122665) (lf 70926621122665)) (lf 3359103))) (node (node (node (lf 13355901063) (lf 14362001424) (lf 13355901063) (lf 13355901063)) (node (lf 92487031301390908245950482) (lf 12819005460) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 794719) (lf 6936777489418304241676) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 8560199080687033729084) (lf 2056383) (lf 2056383))) (node (node (lf 12013707411) (lf 900805692213280796) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 1062972119015325738) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040911015) (lf 13959856148) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 127557308317784) (lf 3211559) (lf 3211559))) (node (node (lf 1946378259) (lf 113257214492724) (lf 1946378259) (lf 1946378259)) (node (lf 12101532535098123534344) (lf 1062972121699680338) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 8255332435) (lf 115461069619256) (lf 8255332435) (lf 8255332435)) (lf 3359067)) (node (node (lf 8191210140627507527822) (lf 9150566962934502342742) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12470404365078690807826) (lf 7231970428395444469768) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 141303956185273) (lf 8707755006783841157158) (lf 141303956185273) (lf 141303956185273)) (lf 900803493190197272)))) (node (node (node (node (lf 548869) (lf 13422362691) (lf 548869) (lf 548869)) (node (lf 56628540203047) (lf 828737104602660872) (lf 56628540203047) (lf 56628540203047)) (node (lf 1761367) (lf 8707773004689676255240) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 936856486981173304) (lf 16846119099) (lf 16846119099))) (node (node (lf 1812045835) (lf 83566373748760) (lf 1812045835) (lf 1812045835)) (node (lf 64325524299797) (lf 122605479362580) (lf 64325524299797) (lf 64325524299797)) (node (lf 942181) (lf 7305793435686459179020) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 891820484533469252) (lf 3219847) (lf 3219847))) (node (node (lf 10537345173) (lf 8043681221830785957916) (lf 10537345173) (lf 10537345173)) (node (lf 581699) (lf 1004413780731969604) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 114359142154260) (lf 1925227) (lf 1925227)) (lf 3326265)) (node (node (lf 85835946946058649289785356) (lf 117660227125306) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 120410416439435) (lf 1099005865245966440) (lf 120410416439435) (lf 120410416439435)) (node (lf 13724936103172250566708) (lf 13154091076) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3342697))) (node (node (node (lf 1335443) (lf 1008916278633300040) (lf 1335443) (lf 1335443)) (node (lf 127555698213000) (lf 1044909887320743944) (lf 127555698213000) (lf 127555698213000)) (node (lf 66526426882073) (lf 6124985642184786214924) (lf 66526426882073) (lf 66526426882073)) (node (lf 139105067245757) (lf 114361558073400) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15944059559947) (lf 109961363914776) (lf 15944059559947) (lf 15944059559947)) (node (lf 9076653869361651925158) (lf 13289119814) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925283) (lf 909804096717406220) (lf 1925283) (lf 1925283)) (node (lf 3178765) (lf 8707908145663846449220) (lf 3178765) (lf 3178765))) (node (node (lf 14429642887) (lf 12214255662) (lf 14429642887) (lf 14429642887)) (node (lf 98531217785703672605851654) (lf 1062972120894373958) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 97867943788586) (lf 1941613) (lf 1941613)) (lf 3260743)) (node (node (lf 846764701413228684) (lf 123159664394326) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 7315431437) (lf 81372987424776) (lf 7315431437) (lf 7315431437)) (node (lf 16712130791) (lf 134153975529546) (lf 16712130791) (lf 16712130791)) (lf 3449251))) (node (node (node (lf 1105927) (lf 102258474123280) (lf 1105927) (lf 1105927)) (node (lf 15906349197) (lf 105012756414476) (lf 15906349197) (lf 15906349197)) (node (lf 9224371956382669815962) (lf 115458116829196) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 882808887232200764) (lf 1007735) (lf 1007735))) (node (node (lf 10035172900632860393480) (lf 9150548914451132366872) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33539064487979) (lf 15571083368) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443547845) (lf 1062926485121892364) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 1062963874825601098) (lf 3391773) (lf 3391773))) (node (node (lf 101715094462613) (lf 13422362676) (lf 101715094462613) (lf 101715094462613)) (node (lf 1646665) (lf 13959422044) (lf 1646665) (lf 1646665)) (node (lf 131407344877774) (lf 111062620389426) (lf 131407344877774) (lf 131407344877774)) (lf 3162451)) (node (node (lf 1319063) (lf 9298122893429356281928) (lf 1319063) (lf 1319063)) (node (lf 8781650092566125297862) (lf 129751499767816) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66527500640313) (lf 15838576732) (lf 66527500640313) (lf 66527500640313)) (lf 3473791))) (node (node (node (lf 13745036271623) (lf 16643981328) (lf 13745036271623) (lf 13745036271623)) (node (lf 133602945163411) (lf 801722103908155412) (lf 133602945163411) (lf 133602945163411)) (node (lf 1843423) (lf 7231952416195958210572) (lf 1843423) (lf 1843423)) (node (lf 1958079) (lf 114361826508860) (lf 1958079) (lf 1958079))) (node (node (lf 12013756563) (lf 981870486713958428) (lf 12013756563) (lf 12013756563)) (node (lf 1548349) (lf 1044940128856637490) (lf 1548349) (lf 1548349)) (node (lf 9076870068535266164902) (lf 127553281785876) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162411) (lf 129756331606108) (lf 3162411) (lf 3162411))) (node (node (lf 10537361555) (lf 1008926169741606964) (lf 10537361555) (lf 10537361555)) (node (lf 128107132035271) (lf 14966030424) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443662547) (lf 129754720993336) (lf 16443662547) (lf 16443662547)) (lf 3318163)) (node (node (lf 6509830173) (lf 1117010363386036310) (lf 6509830173) (lf 6509830173)) (node (lf 16309215443) (lf 846751502910849032) (lf 16309215443) (lf 16309215443)) (node (lf 1121531563521933496) (lf 114360618549290) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 1116982327987077144)))) (node (node (node (node (lf 1106053) (lf 14362632278) (lf 1106053) (lf 1106053)) (node (lf 12282290311) (lf 909801897895477256) (lf 12282290311) (lf 12282290311)) (node (lf 135804116164807) (lf 1098992667415445512) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926889558125) (lf 8707746009480191049784) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5033517067) (lf 1008889885857529880) (lf 5033517067) (lf 5033517067)) (node (lf 31339772796967) (lf 1062972117538930708) (lf 31339772796967) (lf 31339772796967)) (node (lf 106994141370981130044981282) (lf 882782498953134092) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 909834882774548548) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 8043744272225569259548) (lf 1237015) (lf 1237015)) (node (lf 1630403) (lf 122608700588100) (lf 1630403) (lf 1630403)) (node (lf 7449960491) (lf 93469628776486) (lf 7449960491) (lf 7449960491)) (lf 3506491)) (node (node (lf 85837127663780156267462668) (lf 138550948364346) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 981897982089117834) (lf 76974940848136) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16980582645) (lf 13960265798) (lf 16980582645) (lf 16980582645)) (lf 3408241))) (node (node (node (lf 1409359877) (lf 1117010366271782998) (lf 1409359877) (lf 1409359877)) (node (lf 10994736881380117200906) (lf 666609717040283660) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 66526426767385) (lf 936830095748923404) (lf 66526426767385) (lf 66526426767385)) (node (lf 141304224653501) (lf 945857082992246840) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10537246859) (lf 123155503644696) (lf 10537246859) (lf 10537246859)) (node (lf 1515577) (lf 1704127) (lf 1515577) (lf 1515577)) (node (lf 1876069) (lf 114358605283340) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 114362497597510) (lf 3457297) (lf 3457297))) (node (node (lf 13745439023113) (lf 14362001454) (lf 13745439023113) (lf 13745439023113)) (node (lf 127007486189767) (lf 1004418179181199434) (lf 127007486189767) (lf 127007486189767)) (node (lf 8389533805) (lf 108863060230186) (lf 8389533805) (lf 8389533805)) (lf 3457353)) (node (node (lf 270359) (lf 136354072559706) (lf 270359) (lf 270359)) (node (lf 1495254454881517580) (lf 91268592222216) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 16577880247) (lf 15570960488) (lf 16577880247) (lf 16577880247)) (lf 3187075))) (node (node (node (lf 4765048839) (lf 117653515960336) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 76972190040076) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8389369947) (lf 129751768203276) (lf 8389369947) (lf 8389369947)) (node (lf 115457138689183988937637950) (lf 936857586761252924) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1224996691971768328) (lf 9298140881439586730008) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 67623924883483) (lf 16376127604) (lf 67623924883483) (lf 67623924883483)) (node (lf 7047274567) (lf 91269397528596) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 1044946171204403274) (lf 3522845) (lf 3522845))) (node (node (lf 101715631349897) (lf 15033172020) (lf 101715631349897) (lf 101715631349897)) (node (lf 57730333745223) (lf 129757339058284) (lf 57730333745223) (lf 57730333745223)) (node (lf 1657386792662171752) (lf 127555295051826) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3293523)) (node (node (lf 1269911) (lf 1008916275210747976) (lf 1269911) (lf 1269911)) (node (lf 123709085573321) (lf 8707610875103090622472) (lf 123709085573321) (lf 123709085573321)) (node (lf 113643491687329514818043960) (lf 134156257230956) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 1335312))) (node (node (node (lf 79791760533807327459983364) (lf 981902372551442448) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1089971177395601554) (lf 891817739512496148) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1843297) (lf 7748461250260765179916) (lf 1843297) (lf 1843297)) (node (lf 8658067569) (lf 945859282015502396) (lf 8658067569) (lf 8658067569))) (node (node (lf 1220629) (lf 100066027552796) (lf 1220629) (lf 1220629)) (node (lf 68723570810909) (lf 114362028589112) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528037642313) (lf 8707664924895688933396) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326251) (lf 1099008065410072684) (lf 3326251) (lf 3326251))) (node (node (lf 12550627475) (lf 1135030259721961524) (lf 12550627475) (lf 12550627475)) (node (lf 114912455598217) (lf 129755190755416) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846315731) (lf 111063291478076) (lf 16846315731) (lf 16846315731)) (lf 3473761)) (node (node (lf 10805813401) (lf 9298167939321234718810) (lf 10805813401) (lf 10805813401)) (node (lf 16309182611) (lf 936856483759947784) (lf 16309182611) (lf 16309182611)) (node (lf 8389615731) (lf 846774592655032370) (lf 8389615731) (lf 8389615731)) (lf 1335342)))) (node (node (node (node (lf 1597573) (lf 15033720928) (lf 1597573) (lf 1597573)) (node (lf 1368201) (lf 945860934235734024) (lf 1368201) (lf 1368201)) (node (lf 999917328870719638) (lf 1044909887320686600) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68726792364093) (lf 8560181064089500958776) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13624254603) (lf 900803493190074392) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407855638) (lf 14966669354) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876163) (lf 7748524300655548481548) (lf 1876163) (lf 1876163)) (node (lf 3482023) (lf 114362363379780) (lf 3482023) (lf 3482023))) (node (node (lf 5838921751) (lf 9150566931048665137180) (lf 5838921751) (lf 5838921751)) (node (lf 11953940559313576148996) (lf 1004413780866187334) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906726091) (lf 108862791794726) (lf 15906726091) (lf 15906726091)) (lf 3178821)) (node (node (lf 103914386186381) (lf 119860189937736) (lf 103914386186381) (lf 103914386186381)) (node (lf 6241738821) (lf 7231754255613330292744) (lf 6241738821) (lf 6241738821)) (node (lf 2023543) (lf 129755660517446) (lf 2023543) (lf 2023543)) (lf 3506545))) (node (node (node (lf 4630683653) (lf 900803493189845008) (lf 4630683653) (lf 4630683653)) (node (lf 129205167022219) (lf 1004410478438940684) (lf 129205167022219) (lf 129205167022219)) (node (lf 12691900407449987383320) (lf 91268860657676) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1153060609606975676) (lf 1062950674377670712) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1140973579) (lf 7896107267041817853976) (lf 1140973579) (lf 1140973579)) (node (lf 66524279119897) (lf 14093639762) (lf 66524279119897) (lf 66524279119897)) (node (lf 7852630117) (lf 945832893468000268) (lf 7852630117) (lf 7852630117)) (node (lf 3195157) (lf 108857825886278) (lf 3195157) (lf 3195157))) (node (node (lf 48932092846101) (lf 16643981358) (lf 48932092846101) (lf 48932092846101)) (node (lf 127007083520135) (lf 122609103241290) (lf 127007083520135) (lf 127007083520135)) (node (lf 138554371817700) (lf 11409260586) (lf 138554371817700) (lf 138554371817700)) (lf 3375437)) (node (node (lf 221199) (lf 138553498501216) (lf 221199) (lf 221199)) (node (lf 12322920488879339945998) (lf 107761266884616) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9150697582724241866934) (lf 14093615186) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3441021))) (node (node (node (lf 13355786375) (lf 12214255632) (lf 13355786375) (lf 13355786375)) (node (lf 30240126951443) (lf 1062926485121916940) (lf 30240126951443) (lf 30240126951443)) (node (lf 6510321693) (lf 936839991353720844) (lf 6510321693) (lf 6510321693)) (node (lf 2105567) (lf 8707755018878469062716) (lf 2105567) (lf 2105567))) (node (node (lf 5570207763) (lf 1116976278525575192) (lf 5570207763) (lf 5570207763)) (node (lf 102816351084699) (lf 122606687322150) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577798375) (lf 103364025614356) (lf 16577798375) (lf 16577798375)) (node (lf 3473695) (lf 8707908148962381332554) (lf 3473695) (lf 3473695))) (node (node (lf 828746454143238280) (lf 927851479636181044) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 48933166948361) (lf 115455097012306) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990771) (lf 107764488110136) (lf 1990771) (lf 1990771)) (lf 3539287)) (node (node (lf 1237135) (lf 8043744299713359953998) (lf 1237135) (lf 1237135)) (node (lf 15034097864) (lf 936849886690082824) (lf 15034097864) (lf 15034097864)) (node (lf 136905775554745) (lf 936852087726637094) (lf 136905775554745) (lf 136905775554745)) (lf 10200834072))) (node (node (node (lf 110511187370119) (lf 1117015860944044048) (lf 110511187370119) (lf 110511187370119)) (node (lf 31339638579221) (lf 114362028294164) (lf 31339638579221) (lf 31339638579221)) (node (lf 12987084341976450662432) (lf 8707691942095406694412) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8657969249) (lf 1098981670956761148) (lf 8657969249) (lf 8657969249))) (node (node (lf 10182836931263069331474) (lf 117658213859356) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 16980091037) (lf 1044936275599810616) (lf 16980091037) (lf 16980091037)) (node (lf 136904835915977) (lf 8707691946493453205524) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506479) (lf 129749620588632) (lf 3506479) (lf 3506479))) (node (node (lf 14698373275) (lf 119858981978166) (lf 14698373275) (lf 14698373275)) (node (lf 936859236700815496) (lf 127556167467100) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2007157) (lf 12617220156) (lf 2007157) (lf 2007157)) (lf 3162467)) (node (node (lf 1335331) (lf 1135043453861691504) (lf 1335331) (lf 1335331)) (node (lf 14161584277) (lf 8707745983091911983112) (lf 14161584277) (lf 14161584277)) (node (lf 16980599027) (lf 7453331383668640809016) (lf 16980599027) (lf 16980599027)) (lf 426019))))) (node (node (node (node (node (lf 90117) (lf 13087752250) (lf 90117) (lf 90117)) (node (lf 1400995) (lf 12818907144) (lf 1400995) (lf 1400995)) (node (lf 16376283284) (lf 8707754990291166740488) (lf 16376283284) (lf 16376283284)) (node (lf 16846315707) (lf 9002857885863061717048) (lf 16846315707) (lf 16846315707))) (node (node (lf 13490135177) (lf 8264843990133075312664) (lf 13490135177) (lf 13490135177)) (node (lf 33538930286613) (lf 81370236518420) (lf 33538930286613) (lf 33538930286613)) (node (lf 1153045214564843680) (lf 846753701934104588) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3162371) (lf 9003056046445689634876) (lf 3162371) (lf 3162371))) (node (node (lf 10268876947) (lf 138548935098396) (lf 10268876947) (lf 10268876947)) (node (lf 1564859) (lf 1062952873400983612) (lf 1564859) (lf 1564859)) (node (lf 15638241481) (lf 909808494763917332) (lf 15638241481) (lf 15638241481)) (node (lf 3359031) (lf 1062977062656868444) (lf 3359031) (lf 3359031))) (node (node (lf 51129237020685) (lf 9150485880549023481910) (lf 51129237020685) (lf 51129237020685)) (node (lf 6107553867) (lf 134155384815708) (lf 6107553867) (lf 6107553867)) (node (lf 13724936103172250681444) (lf 111063828348996) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3211625))) (node (node (node (lf 1204363) (lf 16644595832) (lf 1204363) (lf 1204363)) (node (lf 1908921) (lf 74773166784520) (lf 1908921) (lf 1908921)) (node (lf 53332287348761) (lf 9003056017858387312648) (lf 53332287348761) (lf 53332287348761)) (node (lf 114852565098911132447113276) (lf 8707773031077955321912) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 13624500363) (lf 1134990677303001112) (lf 13624500363) (lf 13624500363)) (node (lf 100617327796375) (lf 13154902084) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892515) (lf 936859782563315724) (lf 1892515) (lf 1892515)) (node (lf 3260681) (lf 1062957271447437380) (lf 3260681) (lf 3260681))) (node (node (lf 12282159251) (lf 109955995041838) (lf 12282159251) (lf 12282159251)) (node (lf 1630279) (lf 122608834805830) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 127554489745446) (lf 16846250155) (lf 16846250155)) (lf 3162439)) (node (node (lf 6936696433977169445004) (lf 136353267253326) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7315480589) (lf 630578720796672008) (lf 7315480589) (lf 7315480589)) (node (lf 7986798679) (lf 13556744266) (lf 7986798679) (lf 7986798679)) (lf 3309941))) (node (node (node (lf 13221601413) (lf 1134992876326060048) (lf 13221601413) (lf 13221601413)) (node (lf 1548429) (lf 122609506287628) (lf 1548429) (lf 1548429)) (node (lf 999919527894007962) (lf 108861046964236) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1056887) (lf 7305793462074738245692) (lf 1056887) (lf 1056887))) (node (node (lf 13892706443) (lf 8043744270026546003992) (lf 13892706443) (lf 13892706443)) (node (lf 16711622809) (lf 1826908) (lf 16711622809) (lf 16711622809)) (node (lf 15638241477) (lf 1062926485121859596) (lf 15638241477) (lf 15638241477)) (node (lf 3490073) (lf 8707908146763358076998) (lf 3490073) (lf 3490073))) (node (node (lf 84628054252200188107210760) (lf 1117015860944044078) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8486430125394151096454) (lf 115462680338514) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449731119) (lf 103366038880306) (lf 7449731119) (lf 7449731119)) (lf 3457359)) (node (node (lf 778255) (lf 8043744296414825070664) (lf 778255) (lf 778255)) (node (lf 131405666967751) (lf 9127526408) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528306077785) (lf 15838576728) (lf 66528306077785) (lf 66528306077785)) (lf 3383707))) (node (node (node (lf 13356032135) (lf 14630469648) (lf 13356032135) (lf 13356032135)) (node (lf 92487031319405306755432466) (lf 9932890132) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 778331) (lf 7305712370893166362636) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 8707773033276978577468) (lf 2023663) (lf 2023663))) (node (node (lf 14161191059) (lf 10469408796) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 1098983323848310826) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16577781959) (lf 115458653700116) (lf 16577781959) (lf 16577781959)) (node (lf 3227943) (lf 129756331606104) (lf 3227943) (lf 3227943))) (node (node (lf 3959660571) (lf 1008923970718318644) (lf 3959660571) (lf 3959660571)) (node (lf 114912455614661) (lf 1098993770618060882) (lf 114912455614661) (lf 114912455614661)) (node (lf 7718199347) (lf 12348751928) (lf 7718199347) (lf 7718199347)) (lf 3391835)) (node (node (lf 1318945) (lf 1008923971792142422) (lf 1318945) (lf 1318945)) (node (lf 12470512451469747699730) (lf 7305757404690416893960) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1153058410315284712) (lf 114360350113830) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 963859940656201752)))) (node (node (node (node (lf 155655) (lf 13423370312) (lf 155655) (lf 155655)) (node (lf 10846928735012479320070) (lf 882780300131205128) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48934106587207) (lf 114358336815112) (lf 48934106587207) (lf 48934106587207)) (node (lf 9298289549712696230074) (lf 882806687940509752) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 2885787659) (lf 10200924184) (lf 2885787659) (lf 2885787659)) (node (lf 11363464596172608782356) (lf 1044940126843371540) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 876647) (lf 7453367388276404027404) (lf 876647) (lf 876647)) (node (lf 3252619) (lf 8560181070686570725444) (lf 3252619) (lf 3252619))) (node (node (lf 10268876933) (lf 8265042150715703230492) (lf 10268876933) (lf 10268876933)) (node (lf 614467) (lf 114362363404356) (lf 614467) (lf 614467)) (node (lf 8255283307) (lf 945837291782946836) (lf 8255283307) (lf 8255283307)) (lf 3359035)) (node (node (lf 85837127537679366701088780) (lf 123157785346106) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 129206509461643) (lf 1099008064269221996) (lf 129206509461643) (lf 129206509461643)) (node (lf 139104933028083) (lf 127556503011396) (lf 139104933028083) (lf 139104933028083)) (lf 3178861))) (node (node (node (lf 7158066364012550996100) (lf 1117002666804314147) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1062924286098661384) (lf 1400875) (lf 1400875)) (node (lf 66526963769417) (lf 6567707499954620760076) (lf 66526963769417) (lf 66526963769417)) (node (lf 139105067180221) (lf 1044949475108126776) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1946263563) (lf 113259898847256) (lf 1946263563) (lf 1946263563)) (node (lf 9076653869361651925142) (lf 13288333382) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990851) (lf 8707773006888699510796) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 909835982554611782) (lf 3375377) (lf 3375377))) (node (node (lf 14429905047) (lf 12482723886) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821732469624815622) (lf 114362766843978) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727060930667) (lf 101166478721066) (lf 68727060930667) (lf 68727060930667)) (lf 3293511)) (node (node (lf 846763051944411276) (lf 136353804124246) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7315628045) (lf 6936642379230459625480) (lf 7315628045) (lf 7315628045)) (node (lf 16712130775) (lf 14094565458) (lf 16712130775) (lf 16712130775)) (lf 3473785))) (node (node (node (lf 1543577607) (lf 426000) (lf 1543577607) (lf 1543577607)) (node (lf 129754989936780) (lf 76972190007308) (lf 129754989936780) (lf 129754989936780)) (node (lf 6510321755) (lf 9395961868) (lf 6510321755) (lf 6510321755)) (node (lf 1007727) (lf 8560172059089269456956) (lf 1007727) (lf 1007727))) (node (node (lf 1224988445433233416) (lf 9298122867041077215256) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 33539064422427) (lf 15839256684) (lf 33539064422427) (lf 33539064422427)) (node (lf 1099008067021611204) (lf 1098955282677727244) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3440925) (lf 945866978596896842) (lf 3440925) (lf 3440925))) (node (node (lf 88520954912905) (lf 13825065012) (lf 88520954912905) (lf 88520954912905)) (node (lf 48933166964805) (lf 127557309030504) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856946281) (lf 13960101938) (lf 62129856946281) (lf 62129856946281)) (lf 3195219)) (node (node (lf 1319055) (lf 8265123239698251857992) (lf 1319055) (lf 1319055)) (node (lf 8781650092566125297806) (lf 134149546344456) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 113643749955258445950943320) (lf 16375513180) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 3506559))) (node (node (node (lf 13745036271621) (lf 16912449552) (lf 13745036271621) (lf 13745036271621)) (node (lf 133603213598867) (lf 860288693830090772) (lf 133603213598867) (lf 133603213598867)) (node (lf 1827035) (lf 7305739392490930634764) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 1044949475376562236) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161240211) (lf 1008892084880834588) (lf 14161240211) (lf 14161240211)) (node (lf 33539064504349) (lf 1062972119552196658) (lf 33539064504349) (lf 33539064504349)) (node (lf 1908841) (lf 129752305074196) (lf 1908841) (lf 1908841)) (node (lf 3195179) (lf 134154378182748) (lf 3195179) (lf 3195179))) (node (node (lf 10537361547) (lf 119854284357684) (lf 10537361547) (lf 10537361547)) (node (lf 114912455614601) (lf 127556167467096) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443662515) (lf 134152767569976) (lf 16443662515) (lf 16443662515)) (lf 3375457)) (node (node (lf 2214797329) (lf 9298276023513268551766) (lf 2214797329) (lf 2214797329)) (node (lf 14430134419) (lf 8560136001704948105224) (lf 14430134419) (lf 14430134419)) (node (lf 1153058410315186360) (lf 8707691962986127622194) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 10940022812)))) (node (node (node (node (lf 1138821) (lf 14362894422) (lf 1138821) (lf 1138821)) (node (lf 15503646887) (lf 1004413776705437704) (lf 15503646887) (lf 15503646887)) (node (lf 118211661586583) (lf 945830694713180168) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366109) (lf 936857586492817464) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9597722763) (lf 1116976278525034520) (lf 9597722763) (lf 9597722763)) (node (lf 65424767508519) (lf 1098983322371915796) (lf 65424767508519) (lf 65424767508519)) (node (lf 1892581) (lf 8560172032700990390284) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 909834883042984004) (lf 3326211) (lf 3326211))) (node (node (lf 3691192343) (lf 8265105201110486532124) (lf 3691192343) (lf 3691192343)) (node (lf 1663171) (lf 1044942872669577284) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 101166210285606) (lf 7181262891) (lf 7181262891)) (lf 3522875)) (node (node (lf 85837127663781805736230924) (lf 9150485882748046737466) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1053955576127045770) (lf 6124949611188743929864) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712114405) (lf 13288276038) (lf 16712114405) (lf 16712114405)) (lf 3441009))) (node (node (node (lf 4630585349) (lf 1117015863829921888) (lf 4630585349) (lf 4630585349)) (node (lf 12550758539) (lf 1004384090159480844) (lf 12550758539) (lf 12550758539)) (node (lf 12691900407449987498056) (lf 7748299120674179547148) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 139104664527037) (lf 8707809059874974351416) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10537246853) (lf 10201464856) (lf 10537246853) (lf 10537246853)) (node (lf 31339772813337) (lf 1704031) (lf 31339772813337) (lf 31339772813337)) (node (lf 7315726437) (lf 1044949472155336716) (lf 7315726437) (lf 7315726437)) (node (lf 3490065) (lf 1044949476047650886) (lf 3490065) (lf 3490065))) (node (node (lf 18143619751945) (lf 14630469678) (lf 18143619751945) (lf 18143619751945)) (node (lf 113812943986823) (lf 111063492919370) (lf 113812943986823) (lf 113812943986823)) (node (lf 13429788193594314408036) (lf 111062083518506) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162443)) (node (node (lf 270351) (lf 138553095848026) (lf 270351) (lf 270351)) (node (lf 1495254456089526284) (lf 97865662087176) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16577781975) (lf 15839395948) (lf 16577781975) (lf 16577781975)) (lf 3219847))) (node (node (node (lf 9597689991) (lf 119852807651344) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943849737030778894) (lf 1044940126306500620) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6241869853) (lf 134149814779916) (lf 6241869853) (lf 6241869853)) (node (lf 2105595) (lf 891816086218522684) (lf 2105595) (lf 2105595))) (node (node (lf 1204243) (lf 1008889886931681304) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 16375513183) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047274535) (lf 93468420816916) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 1062960569982320714) (lf 3359007) (lf 3359007))) (node (node (lf 6789122479188201341064) (lf 917556) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 48933166964745) (lf 115461539430482) (lf 48933166964745) (lf 48933166964745)) (node (lf 1657395039200723052) (lf 129754318340146) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3342675)) (node (node (lf 1269903) (lf 9150593976835685220424) (lf 1269903) (lf 1269903)) (node (lf 14027440328) (lf 6936804508817045258248) (lf 14027440328) (lf 14027440328)) (node (lf 113643749955258445145505848) (lf 936849888703348774) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1597456))) (node (node (node (lf 9740205138888510980100) (lf 1008923970718318608) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1089973376418857106) (lf 891794096455729172) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332555800609) (lf 828739303156154380) (lf 53332555800609) (lf 53332555800609)) (node (lf 8658067553) (lf 103360267747388) (lf 8658067553) (lf 8658067553))) (node (node (lf 29139004465171) (lf 102265050841116) (lf 29139004465171) (lf 29139004465171)) (node (lf 12685107357) (lf 945860937456959544) (lf 12685107357) (lf 12685107357)) (node (lf 108807751488355205487820872) (lf 6936804515414115024916) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359023) (lf 1044950569250947154) (lf 3359023) (lf 3359023))) (node (node (lf 14698111123) (lf 109963377180726) (lf 14698111123) (lf 14698111123)) (node (lf 128106595131529) (lf 129749620613208) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846315699) (lf 13960183868) (lf 16846315699) (lf 16846315699)) (lf 3490145)) (node (node (lf 15100813469) (lf 9298276025712291807322) (lf 15100813469) (lf 15100813469)) (node (lf 133605361344659) (lf 882780299661443080) (lf 133605361344659) (lf 133605361344659)) (node (lf 8389615707) (lf 8707709977384637136946) (lf 8389615707) (lf 8389615707)) (lf 548910)))) (node (node (node (node (lf 1138823) (lf 15033983072) (lf 1138823) (lf 1138823)) (node (lf 1908903) (lf 945830694914506760) (lf 1908903) (lf 1908903)) (node (lf 1108007568553951382) (lf 1062924286098604040) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672658419804) (lf 8707755016679445807160) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 11476787339) (lf 963853888912785432) (lf 11476787339) (lf 11476787339)) (node (lf 101717107957927) (lf 12819251250) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876131) (lf 891789697939456012) (lf 1876131) (lf 1876131)) (node (lf 3547567) (lf 1044949475913433156) (lf 3547567) (lf 3547567))) (node (node (lf 10268893331) (lf 9298140883638609985564) (lf 10268893331) (lf 10268893331)) (node (lf 15369576645) (lf 114362497622086) (lf 15369576645) (lf 15369576645)) (node (lf 15906726059) (lf 13960003622) (lf 15906726059) (lf 15906726059)) (lf 3195205)) (node (node (lf 88521223348365) (lf 123158724870216) (lf 88521223348365) (lf 88521223348365)) (node (lf 7315480645) (lf 7305541231908302716936) (lf 7315480645) (lf 7315480645)) (node (lf 8121147507) (lf 134153707094086) (lf 8121147507) (lf 8121147507)) (lf 3539313))) (node (node (node (lf 9463472261) (lf 963853888912556048) (lf 9463472261) (lf 9463472261)) (node (lf 1053944578863022218) (lf 891789698409218060) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51133398278219) (lf 97865930522636) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606910140) (lf 1044936275599786040) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1140973575) (lf 8265042148516679974936) (lf 1140973575) (lf 1140973575)) (node (lf 1405189058262908952) (lf 1564760) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 7315693637) (lf 945832893736435724) (lf 7315693637) (lf 7315693637)) (node (lf 3277077) (lf 1044943972181147718) (lf 3277077) (lf 3277077))) (node (node (lf 48932092846089) (lf 16912449582) (lf 48932092846089) (lf 48932092846089)) (node (lf 127008023109831) (lf 1044946171204460618) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 127554758180906) (lf 1957999) (lf 1957999)) (lf 3391821)) (node (node (lf 778267) (lf 16643981424) (lf 778267) (lf 778267)) (node (lf 12322920488879339913230) (lf 108860778528776) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2039929) (lf 127557442535506) (lf 2039929) (lf 2039929)) (lf 3473789))) (node (node (node (lf 11208351879) (lf 12482723856) (lf 11208351879) (lf 11208351879)) (node (lf 63225610018867) (lf 1062972117002059788) (lf 63225610018867) (lf 63225610018867)) (node (lf 68725987057693) (lf 7748380185467472363532) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105535) (lf 936859785784541244) (lf 2105535) (lf 2105535))) (node (node (lf 5570453523) (lf 9298275989428408090648) (lf 5570453523) (lf 5570453523)) (node (lf 138001260109995) (lf 1062940778773078054) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638257863) (lf 107762072190996) (lf 15638257863) (lf 15638257863)) (node (lf 3490079) (lf 9003074068540780544074) (lf 3490079) (lf 3490079))) (node (node (lf 828750302635278472) (lf 963880277192015924) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 57729259970569) (lf 122609640112210) (lf 57729259970569) (lf 57729259970569)) (node (lf 8255348851) (lf 108863999754296) (lf 8255348851) (lf 8255348851)) (lf 3178841)) (node (node (lf 1564823) (lf 8265105228598277226574) (lf 1564823) (lf 1564823)) (node (lf 1728595) (lf 828737104132898824) (lf 1728595) (lf 1728595)) (node (lf 136905775456441) (lf 936856485773213734) (lf 136905775456441) (lf 136905775456441)) (lf 10939990040))) (node (node (node (lf 13490004103) (lf 702645108243398680) (lf 13490004103) (lf 13490004103)) (node (lf 64325255864371) (lf 114359142178836) (lf 64325255864371) (lf 64325255864371)) (node (lf 141302345375905) (lf 9002839847275296391180) (lf 141302345375905) (lf 141302345375905)) (node (lf 17249050873) (lf 1044938474623041596) (lf 17249050873) (lf 17249050873))) (node (node (lf 10182836929063844724740) (lf 119857237147676) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 138551150198940) (lf 1062950674377728056) (lf 138551150198940) (lf 138551150198940)) (node (lf 16712016103) (lf 936852086518677524) (lf 16712016103) (lf 16712016103)) (node (lf 3227955) (lf 134148203970648) (lf 3227955) (lf 3227955))) (node (node (lf 8043618171440365453450) (lf 123157516910646) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1044945627757707400) (lf 127550328922204) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727597867123) (lf 127555966140476) (lf 68727597867123) (lf 68727597867123)) (lf 3195235)) (node (node (lf 319523) (lf 630578720997998600) (lf 319523) (lf 319523)) (node (lf 16443400341) (lf 936857583271591944) (lf 16443400341) (lf 16443400341)) (node (lf 16980599019) (lf 846777890921480248) (lf 16980599019) (lf 16980599019)) (lf 1335348))))) (node (node (node (node (node (lf 155653) (lf 13422362659) (lf 155653) (lf 155653)) (node (lf 1466531) (lf 9127583752) (lf 1466531) (lf 1466531)) (node (lf 134154513055892) (lf 909801897425715208) (lf 134154513055892) (lf 134154513055892)) (node (lf 16846250203) (lf 7305793459875714990136) (lf 16846250203) (lf 16846250203))) (node (node (lf 900803497552822404) (lf 9150287705672744402968) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64325524332597) (lf 105013293318164) (lf 64325524332597) (lf 64325524332597)) (node (lf 843877) (lf 8560136003903971360780) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 936857587298123844) (lf 3187075) (lf 3187075))) (node (node (lf 10537312403) (lf 7600959364060951412764) (lf 10537312403) (lf 10537312403)) (node (lf 1564855) (lf 891820484734795844) (lf 1564855) (lf 1564855)) (node (lf 16712016073) (lf 8707773011286746021908) (lf 16712016073) (lf 16712016073)) (node (lf 3424567) (lf 1099005860212703324) (lf 3424567) (lf 3424567))) (node (node (lf 51131384569877) (lf 9150548930943806783542) (lf 51131384569877) (lf 51131384569877)) (node (lf 99740291233317385788735498) (lf 1062977062656868447) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13724936103172250681396) (lf 13960249412) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3260777))) (node (node (node (lf 1335435) (lf 16912769148) (lf 1335435) (lf 1335435)) (node (lf 1908873) (lf 122604674056200) (lf 1908873) (lf 1908873)) (node (lf 66526426882121) (lf 9003074032256896827400) (lf 66526426882121) (lf 66526426882121)) (node (lf 114852675792886373586534460) (lf 945870283305795640) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7453250302387237781643) (lf 100065759117336) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135801968418983) (lf 13154115652) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990891) (lf 7748542315054057996300) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 1044942872669552708) (lf 3293449) (lf 3293449))) (node (node (lf 14429642899) (lf 123151745187886) (lf 14429642899) (lf 14429642899)) (node (lf 98531217821735768226848834) (lf 1044943972181205062) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15772246187) (lf 129753513033766) (lf 15772246187) (lf 15772246187)) (lf 3211591)) (node (node (lf 720662262378037388) (lf 138552290541646) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7315628101) (lf 8559919828922833928200) (lf 7315628101) (lf 7315628101)) (node (lf 7986667575) (lf 127556905664586) (lf 7986667575) (lf 7986667575)) (lf 3252619))) (node (node (node (lf 13221666949) (lf 376848) (lf 13221666949) (lf 13221666949)) (node (lf 1941693) (lf 945832893937762316) (lf 1941693) (lf 1941693)) (node (lf 1126021967331868826) (lf 111060070252556) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1056879) (lf 936856487249608764) (lf 1056879) (lf 1056879))) (node (node (lf 13892706439) (lf 8265105198911463276568) (lf 13892706439) (lf 13892706439)) (node (lf 136351858475160) (lf 15570821224) (lf 136351858475160) (lf 136351858475160)) (node (lf 16443613413) (lf 1098955282677694476) (lf 16443613413) (lf 16443613413)) (node (lf 3522841) (lf 114362766000202) (lf 3522841) (lf 3522841))) (node (node (lf 84628054252200188107194376) (lf 12214255668) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8486466154191170060422) (lf 13959422040) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943823) (lf 107764085456946) (lf 16040943823) (lf 16040943823)) (lf 3490127)) (node (node (lf 86441664369572614215221262) (lf 8265105225299742343240) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 114912858267791) (lf 9127559176) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528306077753) (lf 16375513176) (lf 66528306077753) (lf 66528306077753)) (lf 3408255))) (node (node (node (lf 7305658333200028598407) (lf 15033171984) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816619585683) (lf 747678908379611156) (lf 102816619585683) (lf 102816619585683)) (node (lf 778327) (lf 801717705391882252) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 945870283574231100) (lf 2023647) (lf 2023647))) (node (node (lf 12013723795) (lf 900805692213329948) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 882803389875388466) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16577781927) (lf 9932832788) (lf 16577781927) (lf 16577781927)) (node (lf 3309863) (lf 134154378182744) (lf 3309863) (lf 3309863))) (node (node (lf 6107144219) (lf 117655261069364) (lf 6107144219) (lf 6107144219)) (node (lf 128106595147973) (lf 12818546776) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577896691) (lf 12348784696) (lf 16577896691) (lf 16577896691)) (lf 3490139)) (node (node (lf 2214830105) (lf 9150593984532266614870) (lf 2214830105) (lf 2214830105)) (node (lf 12470512453668770955282) (lf 936852085713371144) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9445854497302812360888) (lf 1062963872409681958) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 963877532842246168)))) (node (node (node (node (lf 286739) (lf 13825761358) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 891817738707189768) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 103367511432038939215151126) (lf 1044949471886901256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 882806688208945208) (lf 2072701) (lf 2072701))) (node (node (lf 5033271307) (lf 900803493190025240) (lf 5033271307) (lf 5033271307)) (node (lf 11363716799950966136882) (lf 1044916484390510612) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 942183) (lf 936856484028383244) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 8707755023276515573828) (lf 3285391) (lf 3285391))) (node (node (lf 10537312389) (lf 9150485866255372320796) (lf 10537312389) (lf 10537312389)) (node (lf 680003) (lf 945863680263340100) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 81370035191828) (lf 7315742795) (lf 7315742795)) (lf 3440955)) (node (node (lf 85837127663781805736280084) (lf 12483166266) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 129207314768011) (lf 1099008066416705644) (lf 129207314768011) (lf 129207314768011)) (node (lf 16712114419) (lf 129755526299716) (lf 16712114419) (lf 16712114419)) (lf 3285391))) (node (node (node (lf 1089541) (lf 1117002669690388552) (lf 1089541) (lf 1089541)) (node (lf 10994520702000933650442) (lf 1098983321566609416) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 53332287234073) (lf 6789068428839538032652) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304224719085) (lf 1062963873617641528) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1946296333) (lf 117657945423896) (lf 1946296333) (lf 1946296333)) (node (lf 9076653869361651826838) (lf 13557555274) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990819) (lf 9002920912068589207564) (lf 1990819) (lf 1990819)) (node (lf 3408145) (lf 8707773038774536716358) (lf 3408145) (lf 3408145))) (node (node (lf 7896026202252887867526) (lf 13422362670) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 98531217821735768159698950) (lf 122609506795594) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930661) (lf 103365502009386) (lf 68727060930661) (lf 68727060930661)) (lf 3342663)) (node (node (lf 846764701413179532) (lf 138552827412566) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1495254456089526340) (lf 936830095480487944) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 16712130743) (lf 1704024) (lf 16712130743) (lf 16712130743)) (lf 3506553))) (node (node (node (lf 2617319431) (lf 109955995041808) (lf 2617319431) (lf 2617319431)) (node (lf 25841409253391) (lf 122604942458892) (lf 25841409253391) (lf 25841409253391)) (node (lf 68725987057755) (lf 9395994636) (lf 68725987057755) (lf 68725987057755)) (node (lf 974959) (lf 8707746011679214305340) (lf 974959) (lf 974959))) (node (node (lf 1224996691971784716) (lf 8265123213309972791320) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 67624059232299) (lf 15838576735) (lf 67624059232299) (lf 67624059232299)) (node (lf 7449944167) (lf 8707908114877520871436) (lf 7449944167) (lf 7449944167)) (node (lf 3473693) (lf 8707809069770579001418) (lf 3473693) (lf 3473693))) (node (node (lf 101715631349909) (lf 14362001460) (lf 101715631349909) (lf 101715631349909)) (node (lf 57729259987013) (lf 127557308317791) (lf 57729259987013) (lf 57729259987013)) (node (lf 13577380161132323242088) (lf 11946098738) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3227987)) (node (node (lf 1564833) (lf 9150566955237920948296) (lf 1564833) (lf 1564833)) (node (lf 8781650092566125265038) (lf 747672310840082440) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 113643749955258445950943288) (lf 129757942218856) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 3539327))) (node (node (node (lf 40133315338245) (lf 963880277192015888) (lf 40133315338245) (lf 40133315338245)) (node (lf 837769598262853778) (lf 828743701672427540) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1827031) (lf 7453313345080875483148) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 1062963873886076988) (lf 2105473) (lf 2105473))) (node (node (lf 14161436819) (lf 85769423585308) (lf 14161436819) (lf 14161436819)) (node (lf 68723570860085) (lf 1098983324385181746) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528037642343) (lf 134150351650836) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244331) (lf 1062977069367787624) (lf 3244331) (lf 3244331))) (node (node (lf 12550643867) (lf 1135026961187029044) (lf 12550643867) (lf 12550643867)) (node (lf 128106595147913) (lf 127550328922200) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577880275) (lf 107764756545596) (lf 16577880275) (lf 16577880275)) (lf 3408225)) (node (node (lf 6509830169) (lf 1008926170815397978) (lf 6509830169) (lf 6509830169)) (node (lf 16309248211) (lf 7305793433487435923464) (lf 16309248211) (lf 16309248211)) (node (lf 1153058410180968632) (lf 7231970451485188653106) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 13087506460)))) (node (node (node (node (lf 1204357) (lf 14631067738) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 114362028195848) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 135804116066455) (lf 8707809033486695284744) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329366077) (lf 891813887195267128) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10403029131) (lf 819738698689445912) (lf 10403029131) (lf 10403029131)) (node (lf 30239992635415) (lf 12819152934) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925349) (lf 8707745985290935238668) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 8707773037675025088580) (lf 3350935) (lf 3350935))) (node (node (lf 5838675991) (lf 9150548916650155622428) (lf 5838675991) (lf 5838675991)) (node (lf 1728707) (lf 1062957271447494724) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 103365233573926) (lf 16040960235) (lf 16040960235)) (lf 3350935)) (node (node (lf 86322065875085) (lf 9150548933142830039098) (lf 86322065875085) (lf 86322065875085)) (node (lf 1053962173196812426) (lf 6789032397843495747592) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16980549861) (lf 13288308806) (lf 16980549861) (lf 16980549861)) (lf 3457393))) (node (node (node (lf 1409392645) (lf 83566373568528) (lf 1409392645) (lf 1409392645)) (node (lf 15772115115) (lf 12818939916) (lf 15772115115) (lf 15772115115)) (node (lf 12691792317210438467608) (lf 666609716570521612) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1153060609606975724) (lf 101161244491832) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 85771370446980) (lf 136349643374616) (lf 85771370446980) (lf 85771370446980)) (node (lf 66524279136309) (lf 1827024) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852597349) (lf 1062963870664851468) (lf 7852597349) (lf 7852597349)) (node (lf 3522833) (lf 1062963874557165638) (lf 3522833) (lf 3522833))) (node (node (lf 31337759285257) (lf 15033172014) (lf 31337759285257) (lf 31337759285257)) (node (lf 127008023060679) (lf 111057050468426) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980484331) (lf 13960036394) (lf 16980484331) (lf 16980484331)) (lf 3244363)) (node (node (lf 778273) (lf 15033303136) (lf 778273) (lf 778273)) (node (lf 1495254456089477132) (lf 101164197019656) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 16577781943) (lf 16376266868) (lf 16577781943) (lf 16577781943)) (lf 3391869))) (node (node (node (lf 10134560903) (lf 123151745187856) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 1044912086343999500) (lf 1466419) (lf 1466419)) (node (lf 68725718605853) (lf 6936723446222775697420) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 891816086486958140) (lf 2105591) (lf 2105591))) (node (node (lf 1812111379) (lf 9150593950447406153752) (lf 1812111379) (lf 1812111379)) (node (lf 103916399648923) (lf 882796792805621798) (lf 103916399648923) (lf 103916399648923)) (node (lf 6912794663) (lf 97866467393556) (lf 6912794663) (lf 6912794663)) (node (lf 3408159) (lf 1062960569982353482) (lf 3408159) (lf 3408159))) (node (node (lf 720660063086346376) (lf 16643981364) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 57729259986953) (lf 115455096979538) (lf 57729259986953) (lf 57729259986953)) (node (lf 1657395039200723048) (lf 134152364916786) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3424599)) (node (node (lf 1564827) (lf 9298167929425630068808) (lf 1564827) (lf 1564827)) (node (lf 15034097870) (lf 7231952413996934955016) (lf 15034097870) (lf 15034097870)) (node (lf 113643749955257345633878072) (lf 7305757421183091310630) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 819738699561877528))) (node (node (node (lf 9740205143286557491204) (lf 1117010363385823248) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8929061901273685835922) (lf 909808494965243924) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 106390194929471084095537184) (lf 828739303424589836) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034801) (lf 1044938474623008828) (lf 8658034801) (lf 8658034801))) (node (node (lf 29139004497941) (lf 109961632350236) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091067) (lf 105015709204536) (lf 16980091067) (lf 16980091067)) (node (lf 13282160193960349040712) (lf 936849887495389204) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3440943) (lf 1062964968028864594) (lf 3440943) (lf 3440943))) (node (node (lf 12550627467) (lf 113261912113206) (lf 12550627467) (lf 12550627467)) (node (lf 128107132035209) (lf 129757338239064) (lf 128107132035209) (lf 128107132035209)) (node (lf 16309182643) (lf 115461338054716) (lf 16309182643) (lf 16309182643)) (lf 3514795)) (node (node (lf 15100813465) (lf 1117015860944175200) (lf 15100813465) (lf 15100813465)) (node (lf 8929206034056095482002) (lf 882780299929878536) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615675) (lf 114361155420210) (lf 8389615675) (lf 8389615675)) (lf 1597486)))) (node (node (node (node (lf 1204359) (lf 1335408) (lf 1204359) (lf 1204359)) (node (lf 12416508041) (lf 105012487979016) (lf 12416508041) (lf 12416508041)) (node (lf 1108007568553853078) (lf 1044909887320719368) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672658419772) (lf 936859785516105784) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 13624270987) (lf 981868287690702872) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957911) (lf 11946156082) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925351) (lf 891789698207891468) (lf 1925351) (lf 1925351)) (node (lf 3383707) (lf 1062963874422947908) (lf 3383707) (lf 3383707))) (node (node (lf 10268893319) (lf 9150593952646429409308) (lf 10268893319) (lf 10268893319)) (node (lf 13490495621) (lf 945864779774967878) (lf 13490495621) (lf 13490495621)) (node (lf 16040943819) (lf 115459861659686) (lf 16040943819) (lf 16040943819)) (lf 3260741)) (node (node (lf 103914654638229) (lf 13422690376) (lf 103914654638229) (lf 103914654638229)) (node (lf 5033730061) (lf 7453115184498247565320) (lf 5033730061) (lf 5033730061)) (node (lf 8121147479) (lf 13960298570) (lf 8121147479) (lf 8121147479)) (lf 3178869))) (node (node (node (lf 10000343173) (lf 1008889885857349648) (lf 10000343173) (lf 10000343173)) (node (lf 1548459) (lf 1004411577950584844) (lf 1548459) (lf 1548459)) (node (lf 104576584825608357357961242) (lf 101164465455116) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1139548161054703804) (lf 1062950674377703480) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3154255887) (lf 9150485864056349065240) (lf 3154255887) (lf 3154255887)) (node (lf 12416639129) (lf 778328) (lf 12416639129) (lf 12416639129)) (node (lf 7852564549) (lf 8707809035685718540300) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 1062958370959065158) (lf 3293461) (lf 3293461))) (node (node (lf 84628054144109948558278664) (lf 963880277192015918) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 118211393151111) (lf 1044957722653294666) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211051) (lf 129753781469226) (lf 7584211051) (lf 7584211051)) (lf 3457357)) (node (node (lf 188431) (lf 16912449648) (lf 188431) (lf 188431)) (node (lf 114912858300615) (lf 111059801817096) (lf 114912858300615) (lf 114912858300615)) (node (lf 66528440393833) (lf 129756465823826) (lf 66528440393833) (lf 66528440393833)) (lf 3506557))) (node (node (node (lf 13355835527) (lf 13422362640) (lf 13355835527) (lf 13355835527)) (node (lf 63225475784723) (lf 1098983321835044876) (lf 63225475784723) (lf 63225475784723)) (node (lf 8389369885) (lf 747674509863337996) (lf 8389369885) (lf 8389369885)) (node (lf 2056439) (lf 7748542341442337062972) (lf 2056439) (lf 2056439))) (node (node (lf 10134659219) (lf 85765397004316) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109979) (lf 1062972118746890278) (lf 138001260109979) (lf 138001260109979)) (node (lf 15638257831) (lf 108861583835156) (lf 15638257831) (lf 15638257831)) (node (lf 3522847) (lf 115462680313938) (lf 3522847) (lf 3522847))) (node (node (lf 828750302635262088) (lf 981894675969933364) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 57730333745161) (lf 1044950575089516626) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852679251) (lf 111063023042616) (lf 7852679251) (lf 7852679251)) (lf 3211609)) (node (node (lf 1826967) (lf 9150548944137946316878) (lf 1826967) (lf 1826967)) (node (lf 50033618214931) (lf 828737104401334280) (lf 50033618214931) (lf 50033618214931)) (node (lf 141303956283625) (lf 891803991590617126) (lf 141303956283625) (lf 141303956283625)) (lf 13087473688))) (node (node (node (lf 10268778629) (lf 85772107743256) (lf 10268778629) (lf 10268778629)) (node (lf 33538661834773) (lf 945860935041040404) (lf 33538661834773) (lf 33538661834773)) (node (lf 140752589668560) (lf 7231970430594467725324) (lf 140752589668560) (lf 140752589668560)) (node (lf 17249050849) (lf 1062952873400959036) (lf 17249050849) (lf 17249050849))) (node (node (lf 10182836931262867980292) (lf 123155772080156) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 516155) (lf 1098983324787834936) (lf 516155) (lf 516155)) (node (lf 15638257865) (lf 846758099712180244) (lf 15638257865) (lf 15638257865)) (node (lf 3309875) (lf 1062977062656868440) (lf 3309875) (lf 3309875))) (node (node (lf 1286173) (lf 12214730806) (lf 1286173) (lf 1286173)) (node (lf 1044949476249747592) (lf 127558314950748) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 66528306159669) (lf 129754989428796) (lf 66528306159669) (lf 66528306159669)) (lf 3228003)) (node (node (lf 352291) (lf 1004379691844468744) (lf 352291) (lf 352291)) (node (lf 16443285653) (lf 891787498916200456) (lf 16443285653) (lf 16443285653)) (node (lf 16980599003) (lf 846777891189915704) (lf 16980599003) (lf 16980599003)) (lf 548916))))) (node (node (node (node (node (lf 286725) (lf 13423108168) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 860288693024784392) (lf 1368103) (lf 1368103)) (node (lf 16376168596) (lf 909801897694150664) (lf 16376168596) (lf 16376168596)) (node (lf 16846250171) (lf 7453367412465659838520) (lf 16846250171) (lf 16846250171))) (node (node (lf 1138699) (lf 9297861658262689251352) (lf 1138699) (lf 1138699)) (node (lf 64325255864341) (lf 81370236551188) (lf 64325255864341) (lf 64325255864341)) (node (lf 876645) (lf 8707709956493916209164) (lf 876645) (lf 876645)) (node (lf 3195139) (lf 891820484265033796) (lf 3195139) (lf 3195139))) (node (node (lf 86321931657349) (lf 7896107269240841109532) (lf 86321931657349) (lf 86321931657349)) (node (lf 565315) (lf 909834883244310596) (lf 565315) (lf 565315)) (node (lf 1117020816129425608) (lf 114359142121492) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522871) (lf 1099008059235991644) (lf 3522871) (lf 3522871))) (node (node (lf 51131384569869) (lf 109963645616186) (lf 51131384569869) (lf 51131384569869)) (node (lf 129207314800843) (lf 1062977070374420584) (lf 129207314800843) (lf 129207314800843)) (node (lf 13724918087124272316468) (lf 13154058308) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3309929))) (node (node (node (lf 1597579) (lf 16913031292) (lf 1597579) (lf 1597579)) (node (lf 15637880969) (lf 1044940126038065160) (lf 15637880969) (lf 15637880969)) (node (lf 48934106505241) (lf 81373255860236) (lf 48934106505241) (lf 48934106505241)) (node (lf 139105067245805) (lf 114361558040632) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1155085) (lf 102264782405656) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 14966882372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925315) (lf 909804096448970764) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 1062957271447470148) (lf 3326217) (lf 3326217))) (node (node (lf 12282159239) (lf 138546787024942) (lf 12282159239) (lf 12282159239)) (node (lf 98530627489893313900199942) (lf 1062958370959122502) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023324234301610) (lf 134151559610406) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3227975)) (node (node (lf 846764701413228692) (lf 119861129461846) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 6241689613) (lf 8707493781512778776584) (lf 6241689613) (lf 6241689613)) (node (lf 16712130803) (lf 129755928952906) (lf 16712130803) (lf 16712130803)) (lf 3424633))) (node (node (node (lf 882786900221427845) (lf 100059182432272) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1941645) (lf 1004418175020449804) (lf 1941645) (lf 1941645)) (node (lf 1126021967331803290) (lf 13959790604) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1056863) (lf 882808886963765308) (lf 1056863) (lf 1056863))) (node (node (lf 113259295359110) (lf 963853890657894424) (lf 113259295359110) (lf 113259295359110)) (node (lf 1531963) (lf 15570108511) (lf 1531963) (lf 1531963)) (node (lf 15906676933) (lf 1044912086343974924) (lf 15906676933) (lf 15906676933)) (node (lf 3375389) (lf 114362766032970) (lf 3375389) (lf 3375389))) (node (node (lf 84122774184073) (lf 12482723892) (lf 84122774184073) (lf 84122774184073)) (node (lf 8486466157489704943750) (lf 13960208476) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911055) (lf 108863597101106) (lf 16040911055) (lf 16040911055)) (lf 3539279)) (node (node (lf 1319067) (lf 9150548940839411433544) (lf 1319067) (lf 1319067)) (node (lf 131405532717255) (lf 127552476479496) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528305946681) (lf 15570108508) (lf 66528305946681) (lf 66528305946681)) (lf 3441023))) (node (node (node (lf 1122313) (lf 917520) (lf 1122313) (lf 1122313)) (node (lf 133603213631667) (lf 860285395295158292) (lf 133603213631667) (lf 133603213631667)) (node (lf 778319) (lf 6936804511016068513804) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 114361826476092) (lf 2023615) (lf 2023615))) (node (node (lf 14161207443) (lf 963856087936040988) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 97862910935090) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15503777959) (lf 9932865556) (lf 15503777959) (lf 15503777959)) (node (lf 3326247) (lf 127557308317788) (lf 3326247) (lf 3326247))) (node (node (lf 6107389979) (lf 1135024762163740724) (lf 6107389979) (lf 6107389979)) (node (lf 110514274869385) (lf 6376095832) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846332147) (lf 127555697705016) (lf 16846332147) (lf 16846332147)) (lf 3277149)) (node (node (lf 2214830097) (lf 9298167937122211463254) (lf 2214830097) (lf 2214830097)) (node (lf 14698602707) (lf 846751502642413576) (lf 14698602707) (lf 14698602707)) (node (lf 1153058410315284664) (lf 1044926379995103270) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1008895936929988632)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13826023502) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 891787499385962504) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 103367511432038939215052822) (lf 1062963870396416008) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732084845) (lf 8560172056890246201400) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 2885902347) (lf 963853888912736280) (lf 2885902347) (lf 2885902347)) (node (lf 1499191) (lf 1062930883168428052) (lf 1499191) (lf 1499191)) (node (lf 942115) (lf 882782498684698636) (lf 942115) (lf 942115)) (node (lf 3293443) (lf 936859786321412164) (lf 3293443) (lf 3293443))) (node (node (lf 702645114753925252) (lf 9298059818845317169180) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1614019) (lf 107758515585092) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 1062930883168403476) (lf 7315742763) (lf 7315742763)) (lf 3473723)) (node (node (lf 85837127663781805736280076) (lf 136351925076026) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1053962173398212802) (lf 5460866824533992112136) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16980549875) (lf 134153572876356) (lf 16980549875) (lf 16980549875)) (lf 3375473))) (node (node (node (lf 872488965) (lf 1008923975214694486) (lf 872488965) (lf 872488965)) (node (lf 10994736874783047434250) (lf 860268902083624972) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 66526963769369) (lf 7305577262904345001996) (lf 66526963769369) (lf 66526963769369)) (node (lf 141304224719037) (lf 1098992670636671032) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 9887580933094851559428) (lf 119856968712216) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653868811560468630) (lf 13556768842) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8929278100447367282850) (lf 114358605250572) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440913) (lf 114362497564742) (lf 3440913) (lf 3440913))) (node (node (lf 1253401) (lf 13825065006) (lf 1253401) (lf 1253401)) (node (lf 118211393167559) (lf 945866985240674378) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584194661) (lf 107763548586026) (lf 7584194661) (lf 7584194661)) (lf 3424585)) (node (node (lf 270363) (lf 123159932829786) (lf 270363) (lf 270363)) (node (lf 1495245658788495372) (lf 666607517815701512) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 16577880279) (lf 1704028) (lf 16577880279) (lf 16577880279)) (lf 3539321))) (node (node (node (lf 4764803079) (lf 113254932578320) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 105012756447244) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53332555816989) (lf 127552744914956) (lf 53332555816989) (lf 53332555816989)) (node (lf 974943) (lf 7453376421863937851452) (lf 974943) (lf 974943))) (node (node (lf 1224996691971784712) (lf 9150566928849641881624) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 32439015923739) (lf 15839518828) (lf 32439015923739) (lf 32439015923739)) (node (lf 7986815079) (lf 9003056020057410568204) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 111056849141834) (lf 3490077) (lf 3490077))) (node (node (lf 101715094446217) (lf 14630469684) (lf 101715094446217) (lf 101715094446217)) (node (lf 40136939708425) (lf 129756331606111) (lf 40136939708425) (lf 40136939708425)) (node (lf 13577380161132323242088) (lf 11946131506) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3277139)) (node (node (lf 1826977) (lf 9298140907827865796680) (lf 1826977) (lf 1826977)) (node (lf 8781650092016033906830) (lf 747672311108517896) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 113643749955258445950812216) (lf 134155988795496) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1335363))) (node (node (node (lf 40133852274697) (lf 1117002666804314128) (lf 40133852274697) (lf 40133852274697)) (node (lf 1089973376620322978) (lf 882786897200971796) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1827023) (lf 936849886958518284) (lf 1827023) (lf 1827023)) (node (lf 8658067577) (lf 1098992670905106492) (lf 8658067577) (lf 8658067577))) (node (node (lf 7748434236364146507923) (lf 1134992876326256668) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860061) (lf 891817741928415288) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642341) (lf 747678908178284564) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309867) (lf 1099005866386817128) (lf 3309867) (lf 3309867))) (node (node (lf 14698127515) (lf 123152819290164) (lf 14698127515) (lf 14698127515)) (node (lf 128107132035269) (lf 129749620555839) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577880243) (lf 108864268189756) (lf 16577880243) (lf 16577880243)) (lf 3440993)) (node (node (lf 6509830161) (lf 9150593986731289870426) (lf 6509830161) (lf 6509830161)) (node (lf 14698569875) (lf 7453367386077380771848) (lf 14698569875) (lf 14698569875)) (node (lf 2056315) (lf 7453331380370105925682) (lf 2056315) (lf 2056315)) (lf 376867)))) (node (node (node (node (lf 1335429) (lf 14631329882) (lf 1335429) (lf 1335429)) (node (lf 1515687) (lf 114358336872456) (lf 1515687) (lf 1515687)) (node (lf 1108007568553951430) (lf 74772965425160) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329235005) (lf 891813887463702584) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 11476770955) (lf 10200973336) (lf 11476770955) (lf 11476770955)) (node (lf 65424633159703) (lf 12819185706) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990885) (lf 7453376395475658784780) (lf 1990885) (lf 1990885)) (node (lf 3416479) (lf 114362363347012) (lf 3416479) (lf 3416479))) (node (node (lf 3691175955) (lf 8265123215508996046876) (lf 3691175955) (lf 3691175955)) (node (lf 1613893) (lf 1062972120760156228) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 107763280150566) (lf 16846266603) (lf 16846266603)) (lf 3547567)) (node (node (lf 103914386186389) (lf 117661166649416) (lf 103914386186389) (lf 103914386186389)) (node (lf 8634058124478159274122) (lf 6936606350433440595976) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135043461982863588) (lf 127556637229126) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3482023))) (node (node (node (lf 4630618117) (lf 10200743952) (lf 4630618117) (lf 4630618117)) (node (lf 15771984011) (lf 9396019212) (lf 15771984011) (lf 15771984011)) (node (lf 12691900403601495359512) (lf 666609716838957068) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9445872513900345131196) (lf 1044936275599753272) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1171471) (lf 138548666662936) (lf 1171471) (lf 1171471)) (node (lf 66524279136281) (lf 14094426194) (lf 66524279136281) (lf 66524279136281)) (node (lf 7047258181) (lf 1098992667683880972) (lf 7047258181) (lf 7047258181)) (node (lf 3178773) (lf 945864779573641286) (lf 3178773) (lf 3178773))) (node (node (lf 48929945329673) (lf 917550) (lf 48929945329673) (lf 48929945329673)) (node (lf 118210990497927) (lf 122609103208522) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980484325) (lf 11409227818) (lf 16980484325) (lf 16980484325)) (lf 3293515)) (node (node (lf 221207) (lf 136354475212896) (lf 221207) (lf 221207)) (node (lf 1695823) (lf 103363220307976) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 14093582418) (lf 16577650871) (lf 16577650871)) (lf 3416479))) (node (node (node (lf 11208302727) (lf 7516618768) (lf 11208302727) (lf 11208302727)) (node (lf 32439284441139) (lf 1044957718492545036) (lf 32439284441139) (lf 32439284441139)) (node (lf 8389402717) (lf 7305658327697637818380) (lf 8389402717) (lf 8389402717)) (node (lf 2105583) (lf 8560181066288524214332) (lf 2105583) (lf 2105583))) (node (node (lf 3422724115) (lf 9298167903037351002136) (lf 3422724115) (lf 3422724115)) (node (lf 138001394393267) (lf 91265841168422) (lf 138001394393267) (lf 138001394393267)) (node (lf 16040927463) (lf 101165002326036) (lf 16040927463) (lf 16040927463)) (node (lf 3440927) (lf 1098989367538188362) (lf 3440927) (lf 3440927))) (node (node (lf 828750302635278484) (lf 16912449588) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 57730333745221) (lf 115461539463250) (lf 57730333745221) (lf 57730333745221)) (node (lf 1657395039200706664) (lf 103366441533496) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3473751)) (node (node (lf 1826971) (lf 9298276015816687157320) (lf 1826971) (lf 1826971)) (node (lf 123159329751240) (lf 7305739390291907379208) (lf 123159329751240) (lf 123159329751240)) (node (lf 136905775554793) (lf 7453331373773036159014) (lf 136905775554793) (lf 136905775554793)) (lf 837753098071392280))) (node (node (node (lf 10268778631) (lf 1008926169741606928) (lf 10268778631) (lf 10268778631)) (node (lf 33538930286643) (lf 1004413777510744084) (lf 33538930286643) (lf 33538930286643)) (node (lf 12987084341976450695200) (lf 8560117989505461846028) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034785) (lf 1062952873400926268) (lf 8658034785) (lf 8658034785))) (node (node (lf 10182728842672787832836) (lf 113260167282716) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 139100906021021) (lf 1044940129259290680) (lf 139100906021021) (lf 139100906021021)) (node (lf 13282196222757368004680) (lf 828743701471100948) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3457327) (lf 127550328897624) (lf 3457327) (lf 3457327))) (node (node (lf 14698111115) (lf 117659958689846) (lf 14698111115) (lf 14698111115)) (node (lf 1044949476249747652) (lf 134153237332056) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9224480056519836713138) (lf 12617187388) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539297)) (node (node (lf 123156108116120) (lf 9298276029010826690656) (lf 123156108116120) (lf 123156108116120)) (node (lf 16443400389) (lf 8560172030501967134728) (lf 16443400389) (lf 16443400389)) (node (lf 8255135803) (lf 7231970454783723536440) (lf 8255135803) (lf 8255135803)) (lf 109962102112302)))) (node (node (node (node (lf 1335431) (lf 1597552) (lf 1335431) (lf 1335431)) (node (lf 15637733513) (lf 74773166751752) (lf 15637733513) (lf 15637733513)) (node (lf 53332287348809) (lf 1062924286098636808) (lf 53332287348809) (lf 53332287348809)) (node (lf 114852675792889672658288700) (lf 909828285704781880) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11476885643) (lf 1008889885857579032) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669491) (lf 12819300408) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990887) (lf 8560181039900245147660) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 107758314258500) (lf 3178761) (lf 3178761))) (node (node (lf 12282175639) (lf 9298167905236374257692) (lf 12282175639) (lf 12282175639)) (node (lf 15369543813) (lf 108858027212870) (lf 15369543813) (lf 15369543813)) (node (lf 16040943787) (lf 11140792358) (lf 16040943787) (lf 16040943787)) (lf 3293509)) (node (node (lf 103914654638221) (lf 136352864600136) (lf 103914654638221) (lf 103914654638221)) (node (lf 7315628107) (lf 7748263089678137262088) (lf 7315628107) (lf 7315628107)) (node (lf 8121147447) (lf 115462277578826) (lf 8121147447) (lf 8121147447)) (lf 3195253))) (node (node (node (lf 13221568645) (lf 1116976278524854288) (lf 13221568645) (lf 13221568645)) (node (lf 1400973) (lf 909804096918732812) (lf 1400973) (lf 1400973)) (node (lf 104576584825608357357895706) (lf 103363488743436) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609204256956) (lf 1098979471933538360) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 5301739535) (lf 9298059816646293913624) (lf 5301739535) (lf 5301739535)) (node (lf 16711622839) (lf 1564764) (lf 16711622839) (lf 16711622839)) (node (lf 15906709733) (lf 76971988680716) (lf 15906709733) (lf 15906709733)) (node (lf 3326229) (lf 1044943972181180486) (lf 3326229) (lf 3326229))) (node (node (lf 84628054252200188107210772) (lf 1008923970718318638) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8486466157489772093634) (lf 1062960569982378058) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584211023) (lf 134151828045866) (lf 7584211023) (lf 7584211023)) (lf 3359055)) (node (node (lf 778263) (lf 138555109113976) (lf 778263) (lf 778263)) (node (lf 131405666967755) (lf 13959757832) (lf 131405666967755) (lf 131405666967755)) (node (lf 66528440295513) (lf 753752) (lf 66528440295513) (lf 66528440295513)) (lf 3539325))) (node (node (node (lf 11208417415) (lf 13825064976) (lf 11208417415) (lf 11208417415)) (node (lf 63225878470707) (lf 1099000914021089292) (lf 63225878470707) (lf 63225878470707)) (node (lf 12839492374438441861148) (lf 7305676342096147333132) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056431) (lf 909830484728037436) (lf 2056431) (lf 2056431))) (node (node (lf 10403094675) (lf 10469359644) (lf 10403094675) (lf 10403094675)) (node (lf 7010609527555859234970) (lf 882798991828877354) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16040911047) (lf 111060607123476) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 13959397464) (lf 3162407) (lf 3162407))) (node (node (lf 1269787) (lf 1008916274136809524) (lf 1269787) (lf 1269787)) (node (lf 12101532535098123534404) (lf 1062964968028889170) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7852679219) (lf 13960151096) (lf 7852679219) (lf 7852679219)) (lf 3277145)) (node (node (lf 1564815) (lf 8265123247394833252438) (lf 1564815) (lf 1564815)) (node (lf 12470512453668972421186) (lf 8707691939896383438856) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 141303956283577) (lf 891803991859052582) (lf 141303956283577) (lf 141303956283577)) (lf 900809545872900120))) (node (node (node (lf 110511187370117) (lf 7379400274593406222360) (lf 110511187370117) (lf 110511187370117)) (node (lf 64325524299827) (lf 945837291984273428) (lf 64325524299827) (lf 64325524299827)) (node (lf 123709957996704) (lf 936852085981806604) (lf 123709957996704) (lf 123709957996704)) (node (lf 17249018081) (lf 1098981670956793916) (lf 17249018081) (lf 17249018081))) (node (node (lf 10182836931263069331460) (lf 10469900316) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 516151) (lf 103360469073980) (lf 516151) (lf 516151)) (node (lf 136904835899593) (lf 846758099980615700) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375413) (lf 1099005860212703320) (lf 3375413) (lf 3375413))) (node (node (lf 15944730714125) (lf 136351656640566) (lf 15944730714125) (lf 15944730714125)) (node (lf 1044949476249731208) (lf 129749620613212) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68727597867061) (lf 134153036005436) (lf 68727597867061) (lf 68727597867061)) (lf 3309923)) (node (node (lf 417827) (lf 860268901815189512) (lf 417827) (lf 417827)) (node (lf 16376283332) (lf 891787499184635912) (lf 16376283332) (lf 16376283332)) (node (lf 16980598971) (lf 8560136028093227171896) (lf 16980598971) (lf 16980598971)) (lf 12215148598))))))
set_option maxRecDepth 524288 in
private def p30635 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c00084d5041a0ca4308c6e50c1f1da439545c1817a01b405f8033005e00c46138c410b8230e4697802f1e86311c34d8493096600bc30786851896170c3a78613189917067a184d3045e1b7c37286850d221e043958f591e9d156e32885550f82152e3e1878e8a671ec4399450d8d2e1baa27acf45045d0f963428722845f001c00084d3041908b639181c18f621e02001c0bd017e06e40d98033005e00c40168009000e000c0be8611038202d404b8099045a0f94289822f0dde1a4439b838508a6062c1da86cd099b1e5c39e43e5848e369a116c2471a79082e1238dc283833d941878611045a05f405e806d017e00c401680b5012e02640e081c319c2334c6768f5d09921bac190868906c61c947ac8cdc83870ff46d4839f1b950706308817d005a02d404b8099038600c40e08cdf073e339a0e1c50f0a1a34ca0e0c61102fa00b405a8099012e02f4003800303821a14374822f1a660e7c69c41c18386185411684b300da1e043ce83e50c2205f401680b5012e08b405e80070006170c0e0822f1a6d070611684b3005a18440be81c30c2a1e2c29984ed016a02647b2806d037206cc01780310012001c376868b0efa070424887c10aba1a74363818b073e0fe46cf41c38c2205f401680b5012e08b410580bd00da06e40d9802f00620624363869d0f8213342878f5d0386133e3d886e8899b090c69641c3800e000c26785c503821df434586ed045e34ac10b8d1083831e2c3c084b30b7a070429984f5099a3ce20e0c5bd0b8212cc0e181c10012001c2a584ed0ca2156c2484f658c2200cc7b28f67848e36327b2c17d0c2200cc0168f63816a02647b0cd83073e3622308c22d00da02fc019802f006200b40048001184e3104623830f0c223144263832106c60ff46218c4b18a6134419485c3096a3d6e39584f70d221e1a308c02f006631040188c27045a01b405f86110d3634be1fe8c528d3700bc62384b3005e00cc620830f005a0024000832106c6310c6258c4d09a20ca42e186131eb518460178033188213246298493045a12cc1058c39188e00c403680bf0c1e1a1430886151a5e1d3a308c1b9036606247b086d1099e1a6c3e6460f805e00cc620830f0e463d64621806306c60d0c1de8c45073e3132267c4b3038607043c0874f09ee184430784cd099e19427b0c5c5042e30f27afc5c30c2e12d47adcf5b0e453d7600380030a1e08ba384c6950e113d6e342874f8f021e741f2468d8d1a1d3a7acc00900023d4e26883288f0713dc288c6890f050f9627b848d0b0508b605e802d1e863d4c1f2851104593d5e2618f5487cb3d0c0be8031005a001c0018f4b1e9a3d5467082471b66143c11786ed0d161d34004800507f20ff46d78dab1b6a157422983e49e973d0c01684c3098e3d2a7a9c20b0066345c10d8d8a8d2f1a24392420b82fa02f403680bf006600c40168009000e0004105869709a6083436f86e50d0a1a443c0872b06523d3c1d880b5012e334c1238d3d09660ff427b80b5012e34fc7a8c5c31a6d3d3e019802f005a31046238c43061e0d8c19084b1099213dc6298d2f8b86312a34bc033005a3d0c11683b10a23130c7aa8487847e34d21d8c23f1a5d08b611f8d3a841702f40368033005e001c00180010416134c10686df0dc21a1434487810dd608bc243850f0a22144c27a84f70cea154c3c886970e760ec2105c17d017a01b40168007000600041168f4304163d347a7830f1eaa091c6d9850f045e1bac34486e1041a13546c8836506413d3e0198007000600046c282471b1a143c11786eb0d121b8410684d51b020da4496420b806600c400380030002125c24d8f4d098612fc6a28cdb1b1a0384287822f0dd61a24370820b051e09c27a6c02d048e3d2e6e680b501323d1e6d2839f1b8d3d0e019802f005a3d0c6208c471eaa313a37dc6710aa9122e3d986e0845b02f403680bf006600b4004800700060004245820d0dc21b9434486910dd61cac116832905923d1c7a48f4b09863d541218d72891700cc018802d000e001400180010916123426a822f0dd61bb4344868b0dc21bec10582911e8e3d34164826304fe3d3c7a88f531eaa33841fe8db49eab0c3c1b783209ea7088c6ac4f518982130c6c74f4f9b1633a41fe8dce9e9b3d2412182231aad3d2e1218d6c9e93090c6bd4f47806600bc0168f431882311c6278c43061e0da41904f458dc21ecc3754f439882130c6274f418f621b7a79fc6fb1e7b1e943764f3b89a613da79cc1c30382184430786509e6f034479ac7711e671e5c3584f31824a04a40154f2f824e048c0154f2d823a046c0154f2b8bfa05bc2224f29817a033a34cc5410cf2118c05e81ef08ee1dac3b8869d0d321d843588795087e03341d185529e4f03841384f259e4a0ae415a88a49e4b25fc15988b49e4703842b582709e4307240e881a89e3f05ac0b783949e33072c0e981a8990f3c6464383a71cf93c661d483a519052ff61a6835b06ae2ff278bc201093e099c10a4f139e263c6478b4f1d9abe35cc13b8d4a9e333c646bf4f1b8cb6194c11982e49e273c4c14282771aa93c6613d8d429e2f3c4c6ab4f1581c200ac25582729e2735ac13f8d409e23016c787c05f03c13c3615e811f02b13c2e7858f0d005e309a786cba91e1700c401a8b909e133c2466183a71df13c261d483a5197d) (ReplayFast.packedGroup 6 0x35c7ba46bd8d7a1e8a7c6c1f502b53e2e0bb822e9f13015c031837a9f0f018c27383469f0b08142ff85f904e90c6618383189f070c142d6811f05553c6e0ba8f1a9f0304847b84f7f83d21ddc0c686d18e2e1b427bec5ff05c111e623084789ef70c1408f82a69ef31dbc3d3c7a90f4d2ebe5d78185030e2e3a5d7cbaf03022e8a7bbc6550cba18d27bac307007203ec37683189ee705ac05881a29ee311b42d9833508393dbe1bd837f077a0d1a7b6c3130a4a12ba240c46903ea19f424042e386060b8a7b5c1c703a2054a7b4c1f509011bc638a86f09ecf3d940f881d1034d139627284e10cd509860ff82609ecb07c40a94f638bfe0b8a7afc4d1009e13dc03a86f38f0e1a963b486a48a97152c3794f5d817a0942172c30305c93d6e18185ff05c91aa60b681a8815f022c28780af0d523d527acc4b709ed10de20584369eab07f404582309ea30dfc1bd83c3068d3a1e7a88ea106aa3a1a7a8c35b069e3aea7a6c431138933262148423084e274a64acc95027604dc6164c9598e604d461a4c8b99163254648839b199132566458f4d073232527a7c35b096e0c627a6c39f191732ac65483a519151aa626786a89e973c947a58945056e25527a5cf25112d3d2632e86530bd5187e338861e9e87048420d4f398606159c2b582e69e470e841ce8ea69e1f071c0e881549d930c0c2b3856b05c1367e0fe8091046134f62b484008e3f1da438f4d39838e07440ad46bd8ed21af23bec4c50c66165a376c7210d7f1c5435f46b1874a0e9c5d3411783de19e42308541060202f4163876b0ee21f0c3cb86d30de61f0435887951a66094406680cf0aa6155411584d3009a022c017850f096608c437786ed0ed21e94347877d0dc6003c248820f022e16840e2865102be17bc1724d338a820c0405e824e8f2319c42f9853108a218842a987b50f6e1e42698c4610cf211da34ac0b10d2a016c0154d2f911a19ec33545e1862211bc23683468bb7176c2f0866a9a2f04dc07d415d895e162c29c415982b207240ae4d1181da0fd214cc2ff0531338e350871a996b3a5c1d28ede84d300ac797826905552b3e04c8390959305bc0b58390956b1f0c379418b88c211dc0c58aa78eda1b263db86c8953304840ad48e18cf2118429f83bb117f15542a5873e911b17ec2fc84ae8fef02641c9474f8fee3a743a78e8e8fef1fdc1ce839b19691fde76483a919451e2e0dc80cc8ee717f431d474f87460e6c646474d81320e5239ec60107da111239bc2f90c791cce3998e9d074e32d2399c3a507563232395ccb11dd20ea474c47258eea1dca391c5f702ce0b4a374c46909011b9e23583030c1219aa370c04506411b7e2c88638835b15d40768270835706ac0e381ac8d771354028832a8d431ecc35045ed807602d22f4c5ed0caa17a234dc3e50e311a2e0f881568d1316dc09582aa8d0b025400d80130126021431fc14b028e07822e0c5b70256106a286c78d0d7513d62eb85dd0cd5121e0218320890704542ce81430813174c1d8c6c30eea1eb2117c5fd0889082e234848280db0c4c03641c38386053408741c3800e07840a4810e80db149405183928013181c170400781be03740f04003816e00b405f806d017a000c00381c308120c3c0048321048e00b424380311b6633ac1b183fd0486082c6cc8dd11b920ec46be4009805a121c18780310962131c2648db3159e33ac5658dd10416170c1178d250d2a1b9c0048d98890f091c243443b88762342243c4871b663d546e644878986131c6e64409838600cc7b343b19ebe3d62117c4d3045e070627b81c10dbd070e019802f006200b47a18c271882311c628830f098e0c841fe836318a6312c62184b50b8600262688f5b1eb1001e00180bd00da01ac05f80b7006200b400480050b8218fc1d8830f000e33840e1823f0162334c7ae86eb0dda1a2434586e10e4a1d341178f5919a23374100806306c6139c0158321068a13241f5840919da338c2ae83e2838700c411f8cd30dce3d742868cdc800f18fc1d8830f005a070c0038ab51562121c34a8f5d09ea346a003c3fd061e001c1b181091119001e11f81a1005a1a147ac80070e4a1cac34486eb1eba2a6454b86948d0b12cc6cd8d931a6235bc2e18f5d0c2a133c3a741c3805a02d404b809903861c8c24382431eba35cc37486850d3636b2391c4b30dce1ccc2688f590e461c9434286890f021bac27b8f5d1ea11cce6c98d3104863d746b786e90f621a6a395cd111a323d74286c50d1eb11b9e1b188e0876300cc0188cdb15462a9c01683b11eba1bac34486e10e4a08bc7ac8d171b020c4434a8f628d3712cc30a85c30e9d18fe018802d0d3618fc6708f5719d118fe34d830f005a1b9c39587331eaa18fa399c02d15922b1469186951e991cae187802d09862b245628d231e961a560ca819b0162078406e86948dcf00b41fe830f000e1b9c190872b1b620d946c8472b9eaa0d8c6cb46e7861e14a4016849b0986373c7a48db115922b147a68d9705d218540ca819b01620d8c31e81e11e5a22fa31fc21b1a3518f631e86530c7d1a6e0198d851b161b9c34d4695840202d401581950d291b9e019803119b6019c01680071b020c441b482230fee2384446819b01621a76796815a8d37086c68b469583363c3a348c2051e450f2e23783ca841b1a5437340078012)) (q (ReplayFast.packedGroup 6 0x15cc2225063807a0212830c123054d417e1dc87430ee1417615385b104e5416e0b481050349416612b8722a0af095c169504f8232413a82ac0e104d9414e095841ca0a3048420e504f88ca0bf42d282570e0f0a6438387c49f8719cc7e1504d862a0c4c221504b88462782824c16d034d411e2d282989e2b3c540ad815902163cb278ac07700fa3cb478a5045810a410e00e810ea0831b5c3a34f5f823216943e446d1819e3d7c0c6418f8da2063a3dfc1630bea1efc0c746d38d821b4a81fc04d09a61f3281ec1210f6940ee2888490a0730f9c2e050378d1e1bba7eec2b31fb940d6288871aa067198431d503183e611fa817c607046a0b927fcc3031ff140b633e847ca057047c0ab502987fa18f2813c16f03514076119901ca04b1d543b750238ec61db2810c0bf0199407e2988fec9f8319f47e0501d84ca00aa80dc16902d600aa80cc1130285405e1518270a02b3ccc36c47418ec61d02809c73f20231e3c2a9500f82da3d6a806c1f10212055a805c655055940260b48105034d401e23c8f9702891a660b385f70d31401632a865d0c75400e11d824aa0030e0c39f83b89fff16bc3354ffd87063fee2a183b89ff3180c1718ff78ade19aa7fac543049d3fce291823a9fe3181c1724fef8cfa1ba27f6c0bd0a821f1a7f5c45b1fd319cc23b4fe78bfe3f9633e863a9fc708ac6994101820e04040154fe180de033a7efc10902b13e8e7d185529fbb07bc037842d1fb711e47cb81429e9f19e47a78fa09fb31b043574fd79e6a11e27eac5f7070610fa7e9cf2f05593f4606083ba9f9f18242244fcd823e0aaa7d5c53f1f553f2e02080b49f93180c0b8826b05cd1b5636486d48f7f1884368c6d10f7d3f1e0e581d902a93f1608f82ac9f873d3c23b478b8f16063a7e0c1f304153efe0b784469f7b0f9c2204fbb8a7e0ee27dcc4e706893ede2f9843e9f6307a47d8464583e204240d2455782f2182422345518aae19142a84fb58c42192c2a94fb388da0f9c7954fb19f422a9c0c74faf8d061adc07d4fad8e4a1be27d5c0bf07713ea679980ce9f4f063c55384769f4b17f42234fa39ede11e27cac4771edf1c943cc47c38f86033a7afcf330d993d762f9843c9ea707640ad4f4f8c421e843b64f379f423c8e79a80ce9e2b00ac08181569a2f014c02a81e08f9b1a3c36d47cb9e6e3e823e4c1c50efd1f1e06685530f871ad43cd471f897a1c7a3dbc1f11f291ed6197841c8f6704ac2db85c107d20abc07682728f6303b42ba8272822f0c0c08b469580821a523d4c3131edd09a6182826882bb13140ae469988961a623d2c3551ebd062e0f4818a890710a424147338062345a395c7330e551e5e1028f148eeb0e8c791476980663d3a3b2c3011eb91c5e1848f528dbf19ec36f424f8602093a118c1fd04610e16185838488ef118423b432586120c92195c3090655083e0fd820e84a30c0412842538602094a131c1ff04c50f8e18683e2864f0c24193432986120ca2196c30906590f7e18683de87c30c341f0443f88c610fa1dcc46707711b5e38b86d68e271c5c38947078e2e1c1a362c7170d891ad638b86b4838b1dd40e246cf8eea1b3a3a2c7750e891c563ba87648d671dd435946c38eea1b0a007c715001d1a9e38a86a68d1f1da434747518ed21d423cac7970f291d0e3cb87428e631e5c39846f78f2e1bda3aac7a90ea91cbe3d4872e8f431edc3da47638f6e1d8a39dc7b70e751de63e187788d271f0c34947618f861d8239fc7c30e7d1c2e3e1870a8e071f0c381478d8f1a1e823b3c78d0ecd1d7e3c6875e8e6b1e9439a475d8f661d7236ec7b10db91a0e3d886828e931ec43a446518f9219423e2c7cd0ca11f063e286508eff1f2c328477b8f8e19423bcc7c10ca112463bd84908dbb1de424846db8efe12420e2c6db03891b6636c81c48daf1b740e246d38dae0712349c6d30389003e349800e8d1f1a3c00746878d0e003a341c683001d0b4e17e82d2887b118c21e440d88ca1032207c465081d0eee23383ba88eb118423a4f8b88d63e2a7bec3031ef908be235822e9ed311a47b44f4388da3d0a7b6c2031ed93d8e1818f629f4307bc6984d9f8a26367a564c31315912b3e1898ace9a2315d4688474d86261d327cfc1f30dd11c8e17e87228fef0c4c3fb46bb86121aea370c30f0dc1121e18784868e7b11ac39e4009860600221e7c46f079d0c861878320888311ac220439786260e5a1c8c31307210e3e189838e9e4f081479343c988de0f221e6c46f07990aa618282a8855b0c1415642af860a0aba173c30305cd0b8618182e085bf0c0c16f421584020852136c20504d909c6102827087eb0c541fa434586220d1220ec46d0839106e236841a854f0c1415342ab860a0aaa13ac20504e909be102826e84e70814139423b840608ea1a3c311068d0d0e1888342867f0c4419f434186220d021c9c31307250e561898394882f11b420b441988da1062224c46b089111162358444888711ac221444788d6111a78fc3131e3d11fe234847e88fb11a423e4f8786223e1a7c1c2c11f05170623685c0835b08140d64689860a1a227abc0431ead3e7626085969f3704dc6734f99827e3e5e3b786c18f521b027cac10902a91b5636a81c49f2700e418c4f918dda0c627c7c49f0b2d1c163d487048f4705b40d1471f8b0e0c6438f87a29eeb) (ReplayFast.packedGroup 6 0x1cca055ca95043202ac3ea81ff140510de25a828121a507fe18488bd06420864503836f132a26141a486610cb607340ea804f143a292421b8a8b145e2a0454984d1096a170c27b878107ca1c5c19583b7081629f48678a670dd22a140ff855f14321b7422385090fed10de0278349060a00c4577813700ea1a8c286875f15ea0b1409b830515fa2bdc21b8f2516ba1ccc86780d715d12bd6018813701f62b42577c04f06922dac5bb84d115ea12d43c484f714d7085c57e4a49940e0dbc50e804f130a0d2432d81cd07ee439c3748a6b15de29245b58b6515ea1cb438b83b721c62ccc1cf824716e12bd601883050d4e01d409a82c515e92bbe018804f026e01d434f83e50e922bbc5ae840b01b22bce195848d07c52bbe268871706560edc20590e316ae2cbc4f2838308422332535c66721ca076c20e830515162a0453e840b135617241628a6a943b013c1a483030cb60c1433385bb0bc616341fb826f143a2a2c5408a7d14ce134420580db0ac628b619583e314431a343944a1d86922aec018804f026e01d4351875f086e2ada3eac7d515292796467844b11a9265645e8321043226141a490e507fa0fe44ca87d5039a196c37481d50cc2111433385e3060a27945b58b7716ca2d4c268855d143a286625a84f70f0a1e342c1845708a227ba4f2c1cd0cb61ba40ea8661088a199c2f190e503b6107450c8b7916ba102c4f2865b0cce178c1828a1c9433013c32d86670bc643940ed841d060a28645b1840b135628761628afc9433134425a85c309ee1e041f2871706560edc20590e3165e0e0c4678a0d884627ba4cac1cd0cb61ba40ea8661088a199c2f181db083a28345138a191439261633390e503b6107418181cd060a05541fe83f920aa2aa432d86670bc62aec1818305158a2b4455b8a9b0b86102c4aa899504ae2612503d0e504360df2055ca95117a0c8487286610cd2077c0ea80ab07f2111450383711655281e1fe88bd04360fe40ed81cd140e085c0ad4a0783aa1984222865b140e2d941d083ab16662dc428c8539072a18e401182f9021d28665168a211432170c538c40b13cb279422589e0940f196c33385e321ca076c20e8305042e2bf44d58f4b15de102c57949ff885210bc43947d990ea20fc211887881572a5445e832104360d2454a90e501562a045458a7914e20dc44ff802f0fb204ec10b8a6a8fb3013c26880750d3e0f94195840b14fa0fdc54980fb896a170c3d240ab952a08643338a9521ca076c20e80ab143a283407d8139042e281a07dc0a721d2289c50e81cd03b6055432d81d50cce03ec50c83f7034a28b42f190ea81f707340ea840b034a2202055c1cd03b6055401a8a9506920c0c1828abb026e1f5402780750d3e1a8c28680fb0156034c3ebc26d153502ae184803501ee02ac3ec868281f700d403a86a30a1a035c07d80ab01ed1f568728aa881f7035c0ff8303060a01d434f86a30d0614343ea87d704ae03ea875c5c311092cae1e68b4721c60e8459548bd860a00440098045007e010c18e8215093a137451a8a61117a280a874c1831441434e2af90d2917b22f41ca8aad07422afa45ec1db0cb6073433390e702aa178c5628abb15a20d7409b85c31179439e33081d507ee1112872c3051713139c031821495fb2bf45c48b770b8a2daa5c4c5c90b8e2e2257ecaf515ee170c57e50e3860a0e3c1c8849d00360852870c5190e99437e261836f0dc1437604290db803602d286cc13b00e9435e2688324a1ab01641a250d38b86161a868c929056e222a867c303060a03b42ba8274a19b146429c437386e6432e01f8320a19326ec15b897ca18f15ac13750c586b20c62861c5bb058943061aa84d1217f013c1954f59869a13447ac50bd89b60d1285dc56301b60f8a85cc89d089a228a85bc65b0cce17aa85ac65b0cce179a859c5410aa53d362148f4c8ef30bf42fa8778a163252417689869fef15cc7fb50af8992121a856c6e92157195420e50a98b3a10942e550a78a821552852c51b0a713fee0608ffaa14704840aa505f83de02fc82f8478a14305e43048444a13f19ec2c885e6a13b19fc2f3500783da01bc803509b8cfe3e7a84cc2f51eb5425e2da82aea12b19cc2268476a12719fc374509183de11e27a6c1150b3a1032664c7050e1927ae22e87bf85de1efa464c42f084627aa45dc8c911aa22ec21288c4919333247a689e49173232445c508f885a10ac442508d830a061c61a49c9a11a272421089cd089a275a4e4c90708b62722846c42b083e278422689ea919310b4464508b8be63f0a45cd089138e10bc45c50898842108c45e48c98856107c46450878b3a173a749c169034503ae64587751d260ea476a40e781d6039c0f0508588422202841ced319860e74751491b88ae1164225891a9e130f9c20b4e9f9e123a7a7edc67703da10bc7ed5081860605b40f0501982da0b9280bc06f20313c5e78b9016a08f0464823507fa0aa3c4a807c2f7201d41f60b68f62a0f707cc354507983ce19c4056901ea0231de4808478b83ce1acc367878a9fd702b47f55077817e3fae0f38feb20eb3cd406650738206042c0155015a02a0332838c3e708354196832817304d941be2628596a0db0134107414380de050a832c1ad20ca09ba835c0f503ca0632834c1e91fd518862f98620a0cf115c22e891ca0cb))) (q (q (ReplayFast.packedGroup 6 0xe5e28e83969683145425f84ae967301740f04b3784220ab2598cce504fa3532591cb3716462cc41aa8e9a96472c8c5f84b37966e2c8c5f64b379d0a2cc61ad834f1d652c8e606834d17f51f967fb82728fc71f8c3f284ae95b3108456c48319062108c4194b198a8a12ba588c0bd20ea3e821ddc0bf0a7e0eea584c6570cbe18d2575c67b0bc52b862258fa095bb07a40c64ad98cee421a130c55f04c12a261a68f92918b04dc4624a7788d211b423589110896244a538c56907e928b62b58596944b1154489400180020c6235cc6a10d712866041815a93e73d0434f49dd8d4e1cb23e5c7cb21ca227a3e5c421085e226a332c29b04dd1966263848689e707bc3e5408d889627ca01bc08d21c600dc1d58ac2899f14ac279421d805e1e9201bca57152200dc25b84b5145a2c5a01bca57011a2a448808b6121fe2b8451289dd08d611bc1c785090cb22c5c01b821d03fa133a32cc46b14ae28944ee865908d219941fe8b8d17022dd42f1855d0b862862516c3fd17192776236846f09a613444ee46dd8046043a267c30d099e1b747aa85630aba0b1c5759107171928961a490f916520d445ba4a1381c2043a506d03506311b460f386d0938f102c4e349dd96523e1c56e408d811a29da4e9c90d089e274a046c08d151227741d08a571682284c50685c3166d284e32c86650bc5283652b8b3707f22cc45968a0d144a0d741a88a1321ee2c62512c46908da11ac4e689d3138e4224227810912192836234846d08d60d8c5388b1893bb2c240464787a0820ee21eec7830f3d02365448a5716722e0c0468a2d2216295c5c184b50cb219941fc8b5b0bc62da42e183dd06ba0d4451290f716450f76884830b08d211b4235846f13ba102c5918f8721ee2b6451281fb009a13dc3c087870d061a941ee8a0d00e92776236846b08de27841c189dc945b44240008005006e00bc5888a2507f243dc5ad8b6916461574205835114594426236846f09a6134456c8f8716452a268848a7795120e8453b510987fa442459c910b873a2c42884c3fd16130e841d38b08a20f15ac882c0e104e543ee01d8084970f014426a832896fb3de42e94b3d822a07b421186731f3211d252bca57170e2cf41cf8b7ca1ef11b4237910494af43dc87d8a56a20b01641b38340a1ef43dc5be510386e2432a87bcb8721ed4406236846b08de0e441c78023094a0fd25c3c46b08de2e1c5678a56a1ff11ac2378525814614941cb50fd8ad609ca5c3d0fd21c62e1a87ec3ab16f9234622588d0a1f7091c5c350f988da11ac237833f0682127400d8396a1ef0e8459e50f5855e0b12879c46908de0f527fac0c11fe943c610c82aca1df07a487484768ddb1bb407b50ed886a1d7438d50eb8cf23e84874cf6f0aa9439e3c68784a1cb10a44b14d11862a3442871c46b08de437628c838ea1a719f47cf50cf8c1205e41724fb980c63ee2836cf790b9d29e615e82ac93ff0d5c25b8a788fb327fc3ec503b8746301a7bac3ab17892e2e5d982811751176e29c849d0a2e14542ed8a948ea3136c1a146fd8ea21bf25bcca2107bd2dde2fe844096e314641c94b6b8b0614c42794b658a4a0e525b1c4d106aa013c1944b5d86aa3af25abc4d320d92d4e268835509ed2cce14d8270965f125424983bd06862cae00d839295ef08cc0ba82de95eb10c448e4aef8b220b12576c13700e912c65518a35048e12c235bc6830d6d2ba61b4850695c7127c24b8506956f00ec86e4a9b88ca0f8a54ac4bf0a0d2a4e181830520a92a2e29887c6950b005400e80849503005401180b494fb0d5450e4a798b9213da024ca9504360122535c973056e267a533c4a50475292606b80d91536433c55b4a2f8c1e1b6a4c2c3e5043b1c6418c40498092087456284b71545260e24e8538843b2a54024821c8e871d0c3ab48bd822a421c1d8c3b1027d20ae859854b0ec9087641589850cb6199c51788bd149217ac55181db039a08744c18154949320ac4c28aa3145e43945548ac5069a292410e89831406298455d837b026e2262524c82b130a28bc85b88bd860a22f47a582c5153d22f64c2895521ca2aa45518ac5069a22f454d812f1eea29844c18a9f0b922aea517cac515a228bc4aa85c3157528be32d8667042e179250ec04f00e926562e28954932712942cb4985954622f48728305158a2aa454d834d13262a7c10e8a030066013c4ca8ad10abe0a0413f8a611542261430683190e421c74353878d00ea160c503c12f218526161818984932b22f454d8993153e260c530827d048a2a824c1cabb21ca2aa410e8a03009e00cc562834d09a2260c38c83fb07ca2adc205832a93270c0c13d827904ee2b445308aa10c66261617d81a1157e0e9c51a4983a1ca0c641ac8e86917b0c0c182826f04da127c00e821490572a8c258cacb074a2afa12fc49d042902ae29280a304750126055831b152a02ac25884c30992131c1828493042a015c18184950036125c00e827500922aec12f8a02886f40ec27b425fa1ca199c0ed841d155229ac1a9865b0cce178c1818305138e20ac4c9898308162b141a98309060608ec26884f70f020f9438b83b7072610dc5768b8b15c6097c28786dc886f0d4c26884f70f0a1e3455b8aad15962a6c1fc839f086e2a123eac03114c11cce24e83928d7b2d1c0c18a7883ff035c14084370d7a) (ReplayFast.packedGroup 6 0x10c44cd51e58f2a153a8f1c13719e54786485842f10fd477e188830f06f547760768404a3b70bcc17251d98e761db28ebc4c5145922f617288bd05c12ff633b8bfca3ab115c23b4ad98cee108487b8ad8a39b47344354fa783a207640528f2c9d3714741df838e9d2b3a6c0db82d2991705bc322477583de3e9a075cc8b01d61dd41d583a71d293e9e05684591f4d474e1c18ca2a3a321ac178884aa39f014410751cd90820bbc42d51cb83921ba28e4c2eb05da240a8e3c4510e814716176898e9dcb190c45c4e2f83ca2102715ce2b0b8638ba713ce271dc33b942e28ee0a387145429c498192ae0ad44c051c192762484176892aa37f05b417982e2931b0bb44c651bd8a6e12ba8ddc7a10c353ace7598476a35346a445451b9909646de43482b9106d44a689488689d1b3a34105512d80a244b242cc869106e0adc42c51b583de2df28d9c1c7041546c6298893a9283108c4a0493f885e10a449f47d9825e1f62071c0e307fd46be3d89107080146b600b8025016946ae1998064a1b7004486d51a9857225228d3cc9b06aa33028bec1c90559302e605917d1c4d094e0608252a34b19bc4dc4e379c2a38dc1a68e0aa3470b9413951a185d6263a8cfc2eb130d467611980a493d343f43d88404811b02344f44833885e10c4414482d905a20cc21687e8a0cf23f422989ae93d3419c4fb408da0ce0232463c9e9233a231c469519d885e10a44f148c78842231a8cdc4df068d46667a08b569f8714c47e1519799d60a046a951958ad609c28c9c953131a0bac47f51918cee26d28c7c44f1361463601780311869462e1f5841a9d5f302c75783551dc146260f481ed10f9461e688840291df23a4475844d11dd46168c2835706ba2f828c2ce4b06b22faa8c1c2f1137d460673a8e4706b62f9a8bfcc0b1d2e0d3c757517d826a341a8bdd0531171449e8938952a2db124c8b65113a226368200fc01f003600441088f2f00c945e64de88ff05de26328bbc897117721f417888b6917322e445d4eb99d723bdc1aa8c16a2a739d4729835517cd09a659b82688c87454c3214ddd89a637728bac8b103ca23f27a8cf5109be0dea49ec42b084224f28b9c41f122945c62158421132d45be25f84d6a2db12542a4516b8a3a0e4a8b4c095012607828b3c0110026031a553c1e9154d45968a883fe825704ac8a882aea2c70d6c5d04f399e72165a77dc5c51df545861018205102a41b4400515f831a1ffa8aec111055d456e0e482aa9137109444d4fd5893e12942a4476388ce3f542fb8762a2b3165c78947c183a208ba23ac041021d06361008205055104fe0f284750ede1db436086c9031a04fa3b1c7630f81135e26b85069633151c58c4f979f2e04f28abc3ed1705455620d841702520d0a8a9c3150622105a8a8c205062a15d4257514f8a0a17aa8a6c2891b89452e1408d4c8c873cc420e45d599b6337c1cd8cea87d30fa47a145d18baa190c2e8514987d2105a8a3c16f0349451606381e0a28707a44205141824241c27fec3ab191d1d067ea87411ff9173e382829887630ec42e7513f81ea2a9a89ec67708f144ee011801d018d44e609582ae95bb03d4178906908b61dbc3b686c10d9204f40db8adc954f0bc45534f7f9efe11da89acce9226a373a65bcdb519c20a046a5407393ba01ca659ccb30b8a32da89bc0f5027d44d61408d50a267071c22246a183a20aba343c6a10d0d44c62ce840e9d0f19e423c4bf39d0e2fca75ecbbf1b0a0d6c6d84c0f9d7a303a897c42d085e267a369c6d3027d44b626a832ca25703641f14ec382560ab2610cc211d520d3c761511b85ee18ea75ece9d069e3ad2759cf3501913a360e4841c8d870d4c75946219db233341ce8ea8836303a488d418f82ca063c31041938322306c601834b17f106460c88e8d06a63a8a0c8c34f06b23af20a0c431028105160c881af032505062ea87ad0d8605140d88140831b06dc0c64aa788b641a4553819293d327d446c842313d144a642c82b51095449e45982b9137544961408cd2a247366c66e82811a8d44863d882aea23f00fc0424b7d8cee2df288ecdad1b0a0d645df506d82f20b9a7b0cf611b4e36341cc8dc8a02f0e9462044098b3e102480b4b8b97162f2a5fec57f20da11e25f9cc1917fa2fca88dc2d504e544660f691189fbb044c7ee5119885e167c089867708f21dbc36087050f4e3a6c09f82810b9d445e337857f0b9d44562cf81130f91444e1cd8d86a22319dc0f6842f08f1443e6da827b1a954436372860f0d75442e885910d17720d2c5dd510d86a60d646c0508b8026422a885cbc31b0e0d3c6c947ab80622ee2398c7310f553e667cc8478a213001c08750ff86aa0d6c7464b7d88562df423c4f619ec20e6c1d28da2a1f30db402c8750a1ef3de423c50e58f4e1e4a845c01b01094226072827093e727cc03948bd81d209c234ac2010d2912ae21488bc84d312ac1345027889a422a803c42d200d20ae2a0882a9e2f017c78b501783d6405a5a0c4d716812c460f78b10951312dc54449ff89a627fa7fec0c11ff93f560b38fd4966f049c59b4a79823e29e254cc1f3204d1da60fa8a98860f0c1c3b44f2b88d63caa829c5b720a5410626b84d90cd50dce2618372a06b130c2434e9b8b3e0a625c6c3e7170705bc2224b81850e2f2a5b4c06106812d6e0e881c90349)) (q (ReplayFast.packedGroup 6 0x467297cc1e9089e3dfa97bc4e30b564352926d24d1b1d145628a85170cd545168b49144a5eb0cd4095c5b702554bce3298576a5e316b484f52ef8cf617aa4c9c49513254bb607685c0a5d70e6c70e52e992fa22cc1598952a5cf049489e518b8b56462a972c6630cae17aa1c5c0c3071547f68fe8d8d0966362a971cdc10b8a3712970c65508354b7e45b82ed114d4b761788990a5b733a413e8d50a5b30c4419a83e9095d4b5e6b385c31ad50e2e1c583caa5ab1ec434452cd815a238a931c121227b16ac20d513982ca10f286cc1ef227941661dc874308193e467c880f8a08f16dc89c4cc985da095c82c8cc9208d2de609d8a1c96d7013486c4b2f96f243023a9c4e7042e1a2410a4733877a2da2267d2630e510f8e04e83c107210cae4ee8a1c801b102c26883090b8615741f1800d00160cac39483e50d2e1e343c08491099e160a247cb2f077a0c8400880130e660d0a1f1c55d09a212e420585c307c61d2c3a485110f3a2daa038c13701b20c3401a804f06a6102c3a9848f091a0cac39686bf0d4e003c07b80a900e11d4e09b80d9006a013c20583e3259a1d4a969c3bd06854b461b783d8a507013c1a9840b25060f82967c3ab1a9d4b3635f86a701ee02b40384a1983ea047c15e8a18a47b16b491e52cb83ce02b47f6502385e215fc312418f88aa063a21ec1e9089e34c4811843c9a7b34f42cb48f391c6472447952c98cc2196c31c4fff897e14e2545c46d1ffd10563388a8a8367125c29c40d1882a0d1a065c0cb03660342963c2ff02261b5a962c1cd03b605527b7cf6f1f410a36176828ca587091c0d452c18b5a17aa95fc42d08f14af62a090e98cf243a4848516da2da470a95dc51907294ae627d8501095d4ade24e838ea56b3b8c76283a3195d4ace254849b0a71129e25384990a714ac62498344a55f127424a8506a55b16b415552ab810605627d7c1fb009a04d47d752a9877a43e2341c1fd01161a0a900c1fb24011c0e20590c08dff131c866428d856a095c2fa857f0e061bfc1464e9583ea055a381c7030e163a522a7c61d0c96153a953c16f03e6069a952c0bd20294a8e2d58416a543164c2c684aea513136c19f520d87ce4834838417782ee4a22936c03b24d94a7e090929d83e2055294dc3e506494a663169294a52f08841bf4979915e0adc4bc5295898a14e2949d285095e0e1c223529188c611944d3528f8ace15a45c1528d82f21824171528b89b6435293dc313098a49ea91cc6570caa48e2944c1730055102615b8408a50f072423f4fcf82f23f3a8d9c67d23663e92942c6010c0a12ba941ca21064d4a0626c85af095d49fe33f847ca4fb145c28c8440a4f714642575279848e28da93bc5fd24eb19f431c409188ce118c0488513070949ce02180b4a4e319fc91d526f8aba118c23283dea4db0264015526b8d1a4982934c46508c204dc21a92610e921d6a933ca2124c149963af8728a1af119c23290d6a4c71d7c21a526188c6119406c83e0a4bf072420c525d809e0c9a92dc01d042209b2207ce87204a103a92cc67f1ed148660609218a4af0c142d6866a881310c42044b6581462d92928c06324a149560fa847e9e233c4410a5253991e326c1a68cc0a4a3139c1a1489b8862226a927cb8b06a6448a926ccdb05023512925cff704dd492622e845111d115c62b8856d0cd5491e26383208dfb159c2b2866a84c3157c06d82610dfa0f8a922c64d0ba5490e2d485a7095d49062a08764a37b14d48de523f8a7e154a91ec2c11f8948ee2d585e2a4730cbc3da81d9079944c608a8429226113fe197837c828707ac0a144f989f213fa848c679212113fe27f888ca46f19ec31a5235984e0a0461d5125a24a34a2224c5ab08390fce1f98448a46719fc918c3d108f948be271866aa45b410428350b1a1622682915cf0f034929c62038a71080148a62a091f08a971504128854b23e319d48f852198a863fec90c8250a44f047c0a9522589b6141a911c109034d48862c8863ca3e719d48f9521f842e0aba90ec0a70495486e2c88aea9feb3fd47fd92198e8a1be207fc1f50cfe082a07cc0ff000a03e2877c67921dd485e1c1853f0ce214c422885f30a9a1e6438a8745087e48560dc83b8a42707440ec80a4a423131c29c4f9786223e5a8efc9b908aa26ba862c03121893c5e0728f16a34b19dc8d24e2f83d638ba8c8c675232145262d791489fa3150c7e851578c02455a1f4c5af07d13b0e2db8ec2a0fb0bdc83e478788ce1e1a2edc4bf0bb53d468ef8f50a31346247434f9789be12ba418ce2d18de0ea4704482f83da3e5a3f4c3a718dd1f8e3f188310fd11f8e3f187e7085220ba3f1c42f08421f8a095c12b0b8105ee04f82d901d205ea74bce97074e32ba907c32f20a548360e8844499470e646515205a40a30fa905c03919c148267ca91efa3de26da7cac6791f2a154a8c2c4df078615228c0d1852301481e5cd834d174948166b6839d1ae1480e7c58b7093e701344f9520180a21f328ffc04d009e34628fec4bb096e37328fdcdb307363672722cbe51cd60d6c72251f999ca04d46b151f7809e013462b4de1809e01346f051f598820d3c62151898cf243a24bac2b712e945d68c49174a3e73a1c27890e8a3e313c42aa51ef935210a445851ed883a22e27b7cf6f0aa147ae1a78c9ea3d319e47d151e7885e) (ReplayFast.packedGroup 6 0x1ffa808c529259531563f58c551f47081410181191efa200417587fa99ff3dec3ed4c5598aa20623e4c1190fe20c041028201038a04443e44c5598aa081410181191efa318640081630fd531563f5881d0cf21dd43e847c9a00a0aba3dfc7f1017a0c04102820118aa318414a90148b4b081410181191efa200208cc119104906be22a906a823304643f88301040a080c3e8881d22c2150433881af0b4a06ec0af82df1002058c0b387eb102a4cb41258a990a5220640d490111f463e540f8859926624c922d2c119035e207433887f10a821f4405e91610602081410085a50ffe411c98c82bd102220843ed84650b3a04543e445a58ff604640d7881d0fe21f4405e9161040a080c2d287eb05e24cac40091b305c22054329846308aa1b5490e87db1ed220622d2d31710020bb499541af8fa2453c0f587eb0fb64c5c15e82c310021ffc3fd828d104104663f88301040a080467f88250fa220743fd8811017a15043388f1322b2119416487ff0b4a04640d791610f92453c0f787eb0f7e20628b0c5ef0be617d48b041af8ce21fc42a08205040606bc0af82df100217d40b1904f0fd60acc99686450fb533fe10288250fa220743fd8f1322b216ac67f87eb262e1efc400881905da07bc99693310bea4872998c44d102a3c848384cff840a080482387ff0ff60bc467f81210fb60acc6ab4cff85e208147899071083620541fd84551aae37c413c8cfea65f0a5c0e2532d8ce21fc4053901e89ff0f4427f532b840a095c6a15159895a081424d9158a63308141009318a44707c4911521d8fe2080c7a78b110a524872994c5910bd14c9e67582791aa54c9640c87db08462042991cd4b1abe09e4670532187ea100a3dfc4ad09361efa98ecfbf0ca63e7a800c81d095200941c99001263a1f4498fc7eb015a079c406853f017e105441250018fa21fac05681e7101a14fc05f80cd102a4004355531d8cfa17f4075844107ee18d298dc20504060bd47be5319857e0b2298bc20504060bcc3f65315815a30fa8d9c179236518960f981a48c4718943208622a627099417344f98032164432e84f915d54c3e04c8fca93ab2754485845513954c3697d8fc48ddb00e4376517f8cc6195c2f14e858b5213a2376c6ed06312fc68bf8bf11d0a0d2c5fd5215816a3f2c01d90a2a40308f417351d389aa48025f8cbf11d0b0d4c1ac8e84a39f0bbc4ab4cfb98fe39a40c18cfaa37707a40f38864a3670814101860905cd453e0f387d09d6707a422c80ad1d65420e8418be106aa392a841c34f069a2faa83ac4bd063141361a483d89e7f150479f4fc18cfe0f627dbc65f0c713e6633f914e9e7f081c1284eed8b5a0ab276ac65d0c711d8e17e86750ec51a1e3438074881319d427884088ec714fc3b14eb583da3e6274ec2f91d23091c0d54d9f83de3c8a655c7450e2a0e0c90a8fb6992346ec3b648278c1a165a411c3cf07a9098e2b18262903f07c40d1881b83a2055a40bc2c32555202e0568b108feb075c33542c98b5a0aa2131c0db0592098c79f8d9e8fdb05b416f47dd9ca60d3473a47d3829e0212189d08306263a441d18c8e8f7f426c2cb4741858209c2189c39b06250c561ce8cc086270ea46534311842a08a2187c65d0ca6179a013c4d5239d0086225874080330c4c413830f10360084013801921a602d2187c313104e1efc40b8021014e207c3fa87d308962c42010c0210626209c18a881b0fa602b486987ec8043008418a881b0626209c3df88170cfa114c7cf87ec80430c5440d830f06223274648802119620f44405834b197d0c563e981ef0fea207c2a08313104e0c3c18a8cab0a5247a43ee83ff0b22208a409c0bd093307bc066431389320c4c40d8e9d0fda113498a480f814e033224cc4990a520c4c40d86730fea32ac053880f0fa5126624c881e901f02f4253c1ef20ea11da24cc31310363a743f6904d102e11343fa8541181e1f4a189c60d1026207c25385311956029c74e87ed209a205c22887f506263b541c1880f07a2207c3e9880b0ce242cc24c930e90273a743f6904d102e1144306881f094e14c477447dd884210bc40993130fb93a7640f87f520f21f4a655c30f062603aa654cf330ee211da607c1ef1f291b5608982ff0daa41aa401c675210d1efe189831516ed128629f91e889330c3c1888ec1069e3a9a010c7d3101e207c013801906260c5401093170932434c3f680b509422ddc40b44a18fa602b4189838308a632a224cc80f103e209c25386710a6212643e9802700320c4c18a87ed016a117405687bf1956200c1c1930c8933207c298880f0626413440b838308a23b52010c80f103e008424c830f0942006418883d310163f0441384a70a62303c75a8e9d010a0d3407f85071dd93f063e9802700320c4c7e091b30fda02d440b80ad23a54c5e187831103ce07ac3f687dd01060dec86984eb104e485c98ad04d102d47ce21591f2a6270c4418a931182421062987c7990d66032a986cfcf102d4c2e0e881c9034d41360b7904ca6133a945fa83551d114c1e87e87b101d208ba815c2c120554c162988f94a60707c4840514783e2451a980d30119da09fc66a530184fa0a246aa47318e6210c4215889e8e63257c217889886c31cc41b052ff877a2dc23d1c2f30f454bf697d82aca2cf0f148b352fb89c616dc86a519d82ea)))) (q (q (q (ReplayFast.packedGroup 6 0xac40dd82c9104106ee0dd82b30ffd06ee24582b103f21f4424d811905d21fc41228821103a15042be82f90ffe209412b867122c217a427590a70f1e2ad4385876505a60a4c0dd87788afb046416382fb03f22084158849b09233ddc84f448b8ffe0ac40fc87f10fa202f424d8301104220743ed88010a8246cc98b931b102a1fac412846303ce059433891611ebe20442d5843da4c642741ed843d103109762d585e683f307e415882b505721fd20fcc7f10fa2126c4068119101608841118245048615f440e85410cea1f3c12e81f91dfe1554872848a83f313bc27681f884bb2e44612825d1845122e33a85bf0b9a13bc27681f91722309412ec5bb0fe202f4608929307a220641d58f3683f3097402681f884bb080469341f9840a07e41018d5518a6374469f802f0116143c12e8b5704b2096c3e6425d8dca122c347825d0921281e2888b57051e281a2dfc5bf1b9d16061e892548afb04644058243048a088c110880d0b0215f41db81f90402080c5c68bc71b9a37046918d3b189e013428783a31b6236941de8d9706120d4c26a8a2e971b0edc2e18c4b1b86347c69b8bc30746134c287804d1b4236b41de8d9306120d54517480b823209141218d69187a201e1d58d64835f05940d744a9a476194c5c6449b823212b424d84a90b2e0be424d84ad0952165c4068807229e20743e887eb1032116440587f0a29f0f448164807893612b425485970fe22084403881d0fa21fac2a09243229e47cc40c52939042201c278881ca50b07c4322810910354a06121872a895312a42c89280895312a440c52818fa220740f787f10a82446441251ad817a3cda254c80d246619fc08c82451f3e46b433f81190936009425480171f3e0c842c882fb23660e5407552358cfe0f2c800c1cb041520363f8881d20021f4440681ef017a19e43a3873f0d6a1dac3c780cd08ee0eac859480d8fa220744068fab20021fc433c92350f3242cc1cf83a3162149b622c880aa46b1fc440681ef017a1acc06686790e4a11dc1d08faaa003206480087d1103a4c7c800882509522074012839302321fc42a082e90f224c7440a5001a00248d43f551178852167415c9116940f13dc5038074a0030464121824502fa400440c52438fe202f42a084810b221f6c88a8820900703d4401523585f20462917c34b193d48766f681549673018459c478b815a1e2a698c4571a6139ee730839f1cf546f67d381a4a1c343841ca85210c753dae0f88f6b034546ae1398f12a2bf35fc1408d42a0e3031401547c187ce1f048384f3783de3cda2d7c41720a616bc1384a2f945e0ca28aec4a309ba136c8acc0650055150e15e910884a7150c1294cab88a214fc655513f8dd20724838511988ae4c1288ac1eb00de1f0e3e191f0a21b0be40d550a9a21a009a576c03115d9137e26f922e87e30fc42b580ee803300648de507380324ae2835c0192541407e00c926ca03b0064949501b80324a127e9c019250105de00c81769f4f006480d4fa38032490a7bfc0191fa51a7600c869c9e6300647d34f2f8032407200fc019003d2c6600c8b18968300645a0410180320402796c01920e53c5600c8f148d2b006434a4d2f803234ba0aec01902b9223600c888c9be700647974ded80323cb267fc0191e6100ae00c802a895f00642574c5589e242a230dc4510c3515362a6864d0b95186e29f85310ce217cc65587bd0c351f2e3e58954960748d46294add803213d429192a08fc712b424d84a909461f8a3fac205040233fc3ff47c785e6043a3a9c22f05f51c8e0ea87f48dbf19c480f469983da4afa2f7c0630ea516962fe863484d312b4134455b82e24c4a068c4e301a10fce04c927282e705cc1f9438b8a8a0e2a247c363091d0b3e0f48f7e859b07a456e42698b6209a214bc1e5227d0a5606291aa838b0ae488c41198fa2207408c81ef03d6156a08cc7f10b4a17bc08c84ad093612a425181c5052e206434c8c55102a17f40b786df171a19143f141c58fe202f408c80a7048e0334355870b0f8e071414a846108c620643df8814838b16940e285ef0232081439188150e6e3cac6f883a507ee37b214ac7f10a822ad43b28d33017a169418082cf0d260a5416687fe8f8f1fc42a080bd019a1aac55a87651a6616940e28301040a2c0c6f987c7059e19d43498821052a41aa2adc7db1f462062166c7f1017a04641808205040240148ae9014852f17bc8698118838b046440e87d10bde44540e290d31031071627587f10a8202f4102820302323df4400830108c219e40f785550f321e3c55a8d330eca0b34165855b038a088c2cc829722bd445610281190ff61f442f790d31032315488a810922b24c044088591084220828acc205040604647be88010bde1fc47d986991029445640c87db264a10bc41085ab243531560f78c549f47120408c4c558fe2150405e8203212247a43b885291e66203c12545ef8bde1faa3e4c029002e120408745ef8bde1f423dfc67d0ee517be7d181e70fe202f408c8c550cfa08141018f7d18c220743df82470c7a18ec80285790bde17f440a84630f921ffc88a85911041445640a84630fe215041808675222a200e24087da8f93081410090470f924c641548a7910221eb441082b10fb610a440147bf83ce1fc4101824b0a524b2c05686470cea1efc410906ba632) (ReplayFast.packedGroup 6 0x481c1ad91eaa203116c59e50ff9912324c1aa8b98887b06b421e43b988a60ee2879c0ef005542ee85d89b8a1cb145c30184ae95172a2c2d984ae9d6706e47594d2f9a5e26da871c59f056a2ff2813c86b10c6409c43250c999ca452c6e250c5a18a32241a88c92a18b0d5c9174d81a18a36041a88d8aa18b0d5c1a58d96a17722dc21189aca13f0cd42745097a34e2e826fbc97b1bee26da841c99b00de22c2840c1ed106d325630384ae971f32545c78139174131b663c8c6d073e31d25cacc95172931de63985c318ed1f662da85b1095d1b563ec86d48a431484335482f905e1a624e8c6750cee27427fbc5d90bbe19aa6c3cdc11b0e0d346c94e83978637041ad8d869cf30d741a88b9a8e1b1f4479346318e1a266a315c62b0c6219aa73ac973056a267a6fbc2b711612eae5d5813b21012f4e5e98df706b237ea6ffcdff1cf23a0c2e38e749cf317142e48e789cb7396c63f4e4b9fee392c1a88e429fef0d2c1ab8e569843308487f8bf9069a300a72dce690742396a2f2cfa30bc9380e8418ff71c8532ce6598c6e991f33048b18c8e9bff380c6ff85c31bf52f9e274888c86170c241858e4e97572eac09c8be6a10304d467e504f97a6478c6fd5043840e01243e882a50a2a12ba820c1d30396069a7fcc65d0ca61792376c137218a1bb4390800b0d4e2bb2611cc2319c137562698dd49fef395c1ad8be29f27131c865426b84d612ba7c8cfa30f893d7e6bd835b176d3cee1438d7e9e3f139410a4f119f4e078277fc0e100553bc687e826f02462e326d2c88d0c691a2e6f6868a9b433e9c0d34d5587ee106211cc265047200aa697c2b512f51cc639889549a2f02840f04cf1814a00aa630c2350a4d30ae80d8440984b0a1c6e2412d81ca04b2611c2871b69304686488b2971b3bb415684d90a0d2dd630c86171de12d8685080aa96a333fc20c4b39a4ca10ca596c5ab22a91c4e3898954965341ac3c84b178142027431f4af385aa0b641254add8fa209c2561cdb31b5e18646b94a91a036111a4b1c7b10aae3442389c713085610944b14a778cd618d418182fa94bf30f46b2818319ad296e22d844d1211295e0ba8a4d82e200aa523c41f1299290e5f3834f1ca527f6020814702961fd44fe80b5032a1f2251ec0a1072928e6182811f03c128ce8af8cd89187108421788c294430f9c85049fd83761fd402081010169017e090815680b7017c02d81e093bb074c5648f1f0a8a0f324b4c0ed0aea2cca4afc4b51e75256e84b812307e9231625e8f92904b06540f04821813e078240ec2c302b120561c983910a421112401c1e11f4e200a408c811102a04ec40cc13719ad20565da8139175120468fc8bc2806f00dc59c4543806e150a26fc03709bd203601b8adc901700dc9254803806e4422400c0372289145601b85148fff00dc98147e5806e1f923fdc03724591fd601b91688ae300dc2b846fd806e1bf23f8c0371e211fae01b92568c7f00dc31f47db806e41022edc0370bb51f4601b8ff68f9f00dc84040e7806e039a3e6c0371ff11f2601b8d1689cb00dc2724695806e1a523e2c0371a5d13d601b84f48d0b00dc34241c3806e070a003c037000d19ae01b866a83c300dc0f047919f46179a2c3cd4d0522347a1eec037032a44220bfc4b507ba161a07ec0d502fe03f201bc03715851de625b83188e7310bc4d5400d86a212d4006471392be10844ad470f82ca4be2130c40b04c11c364cb842311511a0e02786828e172774236470586a2178236ac83d1076108441f46d38022410a35dc03d0106284a347c4db068d1786205846d144242ea2dfc03d021d16be90082fa89530d7403a86b901ed11be01c8f9088db102c35d446b80460fd2234c1670da5077608a8eb4839f07b415c8ad8806f073c01b846d074243cc0ee41cf839e00de235846f21c600dc1c741cf88d211bc1ea81ce88db11a423783d5165907761238a4283af013c25441cf96a20e7c5964037892a1274235846f22022b3c1c885bf0026006c19085e10692073c01b83ab147a297c5218a4709720dbc52b800d149900de2df8a5b16a20dbc01b80f10805073e2df81cf03ae0ff40d281dd16ea2a445b08a5b1652102c0c18a7683bb075c0e781a503ba11a423683ab147a29345218a33148e440c205815513fa16bc46245bf8b7e2c5c1d58a388b7f0e941d38a5a8b5f116453b457d8b223dda1dcc16507060ebc39c873f0ec20ee4325843e8953102c09b80d9086a1d6c1f2874915e5126e06180c51e5910f62d7812508310a660d68fce8527115c2288968837706ec3fd41f9840a080415e8f7a837720741498119040a0914121843d037619e433888190ffe209412b82f90fd61f244018cf1259e30aa0ddc43d02321fc4122854103f20a4c0dd87d109360ba410287ff04ae0a6417c88250bea14c43c8904f1bd62054254881085330b1c08c82fb0cf631843f585a503ce20542fb87f1017a0464174830105a61c34388870f0e261c1437b87650afa06fc32782988afb4cbc3e244a9844612a221ec119087a0bd4400443d904a10f4400448b8ce214c4859443d852646cc98b87ff087a20540b287ea887b1fc498b91b30ce215040fc87d1017a126c08c82e90602458440a87eb08c6079c22a8f5f0daa20443ed85ab058610f20fcc1f910410a4e0fc9319104106ee0fc82050402)) (q (ReplayFast.packedGroup 6 0x235c21088daa7571efc53853a9950211d29d3c58f0b2a12ba706c0b301623b3a703ce0d073e381a9d2c7f5016931a67088e0d075631a25ebc235095d20b65eb882d17a9290e5218e46a7474a4c4855159814a3cc48ac4caf9dc632bc1d58edea5d738b471483ab18dd387670e8e2d073e38a2928d2eb1c1133d61d18e1c8c172f6409b8cf48a47148c3054b69a4a22da29c6d38d1ac52fb61ae8bec8d3b011434e4edd9d62102c76e53a189b60f3a406c20310194e7e0e681db02b53d4e0e58f52a73b0cdc032539b82163cc22a4c66b0fb615223c3c53f0f0d306e3ec82ac96d33b0c19f8b6909c60ab25aecefd16ba306a9cccbc306aa364a9cbcff1095d4e560e38ff0a7271f6415449f789b6442a28fc51f0a4613d22c4c9f70852279a2c2c5890912161235cc6b901f131ee1c083b298ef31dc63d4f879f0e0dea6f5c2571bd54e462a0902297af0d641a58bd6a71f15048f4538d9aee0a146e2538ba67a09ca3a6d0cf0e994e2613881ad25cd479e85081ad251944be89791e68fd31fa470443c996320f229c3c901131e0bbc4df538593420bc447a537b8bbe1bf49bd5363a1424d8a61bc3a9186d4e0e836823d25194e061ab8db09d33262c17689b89947102c8544c8d9d32328c646537f96122f9a9bed19d005537a66db85631a99098e76e8de91d8e098c6fa537b8c163fda9adc29d05aa0782980c53526b528ce9808a32a6f318b43139108a6ef1a0428a4ca3874e328a9bac8ad084222d2945c1d125154dce80d8444833f199c32d85e28333067c0cc81e0a2d3198c8b44f8f89263e3a7eac2731faa1f9299ec0e52679427e84f888ca58333440c28d209b0f189c272815c9b0336046c351258cfe4b0271bd1251a7d38167028e36a6e3215441a842310a125964b788a1084625929b7c5150a414db628e838ea6d746542b5931381d20394989826ea6d30abc87e93678f620ffa9b2c51d07294d8e5c182fa8a43164494a451d8a3a1482747c9932529323664683a11d1d4d4613f8d4aa3bb03848ee4ec5860a16b428a49838926260a70cc5df26a1383e6578ec507423b7a702ce051c1e0d2c70c4e0586a20d5c70245e58cf617929b0c67b0c714d7e0e583cea3f347e45455109860a44229aece6919620604684535b8a6e4cba9acd16b07260e443028ff6a6af32fc0c08d0c94cf19d4965427585b2299c13a53558cba194c2f15353a6a602aa683cd07195e06047335353a51a1492997c67b265d3b4658c83cc9d43197432f84e89b071f6476741b3894a06ca18aced1062a3a82622cd4519b609f46b64c41988a360c6c483a11881360e1cc839d189931166228d83074e368a9a8c5d90a2a41aa6aecd5d187a0e746ac528b8392068a376c3590dd908e6101823896f30d4c5bc41dd8846077207ec03501f9315633a8c5486db0db4945518b86e23e4a092c1252315034603080d082e718040b952f5810201ec7d7c1bb0055139610384e49dcb00c47d747df8fbe3b92877d2f520a5408e22c90ee8cdf19bc811522b83e248aa797c2051e5d4bae9758e2c84d705c4135534fa19e34429a6c09b013e18fa611cc231abd3dfe7bf89b8a69709fc6a751d9855606346f94fcd9f9a080415343ad875a476423b5349915203d447a5183a3062402129cab50e7e094c7fd822b0702149a9a3c18111c54d16495893b05de237a7bfc95105e223f2767c18d1efd251e1d18ece804324844a3894f12a200844a5534385ea1ec4200483392963fec490482d86a638123f3ce2d1c120e9471447df905a20cc3f3842b0fbd4d0611982e69c430e6c710426b823209ac172533fa636078299ec0e903c14cee1d18e20a67323f44a882eb13153b6e1d08edaa66f2cc46bb4e979d2e3b7a96ec8b1084e26a2949c883084e244a8d0d1a112a909ae11a826b05c5473e8e789469d333b1c74c839d196147268e492dc99ff33fc20d512fa25e4a4c4545335a66a2e741cd8ba6a66b0ea41ce8c08a667027c11d40e78802039c5384c918ce6324423b4a8b951619aa998cfa3243534d66a58dab1b3a34d41318d72a65f3e8c8f186270cd54cb60508390a657197c31d4fd38cba3f4a5f5cbeb06a22f8a52dcbe51cce0d4c72844e5809213924eac9d514b6243c22789cea64b07440528df2a63f0b940b88add05c14c761828df30056078407482aea63705dc51e531986fa45ea98bc5b309d1452e092914aa13f16cc84f47e98fd238a2989c30303c14c162c89236a60736b497cc13719c14bb66f6802b000e055a8e9c30923a54b566d98c470746367295fc4c90641369e1d083ab1b4d4ae626c85b8a54301947d34a6b94d622a28f3c8b123ce26da949c42b11693f363ec82aa972b1f647e64b8f971e2e52932c7d9055d495e29384ae82a707340ed8152a2970fac20c455ba296156a925c891127e250a2e9c6750ba5325626086290ff5180e17386031929490e04c83cea45f240447182b511e148b633186570bcd481e301860720e548069768688a3f3199c0ed841c9fa7149c7e951eb86b238228b4c65d22d1478e7d185e2a367199c0ed91ed1575469e6378e1d074238a28b4c5270fb141b6304906ca2c716a410a5161934225242bf899ea2bf3e1c662d2d50b81330666085c51989455601b8344a297197416b82aea28b205407551098fb219aa140cd6b1a820a0466b50ffa1fe) (ReplayFast.packedGroup 6 0x492c49f894090ab255442a842f10690a6614c826e90a73c647908064818f0174063484f830a061c61848498c4e18b43fd40e381c6101a350c7d904ce1a847b14847a76600aa35cc6b900e91d8e423884f1092215c3b1885294cf192c7ca427f9aa235ec13f8dce92df19d42a9488f884210bc447492592aa2494475896f14ce2152354c1f303521aa49994f879f0e0dfaa0bc5c30c35256e24f8d1112b5505601980391751504e9c78952a82302c4059802a820302c405981f1020248729f9c04108ea284c06f82dea39f06cc4c191ce83d34ce49f981e911c5503e7dc85c11711503644b81dd129921068dd8840a81700644468576a813264c93282c4a80f074c0e581a2a8070dfc1e2837aa7f71ec49b4d10707fd4c66764906e930f43d4056888090a3239c05688508257088498c8223130e3af412282470256426c7cf81f31e323c840d581050f9e19543db82c5042e4da2440c431084a220287ac431084a20ea513c29d053e0b7439181e0825708840958223130e289c1228119130606cc87a91cf9c3241ba87ac245048204ac11093190446261c8c088f327c20ffc0d690cf1a22414c123834927f60f4a4c3d1cf263204ac11090f506fe40c499242ef93420bbc4c350f5a39e4c6409590f50cfe426ca01936f280b0c0c4795403a63243d48e7812b048a090433f85e30b5a45fc9aa819f21364c7c47950f5a1ea04ac74742ef85de23d23b1c59f0ec5500619183baa1eb04ac0d991cf263209041228247042e101ca008f9f03e6042479093d50caa43d2a00d32511e60f4486790dd18810e761ce8d8ea7fb35ec6bb85c31afd473e12282471ada30fc1d38d789f0f0f447c351c984fa3382479d1cf239223ca949d293085a107c44051cfa39e23ca9f4c691035a100298cd3fd048e39167228daea243030c1e750718676414a74bc295267d27e68d286730cf227e2061c0c320e12c8e9d7810d0355285628a91850cd504ae1118245023214d429b9331224240b474b812b0c5a091408c9121044209041238a1516460b14182822327923df698c8dac96474a5c7be4a15848a0464095862d224208841118b23279228545514f7d857a05c46b98f7d1b5d4a5e084910c9efb4ce422c88f482e33df484c8171232945ee11093e882574484816812a9d2f088c89092969c8b36141d38c468257091c110912104464fa474b840707fe091476a82170a6a14dc120812b058a06b40848f7d27d625544a4842b26723912095ca79117204ac81c90dd191904ae45c917b067604aa9ecd3bb220a4faa890c5350a6e088412281192242163c316822327b21204162830526f24f2458c837b07a54f669ec93a6a7ff2c641e953d9a7b20f62890c24527fa120433e8fef07fe3b541628639039217fc10b9120a7fb088c110824707b20f541bd93fb877a31027dbc6571f6d4fe69a787b0a7ef112c4d381dd115d4fd64a8844b129d11a643289351352262c45889af060202f408a8468a333466438c53f3a3264ce48f48541124224ac17588dea7e3195c2744ed58caa3b529f7c18119d1480e90190dca62f0cec98b53ed89ca0062513caa315760d641ab8a2682e705cc13653eba6a235ca9f4c22306fd4f9e1ea8cf186660f141de8cf0873b0e7462953e5823214dc9f1c88d0c713e2e82a8f270ae715cc80c4b71823214dc5b842dd83c20b749c54be79be60aba5b8c6390cbe2f9a0bbc5fd1f1608bc2208df302ee0a545b8509f8cbe427a9f0c2e105be194c0e386e89d333a644a853df8242106c9edc65527b525c61498970a7bb05bc22153d986fe4f641bd53db8cba198c54553d986620f529ebcf2704e2046c0aa53d583561aa488253d3a69635e29e8cbcb04fe2eca952c30125494f3e05680ca882b14fc20a53cd99d20a246e753cb8b86313a6cdcd27170e366a308c611004d4e069c08d84a793163c31384df00310e761ce8da8a6df17649b753c7880a06b45195351a6a236d29a5d34b1b954f166bb93c39b8a09fc6a653c18cba198c3338a8a947b146451e5313a62609c29dfcc4b074e36fa99fc51907824cfa9decd7919b2060c61f53bb9ae636d41448ce0a77321e4056891ca76f115c22589b2a3a7248449c82b911151ac63588bf907562e627b5c1091ecb3d947b54b4b8ac6474a4c0c981137d05fe2ae817e942b28541ad8b4a908307bc42053b58b8e172466750f7870e1f622e5c67721ee19dc2e547cd8f9a2f5c9cb53b39bda01929d8c7d91f893d9605980b11bda3d9273ace751291208604d8820a72f1f349cb530981c21f9287fc5ab0bd5308661090ff07560ea49844b2b860642849b6433f867e0d0424e8b2a991f323c9d88ba506ae2e629d8c35906ba324a9d7cf21254306a478c92a09c2b20b45edcbdb1c2a382a9d6c01d018e4cf21e4c94911520acc4b940c587960f2406283449e4701bc0f78f230d3137562688dd48a470b6c291429185222252921c093248538561a78e14a3a347444205325a70a2522478c8f110fa0adc48051a9a352267a96ec457192139360ec93249c0f381c4ab4e4992a2388645882b9136d31a66348c7598ea31e61d383a91c7931d663c83a518e931f66438c7d1c9a0eac7244e07916e0ae44df43998732381c1d28e209c2304140ca803700550e667088e3d0732388a456c3ef170518c631892dd085a107c45648cb9196))) (q (q (ReplayFast.packedGroup 6 0x88c3a086ff238614e44c181b306be07d40aa8f0f023e2a449eb94311bad0d7e162812b098e091401082610dc20c8400a87410a72145c37f82230022432c1208247062e14a444d8fbd20a60c8c1af8c05a04e35e21afd32506be1cbe8c1895486bf474460284f10aa21e4c397917708620d7a44dc1b3130614e48e183451bde226c9dd8a3307a609cc1e781d31fe1226e4a489551136454a6f7c8f3219e4c823a0c67d0c723fbc24087410cba072460bd21f05893016459806f0862305c5d083a118091d060dd867d0c7233ec81685fd1f0a100c1e990711a2109863a082bd04c1375e00490668e83091c1208261037604ac3a086ff063a3cc4111802103ea06cc2638539048a088410b942127ae0fe49f0925524fa23cc1b194251bae37bc9e983a1187d37be72e8d7884c31d040d9812b098e14e48e186ff00420904122824704c219fc76292351f4223cc1378217044637bc519895711c611746bc4def8cfe178c2d589830dfe0fe43699425068e37bc6bc4e5da492255a130c12b098e1d0429c802104820914162821704c217049d9904708fe4e543d8426184820b1412381bb02561d0437f82450042085c18e8e4d0442088c130847d0caa0abc509943484c306ec37f831d1c9a0a3c263853906c64c74479826108061ec4519942512aa2534214889684c3131c29c86ff07f2284c93e942504c24f4c6f7cc3f0742375e7278e611cba37bc3828dd684c3255c9248260a1df41e4490496792ce10a44514df1863a0fe46f8865519fe484c20d4df188fa1ba41b1925e84c337c47388e7f04c23952813d42727c6240a5b8d2cb11151d06010867d048a04ac31c902d0cba0dbc1b1821716e100861238021048a1d040d54d099c9636b2658c4c70dc24432010c741025600841ec8241048a091c9dd90270dfe396c47990cf1962213c4774cb19a124d1c6585027825600841ec8741048a4eec12082470376131c294853521960c84009893f04462554a1990272132433c7878731072a383a813c949267210ac0f4493f84464cc23a0c12b00420fb626386e0804309141238741035604ac26383ed0a72145c12082450e8240640d9831d204e1bfc0dd8105220a3efca1593eb00411d0609584c707da14e4813893f048209143a0840321de0afc0d650ef801223cc6b947418256091412083ed127e409c18e81b3098e14e41fc927d21de03843a08a12a1df002447993eb1cd223a44a85027927e04ac1f686ff0482091412381bb098e0d8c90883d52386260c0d983cf03a63fc415f82c304de0c745489121204e501c51988f3129e25442258d78a04f14a4082917511e635e448d8c3f11fa02b4813493f848a091c87781ab07da0904340812b098e470c29c8fa111e6088c0d986ff20ce462c1ea882303be3f1c28a82c5284a0a7c907893ea1df0fb411181b30256131c29c91c30d021bfc1208245048e01141fc8fa121de042408282c5224217049ec87cb1c1d43be0d984c70a720fe493e85171306470c37f852921de419a7d0c517060600247d0931ea0cf23cc9ec9066a1df01140dd83d506c6208c890849b04d6452c47994252412246c8f75067a86625527d0c305053e14521f6c1bb0256131c29a822307da19ec8f14e9791c624844258543a4da254a1f6c2451daa088429a8241048e06ec09584c70a52150c0d583ed057a3c3c7ad9429146625544928d070842253496c90509a0f07a4739845911c50fb612282470a8606ac7db8ed50446085c29a812b098e0b1487783ed27761f2c68388e287db100c0dd836309d212bc8a883ed14661f2c9fa8dbe8a8709147db8ed50446085c1108241025614a402283f90a860af40a681490212040c7a18e971f424cfc8678daf20ce1164a1cc44b11f54cfe13693eb12aa2494210894c9f433edc76a81bb07aa0d8c890829516e2196c99f4e9783762aec6d683d51d2e44822a1c12b098e0fe402280f1048a3edc1118217044214d41208247037614a415882c5060a43bc2a1817701c2284c14e8f19201e1f943369439118e223c36a90b30f321c948f793f71f4150e602280f103760ac46d683d5052a200c0f18dbf08d34fdc2348463135d50de49088e32596212a904d175118e223c2a09208a86b258c20148e988961164474523587a248d29d1d04101694a4e94993a3120e108c43f54339cce39ac2e18e6ea8633f1c37f882303ea428c0aa811b2641208e41183d8a85f008c07783ef0729210642091910cf226eaa16c1f52679210642083aca857030c58c83caa85306b4201542788a611744d954259902397c1d08e72a63b3fc400481c703a605d414f80652639508e78d802a8d7304dc35c53e388a223ea9bbd3770a7133ee33e93e2909f213c67d542183ea05529d9c36320a544860dd836322420f52725c2c50b8222e2411c3631045150e1828ed503760abc72581d1039207649d981a90a85392e7db8e4aa81720dc21488609c973b54274940a9c8f0b5417d47dd9c961f74723541f833a065c3e447d3807a1f4aa0ecabf03062982a0dc29f05ae19aaa0cc0c307994fce06183d4a7930c0c13653b383764ea40588940a66718b49e4524ba7e623ca071c3ff01c60fd27cac67d1fde17f40e687da933323d422989989c2307343744c31803e4c724a0c19b1c2124fe51987ca91275014550488fa49624fc4478892927f) (ReplayFast.packedGroup 6 0x6ec1568b37040e200c0f1891908d238d2083c02110f2090480782470a523c4c74e87cd271a4154083837106de4ecc1828fb70452223c46386d52612081c336882a90f300848698021048e24740848241048e21e448e8021201e3b5479093fb05563d2c6af83d50f6a1f2c9df8e0a923b44340104107820e07c4882905504d205ac0d4491992aa46448dc895310562482474ce9d004123760f7884a90f30084120900f26ce3c4a3e6cd5f1b6a0a146b94763923a114c4f743119c4e0c447154543a19e28f484c43118b8e172477742dd8fb212bc58c84fd04260cc427441e9850a372c6c783a718a500862a18311004207a478982dd1bae483c12093f908050b762a1831100423c4c3b181f703d20c1450986bb008a1f3424b85030a6e08a41bf837b0d020a8c15283d5142a0f1416e47cd83d20c4401085431e261aec52d87631426011418287cd03664ddc88282410b6e433c72e47cd8a6a45923cbc1ef22851d8e041854303d20c440108f0d1a7209041238f1301c2042c46e81e901063c3418880210a86090478987cd10f2042c0708a5b048e047c0ad81e31a723d4c0dd85290ec614d47ad80192762496c3cb873d0436029427f8381062e4f9433683ad26724ee4633487983d2020c78685430622008478980e1048e090469c810b10f2237628184c709fd21e60f480831e1a1f342a1831100423c4c9c68a5b1a7206ec3b185352762086c96b47cd83d2020c78685430622008478980e1048e090469c87cd0a06131c08584fe8f9b07a40418f0d0a860c440108f1301c2296c1238241023e056c0f18d391ea606ec29487630a6a3d6c00c93b124b6086c085873d1e5a13fc052831707024f9433687cd075a4e3442ac5c70b92373a3e6d3391bfe250c43c891d259627d23b1c1b30d02470c3e69104875b0eb42a8c459089624622a1c311004207a429482470aa2150c3b18c73259a212a3b1c92512aa1f2c42a842f241e3b0c45083d50432086c46e455186220084041815903d20c440108529124a25542a887631ac5214687282e48ec710843b192d68aa307a41888529124a255408f80830042056c0f1919103760904123885108f21dc43ca8d391ea615441148ee104220f5479680a5071223a46df45518a5213ac2a8895290a3020c69c85c70b921084081810b10a21d8e10d876290a313fc7778ccf276621423b1cec31299150e49f91b883d30c4401081e90482150ca148f128a873c4c2a181ad142601141ff45438106056469c876283d30c442948955124a07a48ba88971242254c217938e83d314a4188892512aa090401081bb0106056469c876305be150c0f48421129a33ec6f741e983d237ea2a1c3110a52150a6ebc3d5184533ee7c083e900311d8e79390551eb606ca2a1c925225248bc2a189208a37433464644ff83760dec9f3837e873b02b446f431184c20c443b181bb0a360904123839d0102086427f8406873b1d8c67d82610622146c1238dd7048206ec1148211080e1bfca1a85c124020c743d8839d005533ee3b18503219a146c1308311043633ec7d0c2a9054e38fe32a91ca99f73b0ca1a451b862233ec3b18f4b0a3650a46eb451b84c206cc4c185031ffe145c28d826b001237be4798d5684d709c4135826e9baf0984789824112aa4f846f74b9786f60dfc1e8834689ff0dc437f847d1c9a402a1cecf1b219e1ba423e81cb07a243748ce43118622098467d87630d7616fc06f8241044a0b7c6eb431184c233ec3b189830da638fc188824104520e7437f87a909fe40e486e439d840e14a47d0866d27522e5c9f08a13008a48141ce91d09f434ea44c185290dd211f40e383d122da3e846ff8869262a24027d0c1bb23a223cc9cb831b073b0e746ae43118da609844c183109c7f33ec9d482610ec606cc29485031ffe433428b851b1f42086c71f8655055a0aa40e880dd234538fe23e836f1c7d3e8686693a904c206cc7938f4b27c223cc6fe8df90742319a71fcd5d237248141cec93f050a0e725cbce3f270e240443480ad190632046338b9708ba04ec45b4e3f9bfe47348bc882b268938ee71f8e350b8638ea7c2c859015a23c2798c21b1d85397668883fe9bdf23cc6ff4dd79e2623cc6ff895499f7286404181f50ec606cc13081591ea64e7c69c800704e23da432982e311e6020c7a9939f02b2001c0d9827102b606ec78989551bfe140c7ff90cd0a36091c9cd4763890214d429b8261048e375c33e81bb0ec63c4c7f78cfb0c72072424f85fd0bfe3dc488291868ec719f40dd89551fde40b467d8639039207341e884fd0cba197c2fe85ff1bfe31dc6f793090556238c0c380ad0ec537be4718181030e33da6ebc1bb1e961f647f78cfb039232ce10982ac94b713f41098228927f25544a9867511c64b2c8e948dd8cea08a46598207015a20ac46e489b9aee4534672435f866a105a130c02104c20914123812b098e1d0484d835e8e831b840d5435f804209841228247037604ac0d581f3048a091c02281091e3206a48188f9f058a088410b816b06c619546184261825609842638321002a1b840108241048a0d7c33f87410dfe470c29c898303663b147d0827111e628cc33f83210022432c111894924760d1452d83d3079e072c37447418256131c0dd8535127d0d7e0958261098e0c8400a90cb0dc2008412082450376)) (q (ReplayFast.packedGroup 6 0x38ae27885d09b17465c6e840638402018c0154851823221426aec0a10725341e08c888d26c1331e2b580e89927467c47a4c838cb640ca620cebd217a2fc24cac2871329301696d8d7a97f32ee41ae8d8a8afb15f490d4bef97de324c66683a5198d2fbe5f78ea9074e3c0a5f7c3ab07523a925f5cded1e5a055a5a3c841168d1d4e850875293a7172477d44b5896a274a5f4cb991b9a12e46e74b99896a12cc6e84b71805e03ea523ca47129128961d583a11da527569cc835d06a22eea382cbb317821c145dd49d38b86160a13ac1e1267a09d2173c1d105f60b9c10182331bd927266a591c91ae510965f5835d06a6395a046c9d5011a272421289e7144a277a4e6c9cd085610845b849cd939a274c2279172939b273420f89e096e3241c22789c295ef2bdc0f5886496631b9c14f928c95ef26244584adda2ae407252fcbf917de0e8c5cc4a4d80460fac67f443da0a610f24edd3cb18a526260f7908088d711ac1ca4971a7922b724b7c815088525b60cb810e92d7180c17d4967830623c24b0c32b16c50a4e149897092871184232846713b524961228008923f3acc3ba491b80f2487247cc63304c123a632a93f091bb3e9c879489388a226ba149c293089625b242bc8dd12a121066fd891b123e114448b469585be2bdc52644739106421444243b98cd613a480d43ad86221f344aa4377a1420e421afc105020d0b769a68f2c82ef14d47c841719aca35e41428dca8043381c4b38f1306061f42004c009025609841fe84c70442088c12381bb03560ddc29a933100420df49998305258a0b12010c00904c204ac1fb81bb044608841fe824703560ddc29a93a706be163c26393310c4e15e418b82b1048214a401082c501d205c42408f0f1f8e0f542228b1910460e040bb82dd1af24ef4a1c88fc85bb2cc499c91930cf2210422c847308960eb456c891082ef25544a689250842341a010c00902560d8c13083f70376088c11083fd048e06ac1bb8535274e0d7c2c784c726620c742bc8317042e0ac41208529057a4de416e81770a760f549018fef038e42641dc8021284a336434a885708a603d445748579daa240234acc8317d239c40388e5480433a748c9896f0cea1e4c3d38021210e10a4a058b711da90ee64aa869510ae2584476896b017e02b41dc46958cea50da1bbc893239d008647c82eb131100261bb869506ce131c1b88083007e01ec10c8247048206ec00480211d1e0ff41fb85350b1e38ac0748f4b234e480c98d8b1928323b440ec942e8f8301c47184695837600240108e8f0a6a4e9c71384fd045100261bb8505216e06ec97293010dfe131c74883f7130630ac12383fd03560c740d992951e92090434a826b00121f0234ac1ab1e924b940dd85ad0fd62cdc34a85430f8323cc602454384ca508a1bbcc411d2606ec747853506ee13f49d3437783763a4c6208e8f1c4e08a404080830a6a1314123824106ee250c7a58d5c86ef06ec7498c411d1e389c11480830a6a131412382410a8623a43318377071e480c3e0930707f64e4c8868f4b1aae297c6b148e983763a4c6208e8f0a6a389c114807b01024c6c12085430106019c3168627098a091c9bc8f4b0fd20dac8fc8d571ac623a41fd910d14bf3a7452f8ed590fa10a447c4e9da3422402474d203080208bc1e880f1118e223c36a80bd23de19e49fb8f36878f3d2c47188e91ac90dde1e383bf06ed310628292e5216e06ec9808e93048e13148668c409d270084748c5050bd13976123851a9c57250c16e92029c4f163c313862d27d925d64ba89a287bb07541ee4e07a0fe24726fdc45923bd09d604f827486bf16cc1af4df18a8e4c5a6f7c47113f1375e33f90fe99f7081477f4cf38ad63bc2517c309145d333e3318fd2992b18bc64a482f885a20ba633c20520850f760e383dc985b02648704bad80f2368251ec22917120df250ac4fd095d27d648e8a131e25259e48e8f271e25250e7268c1a927f439480c47d98fb21a52474c8e9030e061461646dd80261b7248cc10d020a00aa427c84f26b923a66798dfd0306319a415c2b911551ffe08292f48d2b393415545c5827204ec5d640e984e209bc0748f5a89ff4414793811f0ffd00861308020820f081c0248694804300844748247048213fc2e2893f020e00844158a9903e625540dd894f035228f46ae90311be20dbc63b8e3b08a20e844b38e1e905713fc083852912a220ac22b89569057254c4908919109513fe08381b3127e3c4c882898303760084120901921ca131c329816d1fe23ffc32e82471e4e3e7c78980e11e420ab410c810d09fd171608380211286091c0d985290b8a07cc79093d5105517162e28e4908ae381a4a1c021020e06cc49f8f13220a260c0dd8241048e4064867865321ca131c7cf8e4903d24edc6bc493f9d220082415c9551e9646e44a982a70cea081c41591d2924f2484a098950923b24744938f3b19b1249e142828319d924766ab8d6b0512335a48cc541181d17164aa8e492372254c0f78f6f181e1714325854125ba249a083c261020d23a60dd8247021207c47b28f731d2601fc43cc0790055200e32a93c0820f00848698021020e11a60418fde820f00840838955232221e4120900f048e14a447480f1008a0fe476a8f191e423cac20d84691e9650344a844698f962aec07889552322) (q (ReplayFast.packedGroup 6 0x2540b4803b10f11e8e0f881090586055c0f881bb05e61e8c7b980b31bd9289e0b68f8b05bd25b606f896c93b7276c62547d18fa2289a67ad2e5265d32c61228c1b923a25525d6d0fd12391f1e07087c720a92b7624e849326f23e3a4f2c201267a27949be938a93cb080499e82a31a2e00aa4d3ca571eb5249e7168cf518dd22b632a829f12e1223e8398ff890c30ffc37084028fd34f6c20b4773839607640ab45ef8bde3ee23b0c18501f11cc602c836701091c8e1228f1289e70d645b543dd8da6014c00883dd03361f221f5c1ed0bca0fac0e78e0a87d707b417c90d30e4602cc05884f30e620464802864319fe0fac015833707b11cc62f281ed039e1f9a279c1ed05f2401427946ad847e149a279c723014e1ab42f281ed039e03a486992ef11721b542ca83990fce0f541de85f7118e019c8f78731118613ca398c0b10166073c07482f9023217f40b78773115a2b740158f8911d11c8e2f281ed039e31a2356c1ed0e6d17de1bd83bd06fd17962f28f4b05f207b491045e583da073c17c81190c7a16548028b370ba2084c446863b0bca02cc058835f23b200ac07684008bcb0be40f69005039e04648868f21021a0aac2a193fa8ba3383479082ac88f316b47068f211dd910fe7d68d3283db434c49283d9048e44340f68219048e249484581cf01d204ac29a853705f2046401e8d830fd23d2c2c885e483db0be408c80e90a6e14d40e7812b045210fc869892507b214a471387cd03da1cc4493443f8cf6361c2f241cf839e249465841cf85f2046439b84c90ba21c8c05984872616073c0f88bad0f6d073e39b87230992121c0e783631b5a1cdc2c882f921a60fdc2e8930b200a106c8f7872305f21cdc26484870b220fdc2e8930b200a106c79581cf06c6029c86983af1b59073e17c85d10e6e1c8c82084c907ee3cac802858f1dc6121c0748119039e0df41e68acf047e0864274888d24ad073e60d87370e460fdc79582f90ba24c2c802841b0b2215e4869907f070230b433681ce875f231c36a888f11862c420e7c0a7062e1ab44f2898908f21dac3b687710ec21cec79981cf093206e405e83af087e474c56c443f931e26c42fb844b087d0ebe4d3844b075d073e425886110d2073c41b49e59c9227944328af7019a02f449a49e58d5e1e9c4db908713511ab618b86d5111e02f468386ad0e760ebc8f788c38896230c82589e4a0ff0be42e890411dc6434c4114c1b8e461f7e11f900e8e4744342e8c3fd0e6d03a617c87230c7a1c8c17c80e9049644341fd8f2b16ca1c8c074910d07fa03aa074c22305f21c8c802821b1c1a306c26081190fbe13f4446863b0cda029c28284eb21a603a41fe85d11e96382c36a88c7111e150405e85550f321acc683c0cd09322bda2e8c0b101660fec67f40e985f21c8c802821b1c1a03a460d84c102321f7c27e888d0c7619b405880b30a0a434c7a585790ba20fdc3e5cd651ad20e946ac45d189d604642e884011eae4c8a2e8c95503da174467f87ca8ba317443d6872508f22542074c21b0e460be4802856b047e088c70680e898370be408c87df016202cc0418a6b9bda1eda3efc5910982141c26d84dd09b24abc39182f921a61f7c8868f21252e0ff48f681190446306c7a58e0a8fbf434c1ec9035016202cc260850709b6137426c872305f2088c11287df1c1a341c0848bf114d61f9a683d30b20fe069a3efc4db09b207c43ef8cb48e470be408c85370a6a341c31686270012162c54a916f0ff6136439181cd2585162e2c590729a0f341c059810d2219341e84082f90a6e13ec6835081848e0be40048ee102562a5426d84dd21a60f6429a853702323c8460d8225254207c47a587e899631964658507f83a605a48ae50718bfe446a833c01f0589419608c93ae90ab215496b5043860a067c1624f1782f241b478b81e0944f289c9894fd3835a42848324e8d9d1a3f4a6f3c7cf1bcd40ce1e9847ea0170e0c7d54fa98ee206f47d45001817a150488a4ffd8ce214c491f4fd387a20cbc91c900107993a361e8832f0cae198c746475186d21d420c6c18d055215ac25745498a3a1522751c50f04613a7e05384b0919f25e44674e359d463a7a705ce351c720e947054ee38cae4caa751cfd31ffa3a8a65accb51dc53fce79a80ca8d3b05640fa869c9fa70e9c1d28cc29f7b136c1b492d29d770f9c89f86e90cba44ca6eec66b053e202a431c0771a71216e431886b10b6217c8e388448fa701643e944d589aa377475d4fb786761072600c3591801245621389149f233bc448742ff85fe25ca600c34b18013ace4ea8eb3178d24368f0890c9ecb0c740234f3b83424ea278fc65525e507b60f689509e031d241f04eff808a3b8277dc66b05423c7a778c45d08a22422777d169055d185e2988f010c2e3be267eccfd211a4d5a67eccfd1902060c7394b7d8c9a2df2770c4c306413b5695883209da72f1c09b8ce883db07b444b4eb386a6365a3b1c90d120e10a443f45518aa21d8a6f3d38b055d148e3e885230cd5135626884d51bcd16e631a8f7726fd083e269820e8adb43dc8b444118822138c2b685b88c9319242e646378bfe19f431b4ea9a64a3d8c7494ea589be0d1274ec35906ae2f1a749cc93129138a68fd8d8494bf4cd452f4df59fe61102131cdf51c5209dc13145d39ef2174a72bc8f31c05) (ReplayFast.packedGroup 6 0x294e0248e18949f01245454a4980924bb2521c049192928d60249154941b01247fb405b8092016a01bc049006d137e02484de9017012440548018092200228ac0490a291f9602487e48ff701243fd47f580921fd22b8c0490ae11bf602486fc8fe301243f8463f809218fa3edc0490fb5176e02485da8f9301243e447c580921f1227ac04909e9070e02481c2800f0124003466b809219aa0f0c04903c1280e492824a8d870d7436149c780923f5401193ac92eb0124410823a921b07ac7f045c58b8a302a441d1f309e22df242ac5eb0a022ca23d2cf9f07a91d3602481f11e211bce0fa8f148cd3005413291d889cb0ef419f4201898a08042b591d7095e189c31684e48ccf170c4e346618b1a41ca32dca430cb60d4c1a58be08cb7390c1ac8be28c3b170c67644b1a18229f42148b528953503c1144305808a284a13bc277050633520a9c1530c390c0e17a863683bf0124a168a8483b721549718d628383134c0e041d59e8e37320e6c07700fa295a0cfc74d04950236747826080c7480403140498092067c04681df0962076c33083030cd2196c0e683050cce055c1fe810915fa2554703824514ed01260cf81df011a1e942588049040e196c0e686e923661cc4114419f811a077c85b408d811a088425883fd14c229240ef8ac51406067c51a941d009201342548aba833f12c43d290ae811b077c3d284b1158a0884501819f0cb22b2c046835515622aa42478abf073e2ab2046c08d14c2077c562804915a21bcc55d419f946a067c0ea90368d7b0d7437941d58f4a491c258419f833e196c708419f8962011401f804303be1e940ed81cd03aa2aec0aa819f034a1af43ebc90d211e2bd444146bd8962010c55d81df033e199c0ed81cd007e01140aa87a51172106c1f381d5034a1f5c1ec86bc8faf077c5278a5d14a6170c2a841df92ea1e9425881d503be2ac456583ed048a0f643128aa101d250120efca0d044a25d425884c30f4a0124181830503be088c54f8a3514060c84370801514c229241d18aad0156123c54b8aa901160c2477282790fad28363d283d9156125d625887a520691f564ba88aa8f4b2ac44928a0d09620d8c1b783710092081c1148abb060a2b145658a03155212cc5498a610faa04dc86187a4952712c41fe9042941b12c40ed8371039a05540468925141a0c0c0e681d50352320c4798aa0941b0734258837103b605541fe892509620dc49cf81cd03b60554549836f0cc207545518a0d0b5d2a8e330865b0c690d0e1a18e2f10f928360ed87b7208527fe4ff8357141912c655184b1074e2afa81bcacb07562afa35cc0310d713be63ed85ea9d3f10f49fc48d1983e3c0c1ae8ef8895300c409b84a88de7013446885c30de52fd6079903691a30d7457646f38de6257a054c3bd0fed003e0548069001d1ac67398e77073e397a324cdef08ed0cd619a837a878f1ac44688bf507522e8a128c54104a1054e320864881d3091c25f821b01d214d408c86e11dc200540a992c90446247474f850709ae136483f867d090249d42ff87e505520f1a83fc3d92097213c4714e9f823214d40a9867b09f63a7a0a9c4bf0dc23e4c29093a72096088c26d81cd02a63fbc8d9504b8a420402773c4d106a213da31dc4af111a145431d4393989e0eac7a38ee7091e3afa04ec09d01860e4a7fcc04f06a60ca27dbc9fd1f6d3f6e97385c104e13f5e09087f524293ede1b883dd20c51c36549870c934f04644d343dd811a0f72279c03309e5293600a8a4c93fb02344fe41d786a6075a342c08d0d0922b633188ac8e6300fc39845e5856217922d9c5b31f6d3f3e0ba934095ef262457b4825833602344124fad945a5022591c119164533ce174924a818b2c6406246a1898233ca256c4ad0d41250602089409d4f0c0c98f4741890e1d0274fd3e50c79389e26293788c2318445c34e0b857e4bc26f6c67f0bd644948b14d8783721dd250acfa91fb51a2e084868a8d6f140c50a434383ca079c41b40fd88361064271834281ab035435b80fc93a327444cf4d0783de3f5c6834d838ca616ba68bcf4925ca149a67fc73d20390a662e4813b0f49002612280091f2505ce0d682991f9e05ca5a3c33b25452c0696f889695e31e143c684b4940f074c0e581a491a33a9c60f834f1d8121e626b93a10a0d1f8e09382a68d5b115c4684583a1ce160a2bbc7190e421c6c7a086a7140d0ebe8028ee30f89077e32d81cd0415023674f83af0442073432d81df041602342bb83af10f219840ea83f90d5a1114330865b124a18d45a341df8aee0ebc33481df0cb6073437486ad261e208a356c1db060a1edc162408d8cb6073437486590aee21e455d81db0cc219a432d81d50cce0fe420d8635088a22e4084940514ee02345804577875e21e432d86670446178a1d7c879216a15dc43c81db0cc20c0c334865b039a07541828667014e0fe455d841b088a1ba41d780830212196482a8a771e261c4a1d7cabb060a22e41b883af1bee2bc22bbc049040e08a426181db039a056c7ab865b04162aec43c86610cd2077c0ea866707f2106c22288b90fc613f41b283cd159e2a4c2bb84af0cc219a412386ac90f3029c1fe84b0838307045ab484992ae0be44714169895e084c9d84101898a212203fc1bb020101e60f881bb00fe01e48de409583e206ec0d381ab1e1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x245c21883b103062d9a43bc44512de0cec80d4871815a21da212caa508be0d244848a3712222a943c184c908be0d242c88321002e004c86583f712120ff451b846308c217642ef8a93084a21c489e8b5b122627c44f688410a623722489d13d03a2483480d8b4712dd21c6232846113ce278c4858531170a0d7451544258f0613241a4859121960fdc93f90932136071c0e4841b10e2110c8508753091e23cc2128afe92231e0c264858d0642005c1fb8f4912221274489927f1bae424c84d83d3038e40744384913893a244c6158387165a250a489c46308c226ba488c78309921644190801707ee0ff4231846120d63e8c58b867f135e119423090a1170648349b18e9912262b040c18cd892131e0c552845f06921de47708017121217742eb858d0a3a41ca484c45f06922a9451b87791dc2005c009878309920fdc112890907fa11945a4848f04464abc3f48159072a242c45c8b27130e26aa485cb6707562dca484c5190dfe148408047799c8628da0aec4c10a321de486685dd02ba189c3ed49078ca64832482d2f70bd521c62318465122202b44384873922602b4439482982de189222fcaa5156628fc3c1846708c6119423084c908be241c4848905139627044e28829251e05bc80e8b19034a0cec9af490596b61e0c1b189049213117c5ad846708c611940f981a502de24241b183d11f3e42ac4ec49098f06118c23289c307ee4b847cf490788be2d6c3c1846308ca123c48381f3034a2b240b783d11aaa270a483c45f091e2d6c3c189059aaa119423089a888bf1e0c2648a37220624141b1836f120e0fdc22f8a01141e286c9338a3a88bf117c3b38b1f104f49a458e47679df6133c394926b16a9117e3c184c908c611942308a8314e62a345438a7f1df62cbc39485590ebe1d9c219845f0b76209a483ca37120a1e0c2649103146e0d8c3c1846708c6119423083f7120e28045438a7f150629cc484928314d2034c87e843d2142277c1e889d8920b1e0c264910308c6119419083f7002a005c482890714022a1c53f8a83121229a42b590fd04e242842e089c29213119c23180db250629cc24783a114e9241e0c18b67144649a45ac49058f061324233846308ca1184482890b120e242459c833b091e30aa528ca1724d2292e1fb8b42948b2c1c77d8ad5043e282a51fcaa507fa1e0a51dd0d71df628a2518c3fb0f0527ee2b180db15351de628c81011ffd1a6e1ab8778869b0d3434d8a888f3b145c27a478395be2abc3ce8a311c5e29647528ab315a6292c528839f147e123c51d8783099e29541b989fa8f3b2b7c7178aaf14b23a945598ad31df229142ae926f149629443a486130f3a12d486f8a54955f2af47888ea5156638bc78b848f155e2b341cf8ac09e2f2b4c3c18aaa9e232acc7528f57158d133e2328461026e0d4c2678efa9e1302d40a4814d0fe93bee233846524b93be61fc8ea49c7f38fc5604ea59d4a2a92772c05500a62092752cac11c5e38fe1d28acc8123026404b809096ff00cc01c8a0095bf2b7c7178b49969e0eac5a44adf95820eac56f4b3f898613742834b399e12195475d4b2783e62e0c32986e88833106471f8416960f119c232912c95bf38bc5b98e2f15be2c545698b07164e2cfc5158783170a130c59c478388ca11841a88782967f38bc56f8b15160e2c9c569846708ca11841a9804f064e1ca43af8433086a170c09b8b8521be2a3a583ce2f15be2c542478b07167d2ce67178adf22062c52583ce2f07422dfa57dc22715f52b7e7178a11874e2dfa3c1c5c31672435a048cadf01222c1a38fca110742288a25ec4bd20ea1c7c38d848d0f051a6e34d90d69c5f38bc93c8e4395820e845574e2f848a24941238e2f158228dc1d38aa4948329045a483a7161538be55984c70642004c95d83d924ee1bfa70cc67f04b938461a690d69c0f119c232804f069e0c9a383d2a707b117c6037890d1fb204f212dc25b0be21c1a6f3c925046a092a6f2cb9117720ea45e447cf8f9e29f263ccc791ab1378622183c112dd377612192a69237004400d891a99eb07c40dd8f732439025608480948e9b06ec03e80770e992fde5fb822119e93006084922a97ef042494e922b023a01fa5f9cde100e92fb65f98bed06ae30025f6cbed06a60d445fb4bed97da3a2a67ac1bb03e240c47cf810900be4a14329865702b2055c01d811d02362fac80f8fbf14e20dc48198ed5248533368398f4893d719c44f5407396c6013c0394c958bf618a48014aad842608444468aac8c774014274863a910322043b14c83a21225c2140cf4b05012456666835d1985221648a888497c7086453c808497c30ea46f24b7d989e4fbc6bd404980923f5a58bc0491df118ee024863a93cb01244f24afd809233d21d7c049075d0406024810095eb012458b4ad18092507a410c04910412b2e0248de68fd301243f4454980921522562c0491e2d2afe0248ddc9577012475247d180921f42558c04926b52ab60248efa8a4701242914aa98092506a13ac04904e90b7602482dc877301241dc4177809205da551c049274925060248940954301249994a9f80924f7a54bc04926012a4e024936e951701249bd4a7d80924e2a406c0491019147e024851e94ef01249b241998092066228ec0490a392986024936c94bb01249ac40e78092039a315c0490c55) (ReplayFast.packedGroup 6 0x4c92005c2bf12e1001626086fd095d0006000800516ce00140da83a5048e2dca000c0050f062c3c2648005000206d458f8b4501a62c3a002c00b000a00e4048835908ca118409b84350ebe1c7418c84bb036a091c5664091940a2acc11281b501220a6c0978ac7000a002c01c846508c20d5c876869a81230004555400b800a00040da878300162c1458d84c9090e440c1a48a0f07ee209a005caa5000a06d43c184c901a602441a4836714a1001600081b50f0600140058a7b14de29cc26480d386c6121a005ca3f000b1e0c0df8001036a118c2328461001629ec53f8a7301a60a6c0978325151a0d5c1068435000a3c043ad432594f60004539836b09b64aa41b68a7524c60e6c54a8a8e81a7002c53f8b7f1402034c1ac8a8d041a04ec1118a6c81a7002c5008b7f14fe0d5c10680d3027629b214dc36b00b243ea069c78308c6119418387191e821d241f089fb01a629a48ca828f05360c92193c4c109b62ba2113c1bb1e59087e34289fd0bda3b94831420d88ca118410f843480172acc005800108ca11845638aab15720da426d820d140a00cc1ac821f086616ec54a8e3e843f118c232875b0ebe1d2438e83df09120c62106c00115560da40da8041041a089c02c90f90d0a06ec0a583c51491002e0da80410002002c5558ab306d6016410687d30d0a06ec0a58bea841b0004555836b0761002e5028357096e00cc18c87190e921e0c231846515662ae41f089fb01a62a748838425232900060008ab900161e0c0dfc3fb14c5002e00581bf069a2b1a005c00b154906fe3c1820d037e15a410f8b4f04932494080c2490c66040408c8b4084934acc4c183268203040431384f4843f1e0c0df8569036a0cb410f824902322d04193849d09b2260c94c86270cd50c9e5a084c1152a1e74257421f841a2dcc0058b15069606fc2328461064e28ac10f8adb160e1ca43af8a31151e10d409c8afa864f08345b98327037d0cb60df820d06ea24945b98a2b064f28c42678a8e837f083400081be841b089400580010f0608345868b0f14160fec2678a6e841b12ec1d2820d00020c9c5bf83190e320f947038a22864f1e0c1fd8b58841b002c1068b0f06a6282a106c34f0696287a0dfc1b5048e2d7a005c00b01231e0c26484870369002e3c1800100160dc4525400b8f0600041fe83f714fe2d542678a1a800306d43c183db001600042648b4507fa121c541910306921d9c50f400180160004587400b800206d4232846100161d2c34b875d160e06fc1068b0b14de2b542678091141610d486b803b00ae04bc589837501090836005874b0d2e06d43c184c9041a3d5c2439103069228ea106c7830992002c0df874b0d2e06d453d84cf142e121c1b9834921ae2d320dfc74b0d2e00043c183fd160e2b5404890d7148a2c4a048c35306a2282c10f8b1280170004233846308ca49844fd83e107be002c069848d0ab20cb439687290e4e08343af8735037e0d4419381b500820d4c3c183fd15ca02441ee8a0a864f06d45378a7b1eae2a320dfc1b50f0611942308433037e29bc53d8a6909923d5c54691030b922804536919516660a3c192cb5714c906fe3c183fd16162b943488425220d0006233846308ca0cfc1a5800107c20f7c00281be8003119c232874b0d1a1a5c38e8325064e1214000433f88be1c641f2833e88bf118c232845f24c227ec1f083df000a122418c8349069e06d45418a1f15ce010434283dd93fa0f7467d445f8e961a5c19fce07160e384450f8ad7043e2db20dfc00b0912261419341b5946e06d429081bf074e2a1a0dfc71f0ef21df40df81b50f06200c22f8519253221c45bd834d16420ef419f8ebb21b921c60da83a7146d200e3bc878308be06ec0ae477d837e0f6438fc92508bd193e32a8f688a431de4290845e8acb3aec32a89068a431e0c1fd8783037e146494c84c5036a0c5c231846508c24a5409585210c66189c90189250ff604641df83bd1c4e293c2b289c313be2784702848112f115962328461045e071c7f789a888bf06d451b83a9142110963c1846708c6119423083fb214217044ef89d907a2270a1d8c05920c506fe0da8317148106d64848783154a132422f834907fa28dc23083f7219610940df81b502b2193c1d888b90b8215946fb8af88acb0d741a88a0f091e1c7a1d8c45f06922a943c183fd0992432c0da8159146e24240df842507ee15941d885c10efa0d745118a0112ce28223becb7b151a259c57c4565954a1e0c1fe83f71f3e20a45ad865508364a420daca3708be2a9448481bf084a15940da41bf837e2d122b2c78309920d2486585650c9f285c1ae8b4c8acb0d243c184c921960fdc1d885c10aca1954323c6e903ea0b122b2c5c11e860b121d8c349076228a45bd835307422c942728b3a87630d241ae8351141e139438f41bf8f0613241a490cb143e2d9c5b683a106aa2cd42478b1e836b10943c18aa509920fdc51b846308ca11840da89df10e6455c7958596836b0ac42128aa50f06132422f83490642005c00890cb07ee0ff451b846308c206d432e856510060ec44f781bf253e06ac466877d0862242a1d8c445088207441c380fc837f118c2308871122d06d62128aa50f06132422f83490642005c00983f707fa28dc2bc864f08c606d40df864708c23d0c20d841703a22d6c43b89ef119a)) (q (ReplayFast.packedGroup 6 0xdbc261802d09f64b4484d80f30642005c7ab8591101a13d490382fb049500b61b784c30642004c1ec829106de130c19080170446004c7ab86e1219603cc28384db09ba0c0c1ec86f3050200b41e991b904f6335c425868b1ab647fc61e8d690612247411e82fb058e34ac05781fd01162fd4751430386de130c57183210026165c1ec8291a55e141c7ca8fef07a60e540e5887885030dbc1ec84c315c64abc079832100263d5c140859714863f9c801428184460dbc26190cb0a0e13747ab86e10642004c1ec83d304f6005c3798ae3255e03cc00a829106064e4c140430387b209cc181843909ad145644088850ec5135e408887c887302b45c78c4d08ba22da148c22306de130c865850709ba3d5c370832100260f641e9827b002e1bcc1a184d909ae2b8c95780f3002a238c056829104e209cc156830303b221e41ca86e70cda2e3c44488a10e3e3fb2148d3931e9630f213dc507093a20a4312839503a621e2079c22306de1b64079836f09861b8466b8291020233b419080170e16005400990cb24224abc1ec86f3213a16b41388cdd1752339466a881106a609ec44c429186de130c19080170e16004426d90bd0a0e12bc2d58fc10a2903ce1b784c306421c2c080801121961b847ab877f2422176c85292af01e642f42d5909d07b103ce0ac8811002a0f64238909b213a16b413880f30436161a079c01504e2056440885bb005a0a443f08899087221fc8918b030d1638dc3ad80f30d050a460ac8811002a09c410d8783249e2ec45da82911765161e8648d630b0e22523c1c353249e34646a382911ab51dfe1b786d88e170dbc0808ae30b4e06cc2fc83d9213a23e493a405180a20d4c3858aec81a70f14069477d92ba2564472838308a63b1a3aec75d1ba11dee67389951b951de65588a7c8ecf3d1c781457384da15cc138409381264e8a3afc75f08a63e423afcef1139d1d761cf8da88e9707ec81f44df8fb6137c1bd473987ee106239ac0831a711c9e3098e688e3f228429888a28dcb1b9461e822506e242bc2f481db0486306a38ec4c922051b968c588071ad10406080858f03651b6612280e88daf18b43354697848a2472116c703045a3b9a349c5d70a3a0012345cbb517022ea2332c2b91345185677486151dd519460f690048bdb434449c41e583ca0ae489b40ffa40e3d22068c2c301fe0f4c0418f99102e14147488f8d07fa03441bd454f884242420a9c6710a9e1e9c0a985cd0f7619348f2454f8ce21e4c3dc854e8aef0c6c6d24571838e206a0cccff321b1015686d8055033115a69db8e988a871a2c2f6452187fe15c407144ff865a34f2054c51d0151133e74e8bf8891b19742d58aba891339e464f83531749014e02983ce841b042410643f187e2165a233c01300362bd404244658cd6406c53b4433984e33ac1d18cde872f43d441f842710e90ce60208f09275109be1d28dae8333014c0cc42059f4e20020d8c1f5147105464aa88eb0842239a09ac0270026006c0118821134e43f2013c633004e0bd48839342804f15ac17a8273002a13243178135004e11f41e88320804f15ac17a826f004e0cb4152862f0c522afc219822902a213241219103195d05462b582f504de009c19681b1026a132431786290fd6081455f87b10b8209cc00e8023002a440c0a841b186ce4bea0a8ced103962fac1ef41358ad60bd41378273004e0cb4264802303621ec41028338804f13242b582f504e600541028b19064218bc4e3826f0f62170400e919b0cc610cc0728239004e11f41be90f102a207da013c243099215ac17a8273002a081458c930700460e5c1908591069218bc4e381e304de1ec42e0801d233610cc14780e5220e08e488183d508e2120409a8665004e11942338489091a0e8c6878ef500e23b02246cecb1a0601c47554489a076307a233c467090b0e841d58c0888cf119c1d083ab1a0a01c4756446787420eac7664465804e10d65128dbe804f10d40138463994e330c107c39f197d009e0138b9b19462e7a013d1f7004e1b9430786a515da30bc2368c32804f083c0138c9e886b30a45c98c5d18b6075c62b41358b82466c29d8663055a081c09a843508c2118c1d58c6c88c72f7470b8e3103ae33da230ce331c362f7c0eb8cf8886b38e463983a31c3d04d68e991b9017a1d9437c86b3019a033c056887d026a04ec5128d0c886715ac17a826f220e13243178629047208142198b19044a271c21a836f0b221fea21ac62f08fa3c340fb44338ad60bd413786290c5e441c12187eb157e290c1b792ab205a1ec42e083df195d0ce611e881522d108e617c85950b2215ac21a8f1903561a4488384ff07f60ff479585c107d606ac086900f20e2118400d8f1909fe3b8c80290d3040a085c1108223047208d42578395067210cc1894461840a150a11cc20520ce13a411c84ae8197032c22fcf35212110d63ef91070f62073c2004433821222e20f6c247252e07b2212cf67261641043a643dfa3de4dd412dc4230e710006000825a87bb000495243b180024b1a1cdc00120290dd6000877a86db000436c434d80021a4a1a5c0010dad0d060008650867f00043bf432d8c5e18a43354325a2e2266a14dccfb23b108365ad81f102aa06940e9874c837f01342698576836b015483140fda76e224c85d40d381fa0d02048d0b10fda) (ReplayFast.packedGroup 6 0x9c241fca4302e91fb624b87ec82ff0bac0bf46078c0e31820d7c2f1035d04a6094939c83f316a458b416983f205a2256c4a509591c2e303870a906707cc82d482b804e28b2413c1ed047119a60118668805300a4526482193ca4c4a06ad12107b1022604480d4875b17a41d6481b88e2230a403c2e91d51200e23889cc8947128c56e4169857a05a2244c489212d20061a48c408fff046449f469582321a520bbc53702ed12b624b84ac899f133c74147ed894a15ac5ca46df89161b7c3c780a7156a3f8c12547e588ae3f0a3f0c67323a91f7e26884368fa70f4481847ab83da18f23cec1d718d50dce1b985c4891b12342f14797821241023c1c53113d51dfe1438cea896f12dc4ff4763a18a494a354c0bd0bcf4af484884eb0ed62ad479f82288a3707ac45945198a8202f436f80cd0d661e642aa8675137d11964be8953056a26ea1e3c8590bda3044478926d1bed0a4611e86a882bb29dc075401782ba1d8c085803d008a010400b911d05620f242d68e0b03d242742f4821b1b5a3b0c31841e98b26146c395401782ba1d8c08582b1007a005c00a801107a60f6433f8465043613ec2808b290a8a07a41e485ad0fd60b242f3860721f907a63b183d30562005c0ae8011007a0f6423284fb0cfe14045948545021a01140f48241048a3b1408081770a2e3a9c70c8abb11e6196a0f4c011007a0ac4232821b021a042c0228041078d05763b1810b056200f40228041002600448d4877f02ba03ac3b1801100260104022803d021604348dc877f07b246a41588245052208a45f68c8f2302503c05688e307f607a2148d2af097e0a447ff415d87b20f4c086810b007a0114020801700260ef45f6821b078e057412082450a324bfc95d90cf24ee3ffc72b477fa3523d2c3958c8d257640e46204763808a0104492872b007a0ac408580110082011449287631e96296c08680130efe0f44075839120722e5c10d83c68eff0104022810b124a004401e82b10ec60f547a5920f07be38d23b1c50506fe11943adc3d50b5717dc07544659bda08a21e3c017002203ac3958c691f7a1d6c1e983d908ca0efc1e3876309f6140433f8b290a3a1a4c1c385ab0a411d8e8dc806f10fa02b48fa475b81d60e04634872b068614148dc91d31e9638d476183df07a21d6c3b180ad11c60ae443e4763817a0334355873f10663fec415475b817a240405680cd0d561cfc7fd89a288cb005c00983c923520f4c1ec84fb0b5a140433f83bf08c91c7667f8a708e1708d41704707829205340f041b5828e06d2358c92507b1199e95f85e88a4b45fc2a2854720d50bb62d68ece85a7163458c84f480c73b0c031864284af17d412b82ed05a50c4e1ae831285bb15fc715417f82c6415a0bacae31f39021610f87ff1f95014e1108d73044a014c38e85e880a7089404283fd1bfe014c1b8836706920fe47288e6f1cca39ac3e684d102fd014e0298085001205d48314053810a087c0298225023200fc04283f900b2006c5a8800907fa37fc12582dd214202ac6fa42dd849614943c186670d620b741a8899e85bb39641cf8e4e82eb046403b8f2d05ba1a141254085844a00fc042832109921ce2029c053010b0dc46b94053807e046438583732196125424b84c9010a1c1c081849b0c7e053c2f48dff12aa46ac0ba817914ae0e540294707a19613243ad4085a19612543858763010a3edc87d8ab72116014c3838394810b432c264870b00121d6c1fc90cb092a00fc042908b00a60e5485090028e171d8c3bf91028ccf39fc72a8e730e16199c73847839d0232141d18e608eff1d8c1df84c90eb61324261917f0cae198c004803f1f6e08841ec8f691f3e021459b8c3f1f0a38046fe839f1bf11d8e3b1877f043e1d6a3bfd0af0ec700247368e69075631fa341c0770d051d6e11282210e711d46410824a8e7337fc2f48c1a8e3f0b0c398470b9ce60d4472a427999b2355c13c8d4280a7016402946e789361dca36cc35d12bd182e8cc83068b8b302c2e2860a8daf189c36b468395ea3cb22edc797237623f22c3c117212115de32a865d0cc640643f2441997b60d2485e882c882709146344303832e06740f041a3959207cc9538acf034509ee84983030832249413d84130aee0fec2ea45778b821ba432a8f43058a170437486551e863d2c2098303083224941cc441384ba15947468993071d09ee23f83030aca3a340788577265a0f8c0f0841304f515de1818419124a3d8226bc0390f5510e61749009282206a220cc36308fd0c0e20c90ad0242414c2b28e8d124a0fdc849843884f709ec23f428183ea428a13dc41906c6100212ec28106063fbc0e48f7104ba24940dd8595111a3f94013859109021594746827b08733d2c162841b98d22b3c1cc43039fde07247b8828104ba40b41b1873885033fbc0e48f710376120486985651d1a249436e86d307220a042ca83fb274e223420d8fe50cc608f429342819fde07247b881bb205a19f474689251b4a3ddc18d841d0ea2132a13dc6890b6e487a12ec1bb0cfa24942bb840681e707c408490a2815f212c4a98921257a2542016c02d25a219fc1b784c304460c8400b84fb16521294057836f09860c8400b93fe815f0dbc01684fb015e0f4c01692d10cfe0dbc261832104461b8412e80171652129400a90930806071c80e83f4815f))) (q (q (ReplayFast.packedGroup 6 0x175c2ee80c509821f14349880d000a181c125903516022f4a1b4c0c511a61e0c2c888d7107a2bdc36f889085df190440c8d62818b088c3e4822506d2136408480c509f60bbc1fd926321b60d12177c2ef0cbe13642608369018a086c91e8691037608fc121854905a616322a4c65f0376130416983fb0bae177411185491e3a34d2177c4d909820da4062821b09f648f434882231a7206ec084823f0c063d4c2eb85dd07fa1a4c3e283cf048616345f882ef1ae5163692c83d689b30da4260821b021203140dd8223255e141c112817514864ec426c84db1ea61a4482884810b1a0f5c98788788b1b3c743898dac818b088c260874f06d2136c283822502b2175c2ee81bb20d616341fd8f690a3a498c1ec80c525111d3e11187c910e60ff43c1821b0e9e376c5f08c5891d74abc2fd84f48e9f1d3c1b488ea8e9f08941118d3902120da40dd821b02ea48f448484f5120e1d3a439c3690446081c439822502b234e408488f902ea48f448389098cbe1a440dd85af09f61e0c125851f20d5241e111822502ea13ec2ee8f5303761a4c1e783d291f30da443988eb89020f62439c223044a05641fe87db8f061caa3a7c4fb0f0617741fe865f0d261d3a1b4c8eb07fa06ec26088f909fa22343c188eb06d204242c793a71dc61f6c293930f04951f6e11f8f6d01d50da61118735047a1414260882b11d6090c111821b1ef608947a988f907f618bc31487db0c6606ec081810b274e4a041b4931110e6456247cc50511d604240dd8223098213f439a8a2d11f208f44b548f991d61414260810904461cd451688f90b2e1cf481348f991d614146bc82230e6a042426085678b2e23cc2b382e291d7088c95545cd8cee17347bc84768df71e3c37d436583564c2c820840106ca019408c80431b4122fe9c98f4a911f14fc45f8fba89af135c66d482f817e341a28cc85911e2304428c85ec8d33150433a85548c832f640168bd50f062f7c1d28bdc809307d4024454785ea3f9a251ccab0f3248fa130c1ef0d323ea441741518c82192c2aa412b955206b2046c92504c204ac1fe8659098a151c0dd84a311d60b0c15e83f7041a023455086330a6a0c843f4884f1b5a00544478150811b23ac161808c91d7098447585df152523ae130812b07ee151c2518d0891cf23cc02946d98b861b62461c8e5085623aa44acdad177e33846da8db10d7a346a449ca5705c9223e8ca89c88a8f0f64251c4a324fe40b404644a3848a249408c83d304c2128c4c18a530119128e29a84810b224e9c16285470945130e261836524491cde39b859104c216440dd888505f24d82442c5fb0bf2223a40fc109103d1cde2c88736827b109c09e44f7896613da428c2f51ec5026e04d80a3079d046e5f28e6b06ba399a077c11b01dd20c686a8d39146913ce66b8ba919a213cc67247c9844a05623c5c1091039109608484248f072494080446d835a1ec4761934e86570d4c195846c8e3f333c8b492b88e2b2494418451983ce02b428c436d819e3ccc1b642678a7e19e482f423b894a099c11d4643829a07da302c3650891180630086051999185e542906315a216fa2accbab209d150e1728ea110a1144e18186d28893136c54a439b89b22a52185c5e912a90a4e22e878a851b32a49e7425784463cc20b6c2f102d908168878d5e8363309c1438c52834b079c0568782834334e47a981b082db19cc6c38fea82cf05b40dd8167007602c41108542833706ec102416d82ce06ec05880b314d5059e084910d17ee4a1412b8bf702ce4a144a889b9191626bc0b6819b056204240f88bf7051a33244db89a90242428c224871f080d05b65fb810902da44344dc416d97ee07c408481a502da262c0d089b7250a25441468257857a25ea0d0cbf7250a2544158810903e240ac3d1859112f6262c4dc81a5228e057c4d7825719921c444d4871516b626bc89e83db11263d720cdc2f31315059e08481aa8253227c43d845b114503f65b08b64810b085c05881a1023225040b380b10736068408c819503360424053830b057e0f541ec85050f9240242928919010a2214742812906f60ff418d823f19fe289c7c580fd278a0a4c6df40fd81fa0a4c9b889651af23a6458891c081fb03f49e9430b82ce02c41cd81a10232066c08480412012246404282c527e6007a0b3c0b1034204640cd81090082426c37486550ca608fc80c8167058a2f9c4a08e9f26d1059e02080b1034204640cd86e90caa0e6c110889507a60d8c321834907fa194c11f901921a6091c111909b032a042405382c507f22f9c4b78815220a15640b3861711862e646ea93fd1a5a07f41858d2d086e144c2878e62918739ec740461783aa1d742e186168ebb25548e289be8c2f1d746e541679aee2c0430b91c1135a0c0408a81668c2f185c4c68952912b426c05881a10232066c08480412012250448c82c50186007a442c1a1023201049f947c98ca2486a1cdc2232062068408c810907360afc11080b112823df21cdc1a10336402408c819507361f24a08439b82120b14111903103420464058894106fa35cc11f8247144e48848588e99160210b47574167936621ac4d2899102ce07ac05f839a910306ec48d4155821207c40aa8cf501664a2a43bd05d1f89218e3f88863042921d60f7886890e7129495c851c90e30d5c6b147798ef2) (ReplayFast.packedGroup 6 0x356c6b08033065502d61118025016a04941b789250f9503e61d28d64816b025c012812506de24941a48153044a0014193821b044602d407c8bb919b647fc14186b9030a362207cc81101f22ea45e48283097611bc0c28bc481f3505440880f90e420c6425d8bf319d61a8c141850d0ec2372207cd41510221afc3538b6b09e60a0c96080f8816b35b46b78d7d176e00cc25d80b50631025e1118d63024a24940a980c5000a025c0ba8fe70bca45d427591271c9246242a091d282eb054c0928925012e40141118d63000a086c0628f4b05520ab409190fc812f088c6b18153023203142608005012d0496012802d044604946b18005018a00941128327221646a2092c005018a04947a5818d000a130410d8223171a07247f78174824b049411180c5004a0894002832707fa20b4454899f044600941128005064e0ff441692af02a604642608429132e0fec3f44125844603140128225000a0c9c09288a9005a38520c6c005018a44ba0a9c153031a00941b78925048638d20c6c18d018a2bdc1118005043607a47618f4b031a00140628223043607a4761802506de08942bc84eb0c82080c66b8137116222d4452859f0b9a112c20083e7115d080e06282231e76104a0f4c18d000a03141ef81e9031a031457b818d018a00147248005098220ac10d82230af213ac10189bb2312150449c42038b9616642ce859f055225da0f4c18d000a031411183df1ac5063600284c11056009410d80c50446090c7d087831e96054c1b78c6882a7001441f40b599c62de2015c1bb274d00963c18153196a054c062802b044a1e0c05a85e5004a49cc6574153818a00ac1128783016a1794002902d0436088c1ef8ec3078d02d611186410fce088c6b180050436130c1fe8cd7026e00c41fb8e251c260cac6e9402b844a06ec05a82230c82358c0c68925005604dc66b83fd0fcd00ae00280c5116a00ac17480c50af213ac45988b70a62054a0c6c00502e905fe0dd88dc820314c4060c4571edd00ae0158119016b001406282230982025e10d8065945a264c45f402b800a00ac032822506f205d2032c223000a130426d8507124a1f9c015c097004a001426083f70986046402180b5206a0ff49859041044a086c1b28065038e0fc401540b58086009405a40978fb60ff41fb8783044a088c12581ab01fa213c95a89270446171400280c5044623c412b821b031a11ca012c101012e009400280c504461304060821b04061ada060c2c903d20314112810106f20fdc1fe8349012e001411184c109d612741c5821b05a60dcc06085e51c92449c8e9939110f90306060828f05de1ab40bf42ef91ae2304466921711a50b4e24e8025071a30aa060c0250faa37dc60885ed0a7e17144fc9023018223c4447816b07020e0c54888ce8593031404b8005044613ac81690310436063428c4101800a05d4011802509820014571821b255e025c062822302021fec2ff8273117d04060628097000a290c260821b255e00941118f4b27263c6c3504097812e088c112864103d20b241bc83f702010b2611181e91ac60314112864105a60b2409288a885930fec16442d386a6384a164c1e9012e088c1128641059204062388d6307fa335c70981d71c49025e11180c51ac6001416980990202025c45c89251c39025e04c809703d2009400284c105de0fdc8a48417124a1c7a080c2d30132088c11281e906f2040492842ef89824abc1fb87e885a707a40098223044a0b4c164c37902020b22169c22309820c8449292ea83d3001411184c30f060b2400284c109b607a40628223004a0e2c10d84af040715ac45f41e9800a136c00d868f04ae1e0c260850709860c8c062822309d607a410187148593382471683a918de080e04c925083d31f5442c8c110a7e02fc1dd88e10e7e37dc3c785550cda11f20c6c47d08fe19548be417f9bc63b7c7588edd2151049611182ee800b17742eb81bb044613ec42a851d024a00141128783018a05fc1fe818d048603aa0c6c50507fa17742eb81bb044613ec42a851d0f06092c9d4909b07b238a20bfc5910376141411184c10b8a0f4c1ec82d32136481c17d88f30ab104a638588f2824b13ec2eb85dd0446080c28f8854800b06ec27d85d70bba088c002851d10a9001600281bb031a0b240bf81250252183410d850504460da435081e88253031411184eb025243ac2a08888825318342388129217218047df436983de481c27a853b22310496002817f0592183428280c5044620e441a8dad083e07a441d8257024a4652164c0c50b2222da0f4cf1d26460ff412181e8831b0314459417f8a0a001423883d8800b031400288b124fe090c0bf850507a505fe27d87830bba06ec01680eb077e1a4a002c369018a225c260878309f6001408c83ae800b141410d83c3031a031445285dd0bae147416480050f0613ac45b909b0ce221f48bb84d90e221e640a8855502fe14ec30388a689b3426c149887c8787046433042c9818a20da0c6c51f044613045c682c903a23fc43504005800a13ec10d8505018a175c11184c125d22e34164818d03a21a8428f8ff0800b03144598505018a22a4002853b023208942828783018a13ac41b888b0786092c115851f1a66162c55a86fb116d0f0e11186411ac640d470a91eb07860f4a002c223044a141408c84fb0f06)) (q (ReplayFast.packedGroup 6 0x6ec37340ff837603fa38fc1bb0f2110e60dd84388e2b06eca08463b837618ea2dcc1bb0b711c4e0dd8c828e2306ec55646f383761bca0e6c1bb039902760dd809c8d6f06ec35b470b83764992381c1bb14ad1bfe0dd8afc8df706ec67f46d983762f9a34ec1bb0d391b5e0dd8eee8d8706ec6d2456d837615b235fc1bb12311ae60dd87d8877306ec1dc46a3837630c2061c1bb01851a860dd8fac8d2706ec54f468f8376427a346c1bb152d199e0dd8cf08c0706ec301466583764ec2330c1bb2211197e0dd8e4c893706ec24d44f9837613e232cc1bb25b100660dd80188c8306ec839462b837641aa310c1bb24f518560dd8fa68c2706ec7cb460783762c62300c1bb1e2917b60dd888c8bbb06ec6f944af837612ba2ebc23f05c117368d8893687c30f8470c45cb98da0eac99d40fd81fa092a01cc039096d014e02987dc8b1b13148378b190dad162e04283388b133dac1f545839b3234946de85e11aa5157650a91108ab320e4214886c896b12cc6be43e1800a375a17bd07d05ee209c31e429993e62d5a07bcd7300a62edc6bb80f71afa02346ab813b098e00b44928d7b0dc2121c1ae81590e824ef443f40f79aee014c5db80f706a6160c6b98d6f187e123c1d18d7081ef03dc1f084c9090e0a621f0cd73005a35fc6bc861307c235dc07b85290c7a35d42ae8d7b27fa12d44eb879f0bd214444af858887c30f841fc8cd887c303dc2948d7700a62edc078813707ee35fc6bc863d0c260f8461f81ab277a1564443835d02b2088c6bd43e187c2162a2c1cd7700a62edc1ae8d731eae35ea2acc5290c26060c31e81ab121d0f8607b90348533156461f40f78b0635cc1b18d6f1af612cc6bb8053176e03dc1fe83f927fa08b46ba40f79af235ec6bb8053176e33640188137053235fc1fb8d7501b2102c38181d70e5a1ca435f868d01ee113c1f042999af635dc2598053176e336401882991aae15e435e81ff080634544b48d428b1735fc6bd8d7700a62edc66c87390d7a162610b8d148b070dbc6b94559875635e20d1c3d10345152609b8cd88a7737fc185403b837600ec11f88928a3f2eb413e451d80fa07d403b8a4882ef05dc757444587fa3612220c4c9105509e6056902083f3019c0ac4097815a025a0bbc6c317f60d446064129893e084c793412582520494046844104f24ca40ed8954824b04a4046844103760494187922d0cf607e40bb4125805a249432c8129011a09e48b7839b0c5606ac09285c5109e056443d4129924a19640468441088a00b49088245035604a439c4445924a196412281ab04f2412a092c08d088208940924441924a098e32c827904c618cc0f6859112aa11048168dad109e230a220c2630b1e189c1fb81bb098e491c1ec83d300263fbc58c81c70396111495d8aa1079d098e32c8279011a098c908918b02b2091438581ab11e6156444b426384c6090437f8659048a06ac98c88f31cb5098e12086ff000a0fdc32c8279011a49fc7a48441048a06ac72d884f11de098a13cc51d011a09dc12282788a3b0ff428e427d84f209de13b8cd704fa350228ec08d0e4503a6074851d1aa212fc1238c3b219a35241d08d4e81d309146a789250a3a354428f80e91a89147e12383a7187514766a5851d124a14ec0468d41048a350c2a4851f1a891526046918b07da05644088277113114ee1238c3b0a3e35148c58bb306ba353228fc3a71a9d14761238c3a8a330b0c28c88170a3214141b945198a32011401f81588a333b843334365988e0d946d9450da70236b2283c5d90bbe3a6c28e8a8a89eb299c648430383c20c0c72382ae89e72bcc0f044d9802225b2261c921111603d446f44c1853a4daa25dd3491291057679d86dd02b912e68af8b8888fb380c1e48d5688e714c44df446f9b9231341d48d88889707fc6e84413919623242c443f193263e3c1c78d5d26e50f1e62883a71b190f0e89285ad000a42721dfcf470c410ebe4ea8eb31b810986037826087170da419389250c790de619383691b0a24941bc83fd07161c9c73743799cda0ff41c5432786d236141bc8eff064d0de61bc8d1b07fa02341bc83f9075e0e2c11083fd04460fe46d68db51b6236ac5df86d90aba2bc21d7c08d00a639bc7368dd91cd2399425c86130aba088c73794331cd6046c2c1895e87172dd430a4379842e0ff41c587cd06f225521c5c5bb167e0c421bcc3fd043617a21b9c3fd0bd10da61228db30486311c1b2c3ab1b5d0cae2598db2864f0ff41d6423b84762f5c13942ef805a249454a902d13050b4e23e847f0caa456a164c665129508161d18da88407368c6e483a3189907a617d88e6832b38141128e14831b0d646b141859ab235941d38c3c82eb4c9c6b441258bd20c4410289548233021423a40c5a85228ca05acba905122f2a04bc8e310fa0ae4480402581ae1a1a002c005023202d404b8025024a0dbc4928225044603140a9d30f1ec103166f2813b18d1001611180c5000a086c0128327044a054c092892506de025c05a817507be3b0c7a58025024a0dbc49282230f9505d61e883fb02ea065405888151ec105d60f9810d20c9046609284fd016a025c012892502a604640628005064e13040ba888d07f640147f2841707bd05d605a8097004a04941b78153023203141128005064e130410d822307f601943208d591a26) (q (ReplayFast.packedGroup 6 0xd744aa88970586179a170cc4f18a6309c5c886bd18710ab600a85910cf63ddc91b85e30bf217ec32042a985521644046863c8553164433d874f0c71045e08b8476854b047c43b42a3a1062192148cf5f0d1d09e687a855884db079c13c4263804e331a12fc03d20890926046824a848b27741f9405d83b20172120c2f90b1103a60748d5283db07b417b420d806e10e2100c41917d900062d0800083bf07ac2f8406b8c4e3252007c06b001d034e11f8290811300d40444079829e01e202ec05d01a501ce1aa8072832b074c6f040638b6e018a093c223024d05de42b8882824f0d245fb81f102120f641108f0f253e05dc01b820d100205dc0218ed4824b14c445940d18626297a048c45f0931014e4fb84ce80331a5447940158182014c00a808d124a09147898949002a024425f892500a6034404681251c32006485e840700361bcc84d86d28033005404884bf124a0064092c6e10249006604880d1011a014c84e85a9044a169c00c82410cfe09141e1922d061e3a9c32d909b11e503460488925043600540468a9508920e6c15480d113060bbc0ca84811e9503460298925002a02341228f131291024649282450182049c120801500a6023429d80d10bd2255404881df040206841148b8917d902464ce8923109a024433a901121a62392100c12704820054029808d0a76077c03e8bf700ee1a5424088f283bf014c04685e9024e25540ef8d630862225a0efc95523a646e48939001112d06ee10a84d90fe1049e0468053002a1c8a068c01507da0492029c925002a049c0298535098a02343c186ff0182005431686e903923f342408f4b048e0612029ce8f0182426c26285390a2e0054852824505c223cc123808d036609246eb8925219a260c8e181bb03be196486a8f9300a606141e480d10dce0f3a0efcb89042a0864008801b06421bcc23e41bb811a03040d98e8f04924492093c3fd04c50056093801504e206cc06081bb024e0054138849f011a077c0fa88628377049c00a8271093e125c120826d232a09143ff81bb035a13720efc127002a46540d690d309b906ee093801504e215bc24b84a5093e465413681ad011a1a4c0608925213a07d454a88310452073424b8241048a150a00ac1bb043603040dd801d024e02346f68925002a491c00e825f040247720ddc0e1011a039449281bb024e06b432c8402837702340608e95150905c66128ce4824f249404680c10622449409381df05460914152821302e2131c1d691c308f6319a0b8c0c1011a0c4489281df03e6049c15181bb0482091415281b323ba09cc8678171099e1d7a152c0c10622049c046912505460914156812704260062151c56b20de080424e801883bf03040468311224a077c2b58fef20dd077e0608fef03be023406081270546081c188912503660a940468245048e32c434b873907164c948e88921015a02f42a588ec854b17143e741df811a03040dd81a1024e0a941889125166e09140ef81b3055b17e493a41df811a091c1f681df1d7a2fb41e983c51042005c0c241df811a46a40c241bb8432049e060808d062206ec0ef85b50caa0ab47e281270452418c7c9840683bf16c40d9808d01820c440e381c903960ab432e822903be09cc120824505c916d637480c08b6303047f7808d03920ab42d885b4837703040468311224a15ac837902d07a606ec2dac5b5003113761ff830508050c4604683c3011a2a541cd92af09ba0ab40e48fef1ffd05c60b8831112a917161229040894f367c84840c18d6203021c5cc77276a3302188ce3b13a63c142e38ef68183091c72286b106221ac426384a7011a14a44928009048a1d8437081590b8a0eb4451889f114220d427580c08623129c18b838b011a100c188830f048a4d82188c317071609040468c23024a25541888605048a3a7a253c08d098a24941ec84a70f2207b431982470f3e1b847c9884f0d1a36b23cfc92507b239123c8c4a71d1d1a360ac87d6894f24941ec8005098a02349728245048e1a340d990cd094e1b8413183f71f2606ac4278e0f1fb6056494944a7898a001404692e5124a0f643468e5c8317062c0dc84a68efb363c1438cda82f707dc0bd81e08ec3023412287cc8d1f03dc6b64659800a08a2301c7030c0518ee28c837a861708842bc82250c7603c4611830a8c77089418845d7a7d64eec070811886970c0405e834a89af30a46198ca3185d070e0028406813b02740e143cb972e00dc1bd43399dc618ea0aad41509ad0126121808d1dc6090c0248155104e2a04456856b04e2088486d823f134e010c2ff82230cd619f419c9053065e0f541bf4339811a09be1ec8d85047309bc6d941558bfe175a024c1550472012454090fd042e411c5774239848602342c8823907ee170416290051e8508e62c8859502aa2a0487e83390446090c0469005047e088410b9047058a41448a08239159e40f41de8ebd1d2635ca11cd0a3039640148a090511dc608e434785270cb108e61ec83cb1d7a27243be41558b2208e40aa82c48473023411c8217208d0556121822102a9015602a90fa8b1b026452e89930fed06ee0dd858c8b1306ec2c4451d8376147211dc1bb04750fc60dd83f080cb06ec032474f83762212394c1bb0fd91c9e0dd884680c706ec031468383761a0a38ec1bb0e3914960dd85248dcf) (ReplayFast.packedGroup 6 0x3afa1b7c0ad072d0d4e6cc80711b790a3622c828c853f0a7c291434b97220e8c5de43418b9631b41d08e228643099c1ae8d6282cf22c40b388fc8627222c0b388de86230d741a88bfe85df0d746e142c9859222aa012c13700490b9e1c98e8a823b42bc08e42d1983a0d4c77b4097812e46e215bc5db1fbe2bda136c185005a311a133cd59041f357c0cacbb506e21b940da8fb70012083c233910307f212543418395223e06548508513200508c66b38d6b1ab600346b0420f976a0024372820f1f6e172a107cbb5001235a20e9c52925d60eac2e583fd091e0fdc66b87c11c2d03ee04d89250b1603ac0e9820f005e026c068812f07fa08c41d583a324aa3b5c1b1836f1d5603ec7a3423187fa083c0e9809b01a2162c492812f24aa0d8c1b7811d04622dc476d8f0684633ab41d08ec0841f083c04d89250b163142107c09b0b162494075809b041e0dbc92a420f8136083c1b19254841f3d1c04d83fd01a2162c107839f195a325c00683f91949083e1fe8ccb193a00341fc8cba83a7026c2c5814f124a074c04d8925029e121460f814f124a121481d40d1924a162c04ec43508c5026e04f8007011a026c04e858b01a23bfc08e820183220d740fc8a25128e23420fcc915041e329a0c8c19103a72e8c5ce839f174d0646242903b11a104767a38c4f0ece0e8476c40d1811a088c068409da4aa001c0fc8bf7261e120404d809f023a0c5c37083f9008a040c24a809d01420e540bc936311e61a3a08ec08d03ea40cc71a8de5077a0d641a981911d120eac644409b89022fdc003809b0b160bec0e9811d011a07d492a903307821c1c0bc875f08dd07e63298f6883a70474003858b011a03aa0c9c5450a4d047604d80070b1602340fa8bf70dc20fe402284810206125424b8f6920660bec06187790ca642847e7875f072a080a04dc007011a2fdc08e83fd013603da08ec0070b162fdc08e8481264904760468c7c81373a4c31b9324800f49640fa809f02b6047400a81a124aa0f4c3b48bf7000e1b840228ed50d3a12047b484970ca6195c84482e70136490c1254007890207d404f815b023a06847a9925507a61da45fb8f690cae001c1e78193261e39d40c240079ed2194c0fa809f1ea6001c69c815b0ed220c43998493093e3e3c22383f510c1034606883be83270054100819308ca14c44c04143984203ac272872a813f027c31f814f03ea1b9c819409f829e074c28e809f039a27f45fb80150496120417d40cf9062136c27185ea815f02fc3c3409589f616a42f540898a0a18ea034c21719dd017e425805f11c6079c03483b712a607e40568089062202544ab40898642017e03483b7002a254c044895700be426c4a883d50a62115c774405f80d20edc4aa81f9015e017c44b806912a6212c7cf86531f7e2e0c1c0838b0e863eaa057c84b12a601a402f889712a244443b78755085e099c1c083b703f205bc1c584428113212c02f889703d601a400a895321a62544057867901122554217826709420e8c417408989f24c12034c94b00d2022491989531096254442b89210a8249b488c895710920aa2044c95312920ab4044805f24b20bba044c08910960ab44ab8953213609b2044c84b1292225c037895312a210b4189406980d225244aa89531096248405e922920021e6444b86b300be238c0f380ad019901a6044895312aa19d44a587f910960d241cd889703d60adc1d689511d1a25342ce8921060202f42a083e721661a6427784ed0762033c034823102861bd437b875506823d34898850b0ac228ba118c0bd060204542ce81eb0c222d5c89886e30eae1d643aa8f3d0dee0d2c1ba824f011e142c168823087631abc1d886aa87cf1e4c3c783b18eaa2ad41d843ad92aa02244a5839b112e0adc7a58349056244443b7876b0eaa2ad41d6894d076344c4308814392a6050c42543ad92a6212c76182070287490449040899296050c4aa83ad112e0fb44a8892122221dc4799876b156a1dbc3aa884b03d61574034877712a6252c1f386750ff21ff405e854110261d9420a83b10226022475a44158692252c4a286112262483c4a643ed929625540a183ad112e0f9c1e88dac87cf10bc21489511d1a25321d6c1430737017c2c083219d2e25420bbd0e91d0e19342e9414392aa254c42589490286225c02f817703ce238a0a1c4f10cea10c40a1879b0f5e49148f841438d6a1b1448681bd028505de02f88e312aa25240bb89530cea212c056832112a614c4240895682ef254c0bb895080bf2fdc02f438b87b60f9c7a6894c85c716bc17143219fda2482136d0ef11c507e64258953129e252c805873f0f1e07e47fe895683f3212c4a789531296402c39f876b15c225443a386b521a609b44714095817e105203cc2430f7d017e02f894900f2090c04a407980be252494280791801017e0848951024e017c0fc832080bf049c1a4810903e2017c5234321909625444a98313894e02f449040af815e2522188c311055a2552188c015109619f47b4889712a617f47f283111296453c4a4900112410c4633e8f69112e15944a684290b3a0454869884b017e14fc7f781c71f4a1d4c1c083db20b10bde210859d081e06f404840af92a625441568955085613c405742ef9242238c4a8884b12ae41a43b887951e66116c33c80bd235a429c914890d00ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1a620093a90dba451201ac0290b22004424080550cfa191c1118fef038e00548a785950b1e40b4869847106c60fdc117803504863b8c3888338806b0fdc1b1837107fa088c00a80351b8601a41d58dbe80d3313c65f8ba1197230d464d84b3073e463406c8ca7102a29841c78087004622b4150850918ca2d2c62e403587ee0d8c1fe828f002a0d2401a8ceb00d230cc6178ca3042e30a2034c3ab1a02342c6518068806b0fdc1b18371044600541a48595006a01ac6508cbd03ae2e9a035c28f06a6307c6018c15090a328c53082a117a100d61b18371062e0d24035803507460eac03c807105ce3aac75b84b3102a29841c7830d01b2021c01188ad054214249678ddf0ac61d2a038c13707560e8c01a828f069201c450e8ef31d961a7c5308f4105422d5c68e4079851e2ffc6098c07194629841508bce80d70a3c627806b17462e7c5cd839f19462e745c98e9b0e2101ae018806b19323274186839f192e2054530806d010e008c45682a118be318c8fb839680d700c409b828f143a13440eb869f19760f947a0839f1ff22d5c90c84c280ab00a40088015205a11c410f8d63176a01541fe836307ee335c230806b03a61e74638406b8022358c10f8bb5005201541fe8cd7026e3fbc0e383f7045e005424090d31502151c121851f1aca21ec229889c80ab004400a914f083601e40c240118cfa0044035801500aa06141cc82430f7e30b202ac02900d600542a391af0cfa1ba40e480110b1e165481683d30c0e164424090d31e96025c8d48fa10d123f341558fb911d640145f680550ec501ae00880290b2a1644240902d21a60ff424390cb00d646a425d8cd680d70054016831707a601ac1de811d03220c841ae809703f101ae00a848905a2025c1d583211c810046014858f0b2a40b41e986070b22120433e90d3011a088c2a380e307fa121c95f83f721961ba41628011002617040e3871100d608bc55d80ed09120b441d58b5d06de1452076c94911520b1414785c101da26646df40ed8a2a03d426b80ad04f1038e0148223011a163c2ca902d07a6181c2c8848121a60884162821701c6009c121823d065a411c2b68143133211ba071c0290b22120410b90d3058a0234111902d07a616542c7867d1fca1efc19c85ed077a37c44ad80eb27521002014c0150cfa18d42fc85fb005219042be40298cfa1ba40e581c9205a03b41e886350bf217ec31e854716123ddc2d2848121a6090c11e81150052038c0168119077a1cc41148c1712c61372014c67d0dd2072c0e481c7205a3ddc20e833b067a00a41de86c3014a3ebc18f80ea822b085c08a813d083a0cf46628214827b3ee408cc3cf072a11ac36e8402822b124c2d984e710c211ac1e740ed8cfa18d42fc85fb0b4a120481690d307a60e3c12e84f901c600b41b1831b0b721b0c076821704263d2c1884107846235a2076ca8127524c8205fc1d9098102be05789bf00b626dc43a89bb1a621dc43ca848b127102be02d89b710d226ec057890124da24e2057c05b136e21d44dd816f1f6626ac07683df017e3a1c81280ae81db0be491140bf937619e445a85e503b902be0788f2b03da1ec41ed805b116a3ecc1ef89ab022a10341f582f90b324c2c60b405b80b6240407691a100be263c4dd8869034a26fc05681e702be0bf42b28481135622d408a80f503121b2c36386c1069a02fc4d1914f133e01bc09e405b81da26ec869816f08e600543ae810700b6090c312405b81da26ec8698473002a2fdc45a8565135604540b7873d10d207ac0f9815f131e0bf4086910502323e7c32a865300b6111c1c086bf071202bc4d1411980be25fc7a582c51bd5041e0b7873d03e62fdc0d492a72012046402080b1020e441470082a71e95057e076898f02c624045fb88b502be06dc0dc88690aca26ac0bc89a30fa6267c213820b01e2077a105cddd0c4905e64dd80ed131e058c48090d3137e19c4239815f10d20edc29f820b0ca6111c1c090131f5503b64dd80ed137e05e430488691272150405e9079091624043c78ab5049e08ac8ed40ed82f21824117867d1f4a151c42890990a6a14dc2ba80ed00da181c389423999d20a1c6e7421f80ce03e613380f9124a35a2072ceed1e5e039488289e8841f0e1c1ea415b845236b40ad822519c236c412285c90615056e0ad84450472026610f82191a36056c0028db10442357c04c920b096e36b204cc0671b0a08946d68db101321724110820e848b03c404c8d8524161a6c38d8511048a3d646c8424580b236bc04c8d85048a0e946d942458182249492a90fa8133091c6d980991b5e0e7c6ce40999b5a091c195815b09920264243834906ce0fdc6c882451b5620542688ee708160edc94d878082b70b040ad430b8442357a11cc92504710b0612382391b6a36141bc8369064e091c112836717d236b46d88d910b863b9c3c2878d0b0a1f340a785d682b736d41858ce080af049c212403d858248f408f85ad02b640ac02b803d17c506f62cf90d901221dbc0de85ce877f3774414420b83e61e9410543b1982e0faa02ec05d03c10eb61588ad88743149c257439b83e641221c5c70307150e5e0fe8024824b049445b438b9f923fc425742a78bba0a9a13cc27910dd016e00d805b0db10dd63bf8dd085a30b4475c4341800e0562188c3410b9638f2168c31105a2) (ReplayFast.packedGroup 6 0x3ec43b880f103723ccc06480671039012e02f884503de029c306817700aa0a5c46f804b0b5a0afc59b86690e29004e49a80030c1a05dc02a801300e206ac2d682bf166e03fc146901880e3017c46f845b05e235e2009c9350006004c4c4888b0097012c499805f108a24dc84a876d0d9206bc46f876b0e7e17cc22680550ce624a47ee892d0566141430681770b9a3d3c648900b051215e44978b3d26aa24c48df832f22924e22025c60d23ce05da009c93500060154161881f11be000c02f82f1126a116c30680c10b9a39f2001c935000624ac4228937127619e4154805f002601c40254013800624d449d805f055203cc49b8679108a24ac00981090097237c17581c4802724d449d82a901e6004c0c588de8027000c05389351276017c154893901e624dc42281ef1256030417581631f62113c31e9005126615e48a0930712620eb413e40039276000c0538935055203cc060863d0af216542c79005002624a415e811f02d20aac579902e802724d402f82a9127203cc49b884503de0304147859f056a004c56c892d03ba24c2009c4f12369000e49a82a901e6004c0018929057a012c498806300fa042c786404b855203cc15e805f1272004c49b884503de10842a782f7012206643b78323016e019c3d3801f044e4aac496888318aa0d3c142868e800724d415480f3025e017c49c8937108a07bc3f987ef01820a3c2cf82b5110624b40ee8931084206f4048819904b202e4001804a83bb17fc1f48f81117a08d435b84af00560c6c26541cb8e6a40bc0b441c582c61dd20c5c79726161d343db41779276211449b81ef125617d48e087e482db1eec3ca87b90f4e13c42a641018022030481440138026006c11989a681e7474c02f8845127219dc445842f222207143b7876b12521b0439f80f311be130c0f281dd200e0444498892d0b6e24dc3da892f2802414a079c01101820be41f582170f5601c48028827016202cc36c40cb882e0d8c1ff40bb927601564228939126e01540f787f30fde222c21791110ede1dac3d3873f00be474c8719117110615740bb8bfd125a24a449884ef09da19342cd91e90a561b6c30790bf0776483c4974055817607bc08480cb0ee603cc02a892921c6017a079c10903e2047c3a69226819707bc158812700be15fc56c892d1262020c079405588d2015449e40bb91be24dc33981cb1fd6000c05d80b9015a41dc22d818b02da07bc3f0876d0e761dbc3aa85310202303c27a83b50766032c325853d118a1c6439084bd07ca14cc3a486a70af61c5c1c28075226244ac89c41b1800a00b408c813d048606c413683a91ab106c63be83a903610c3e04b8c46858303841608f8a805b0014111802c82e305c46b1402d805a017a151c99d0a622682016c02d06d21f32130c50504460014916830f044a13ac12b83c30fd619b402f832115ee0cb4151842d1ac630948c482610a822112151c63105462f0a196c9b5085a358c612826110cd0c8645988b1106e0c84445432b933a2174496899b064318c495e431fa47a00540ac8109061e34e418f81ad028612442d7431f8a320ffa17ec2fd050a363c1ac8bca85fb0bf45db430b87b21f3217ec3590d1d0b9e28c805685a346946f789b6858315dc2e8406b9b1a01ac6e642a788de01e41e342a18d523922146c2330d7d0a1e12585730aee3832069c1f3047e034c25293d484f342c483d899a84bb028c075423190a61b4a109c3d90e550616081872682370d2404d8bf70022061408d825d0521046e0c28057050207d400883491e1e2fb47c78a3480af084c0c2811b046200445fb805704bb017c39793cd09e223fc17889bc846341341184057869208c402b84c90236084c787817904a728b42b34245975e0d7467e42318426061410acdb11b5a0d745df411b8426061410a811a830b088c0c24215842a2edc6bd835d06aa32047298015091e39dc1d18e5e842b2edc109834902b2017c1118d7b06ba42bc44d42138692026c1a4820b862e07e61ec832683db22bc459900b1155078e4d6841f1341077e05e84a6822b19c4298845d0229074e1ce8844839707bc14641a9937e11cc4d889a30ce2128a076c8ff120623dc47d80ed1ff9064632685a3231213dc8f44189887e424201bc037068d0616002811880971a1c025804f081d036606c868682f300441ec416f87ae308a0afcb8b226a0d7486441439e26017a09ec3751ad1048613e805e823b345c3154119923a017a065c35706b6032a08ac2930f321ef47da40ed99561e62071c8db00222352038c2f90f56209c32892971e420ec2034cf49000a0c3a02ac121201900d617482a91efe1e8c74c40298d2245fc3864011a1a6120401485910b2a00448a78fef002a078c0e4803505623d2c8dc80970592015431480271f423f3415582070cc6474c12986ab2041015624080290b2200d47a582b11fde072400a85951fca401465985ec806b00447f781c70052005412e914f0902434c02a803500d20fec0388a8104864eaa038c0290022097486984810cfa453c00a8fef038e01a41fd85910c8e07242ca80eb00e2008c53885fd0f7e0e34013802b0cc2138438540718022453c33e8029002a03ac1118bef21a612047f781c700d21644323828f0b2a0e448b583ef0e224bd46f2807100f311bc1d5901680e33634035c60b1a49)) (q (ReplayFast.packedGroup 6 0x47c6d740c586c60fdc02880c50022164417a82c50f660f7c09840c587ee132417d8075023e17640624051978a34846df8ce71b7201446ca40c587ee42841e8867f1656409c10140758d4207440dc404d80be0134519821700ea08fc44a83631d3e100a03ac05f042e008c0268075146500365f480c5001a2f2206bcf0b17162c0c06b818e809b090c11e8023042e017c0268075869204c4170818500ea03a414794288263370c077cdbf0756312a074cbe905c203147ba8bc8818b04dc0c581c119a101d67698dc0809b3c2c5f483491b1643245c58b031c6e05b416382fb002206dc97c818b06c603a2011c05f018a3c3c7e3881d1e1a0134098823f099203dc129801107ee08bc7718075232a431c011902f072a208c1b2407580223d8c07780ab063a01d2098c4c901ee094c00883f70492098c02183f301de3b8c03ac0d51391013606283f71e1e207409782170692090c11e8441009a05141b28f0b07ee0d241b183d5076e01d45e18705176101d68ff80750d3e0f945b18d99026236520dccf3905f503661a4836307aa0edc06c8bc9178600365e58bbb001a2f0206cd1ff00ea1a7c1f28b631b36364c68c86bd19b901367858bc719d2348c69d8c4f1b7607ec026808b061a03620b6c08b1716432489a8ea3112a1bbc37583630c1e1a9428884b122450316786821700be03140978243047a05b40089429036f3c2c89a8b8b112a06be1a4836307aa448c1db896082db50a417d8f0f226a2e2c0a2906d108205b46a74133a80644ea00cc043003203da098c3ab188504565e38b7d00de210a047c5311b6501ce0ea89db0b8608146e8403186922f0c6728131026600c469b8d1f1b82134c6e1810b03320f541db80731b260d8c0d74073822a01cc39683dd0de2023c1658ea283474a9c41b81a307a206940ea851b116a22dc4559417115d06d6643868e83672a0402183f301a906be2fb91128217042c6bb41a5906e22dc36f88b283230644623818503334c0c5df4191940600441e8806d0322312c5c88c51033204920c8c185013a06440ccc137086506461a58bc8831f03a40bbcbe91a3e37046e184d51b2635346e28d3703f60c242af850f086d03a65f48ed3026e03a40bb8cd519da33740fe850f0abe0c243ef40d781ae2f1c5e185c31795035e5f4818b1a3e37046e18ce51b2635346e28d370612157c06b850f01161d2a0c5ced3026e18720c2c837015a21f20bbcd371a7e334c0ff8d2881d3370c074844b19d505b66df8dcb03fe339a0b4c31706fa0c9a0b1c3a5186d058643181ba82a30d8c2f7414fa4fe004426492870d4105160088d831ed105065e283ab172103764b68223021e16bc06e865d26aa305a09cc08d05f215f47bb86dd0db20b12050c0a10309002e8bf800b003a123208fc2fb2142210208acb870652013c5e6410b8a922eda07fc4130daa1b7c46340f988f61a02079c5e9023a0fec2e087a881931a0423d827b006d02ee1f08f868173441c7978690800f001c1094055813607e201ec2250296053c0da801526523d2401e85e90d220154038c04b0296053c3004055821216bc0e682fa80971a143a8401398ea099a007c301017a0db2004c52b0a5a082421b400380aa24e400180110b9a002449b893b0ce22114238805f0afe003c49684f10026012c189806f05720502025c45d0cdd004e02a89390006004449d857f0b9a002449b8671108a11c43de816d0d9e10c40258312801f015449c8003002224ec02f857f001224dc3388845001e222c8e981eb095624c42b28e8d002501564228937000600442e68009127619c492c888b03d6017c02a88df03a6069422e82f1009624ac0c786cd1266133463d855680ab426c001404b815a11741788144802724cc30d892e801324dc0018011127619c4007888b009624e4004808d00aa24b40098071126215947468933125e17cc29f85cd1956186c2de85c316de0cfa038c0f1001e222c0258939001201544968003002224ec49b884500be130c88b87d3077e1eb449789330e8a402a009c0f1001e222c02589390006004449d8071126210a426183bf002611444994071801e222c0258939001201544968003002224ec49b85651d1a24cc90b892e80ab0ac442281eb126e000c008893b0ce213c4218806f0812120c494893120a6017c191836105b900264228937000600442e68055009624e4078800f111601c449684f1086201bc77e8c19130606cc1238009062a18842034071924a01c409c8dc280e3358c09b80f880ab00b407881c28097003c001909b0985004e77b802d0385003e422800308e204bc1898937002224ec02f82f10229000e49a800305d2211449b8679001e02ec17c82f511be0714495400f801e0ab449d400f801e24d442289370cf2000c174860d02ee0bcc46f801301e22074033891e802724d4001860d02ee0bcc46f805f03a62a9a007c935108a24dc33c800305d2222c156893b02ee0bcc46f84c308b60b3c0dc8f23055a24ec49a8845126e000c0bb82f311be19e417484c30e1e24cc02f888b0fe61fbc4968a21126241a43b887950eda1e8433c845b059e05840db82970b7607bc2119101059a0ac40078e910f1215e40c886230c3e103c2968b5302a1000e49a80030026211449b81ef014e18340bb805500be012c44587a311be116c1789069154e) (ReplayFast.packedGroup 6 0x34023875b06fd011e00680490032426c1628217014100360248019063a085c00681ab020204140238f2107f203dc125804d1f5e08c414a836300da4b52026c23301464f742b48202808f07cc8188363164500360068049042e08f4023836907fa0fe418e834907aa0d8c1db80510b760afc3e381770b06013461c8c3b189217846214051858a0a3c2e083df00e5011e02f8049042e00341fe823d0032073c17983f9033a03c4174831d06920ac484d90311f3e1f4c1b186550ca62e0c02380b703b20f8c60b825505161c04359874510b6080c0f681eb1b4e0332023c2c5051e2fa418186a3053a197c043838f0a12011c0288d1f1786312c6db8d4d1bd200bc18680db0e9501465f485830282011c0268c3913b60702026d2cf075634846dc85e11b29011e6e08d231aa236ec2f08d96801b00640068a0716b6012410b831b05e6073c350909b06ca177c2ec831b07aa0d8c29283cf0772141a006c049042e006402f823d009a003415f9429226a014465b400d839e0bcc7858349058a1a0414788950f4a0d8c1db804700a21ec406c800d00e7347c3088d9280a30d8c78583491716035c0d7404d863a426c0f990310c4a3e7c1628363140e05ac32a86a28093006408481f1110201fc6008018808f348c3088d96804735ec026868e803b014458140198032162c023801d0032085c02480230c7a028434840238092006407088ad008e0dec8bd801d00461b4c509824922ce01cc34890fd07f60afc2e0829d21423e3c5cb817a80e709241bd81b50996137447981ad0aea0b6c6f382bf053a184c33580f90191008e024801901c222b4023917b003a05240a682bd27ae06b482a849f04923d0c16c83cb004609d2024c047003a09242d5935301d5011e00e80f700320fe402383fd060a18f428c872f01fa01cc0684047803a03dc00c804500be01241fe810f0202037c479804726aa0b8a024c5190202011e07b88f30e5e0ff494689db269621040c3935107a203b200ec019042e00740248047004e03844568aeb01520af417a9054808f009c00883051612011c1b440a9858a0286147809d80f201ae0358bc880930a9c00e8019042e011402483fd027101261b4801907fa085c00e801900222c24023c363008a040c1ea80d509360284383401d85d20064078805f05620bec001801d0da6011c12a80e1060a284c16a828b115a45ec1bd91670e020c8c3a28fd10092190c0f08ab1025a02fc0d680ca80930f444d288f70526217a023c019003a0a9c01bc04507fa037200ec2fb0032053415e801d01c23c9c0d682d5115a127c3838f43008e0deca018036808f0af40d680e1115a3d0c3838f27094a127c0a680451fa6030c01b816907aa0e3c07d401d85f608f4836801d013a45ec1e88145265a03aa00ec01907f2007492a80e8803b00641fe82fb047a41b4097821706c600744208dc7189a372c5e28dbf16e2365200ec36307f20f4418d8f69028a194c32b88e91e3e4cb41d04019842e017c00c8047003a02a400882a901560b14062823f0c7a46bc20090cf00923442062c0e7266d02ae054801d008e3c34055823f04c618f2055c0a9003a011c00c917b00be28cc787837b0b2a0044540804907aa0cc438e40a9803a011c00c91fd22f6085c1a4805f047e000c05580a9018a07dc06382bf278e4dac0999194818f07dc1bd82c50d020a743fa84071326461406387d0818b0f441a181a5021623cc8678acf01da03d42ea40a986860dec5199337018a048c2ec85df01523d82091c003058a411c07f40c594660f442c68f6081573c3478780ab27d24f1a055c155180a311416f88f3009b2edc68a81bf063100760238019042e013400e8011015607dc154801106f6017c062856b017e04d406480c7a806031a064c4f314f90316091933681573c34023801d009a006412493e91e1e3d8c05580ea803b0134023801906f645ec0628249019206440fb812b057e007416d90c6825702fc4c982c50d0246144ba8b31053d0326023801900be311406280c882470b14073d04707bd03260c880c8818b0134023801900be3c3440e93e91f1e031462280c988de03249468840819323cc1d38c3e818b3c3c14081f50795011e121801906f645ec10b804d018a00442c886290c5e009c26f80c903ee0b1411e8011008e008c82380110b2a00ac073820f0cbe1b5a064d17b0c5218bc26f8f0d0b22004420085950056104427f854507a9031617d823d009a0064023917b06f6031409182d505ae007415f826513263e3c3338401230a0324095401d8ad60b148ca9389141a00747a84123842e006402680c505f608f49c18131058a411c53881230ab504c600c804722f617642ef8131004607dc1bd859301ce0cd419b8602826348c45308f60818b0bec7868f0f27d205149c1809d908211ba028d24d0752362a026c019080d008ea0183d48033008c0268051047e090c00c804300be004477181f70366272405f8aa2803303dc26488f31d92165c15f90db1502465400c4051818a0134011821704920fdc26481310b220b140288363109e066443e40518b823b8c80280f700a213a404e8de7095a12ba04ec011267202ac5bb881b013904c607b83f7099223cc8508131026e21046d7413788fe49fc0e486a082630d8c0288191108103160268023042e08f4062836481d3))) (q (q (ReplayFast.packedGroup 6 0xce408836307ee4d8c0058dfb0d5a059a014cd671ad2357c25983630061006e11485e907ee3e64892867f1bda16a451e8f9f003604741e8837705f5007e89382a12371003612182a7001a0d8c1b4400d801a090c02f8001003e000c01483fd07f22fa40ed88b50062449c79291b91c921aa4829825a80632ed46b38d631ab608b46b04029902222d40ed8441024a05d200fc12f02b23f7c1fe83f917d2076c08f800a803b2ed46b38d63187a35ac5b88d5a801b090c153805f0002003451e81a1003a308c1fc82d32062137200ec44105a500360008243047a08a41e88363003a00341fe83f903b6007c893805b0351007e0838d62801b000402f8243047a08a400e83d108e2204400f8993099211041fb8f65001a0fc435c8f24803f076c09e88d90a62038a00ec3d125561cd47a98fdf03ea1a7450c8161014a0bec56292b6801b2ed46b18cd71ac2075c6af81511ab5002e5e28c4d1b8e08746ca400184420034000800b003a426c018401d8016007c00e8001001a085c014803187b20852014c2c5075e133c1488f9f206219540f983d30e8208341e2849703a22b2a005c00b001a007c00e80010047426c57b87371342267442e86df0005002e00e8217003e003400080230006002c162828f00d600a40428078805347f40be83d919c236146d686ed177d002e4ce80f7039e002c8584023805235ec25a80228053004423890b104f202141cd401f84860d9400683d9003e426c000401f803a000400682c5042e007c17987b3117200da00fc00d0002007401484cf075e08f412181f3058a40c400f848f021a065c1fc865f00b900a600e805f042e0b14000800d056200a417c82f313422bdc14787b311722f0c6e08dc31a3e266c25981c10afe2b644cb4029803a0b1410b800105e61ecc008828f001a007c01483fd00a100a68b088a9133e265c2148dc4803f3e7c32a824310660b1410b82f30f6620a45ad8a71182e11048c3401d80022fdc093800d003a073c137401d934226745fb83d9011d0026121821280030004004801d001a017c01880330052007c26782a90522011c30c90af22ee240c12281148063000400482a9001a0122004c001003a003402f8217001200c40088033099e00a41fb8e4b006f0f646d6403180be003400e8001042e002401880338522133c1fe830504fe4f0c1ae93d08063002414884cf0052132412981d10d4100a614880b5279a0d7444d4009858a0a3c4ce8009270a324c0088003001721744028809133644bc2c340099af62edc347860b1a290006004857d003a0004004800b048600341098305006d002e008867f05f608f415f8029006e41b400585d902b9002e008823d05f619fc15f802920da49c48bf85208013007400086dd058a085c00484cf07fa0c1402280371eee1b62004c01d058a0a3c10b8243001a002400882f50f6622e45e18dc1189623d468f802f015a0a62004c00d003a0b1414782170002090c17d823d058e458400483fd01390006018857d00620afc02f800b0002133c17d803307ee42844208046806750a40af40318016000400e800d058a085c121803105ea1ecc00f88b901dd00c6267823d042e00cc018400b80020074006805f048608f410b804d0cfe133c1d7801f0646002c0a7848f04020e4a005c3af0016057a026c2c5051e0274162828f0006004417d82c705d200cc004804d10d626fc45b9001137901362bf805b120221a445a89b1017a01bc07a816508aa1b42004cdcf179637446938c531a7e2d5c2878f451ea90006026857d009a16ec006801d00be0ac44d08217057e000c4ce854105fe19c425d88a9100a25cc4048ceb19d2334408980010011013600e800d009a0ac417489d1097622a447a899b225e116409f404d803a0b141478217001a004411e804d00a30a8c035404d802200cc25d916119d900ce264807480630f6444a401d803a00c417384ce80630134018801d001a017c02882c323fa00344ce85db00be274410b80231926000c47a885d100a20244cd8459022d008e3478bb70066008a028c0f702024e12026c01d001a004492c811b00934c9407b868f176e47f4019804c8063007402491fd02aa133c787800d00be014410b8031004501460069325009b085c0114049803a3c3c02482c300ad012607b800d00be4e14018cc931eb608fc0bc884f11e9007600682430062084c006801d062e0152023cdbf178a0d746e34031803a003404d401f97920bbc6e6401d8486007400f800d0425007600e8fc71e1e0af40fa936b0289007600f82bd00be10140d682430039007e15e82c3003e1104a14401f9e1e0034121814500330f641b2400d84420064024800d010a085c00f8031008e0dfc1ea85f71ec1011e84d81f31f3e0b14804930b073619544f482ae8063090c006401f80320c6c0068043003e0d8c121823f042e0214024805f261600c4154804707ee177c05882bf009a0cc419985251f5e05fc1c5880a809b090c2c689c91b5e36ac5618d9d033205cc21d40478486175a018c0851392175c41386a0803f00640068043047e0df402f8049003e0f5405881cf042e000c12180f706360214053930b01260a5430a8faf229600c42928e8510461bec1c585070ad24b7c44d8f9b016900c657b81a501fe00c200fc243010a426c0f982c5034e024c00f8614801b) (ReplayFast.packedGroup 6 0x3c0578165136100a600e80090432002c112806700be00540008571001a00ac08c8029084a0a0c6728ce906a217241ab8cdd2306336c98683f7045e40146738d2f1e86200a015c0010012019c0058225001a00742b882190006017c1218041008634bc2329129017a129c322802a80871dcc7bd8a79261a1104331816f07b20f32020c3d90a1900760058009013e042400481470296086403b800b044a019c02f80150002010400e804b044d00760018001047a0072020c14725fa082c6c0401d803a00ac6b3835704cd00ae6978465225210ac05e8f37120202bc8c7401d9ac6347c69b8d2f08ca44a412684a68013002c0008341003a002c002800100be0c2c005801d005a0054004401d803a0004005802b099e0ebc1fc84a88057002c000822900be007469c8109008200c49c28c93100e267c81781290056076a020c00b0002007400a8243133e076c1fe82a680730f646af4037976a06346ac40319af6355c6bb85c9133d00be11485ef075d0066005801907b2026200cc0c100160062012c0291aad00760008158803700040058cd7187a060447a4017805a084a006cd6710e2099a000c08d04460002005c00d044a002a006c01b003a00340058925000a005c0a1821b01c2009411f828708e9009602f801b001600342828925005a007400280170f963c940a180e10a0613f4125825d0475006e006801d001634e40ac800502860384281821b00360a948178664803700340a1800b005a006a00ec00b048600b449282a6803706b41ff401780160014005802d080d0036111800b805e003400d89250002002c00b805f0102086400e802500f6041438a82a6805f0034492800106e60072012c5e907f601a41548349021e284c06f8f1d05c60dac4798d6f1aee34546a185e11ae9007600b89250002003410c808100f617a4034800b0242007401285e90ad64b941b384c91d0a11e4135401d80be24940008017043e002c006821900520a0c675807b00d20aa400e88f319b600ec0b140299aee33646bd868f00723452012c56b27d23bb407281d1039207641728a7c803b005c4928001001a086403d92e50bd201a400582a906ce07a4742803b1bce18aa00bc00d124a002c0008229003a005c2f4892507fa0d7c086837b1f12092c79080b9255a2e2200bc00d124a000400e85e90452002c154801b0da61b741fe837b09ce2e2431585ad01e608d414d88f3002e355a00ec05f124a002c0008229001a0aa400d85bb00d2204400e88bb25be406411f81aa803b20446ab8bb71af61a3c07b830706f61c845c48709051e0aea00dc00d0036249400085e90016020c044865917123e0c39491070b26072a00dc92500024aaa006c025001a0074492800100360fac005805f1e4a00a46b987cd1e3a0a0c4c9856b145a33840869105063602e40cf8e28804b003400e8003124a000400d83eb0016009405380b30162017c79291b7224e018c2ee80bd005200bc57b8e2101fe0242017c1f307a2066a014c21100f608a2012c00d003a000c492800100360fac005824b0456009457b82d100be46dc8938e210a8234cc0c486f9156a1c94359878f0c923ca42aa8553027617240da861911b50096492800b049608ac006801d0006000400d83eb07a22a6402f91b7224e0b246998ff5156a0e0c3c7848b1365007649280011abe2494000821f003a0adc6b1800b1aae017c00d800d07d6000c49283d501fe0cbc21e837b1e260ff413b401d924a00046b1821f003600341f5800b003a08a4001835f1022068a00ec92500020034005824b15322d94188400d924a017c00d800b0002003400e8067043e000c10c815b224e46dc1a1824b045634cc37c86b31e510076006892500be006c1a180010452000c1038d5f236e449c05e82510df21acc407830e801b249402f801b0686002c000800d00ce0dc410f8f25236e449c0018219017a3ca42a086ab156a093c115801d0b7e1aec830401d84fa11b4200400d924a017c00d8343000208a40018207001a46dc89380bd04a21be435980970199003649280010016006c114820700060d0c6ab801d04220034053823f004a204402086dd19e6401414d4025906e02f406686ab156a0944459400d924a002c00d8001187a00341b18c78803b24940008d671ad212cc005801b00be08a45c4802506f6010c00e8a8113ea465413e4025924a0004005801b04522e2461e800d9aae0dec0068024804f2edc09d8d76804b204466b818110f900761b183fd03b60fe4018401b8036002c00084252556054c041822906f6139c7c492ab084a280c0da801d0c7a089c11b802a803b23cc11982268037002c0008425255600361fe80f703b60404397400b8486002c153837106d1002e00682f5000208f412180112652002c001801b1e96007c66283de80370d246b48d2b187a357c0fe808b075235641b1801b07fa0fe40ed802880372ed46ad804f061230f40178d631022335c00e8025004e3502005c001001a0bd4120823d048605647a98d390452002c1bf837b1f1212e41de80a5044d002e0ac83fd06d205641fc83631a7204bc9948be903b60044117855100150036000800d0486006c114837b01760dfc1ea8033877a03aa00dc001001a01a411e824300360d942f483fd0bd214642dd8811006614641fb9363116614bc45893b71b91)) (q (ReplayFast.packedGroup 5 0x2c0078219005a019c00680170026046200bc4c900c9004e003800b150a0864002911f0002000c02f800f005a019c0068f250fc600fc845826904e61cc4121844105e6076c0b8823912020d443bd8c4303063372007c02d002219fc1e1806925ca17a4012821907fa1bf4542908b04e23e7c849800f038e16ba004c68b224e46dc11c84f100de22d2002c003000e0004005805f002a0024267910b223a00dc02980051e4a095c5b48345078a0ef403081b1002620940754005800a002c00a8003000219fc1e183e100d248b4280928900421c7c1de823d0325002600a8067044a00346c08059001243ec792850d00662da2009d0db01d5002633f89048007001c000800b0026000c8d480388007004c00c8003000e0004005805f0012005c0168229075e503c1fc83f70231005e2678037000a0bf400f4009802600640038001001600240168229075e00bca07844107f2076c40888b48027006406080070002002c00b82a900360074009805e803b355c01388a88037006400380010016006c01440178032001c06080010016090c01180291152204400b801c805300940168008804b08a45c483ae8047006400380010016006c01184eb04ae0caa011c0190002002c003801b11522044121801d818217a41fe82128037098411485e9075e133c1fb940e8027008c9c2400f80ce00342f48121004a465414182ed19ca33a401f835719b5001e00380010026003c33f81f50786025469c87f10cb20c7a007c0130016003c003805f002a1e2c00d82a9270a0a8c6be4013800e496400982250432003c003805f0002002c994801b084a4e14012401b8016005412180070a32084a007c0070002002c007867f03ea0f8406785191b020894885400f8006001c005805f002a000400780670432089403e923d265217a400680130036109401281210bb600d48e882830ad63ca46728ceb27123ccc0f186190ee23fa200dc007048600042f4800b002a4afc0144013800e002c01e400f800e002c28c800987b24472003c00f0016017c003801117ee4e1400482190002004c6ab801b1ce9004e0048007001e002c00082430432019c00a801b1cea004a00dc64f14f1001e007800b00120894033805f000201dc0018219000e00ac0188425270a324c4cf85ff003a00ec00d402b8016003c00180090432019c00a80010486267c00e8d5f032a00a60058212803b267473a899b1d86217419281de800f002400580150296051c0388009001e002c11280150002090c4cf81db07fa001a007c009044a019c0008003003a00a40fa8bf70ae21dcc00681571472044423291290a8202f491781e70f86) (q (ReplayFast.packedGroup 2 0x1c00691a90011003600580010006001c00283c30792004400a8009854635a2002c003000e00040058005005a017c007800d075e08a4a0783f907ee05c4345835d0012359a006c00b0002001c001800500be003c01680670432447c0068f250fc6004c30b825f01a60b02009c001000e000c008800500be) (ReplayFast.packedGroup 0 0xb000a000c0088001002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30635 : (runProg 6 (evenMask 217) (s30635,get4 s30635 0) p30635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h18 h32 h38 h40 h82 h84 h86 h88 h90 h106 h108 h110
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30635 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4470 u32 32) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5959,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6853,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u127 Z3162 127),Z7641,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u84 Z183 84),Z4915,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1298,(R Z6150 u108 108),Z1298,Z1298⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6987 u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7730,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z486,(R (R Z5146 u32 32) u96 96),Z486,Z486⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6518 u110 110),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u84 Z2688 84),(R Z7141 u110 110),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3569,(R Z7848 u108 108),Z3569,Z3569⟩⟩,⟨⟨Z688,(R (R Z5607 u32 32) u96 96),Z688,Z688⟩,⟨Z1871,(R Z6696 u110 110),Z1871,Z1871⟩,⟨Z2980,(R (R Z7248 u18 18) u82 82),Z2980,Z2980⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4546 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z6014 u110 110),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2248,Z6881,Z2248,Z2248⟩,⟨Z3201,(R Z7663 u110 110),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4976 u90 90) u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1376,(R (R Z6190 u18 18) u82 82),Z1376,Z1376⟩,⟨(R u113 Z2532 113),Z7007,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3352,(R Z7760 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z545 79),(R (R (R (R Z5420 u32 32) u87 87) u90 90) u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1761 u102 102),(R Z6587 u110 110),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2743 113),(R (R (R Z7184 u18 18) u82 82) u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3641⟩,⟨⟨Z714,(R (R Z5716 u32 32) u96 96),Z714,Z714⟩,⟨(R u38 Z1933 38),(R Z6726 u108 108),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z3031 63),(R (R (R Z7267 u18 18) u82 82) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4757 u32 32) u72 72) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z6075 u40 40),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2342 u110 110),(R (R Z6907 u18 18) u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3232 63),Z7685,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z320 15),Z5032,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1430,(R (R (R Z6219 u18 18) u82 82) u110 110),Z1430,Z1430⟩,⟨(R u113 Z2569 113),(R Z7028 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3434,(R Z7792 u110 110),Z3434,Z3434⟩⟩,⟨⟨Z589,(R Z5497 u87 87),Z589,Z589⟩,⟨Z1813,Z6628,Z1813,Z1813⟩,⟨(R u63 Z2815 63),(R (R Z7215 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3682⟩,⟨⟨(R u15 Z738 15),Z5764,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2007,(R (R Z6758 u18 18) u82 82),Z2007,Z2007⟩,⟨Z3082,(R (R (R Z7284 u18 18) u82 82) u108 108),Z3082,Z3082⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4853 u32 32) u72 72) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1259,(R (R Z6102 u18 18) u82 82),Z1259,Z1259⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6960,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),Z7709,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z5092 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1495,Z6344,Z1495,Z1495⟩,⟨(R u113 Z2633 113),(R (R (R Z7046 u18 18) u40 40) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3500,(R (R Z7824 u40 40) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5563 u90 90) u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1843 u40 40),Z6668,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2929 49),(R (R Z7232 u18 18) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3733⟩,⟨⟨(R u79 Z757 79),Z5855,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2105 u42 42),Z6829,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3115,Z7368,Z3115,Z3115⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4515 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z935,Z5983,Z935,Z935⟩,⟨Z2189,Z6861,Z2189,Z2189⟩,⟨(R u127 Z3166 127),(R Z7645 u40 40),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4952 u87 87) u90 90),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1307,(R Z6156 u110 110),Z1307,Z1307⟩,⟨(R u49 Z2511 49),Z6992,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,(R Z7737 u110 110),Z3320,Z3320⟩⟩,⟨⟨(R u106 Z498 106),Z5152,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6540,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,(R (R Z7154 u40 40) u110 110),Z2700,Z2700⟩,Z3587⟩,⟨⟨Z692,(R (R Z5657 u32 32) u96 96),Z692,Z692⟩,⟨Z1912,Z6706,Z1912,Z1912⟩,⟨(R Z2991 u42 42),(R (R (R Z7253 u18 18) u82 82) u110 110),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4574,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z6019,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2252,Z6885,Z2252,Z2252⟩,⟨Z3210,(R (R Z7669 u40 40) u110 110),Z3210,Z3210⟩⟩,⟨⟨Z249,(R (R Z5002 u32 32) u96 96),Z249,Z249⟩,⟨Z1389,(R (R Z6198 u18 18) u82 82),Z1389,Z1389⟩,⟨(R u113 Z2536 113),(R Z7012 u110 110),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3372,Z7766,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5432 u32 32) u87 87) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1788,Z6596,Z1788,Z1788⟩,⟨Z2753,(R (R Z7189 u18 18) u82 82),Z2753,Z2753⟩,Z3647⟩,⟨⟨(R Z721 u110 110),(R (R Z5739 u32 32) u96 96),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u38 Z1943 38),(R (R Z6731 u18 18) u82 82),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z3049 127),(R (R Z7271 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3861⟩⟩,⟨⟨⟨Z88,(R (R Z4814 u72 72) u90 90),Z88,Z88⟩,⟨(R u86 Z1122 86),(R Z6082 u108 108),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2347,(R (R Z6911 u18 18) u82 82),Z2347,Z2347⟩,⟨(R u63 Z3237 63),(R Z7693 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z375 u40 40),Z5045,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1452,(R (R Z6224 u18 18) u82 82),Z1452,Z1452⟩,⟨(R u113 Z2575 113),(R Z7032 u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3452,(R Z7801 u40 40),Z3452,Z3452⟩⟩,⟨⟨Z594,(R (R (R Z5532 u32 32) u90 90) u96 96),Z594,Z594⟩,⟨Z1818,(R (R Z6639 u40 40) u110 110),Z1818,Z1818⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z7219 u18 18) u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3697⟩,⟨⟨(R u79 Z743 79),Z5778,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2024,(R (R Z6762 u18 18) u82 82),Z2024,Z2024⟩,⟨Z3091,(R (R (R Z7288 u18 18) u82 82) u110 110),Z3091,Z3091⟩,Z3884⟩⟩,⟨⟨⟨Z146,(R (R (R Z4857 u32 32) u72 72) u96 96),Z146,Z146⟩,⟨Z1277,Z6119,Z1277,Z1277⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6972,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3261 127),(R (R Z7714 u40 40) u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z5110 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1500,Z6438,Z1500,Z1500⟩,⟨Z2645,(R (R Z7050 u18 18) u82 82),Z2645,Z2645⟩,⟨Z3517,(R (R Z7828 u40 40) u110 110),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z645 79),(R Z5577 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1850,(R (R Z6676 u108 108) u110 110),Z1850,Z1850⟩,⟨(R u113 Z2946 113),(R (R Z7236 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3756⟩,⟨⟨(R u15 Z762 15),(R Z5860 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u106 Z2112 106),(R Z6835 u110 110),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z3121 u108 108),(R (R Z7470 u40 40) u110 110),(R Z3121 u108 108),(R Z3121 u108 108)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4530 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z951 84),Z5999,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2229,(R Z6868 u40 40),Z2229,Z2229⟩,⟨Z3188,Z7650,Z3188,Z3188⟩⟩,⟨⟨(R u1 Z213 1),(R Z4962 u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1343,Z6164,Z1343,Z1343⟩,⟨(R u49 Z2524 49),(R Z6997 u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,(R Z7743 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z512,Z5178,Z512,Z512⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6556 u110 110),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2713 49),(R (R Z7173 u18 18) u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3595⟩,⟨⟨Z696,(R (R Z5662 u32 32) u96 96),Z696,Z696⟩,⟨(R Z1919 u102 102),(R (R Z6714 u18 18) u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u106 Z3003 106),(R (R (R Z7258 u18 18) u40 40) u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4686,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1048 u22 22),Z6031,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2262,(R Z6894 u40 40),Z2262,Z2262⟩,⟨Z3218,(R Z7674 u110 110),Z3218,Z3218⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z5008 u32 32) u96 96),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1394,(R (R (R Z6206 u18 18) u40 40) u82 82),Z1394,Z1394⟩,⟨Z2541,(R (R Z7018 u40 40) u110 110),Z2541,Z2541⟩,⟨Z3395,(R (R Z7778 u40 40) u110 110),Z3395,Z3395⟩⟩,⟨⟨Z567,(R (R (R Z5458 u32 32) u87 87) u96 96),Z567,Z567⟩,⟨Z1797,Z6608,Z1797,Z1797⟩,⟨(R u38 Z2767 38),(R (R Z7193 u18 18) u82 82),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3656⟩,⟨⟨(R u15 Z727 15),(R (R Z5745 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R u38 Z1947 38) u40 40),(R (R Z6748 u18 18) u82 82),(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨(R u127 Z3057 127),(R (R (R Z7275 u18 18) u40 40) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4820 u72 72) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1154 u24 24),(R Z6087 u110 110),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u38 Z2356 38),(R (R Z6915 u18 18) u82 82),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3247 63),(R Z7698 u40 40),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5050,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1467,(R (R Z6230 u18 18) u82 82),Z1467,Z1467⟩,⟨(R u49 Z2597 49),(R (R Z7037 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,(R Z7809 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z608,(R (R (R Z5538 u32 32) u90 90) u96 96),Z608,Z608⟩,⟨Z1826,(R Z6648 u40 40),Z1826,Z1826⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7224 u18 18) u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3704⟩,⟨⟨(R u79 Z747 79),(R Z5783 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2061,Z6777,Z2061,Z2061⟩,⟨Z3095,(R (R Z7292 u18 18) u82 82),Z3095,Z3095⟩,(R (R (R Z4006 u32 32) u72 72) u96 96)⟩⟩,⟨⟨⟨Z163,(R Z4889 u72 72),Z163,Z163⟩,⟨(R Z1285 u90 90),Z6134,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2454,Z6976,Z2454,Z2454⟩,⟨(R u63 Z3266 63),(R Z7719 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z459,(R (R Z5116 u32 32) u96 96),Z459,Z459⟩,⟨Z1519,(R Z6466 u40 40),Z1519,Z1519⟩,⟨Z2664,Z7105,Z2664,Z2664⟩,⟨Z3525,(R Z7832 u40 40),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z656 79),(R Z5583 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1857,(R Z6682 u108 108),Z1857,Z1857⟩,⟨(R u113 Z2955 113),(R (R Z7240 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3761⟩,⟨⟨(R u79 Z785 79),Z5865,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u106 Z2119 106),(R Z6841 u40 40),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3125 63),(R Z7584 u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R (R Z4326 u32 32) u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4538 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z6006,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2237 u108 108),(R Z6875 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3197,Z7657,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z227 65),(R Z4969 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1364,(R (R Z6176 u18 18) u82 82),Z1364,Z1364⟩,⟨(R u113 Z2528 113),Z7003,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3335,(R (R Z7750 u40 40) u110 110),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z531 15),Z5185,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1736 u42 42),Z6572,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2732 113),(R (R Z7179 u18 18) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3632⟩,⟨⟨Z705,(R (R Z5712 u32 32) u96 96),Z705,Z705⟩,⟨(R u38 Z1929 38),Z6721,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z3018,(R (R Z7263 u18 18) u82 82),Z3018,Z3018⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4741 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1069,Z6064,Z1069,Z1069⟩,⟨(R Z2268 u42 42),(R (R Z6901 u18 18) u82 82),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3226 u110 110),(R Z7680 u108 108),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u15 Z302 15),Z5015,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1410,(R (R Z6211 u18 18) u82 82),Z1410,Z1410⟩,⟨(R u49 Z2546 49),(R Z7022 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3413,(R (R Z7787 u108 108) u110 110),Z3413,Z3413⟩⟩,⟨⟨Z581,(R (R (R Z5462 u32 32) u87 87) u96 96),Z581,Z581⟩,⟨Z1801,(R Z6616 u110 110),Z1801,Z1801⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R (R Z7198 u18 18) u82 82) u110 110),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3671⟩,⟨⟨(R u15 Z732 15),(R (R Z5749 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2001 u40 40),(R (R Z6754 u18 18) u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3068,(R (R (R Z7279 u18 18) u82 82) u110 110),Z3068,Z3068⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4827 u32 32) u72 72) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1238,Z6095,Z1238,Z1238⟩,⟨(R u38 Z2363 38),(R Z6925 u40 40),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3251 127),Z7703,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z5054 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1490,(R Z6280 u110 110),Z1490,Z1490⟩,⟨(R u113 Z2622 113),(R (R Z7042 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3464,Z7815,Z3464,Z3464⟩⟩,⟨⟨(R Z615 u108 108),(R Z5543 u90 90),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1833,(R Z6659 u110 110),Z1833,Z1833⟩,⟨Z2912,(R (R Z7228 u18 18) u82 82),Z2912,Z2912⟩,Z3724⟩,⟨⟨(R u79 Z751 79),Z5823,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R Z6822 u40 40),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨Z3101,(R Z7346 u40 40),Z3101,Z3101⟩,(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨⟨Z176,(R Z4899 u72 72),Z176,Z176⟩,⟨Z1291,(R Z6142 u40 40),Z1291,Z1291⟩,⟨(R Z2479 u40 40),Z6980,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3272 63),(R Z7726 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z5142 u32 32) u96 96),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u86 Z1546 86),Z6483,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2681,Z7116,Z2681,Z2681⟩,⟨Z3542,(R (R Z7844 u108 108) u110 110),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5603 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1866 u108 108),(R Z6690 u110 110),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2965,(R (R (R Z7244 u18 18) u82 82) u110 110),Z2965,Z2965⟩,Z3765⟩,⟨⟨Z811,(R Z5872 u120 120),Z811,Z811⟩,⟨(R u106 Z2171 106),Z6846,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3151 127),Z7635,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R (R Z4377 u32 32) u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4472 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5962 u18 18) u82 82),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z6854,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u127 Z3163 127),Z7642,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u84 Z187 84),Z4917,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1300,(R Z6151 u108 108),Z1300,Z1300⟩,⟨(R Z2505 u108 108),(R Z6988 u110 110),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3317,Z7731,Z3317,Z3317⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z5147 u32 32) u96 96),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6527,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u84 Z2689 84),(R Z7148 u110 110),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3572,(R Z7849 u110 110),Z3572,Z3572⟩⟩,⟨⟨Z689,Z5615,Z689,Z689⟩,⟨(R u38 Z1873 38),(R Z6700 u110 110),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2986 u42 42),(R (R Z7249 u18 18) u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4548 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z6015 u110 110),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2249,Z6882,Z2249,Z2249⟩,⟨Z3202,Z7665,Z3202,Z3202⟩⟩,⟨⟨(R u65 Z239 65),(R Z4978 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1381,(R (R Z6194 u18 18) u82 82),Z1381,Z1381⟩,⟨(R u113 Z2533 113),(R Z7009 u40 40),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3355,(R Z7761 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5421 u87 87) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1765,(R Z6588 u110 110),Z1765,Z1765⟩,⟨(R u113 Z2744 113),(R (R Z7185 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3642⟩,⟨⟨Z718,(R (R Z5730 u32 32) u96 96),Z718,Z718⟩,⟨(R u38 Z1934 38),(R Z6727 u110 110),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z3035 63),(R (R (R Z7268 u18 18) u82 82) u110 110),(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4767 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z6076 u40 40),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z2343 u110 110),(R (R Z6908 u18 18) u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3233 63),Z7688,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z341 79),Z5042,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u84 Z1440 84),(R (R (R Z6220 u18 18) u82 82) u110 110),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2570 113),(R Z7029 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3437,Z7794,Z3437,Z3437⟩⟩,⟨⟨Z590,(R Z5504 u87 87),Z590,Z590⟩,⟨Z1814,(R Z6631 u40 40),Z1814,Z1814⟩,⟨(R u63 Z2826 63),(R (R Z7216 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3684⟩,⟨⟨(R u15 Z739 15),Z5774,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2009,(R (R (R Z6759 u18 18) u82 82) u108 108),Z2009,Z2009⟩,⟨Z3085,(R (R (R Z7285 u18 18) u82 82) u108 108),Z3085,Z3085⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4854 u32 32) u72 72) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1260,(R (R Z6103 u18 18) u82 82),Z1260,Z1260⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6962,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),Z7710,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5104 u32 32) u90 90) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1496,Z6346,Z1496,Z1496⟩,⟨(R u113 Z2634 113),(R (R Z7047 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3501,(R (R Z7825 u40 40) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z621 15),(R Z5573 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1845,Z6670,Z1845,Z1845⟩,⟨(R u49 Z2932 49),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3735⟩,⟨⟨Z758,(R Z5857 u120 120),Z758,Z758⟩,⟨(R Z2107 u42 42),Z6830,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3118 u108 108),(R (R Z7379 u40 40) u110 110),(R Z3118 u108 108),(R Z3118 u108 108)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4516 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z938 u20 20),Z5991,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2191,(R (R Z6864 u40 40) u108 108),Z2191,Z2191⟩,⟨Z3175,(R Z7647 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4955 u32 32) u87 87) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1309 u18 18),Z6158,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R u49 Z2514 49),Z6993,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3322,Z7738,Z3322,Z3322⟩⟩,⟨⟨(R u106 Z500 106),Z5153,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6543 u40 40),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2705 49),(R Z7159 u110 110),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3589⟩,⟨⟨Z693,(R (R Z5659 u32 32) u96 96),Z693,Z693⟩,⟨Z1913,Z6710,Z1913,Z1913⟩,⟨Z2992,(R (R Z7254 u18 18) u82 82),Z2992,Z2992⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4581,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,Z6023,Z1023,Z1023⟩,⟨Z2259,Z6888,Z2259,Z2259⟩,⟨Z3212,(R Z7670 u40 40),Z3212,Z3212⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z5004 u32 32) u96 96),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1390,(R (R Z6199 u18 18) u82 82),Z1390,Z1390⟩,⟨(R u113 Z2537 113),Z7014,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3392,(R Z7772 u110 110),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5443 u32 32) u87 87) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1789,(R Z6602 u40 40),Z1789,Z1789⟩,⟨Z2755,(R (R Z7190 u18 18) u82 82),Z2755,Z2755⟩,Z3649⟩,⟨⟨(R Z722 u110 110),(R (R Z5741 u32 32) u96 96),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u38 Z1944 38),Z6737,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z3050 127),(R (R (R Z7272 u18 18) u40 40) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R (R Z4815 u32 32) u72 72) u90 90) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z6083 u108 108),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u38 Z2350 38),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3238 63),Z7694,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z5046,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1455,(R (R Z6226 u18 18) u82 82),Z1455,Z1455⟩,⟨(R Z2593 u82 82),(R Z7033 u110 110),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3454,(R Z7804 u110 110),Z3454,Z3454⟩⟩,⟨⟨Z602,(R (R (R Z5534 u32 32) u90 90) u96 96),Z602,Z602⟩,⟨Z1820,(R Z6642 u40 40),Z1820,Z1820⟩,⟨Z2860,(R (R (R Z7220 u18 18) u40 40) u82 82),Z2860,Z2860⟩,Z3699⟩,⟨⟨(R u79 Z744 79),Z5779,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2027,(R (R Z6763 u18 18) u82 82),Z2027,Z2027⟩,⟨Z3092,(R (R (R Z7289 u18 18) u82 82) u110 110),Z3092,Z3092⟩,Z3885⟩⟩,⟨⟨⟨Z152,(R (R (R Z4858 u32 32) u72 72) u96 96),Z152,Z152⟩,⟨Z1280,Z6122,Z1280,Z1280⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6973,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),(R Z7715 u40 40),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z5111 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1506,Z6444,Z1506,Z1506⟩,⟨Z2647,(R (R Z7051 u18 18) u82 82),Z2647,Z2647⟩,⟨Z3519,(R (R Z7829 u40 40) u110 110),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5578 u90 90) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1851,(R Z6678 u108 108),Z1851,Z1851⟩,⟨(R u113 Z2947 113),(R (R Z7237 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3758⟩,⟨⟨(R u15 Z763 15),Z5862,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u106 Z2113 106),Z6836,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3122 u108 108),Z7576,(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R (R Z4146 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4532 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z952 84),Z6000,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2230,(R Z6870 u110 110),Z2230,Z2230⟩,⟨Z3194,(R Z7653 u40 40),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z221 65),(R Z4964 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1350,Z6166,Z1350,Z1350⟩,⟨(R u113 Z2525 113),Z6998,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3327,(R Z7744 u110 110),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z518 15),Z5179,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6559,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),(R (R Z7176 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3596⟩,⟨⟨Z697,Z5670,Z697,Z697⟩,⟨(R Z1920 u102 102),Z6715,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u106 Z3005 106),(R (R (R Z7260 u18 18) u82 82) u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4714,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1057 86),Z6032,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2263 u42 42),Z6895,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3221,Z7676,Z3221,Z3221⟩⟩,⟨⟨(R u86 Z290 86),(R (R (R Z5009 u32 32) u96 96) u120 120),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1397,(R (R (R Z6207 u18 18) u40 40) u82 82),Z1397,Z1397⟩,⟨(R u49 Z2542 49),(R Z7019 u40 40),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3397,(R Z7779 u40 40),Z3397,Z3397⟩⟩,⟨⟨Z576,(R (R (R Z5459 u32 32) u87 87) u96 96),Z576,Z576⟩,⟨Z1798,(R Z6610 u108 108),Z1798,Z1798⟩,⟨(R Z2775 u22 22),(R (R Z7194 u18 18) u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3661⟩,⟨⟨(R u15 Z728 15),(R (R Z5746 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u38 Z1948 38) u40 40),(R (R Z6751 u18 18) u82 82),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u127 Z3061 127),(R (R (R Z7276 u18 18) u40 40) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4821 u72 72) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1155,Z6090,Z1155,Z1155⟩,⟨(R u38 Z2357 38),(R (R Z6916 u18 18) u82 82),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3248 127),(R Z7700 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z406,(R Z5051 u120 120),Z406,Z406⟩,⟨Z1470,(R (R Z6231 u18 18) u82 82),Z1470,Z1470⟩,⟨(R u49 Z2598 49),(R (R Z7038 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,(R Z7810 u108 108),Z3460,Z3460⟩⟩,⟨⟨Z612,(R (R (R (R Z5539 u32 32) u90 90) u96 96) u120 120),Z612,Z612⟩,⟨Z1827,(R Z6654 u108 108),Z1827,Z1827⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7225 u18 18) u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3706⟩,⟨⟨(R u79 Z748 79),Z5784,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),Z6818,(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,⟨Z3096,(R Z7336 u40 40),Z3096,Z3096⟩,(R (R (R Z4008 u32 32) u72 72) u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4890 u72 72),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1286 u90 90),Z6135,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2467,(R Z6977 u108 108),Z2467,Z2467⟩,⟨(R u63 Z3267 63),(R (R Z7723 u108 108) u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z465,(R (R Z5127 u32 32) u96 96),Z465,Z465⟩,⟨(R u86 Z1534 86),Z6470,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2668,Z7107,Z2668,Z2668⟩,⟨Z3536,(R Z7837 u110 110),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5598 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1860,(R Z6683 u108 108),Z1860,Z1860⟩,⟨(R u113 Z2956 113),(R (R (R Z7241 u18 18) u40 40) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3762⟩,⟨⟨(R u79 Z788 79),Z5868,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2128,(R Z6843 u108 108),Z2128,Z2128⟩,⟨(R u63 Z3127 63),Z7586,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R (R Z4327 u32 32) u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4540 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z6007,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2238 u108 108),(R Z6876 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3198,Z7658,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z232 65),(R Z4973 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1369,(R (R Z6182 u18 18) u82 82),Z1369,Z1369⟩,⟨(R u113 Z2529 113),(R Z7004 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3339,(R Z7751 u40 40),Z3339,Z3339⟩⟩,⟨⟨(R u79 Z539 79),Z5186,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u106 Z1752 106),(R Z6575 u40 40),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2733 113),(R (R (R Z7181 u18 18) u40 40) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3633⟩,⟨⟨Z708,(R (R Z5713 u32 32) u96 96),Z708,Z708⟩,⟨(R u38 Z1930 38),Z6722,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z3019 63),(R (R Z7264 u18 18) u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4745 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1075 u87 87),Z6067,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2300,(R (R Z6904 u18 18) u82 82),Z2300,Z2300⟩,⟨(R Z3227 u110 110),(R Z7682 u110 110),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u15 Z305 15),Z5017,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1419 u20 20) u32 32),(R (R (R Z6214 u18 18) u82 82) u108 108),(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨(R u49 Z2547 49),(R Z7023 u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3417,(R Z7788 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z585,(R (R (R Z5463 u32 32) u87 87) u96 96),Z585,Z585⟩,⟨Z1808,Z6619,Z1808,Z1808⟩,⟨Z2806,(R (R Z7199 u18 18) u82 82),Z2806,Z2806⟩,Z3672⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5750 u32 32) u96 96) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z2002 u40 40),(R (R Z6755 u18 18) u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3071,(R (R Z7280 u18 18) u82 82),Z3071,Z3071⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4838 u32 32) u72 72) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1239,Z6096,Z1239,Z1239⟩,⟨Z2364,Z6926,Z2364,Z2364⟩,⟨(R u127 Z3252 127),(R Z7705 u40 40),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z426 1),Z5056,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1491,Z6287,Z1491,Z1491⟩,⟨(R u113 Z2623 113),(R (R Z7043 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3465,Z7817,Z3465,Z3465⟩⟩,⟨⟨(R Z616 u108 108),(R Z5545 u90 90),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1834,(R Z6660 u110 110),Z1834,Z1834⟩,⟨(R u49 Z2917 49),(R (R Z7229 u18 18) u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3725⟩,⟨⟨(R u79 Z752 79),Z5824,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2083,(R Z6824 u108 108),Z2083,Z2083⟩,⟨Z3106,(R Z7355 u40 40),Z3106,Z3106⟩,(R (R Z4078 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4907 u90 90),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1292,(R Z6143 u40 40),Z1292,Z1292⟩,⟨Z2500,Z6981,Z2500,Z2500⟩,⟨(R u127 Z3291 127),(R Z7727 u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z5143 u32 32) u96 96),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6487,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u84 Z2682 84),(R Z7121 u40 40),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3557,(R (R Z7845 u108 108) u110 110),Z3557,Z3557⟩⟩,⟨⟨Z669,(R (R Z5604 u32 32) u96 96),Z669,Z669⟩,⟨(R Z1868 u108 108),(R Z6691 u110 110),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2966,(R (R Z7245 u18 18) u82 82),Z2966,Z2966⟩,Z3767⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5955,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z2172 106),(R Z6849 u40 40),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3152 127),(R Z7638 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R (R Z4378 u32 32) u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4513 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5963 u18 18) u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6858 u108 108),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3164 127),Z7643,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z189 u72 72),Z4919,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1301,(R Z6154 u110 110),Z1301,Z1301⟩,⟨(R u49 Z2509 49),Z6989,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,(R Z7734 u40 40),Z3318,Z3318⟩⟩,⟨⟨(R u106 Z492 106),Z5149,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6535,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u84 Z2693 84),Z7150,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3575,(R Z7850 u110 110),Z3575,Z3575⟩⟩,⟨⟨Z690,Z5641,Z690,Z690⟩,⟨Z1897,Z6703,Z1897,Z1897⟩,⟨(R Z2988 u42 42),(R (R (R Z7250 u18 18) u40 40) u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4550 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z6016 u110 110),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2250,Z6883,Z2250,Z2250⟩,⟨Z3203,(R Z7667 u40 40),Z3203,Z3203⟩⟩,⟨⟨Z244,(R (R Z4980 u32 32) u96 96),Z244,Z244⟩,⟨Z1382,(R (R Z6195 u18 18) u82 82),Z1382,Z1382⟩,⟨(R u113 Z2534 113),Z7010,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,(R Z7763 u110 110),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5427 u87 87) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1786,Z6591,Z1786,Z1786⟩,⟨(R u113 Z2745 113),(R (R Z7186 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3644⟩,⟨⟨(R Z719 u110 110),(R (R Z5731 u32 32) u96 96),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u38 Z1941 38),Z6728,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z3037 63),(R (R Z7269 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z4802 u32 32) u72 72) u87 87) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z6079,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R Z2344 u110 110),(R (R Z6909 u18 18) u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3234 63),(R Z7690 u40 40),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z344 79),Z5043,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z6222 u18 18) u82 82),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2572 113),(R Z7030 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3439,(R (R Z7798 u40 40) u108 108),Z3439,Z3439⟩⟩,⟨⟨Z591,(R (R (R Z5510 u32 32) u90 90) u96 96),Z591,Z591⟩,⟨Z1815,(R (R Z6635 u40 40) u108 108),Z1815,Z1815⟩,⟨(R u127 Z2846 127),(R (R Z7217 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3686⟩,⟨⟨(R u15 Z741 15),Z5775,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2010,(R (R (R Z6760 u18 18) u82 82) u110 110),Z2010,Z2010⟩,⟨Z3086,(R (R (R Z7286 u18 18) u82 82) u108 108),Z3086,Z3086⟩,Z3882⟩⟩,⟨⟨⟨Z139,(R (R (R Z4855 u32 32) u72 72) u96 96),Z139,Z139⟩,⟨Z1273,Z6107,Z1273,Z1273⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6966 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),(R Z7712 u40 40),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5105 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1497,Z6411,Z1497,Z1497⟩,⟨(R u113 Z2635 113),(R (R (R Z7048 u18 18) u82 82) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3505,(R (R Z7826 u40 40) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5574 u90 90) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1847,(R (R Z6674 u108 108) u110 110),Z1847,Z1847⟩,⟨(R u113 Z2940 113),(R (R (R Z7234 u18 18) u82 82) u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3739⟩,⟨⟨(R u15 Z759 15),Z5858,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2108 u42 42),(R Z6832 u40 40),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3119,(R Z7381 u40 40),Z3119,Z3119⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4522 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),Z5994,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2212,(R Z6866 u40 40),Z2212,Z2212⟩,⟨Z3177,(R Z7648 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z201 1),(R Z4956 u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1310 u18 18),Z6159,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u49 Z2515 49),(R Z6994 u40 40),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,Z7739,Z3324,Z3324⟩⟩,⟨⟨(R u106 Z503 106),Z5155,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6547,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),(R (R Z7163 u108 108) u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3593⟩,⟨⟨Z694,(R (R (R Z5660 u32 32) u96 96) u120 120),Z694,Z694⟩,⟨Z1917,Z6712,Z1917,Z1917⟩,⟨(R u106 Z2994 106),(R (R Z7255 u18 18) u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3823⟩⟩,⟨⟨⟨Z35,Z4582,Z35,Z35⟩,⟨(R Z1044 u22 22),Z6026,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2260,Z6889,Z2260,Z2260⟩,⟨Z3214,(R Z7671 u40 40),Z3214,Z3214⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z5006 u32 32) u96 96),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1392,(R (R Z6202 u18 18) u82 82),Z1392,Z1392⟩,⟨(R u113 Z2538 113),Z7015,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3393,Z7774,Z3393,Z3393⟩⟩,⟨⟨Z562,(R (R (R Z5454 u32 32) u87 87) u96 96),Z562,Z562⟩,⟨Z1791,(R Z6604 u40 40),Z1791,Z1791⟩,⟨Z2764,(R (R Z7191 u18 18) u82 82),Z2764,Z2764⟩,Z3651⟩,⟨⟨(R Z723 u110 110),(R (R Z5742 u32 32) u96 96),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z6741 u40 40),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u127 Z3051 127),(R (R (R (R Z7273 u18 18) u40 40) u82 82) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4816 u72 72) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1141,(R Z6084 u108 108),Z1141,Z1141⟩,⟨Z2351,(R (R (R Z6913 u18 18) u82 82) u110 110),Z2351,Z2351⟩,⟨(R u63 Z3241 63),Z7695,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5047,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1456,(R (R Z6227 u18 18) u82 82),Z1456,Z1456⟩,⟨(R u49 Z2595 49),Z7034,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3455,Z7806,Z3455,Z3455⟩⟩,⟨⟨Z603,(R (R (R Z5536 u32 32) u90 90) u96 96),Z603,Z603⟩,⟨Z1821,(R Z6643 u40 40),Z1821,Z1821⟩,⟨(R Z2880 u40 40),(R (R (R Z7222 u18 18) u82 82) u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3701⟩,⟨⟨(R u79 Z745 79),Z5781,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2028,(R Z6774 u108 108),Z2028,Z2028⟩,⟨Z3093,(R (R Z7290 u18 18) u82 82),Z3093,Z3093⟩,Z3886⟩⟩,⟨⟨⟨Z154,(R Z4862 u72 72),Z154,Z154⟩,⟨(R Z1282 u90 90),Z6123,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6974,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,(R Z7716 u40 40),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5112 u90 90) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1507,Z6446,Z1507,Z1507⟩,⟨Z2652,(R (R Z7052 u18 18) u82 82),Z2652,Z2652⟩,⟨Z3521,(R Z7830 u40 40),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z647 79),(R Z5580 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1854,(R Z6679 u108 108),Z1854,Z1854⟩,⟨(R u113 Z2952 113),(R (R Z7238 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3759⟩,⟨⟨(R u15 Z765 15),(R Z5863 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u106 Z2115 106),Z6839,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3123 u108 108),Z7578,(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R (R Z4148 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4534 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z969 u87 87),(R Z6002 u40 40),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2235,Z6872,Z2235,Z2235⟩,⟨Z3195,(R Z7655 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z225 65),(R Z4966 u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1355,(R (R Z6170 u18 18) u82 82),Z1355,Z1355⟩,⟨(R u113 Z2526 113),Z6999,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3328,Z7746,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z519 15),Z5181,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6563,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),(R (R Z7177 u18 18) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3613⟩,⟨⟨Z702,Z5696,Z702,Z702⟩,⟨(R Z1922 u102 102),Z6719,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u106 Z3008 106),(R (R (R Z7261 u18 18) u82 82) u110 110),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4737 u72 72) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1058 86),(R (R Z6034 u18 18) u82 82),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2264 u42 42),(R Z6896 u108 108),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3224 u110 110),(R (R Z7678 u108 108) u110 110),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z5010 u32 32) u96 96),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1398,(R (R (R Z6208 u18 18) u40 40) u82 82),Z1398,Z1398⟩,⟨(R u49 Z2543 49),(R Z7020 u40 40),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3399,(R Z7780 u40 40),Z3399,Z3399⟩⟩,⟨⟨Z579,(R (R (R Z5460 u32 32) u87 87) u96 96),Z579,Z579⟩,⟨Z1799,(R Z6611 u108 108),Z1799,Z1799⟩,⟨(R u86 Z2788 86),(R (R (R Z7195 u18 18) u40 40) u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3665⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5747 u32 32) u96 96) u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R u38 Z1950 38) u40 40),(R (R Z6752 u18 18) u82 82),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u127 Z3062 127),(R (R (R Z7277 u18 18) u40 40) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4822 u72 72) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1235,Z6091,Z1235,Z1235⟩,⟨Z2358,Z6921,Z2358,Z2358⟩,⟨(R u127 Z3249 127),(R Z7701 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z411 1),Z5052,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1479,Z6255,Z1479,Z1479⟩,⟨(R u49 Z2610 49),(R (R Z7040 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3462,(R Z7813 u110 110),Z3462,Z3462⟩⟩,⟨⟨(R Z613 u108 108),(R (R (R Z5540 u32 32) u90 90) u96 96),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1828,(R Z6655 u108 108),Z1828,Z1828⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7226 u18 18) u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3719⟩,⟨⟨(R u79 Z749 79),Z5785,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),Z6819,(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,⟨Z3097,Z7344,Z3097,Z3097⟩,Z4071⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4892 u72 72),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1287,Z6139,Z1287,Z1287⟩,⟨Z2477,(R Z6978 u110 110),Z2477,Z2477⟩,⟨(R u63 Z3269 63),(R Z7724 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z471,(R (R Z5138 u32 32) u96 96),Z471,Z471⟩,⟨(R u86 Z1535 86),(R Z6474 u108 108),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2670 u20 20),(R Z7111 u40 40),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3539,(R Z7838 u110 110),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5600 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1863,(R Z6684 u108 108),Z1863,Z1863⟩,⟨(R u113 Z2958 113),(R (R Z7242 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3763⟩,⟨⟨(R u79 Z791 79),(R Z5869 u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2135,(R Z6844 u110 110),Z2135,Z2135⟩,⟨(R u63 Z3128 63),(R (R Z7614 u40 40) u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R (R Z4328 u32 32) u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4542 u32 32) u96 96) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1004 84),(R Z6010 u108 108),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2240 u108 108),(R Z6878 u110 110),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3199,(R Z7660 u40 40),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z233 65),(R Z4974 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1370,(R (R Z6183 u18 18) u82 82),Z1370,Z1370⟩,⟨(R u113 Z2530 113),(R Z7005 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3341,(R Z7752 u40 40),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z543 79),Z5188,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u106 Z1753 106),Z6579,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2738 113),(R (R Z7182 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3637⟩,⟨⟨Z709,(R (R (R Z5714 u32 32) u96 96) u120 120),Z709,Z709⟩,⟨(R u38 Z1931 38),Z6723,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z3024 63),(R (R (R Z7265 u18 18) u40 40) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4747 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z6068,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2318,(R (R Z6905 u18 18) u82 82),Z2318,Z2318⟩,⟨(R Z3228 u110 110),(R Z7683 u110 110),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u15 Z308 15),Z5019,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u84 Z1428 84),(R (R (R Z6215 u18 18) u82 82) u108 108),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2549 49),Z7025,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3418,(R Z7789 u108 108),Z3418,Z3418⟩⟩,⟨⟨Z587,(R Z5467 u87 87),Z587,Z587⟩,⟨Z1809,Z6620,Z1809,Z1809⟩,⟨(R u63 Z2808 63),(R (R Z7200 u18 18) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3675⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5751 u32 32) u96 96) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2004,(R (R Z6756 u18 18) u82 82),Z2004,Z2004⟩,⟨Z3073,(R (R Z7281 u18 18) u82 82),Z3073,Z3073⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4849 u32 32) u72 72) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1245,Z6098,Z1245,Z1245⟩,⟨(R u38 Z2368 38),(R Z6927 u108 108),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3253 127),Z7706,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5088 u87 87) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1492,Z6288,Z1492,Z1492⟩,⟨(R u113 Z2624 113),(R (R Z7044 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3467,(R (R Z7819 u40 40) u110 110),Z3467,Z3467⟩⟩,⟨⟨(R Z617 u108 108),(R Z5546 u90 90),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1838,Z6662,Z1838,Z1838⟩,⟨(R u49 Z2920 49),(R (R Z7230 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3726⟩,⟨⟨(R u79 Z753 79),Z5826,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2096,(R Z6825 u110 110),Z2096,Z2096⟩,⟨Z3108,(R Z7365 u108 108),Z3108,Z3108⟩,(R (R Z4080 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4910 u32 32) u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1294,Z6146,Z1294,Z1294⟩,⟨(R (R Z2501 u108 108) u110 110),Z6982,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨(R u127 Z3293 127),(R Z7728 u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z5144 u32 32) u96 96),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6490,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u84 Z2683 84),(R Z7123 u108 108),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3560,(R Z7846 u108 108),Z3560,Z3560⟩⟩,⟨⟨Z671,(R (R (R Z5605 u32 32) u96 96) u120 120),Z671,Z671⟩,⟨(R Z1869 u108 108),(R Z6692 u110 110),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2969,(R (R Z7246 u18 18) u82 82),Z2969,Z2969⟩,Z3769⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5956,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z2182 106),(R Z6851 u108 108),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3153 127),(R Z7639 u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R (R Z4379 u32 32) u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4514 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,Z5982,Z917,Z917⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R Z6859 u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u127 Z3165 127),Z7644,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z194,Z4920,Z194,Z194⟩,⟨Z1304,(R Z6155 u110 110),Z1304,Z1304⟩,⟨(R u49 Z2510 49),Z6990,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3319,(R Z7736 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z496,Z5151,Z496,Z496⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6539,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2694 u120 120),(R (R Z7153 u40 40) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3579,(R Z7851 u110 110),Z3579,Z3579⟩⟩,⟨⟨Z691,(R (R Z5653 u32 32) u96 96),Z691,Z691⟩,⟨Z1911,Z6704,Z1911,Z1911⟩,⟨(R Z2989 u42 42),(R (R (R Z7252 u18 18) u82 82) u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4552 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1016 84),Z6018,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2251,(R (R Z6884 u18 18) u82 82),Z2251,Z2251⟩,⟨Z3208,(R (R Z7668 u40 40) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z247,(R (R Z4991 u32 32) u96 96),Z247,Z247⟩,⟨Z1388,(R (R Z6196 u18 18) u82 82),Z1388,Z1388⟩,⟨(R u113 Z2535 113),(R Z7011 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,(R Z7764 u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5430 u87 87) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1787,Z6595,Z1787,Z1787⟩,⟨Z2750,(R (R Z7187 u18 18) u82 82),Z2750,Z2750⟩,Z3645⟩,⟨⟨(R Z720 u110 110),(R (R Z5738 u32 32) u96 96),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u38 Z1942 38),Z6729,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z3045 127),(R (R Z7270 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3860⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4813 u72 72) u90 90),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z6080,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2345 u110 110),(R (R (R Z6910 u18 18) u40 40) u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3235 63),(R Z7692 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5044 u120 120),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1447,(R (R Z6223 u18 18) u82 82),Z1447,Z1447⟩,⟨(R u113 Z2573 113),(R Z7031 u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3451,(R (R Z7799 u40 40) u110 110),Z3451,Z3451⟩⟩,⟨⟨Z593,(R (R (R Z5521 u32 32) u90 90) u96 96),Z593,Z593⟩,⟨Z1817,(R (R Z6638 u40 40) u110 110),Z1817,Z1817⟩,⟨(R u127 Z2849 127),(R (R Z7218 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3688⟩,⟨⟨(R u79 Z742 79),Z5777,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2015,(R (R Z6761 u18 18) u82 82),Z2015,Z2015⟩,⟨Z3087,(R (R (R Z7287 u18 18) u82 82) u110 110),Z3087,Z3087⟩,Z3883⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z4856 u32 32) u72 72) u96 96) u120 120),Z141,Z141⟩,⟨Z1274,Z6118,Z1274,Z1274⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6971,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),(R (R Z7713 u40 40) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z5109 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1499,(R Z6431 u108 108),Z1499,Z1499⟩,⟨(R u113 Z2636 113),(R (R (R Z7049 u18 18) u82 82) u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3506,(R (R Z7827 u40 40) u110 110),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z634 15),(R Z5576 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1848,(R (R Z6675 u108 108) u110 110),Z1848,Z1848⟩,⟨(R u113 Z2943 113),(R (R Z7235 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3746⟩,⟨⟨(R u15 Z760 15),Z5859,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u106 Z2110 106),(R Z6834 u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3120 u108 108),(R Z7389 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4524 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z941 u20 20),Z5995,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2214,(R Z6867 u40 40),Z2214,Z2214⟩,⟨Z3182,Z7649,Z3182,Z3182⟩⟩,⟨⟨(R u1 Z211 1),(R Z4960 u87 87),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1341,Z6163,Z1341,Z1341⟩,⟨(R u49 Z2522 49),(R Z6996 u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3325,(R Z7741 u40 40),Z3325,Z3325⟩⟩,⟨⟨(R Z506 u90 90),Z5156,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6551 u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),(R Z7168 u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3594⟩,⟨⟨Z695,(R (R Z5661 u32 32) u96 96),Z695,Z695⟩,⟨(R Z1918 u102 102),Z6713,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u106 Z2997 106),(R (R Z7256 u18 18) u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4678,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1046 u22 22),Z6030,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2261,Z6892,Z2261,Z2261⟩,⟨Z3216,(R Z7672 u40 40),Z3216,Z3216⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z5007 u32 32) u96 96),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1393,(R (R Z6203 u18 18) u82 82),Z1393,Z1393⟩,⟨(R u113 Z2540 113),(R (R Z7017 u40 40) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3394,(R (R Z7777 u40 40) u108 108),Z3394,Z3394⟩⟩,⟨⟨Z565,(R (R (R Z5456 u32 32) u87 87) u96 96),Z565,Z565⟩,⟨Z1796,Z6606,Z1796,Z1796⟩,⟨(R u38 Z2765 38),(R (R Z7192 u18 18) u82 82),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3654⟩,⟨⟨(R u15 Z726 15),(R (R Z5743 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z6744 u110 110),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u127 Z3056 127),(R (R (R (R Z7274 u18 18) u40 40) u82 82) u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4818 u72 72) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1153 u24 24),(R Z6086 u110 110),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2352,(R (R Z6914 u18 18) u82 82),Z2352,Z2352⟩,⟨(R u63 Z3242 63),Z7697,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5049,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1464,(R (R Z6228 u18 18) u82 82),Z1464,Z1464⟩,⟨(R u49 Z2596 49),Z7035,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3456,(R (R Z7808 u108 108) u110 110),Z3456,Z3456⟩⟩,⟨⟨Z605,(R (R (R Z5537 u32 32) u90 90) u96 96),Z605,Z605⟩,⟨Z1822,(R Z6647 u40 40),Z1822,Z1822⟩,⟨(R Z2881 u24 24),(R (R (R Z7223 u18 18) u82 82) u110 110),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3703⟩,⟨⟨(R u79 Z746 79),Z5782,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2029,(R Z6775 u110 110),Z2029,Z2029⟩,⟨Z3094,(R (R Z7291 u18 18) u82 82),Z3094,Z3094⟩,(R (R Z3931 u32 32) u96 96)⟩⟩,⟨⟨⟨Z159,(R Z4866 u72 72),Z159,Z159⟩,⟨(R Z1283 u90 90),Z6131,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6975 u40 40),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7717 u40 40),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z455,(R Z5114 u90 90),Z455,Z455⟩,⟨Z1510,Z6458,Z1510,Z1510⟩,⟨Z2658,(R Z7064 u110 110),Z2658,Z2658⟩,⟨Z3524,(R Z7831 u40 40),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5581 u90 90) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1856,(R Z6681 u108 108),Z1856,Z1856⟩,⟨(R u113 Z2953 113),(R (R Z7239 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3760⟩,⟨⟨(R u15 Z767 15),Z5864,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u106 Z2116 106),Z6840,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3124,Z7580,Z3124,Z3124⟩,(R (R (R Z4325 u32 32) u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4536 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z6003 u40 40),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2236 u108 108),(R (R Z6874 u108 108) u110 110),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3196,(R Z7656 u110 110),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4968 u32 32) u90 90) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1361,(R (R Z6174 u18 18) u82 82),Z1361,Z1361⟩,⟨(R u113 Z2527 113),Z7001,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3331,(R (R Z7749 u40 40) u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z524 15),Z5183,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1712,Z6564,Z1712,Z1712⟩,⟨(R u113 Z2731 113),(R (R Z7178 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3620⟩,⟨⟨Z703,(R (R Z5711 u32 32) u96 96),Z703,Z703⟩,⟨Z1923,Z6720,Z1923,Z1923⟩,⟨(R Z3013 u90 90),(R (R Z7262 u18 18) u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4740 u32 32) u72 72) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1059 86),(R (R Z6035 u18 18) u82 82),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2266 u42 42),(R Z6897 u110 110),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3225,(R Z7679 u108 108),Z3225,Z3225⟩⟩,⟨⟨Z300,(R (R Z5011 u32 32) u96 96),Z300,Z300⟩,⟨Z1404,(R (R Z6210 u18 18) u82 82),Z1404,Z1404⟩,⟨(R u49 Z2544 49),(R Z7021 u40 40),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3412,(R Z7783 u110 110),Z3412,Z3412⟩⟩,⟨⟨Z580,(R (R (R (R Z5461 u32 32) u87 87) u96 96) u120 120),Z580,Z580⟩,⟨Z1800,(R Z6612 u108 108),Z1800,Z1800⟩,⟨(R u86 Z2797 86),(R (R (R Z7197 u18 18) u82 82) u108 108),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3668⟩,⟨⟨(R u15 Z731 15),(R (R Z5748 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1977,(R (R Z6753 u18 18) u82 82),Z1977,Z1977⟩,⟨(R u127 Z3063 127),(R (R (R Z7278 u18 18) u82 82) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1236,Z6092,Z1236,Z1236⟩,⟨(R u38 Z2362 38),Z6923,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3250 127),Z7702,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z414 1),Z5053,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1480,(R Z6275 u108 108),Z1480,Z1480⟩,⟨(R u113 Z2621 113),(R (R Z7041 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3463,(R Z7814 u110 110),Z3463,Z3463⟩⟩,⟨⟨(R Z614 u108 108),(R (R (R Z5541 u32 32) u90 90) u96 96),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1832,(R Z6658 u110 110),Z1832,Z1832⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7227 u18 18) u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3721⟩,⟨⟨(R u79 Z750 79),Z5788,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z2081 u72 72) u120 120),Z6820,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨Z3099,Z7345,Z3099,Z3099⟩,Z4075⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4894 u72 72),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1289,Z6140,Z1289,Z1289⟩,⟨(R Z2478 u40 40),Z6979,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3270 63),(R Z7725 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z5140 u32 32) u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1536,Z6482,Z1536,Z1536⟩,⟨(R Z2671 u20 20),(R Z7114 u110 110),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3540,(R (R Z7843 u108 108) u110 110),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5602 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1865 u108 108),(R Z6686 u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2961,(R (R (R Z7243 u18 18) u82 82) u108 108),Z2961,Z2961⟩,Z3764⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z5871,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u106 Z2170 106),Z6845,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3140 63),Z7633,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4330 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4544 u32 32) u96 96) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1006 84),(R Z6011 u108 108),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2247,(R Z6879 u110 110),Z2247,Z2247⟩,⟨Z3200,(R Z7662 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z237 65),(R Z4975 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1371,(R (R Z6186 u18 18) u82 82),Z1371,Z1371⟩,⟨(R u113 Z2531 113),Z7006,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3351,(R (R Z7759 u108 108) u110 110),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z544 79),Z5189,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u106 Z1758 106),(R Z6583 u108 108),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2739 113),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3639⟩,⟨⟨Z711,(R (R Z5715 u32 32) u96 96),Z711,Z711⟩,⟨(R u38 Z1932 38),Z6725,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z3025 63),(R (R Z7266 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4749 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z6071,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2319,(R (R Z6906 u18 18) u82 82),Z2319,Z2319⟩,⟨(R Z3229 u110 110),(R Z7684 u110 110),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u15 Z309 15),Z5020,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u84 Z1429 84),(R (R (R Z6218 u18 18) u82 82) u110 110),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2568 113),(R (R Z7027 u108 108) u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3420,(R Z7791 u110 110),Z3420,Z3420⟩⟩,⟨⟨Z588,(R Z5495 u87 87),Z588,Z588⟩,⟨Z1812,Z6623,Z1812,Z1812⟩,⟨(R u63 Z2814 63),(R (R Z7201 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3680⟩,⟨⟨(R u15 Z737 15),(R (R Z5752 u32 32) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2006,(R (R (R Z6757 u18 18) u40 40) u82 82),Z2006,Z2006⟩,⟨Z3079,(R (R (R (R Z7283 u18 18) u82 82) u108 108) u110 110),Z3079,Z3079⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4851 u32 32) u72 72) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1248,Z6100,Z1248,Z1248⟩,⟨(R Z2371 u42 42),Z6937,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3254 127),(R Z7707 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5091 u32 32) u87 87) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1494,Z6311,Z1494,Z1494⟩,⟨(R u113 Z2632 113),(R (R Z7045 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3498,(R (R (R Z7823 u40 40) u108 108) u110 110),Z3498,Z3498⟩⟩,⟨⟨Z618,(R Z5547 u90 90),Z618,Z618⟩,⟨(R Z1839 u40 40),Z6667,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u49 Z2921 49),(R (R (R Z7231 u18 18) u40 40) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3729⟩,⟨⟨(R u79 Z754 79),Z5853,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2104 u42 42),Z6827,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3110,(R Z7366 u110 110),Z3110,Z3110⟩,Z4082⟩⟩,⟨⟨⟨Z182,Z4911,Z182,Z182⟩,⟨Z1295,Z6147,Z1295,Z1295⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6985 u40 40),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨(R u127 Z3296 127),(R Z7729 u110 110),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z485 u42 42),(R (R (R Z5145 u32 32) u96 96) u120 120),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6515 u108 108),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2687,(R Z7124 u110 110),Z2687,Z2687⟩,⟨Z3563,(R Z7847 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z676,(R (R Z5606 u32 32) u96 96),Z676,Z676⟩,⟨(R Z1870 u108 108),(R Z6695 u110 110),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2978,(R (R Z7247 u18 18) u82 82),Z2978,Z2978⟩,Z3773⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5958,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z6852 u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u127 Z3154 127),Z7640,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4426 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30635 ok30635)
