import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s40979 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490065) (lf 93469628776486) (lf 57349)) (node (lf 121506840682637) (lf 837761900606865448) (lf 121506840682637) (lf 121506840682637)) (node (lf 14295801989) (lf 6346382606463792283672) (lf 14295801989) (lf 14295801989)) (node (lf 136905372803303) (lf 8043600166933097791534) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 22541129293829) (lf 3260741) (lf 1998964) (lf 22541129293829)) (node (lf 56628003282983) (lf 1135002774548742190) (lf 56628003282983) (lf 56628003282983)) (node (lf 7584096273) (lf 9298086838244058185752) (lf 7584096273) (lf 7584096273)) (node (lf 16175194319) (lf 8265006138411358617658) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956871) (lf 3178869) (lf 9731956871) (lf 9731956871)) (node (lf 1351139264859242508) (lf 1135020368882270286) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 118211661586583) (lf 8855392004271011168284) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298276040563618513108) (lf 9298276025712291807322) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7822122132367603810436) (lf 1080953530431176720) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362526761) (lf 6862945479326081286160) (lf 4362526761) (lf 4362526761)) (node (lf 942183) (lf 8265105207707556298792) (lf 942183) (lf 942183)) (node (lf 139104664527069) (lf 129751768203276) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1204363) (lf 3408159) (lf 8560280133385698639910) (lf 1204363)) (node (lf 1269903) (lf 1080956277062393896) (lf 1269903) (lf 1269903)) (node (lf 127556637982856) (lf 8043537104443686584344) (lf 127556637982856) (lf 127556637982856)) (node (lf 1925227) (lf 8265006131814288850990) (lf 1925227) (lf 1925227))) (node (node (lf 11342520453) (lf 3293521) (lf 8117513256112264724548) (lf 11342520453)) (node (lf 1384489) (lf 1135014320695902262) (lf 1384489) (lf 1384489)) (node (lf 120410953375891) (lf 6420223628153316507676) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153054011731837160) (lf 8043735284817523802176) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 720655664502898824) (lf 3506557) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 96218744414351) (lf 1080981571400237142) (lf 96218744414351) (lf 96218744414351)) (node (lf 1126020867820241098) (lf 7895981175048344272936) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16577650871) (lf 107761266884616) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 864780748853870616) (lf 12282159239) (lf 12282159239)) (node (lf 12550824107) (lf 7895981161854204739600) (lf 12550824107) (lf 12550824107)) (node (lf 1597603) (lf 7822203208151649861676) (lf 1597603) (lf 1597603)) (node (lf 2056431) (lf 120956211920916) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630814725) (lf 3244331) (lf 134151828045866) (lf 4630814725)) (node (lf 12953329821) (lf 981879287706239020) (lf 12953329821) (lf 12953329821)) (node (lf 8634058124478159274122) (lf 7084333434206809341976) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930661) (lf 8855446057362144362542) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476885643) (lf 3490139) (lf 134153707094086) (lf 11476885643)) (node (lf 127554691580068) (lf 1135014320964337722) (lf 127554691580068) (lf 127554691580068)) (node (lf 51132995510293) (lf 7822194192156302082076) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662547) (lf 9150666030031676768320) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 116561319460899) (lf 14161191059) (lf 14161191059)) (node (lf 16308953267) (lf 1117024662070427760) (lf 16308953267) (lf 16308953267)) (node (lf 123709890978005) (lf 7600878305864728363048) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615675) (lf 81373255860236) (lf 8389615675) (lf 8389615675))) (node (node (lf 87971199090824) (lf 878294296783290396) (lf 87971199090824) (lf 87971199090824)) (node (lf 1581213) (lf 7896026197850478526480) (lf 1581213) (lf 1581213)) (node (lf 15638241445) (lf 9150422824656682041388) (lf 15638241445) (lf 15638241445)) (node (lf 17249050849) (lf 9003001981259928535060) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4764852231) (lf 3359035) (lf 1622086) (lf 4764852231)) (node (lf 1400995) (lf 878307492130979886) (lf 1400995) (lf 1400995)) (node (lf 129757137633420) (lf 7084387477402337886232) (lf 129757137633420) (lf 129757137633420)) (node (lf 139104396091565) (lf 8855364996966898057270) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 86321394720901) (lf 3211625) (lf 86321394720901) (lf 86321394720901)) (node (lf 102816082649227) (lf 1135012670153392192) (lf 102816082649227) (lf 102816082649227)) (node (lf 134705007206549) (lf 7084369465202851627036) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028083) (lf 8855401042256591503444) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86321931657363) (lf 878304191582781456) (lf 86321931657363) (lf 86321931657363)) (node (lf 2007189) (lf 8264825971336519286800) (lf 2007189) (lf 2007189)) (node (lf 14832803997) (lf 8855301938875533361192) (lf 14832803997) (lf 14832803997)) (node (lf 68727329366109) (lf 6567806579146423091212) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698373275) (lf 981874339434151964) (lf 14698373275) (lf 14698373275)) (node (lf 581699) (lf 7896161305839299887120) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 9150539918246993887276) (lf 15638257863) (lf 15638257863)) (node (lf 3293443) (lf 127554355527716) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548869) (lf 3326229) (lf 107763280150566) (lf 548869)) (node (lf 8117288054694580748428) (lf 927833893154439208) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15503843527) (lf 7822122132363240767512) (lf 15503843527) (lf 15503843527)) (node (lf 136904835915945) (lf 9297978763947629002798) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9740061023700435124228) (lf 3211591) (lf 129757942218856) (lf 9740061023700435124228)) (node (lf 88859811120682653817520134) (lf 864791194952532022) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728595) (lf 9150539907251877609496) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 8265096210403906191418) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 3375481) (lf 13892706443) (lf 13892706443)) (node (lf 11611234445) (lf 1008922875703066708) (lf 11611234445) (lf 11611234445)) (node (lf 135254360244374) (lf 9150566931048665137180) (lf 135254360244374) (lf 135254360244374)) (node (lf 8121147479) (lf 5460866824533992112136) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691192343) (lf 1134996725959720976) (lf 3691192343) (lf 3691192343)) (node (lf 8120623145) (lf 7895963147455695224848) (lf 8120623145) (lf 8120623145)) (node (lf 1990885) (lf 8265123222106065813544) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131228) (lf 7231862348601457147924) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597587) (lf 3522847) (lf 111062083518506) (lf 1597587)) (node (lf 2214830105) (lf 1134999476013858856) (lf 2214830105) (lf 2214830105)) (node (lf 1663051) (lf 9297915701458217795608) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 7822347324439237607470) (lf 16040960235) (lf 16040960235))) (node (node (lf 11342651529) (lf 3391829) (lf 129755526299716) (lf 11342651529)) (node (lf 2751782921) (lf 927848738104918074) (lf 2751782921) (lf 2751782921)) (node (lf 8043744303020015894674) (lf 7600815248872875294748) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140753663541480) (lf 9298113881832055013440) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 87970662170760) (lf 3408255) (lf 87970662170760) (lf 87970662170760)) (node (lf 130853629149350) (lf 1008926176385433690) (lf 130853629149350) (lf 130853629149350)) (node (lf 1126020317460381850) (lf 9150359772062875484200) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8121131113) (lf 120955406614536) (lf 8121131113) (lf 8121131113))) (node (node (lf 1253401) (lf 954852741401444376) (lf 1253401) (lf 1253401)) (node (lf 1126002723126591642) (lf 9150359758868735950864) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7852597349) (lf 9150368781461153497132) (lf 7852597349) (lf 7852597349)) (node (lf 8658067577) (lf 97866467393556) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221568645) (lf 3457325) (lf 1458226) (lf 13221568645)) (node (lf 15100813465) (lf 1008913530458210348) (lf 15100813465) (lf 15100813465)) (node (lf 15906611403) (lf 8264925054926368129048) (lf 15906611403) (lf 15906611403)) (node (lf 110016824881924623630630956) (lf 9298239972726016966702) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1155085) (lf 3408225) (lf 9002956974950468698186) (lf 1155085)) (node (lf 127554691563656) (lf 954870336271843392) (lf 127554691563656) (lf 127554691563656)) (node (lf 12544200348022960848916) (lf 8855211860285916020764) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16846315731) (lf 8043735292514105196622) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161240211) (lf 138549404860483) (lf 14161240211) (lf 14161240211)) (node (lf 102816619585683) (lf 1135043458626453624) (lf 102816619585683) (lf 102816619585683)) (node (lf 14832853205) (lf 9150404808059149271080) (lf 14832853205) (lf 14832853205)) (node (lf 16980599027) (lf 81373255860236) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107144219) (lf 878297595318222876) (lf 6107144219) (lf 6107144219)) (node (lf 16980123805) (lf 7822257235954015617040) (lf 16980123805) (lf 16980123805)) (node (lf 16443547845) (lf 8265006130714777223212) (lf 16443547845) (lf 16443547845)) (node (lf 17249018049) (lf 8117315080136474017828) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10134560903) (lf 3522875) (lf 134153707094086) (lf 10134560903)) (node (lf 10773348923201055662114) (lf 954858789453594670) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 61028197556295) (lf 7600923333064909127704) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980484269) (lf 8855392018564662329398) (lf 16980484269) (lf 16980484269))) (node (node (lf 10537246853) (lf 3178861) (lf 10537246853) (lf 10537246853)) (node (lf 8633913991695816810658) (lf 954876383787122766) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1098995421161226388) (lf 7600923335263932383260) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980549875) (lf 8855419056655101018196) (lf 16980549875) (lf 16980549875))) (node (node (lf 117108525670547) (lf 878307490117713936) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691405351) (lf 6198808649475800924176) (lf 3691405351) (lf 3691405351)) (node (lf 1585337444088905760) (lf 7896134297435675148328) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 14020102025499227553884) (lf 108861046964236) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 51129237020685) (lf 1080953531236483100) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630403) (lf 9150539902853831098384) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 8265123224305089069100) (lf 16577781959) (lf 16577781959)) (node (lf 3178761) (lf 8560172045895129923620) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 120957419880486) (lf 1138821)) (node (lf 221207) (lf 963862690173468712) (lf 221207) (lf 221207)) (node (lf 127008023109831) (lf 9297861658262689251352) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016101) (lf 8264979110216524578862) (lf 16712016101) (lf 16712016101))) (node (node (lf 92918464454791) (lf 3195211) (lf 115460666966066) (lf 92918464454791)) (node (lf 127005875314855) (lf 954863187500105782) (lf 127005875314855) (lf 127005875314855)) (node (lf 102158438020455122562727954) (lf 9298140881439586730008) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1974385) (lf 7822347334334842257472) (lf 1974385) (lf 1974385))) (node (node (lf 7600842263877932630150) (lf 3506553) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 15906218149) (lf 1080980466318344259) (lf 15906218149) (lf 15906218149)) (node (lf 12765696388745191374922) (lf 9298167905236374257692) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16712130803) (lf 81372987424776) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838921751) (lf 756694357796782104) (lf 5838921751) (lf 5838921751)) (node (lf 8120705049) (lf 9150341744470226436112) (lf 8120705049) (lf 8120705049)) (node (lf 1990887) (lf 8855446054063609479208) (lf 1990887) (lf 1990887)) (node (lf 1007735) (lf 7748380189865518874644) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1409359877) (lf 3260709) (lf 129753781469226) (lf 1409359877)) (node (lf 2214797329) (lf 878301994438541356) (lf 2214797329) (lf 2214797329)) (node (lf 14698537163) (lf 7084324427007554584600) (lf 14698537163) (lf 14698537163)) (node (lf 16040943819) (lf 8043735274921919152174) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885902347) (lf 3408215) (lf 9003056050843736145988) (lf 2885902347)) (node (lf 7046766629) (lf 981891933633462330) (lf 7046766629) (lf 7046766629)) (node (lf 1744981) (lf 8264898035527627112476) (lf 1744981) (lf 1744981)) (node (lf 8255348851) (lf 9150548936441364922432) (lf 8255348851) (lf 8255348851))) (node (node (lf 3422724115) (lf 3539327) (lf 3422724115) (lf 3422724115)) (node (lf 1466419) (lf 1117012567442522202) (lf 1466419) (lf 1466419)) (node (lf 53332555816989) (lf 7895990182247599030312) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410315284712) (lf 107761266884616) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10330320810210796666888) (lf 981874339165716504) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16980123835) (lf 7084333429808762830864) (lf 16980123835) (lf 16980123835)) (node (lf 7315693637) (lf 7896026213243641315372) (lf 7315693637) (lf 7315693637)) (node (lf 8658034801) (lf 7748524305053594992660) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11074183301) (lf 3457327) (lf 108864805060676) (lf 11074183301)) (node (lf 8265006124671490523280) (lf 1116987276527599660) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 14832672909) (lf 6863008534118911098904) (lf 14832672909) (lf 14832672909)) (node (lf 13429788193594314358828) (lf 7600923349557583544374) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 24740957921293) (lf 3539297) (lf 134154512400466) (lf 24740957921293)) (node (lf 32438747488267) (lf 1008911880586788928) (lf 32438747488267) (lf 32438747488267)) (node (lf 121510330785989) (lf 6862972507520915324956) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007157) (lf 9298113889528636407886) (lf 2007157) (lf 2007157))) (node (node (lf 15944596496403) (lf 756694357259911184) (lf 15944596496403) (lf 15944596496403)) (node (lf 8929061901273685835922) (lf 6420151563962208682000) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832853149) (lf 8264979106917989695528) (lf 14832853149) (lf 14832853149)) (node (lf 16846315707) (lf 6567779557548658819084) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 878304192388087836) (lf 10537361555) (lf 10537361555)) (node (lf 16979959965) (lf 8043645186436697161744) (lf 16979959965) (lf 16979959965)) (node (lf 1892455) (lf 7822347323339725979692) (lf 1892455) (lf 1892455)) (node (lf 9482761497348356702400) (lf 8117333094534983532580) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 134153975529546) (lf 13355835527)) (node (lf 11611218085) (lf 963877534318641198) (lf 11611218085) (lf 11611218085)) (node (lf 130855776895174) (lf 8265006119719660945432) (lf 130855776895174) (lf 130855776895174)) (node (lf 7584210991) (lf 8265123229802647207990) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 3309933) (lf 1171471) (lf 1171471)) (node (lf 1417261) (lf 981897981551394894) (lf 1417261) (lf 1417261)) (node (lf 47834326425623) (lf 8265006121918684200988) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980582645) (lf 9150593983432754987092) (lf 16980582645) (lf 16980582645))) (node (node (lf 117108525703317) (lf 954842291477438480) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424633258023) (lf 7600761199080276983824) (lf 65424633258023) (lf 65424633258023)) (node (lf 140752589652128) (lf 9150512894450206359592) (lf 140752589652128) (lf 140752589652128)) (node (lf 16980599029) (lf 127552744914956) (lf 16980599029) (lf 16980599029))) (node (node (lf 10478164982626875817996) (lf 1134996726765027356) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1459221260487139394) (lf 9150566924451595370512) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1908841) (lf 8855446056262632734764) (lf 1908841) (lf 1908841)) (node (lf 3178765) (lf 115459727441956) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3473693) (lf 7748515307749944885286) (lf 1138823)) (node (lf 1319067) (lf 1008898686447255592) (lf 1319067) (lf 1319067)) (node (lf 15637995657) (lf 6862945483724127797272) (lf 15637995657) (lf 15637995657)) (node (lf 136905372803241) (lf 7600923345159537033262) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11342520455) (lf 3359055) (lf 9002902928456405270596) (lf 11342520455)) (node (lf 8486322024707362447522) (lf 1008913531129298998) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 133605361361107) (lf 9150666008041444212760) (lf 133605361361107) (lf 133605361361107)) (node (lf 8657969261) (lf 8855365002464456196160) (lf 8657969261) (lf 8657969261))) (node (node (lf 1140957193) (lf 3375485) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 1135023665269669972) (lf 1433647) (lf 1433647)) (node (lf 121510733439179) (lf 6862963506918730334248) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577880279) (lf 90169080578056) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282175639) (lf 783715955561054232) (lf 12282175639) (lf 12282175639)) (node (lf 1414162721943142426) (lf 6862963493724590800912) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1925315) (lf 9298239969427482083368) (lf 1925315) (lf 1925315)) (node (lf 2105595) (lf 107762072190996) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483134469) (lf 3211559) (lf 107763548586026) (lf 2483134469)) (node (lf 6509830161) (lf 927836092177694764) (lf 6509830161) (lf 6509830161)) (node (lf 14698504331) (lf 8855211858086892765208) (lf 14698504331) (lf 14698504331)) (node (lf 15772246187) (lf 9298113871936450363438) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476770955) (lf 3359067) (lf 9002956972751445442630) (lf 11476770955)) (node (lf 128104447402149) (lf 1080971125435793466) (lf 128104447402149) (lf 128104447402149)) (node (lf 64327135158341) (lf 6715389547731715719196) (lf 64327135158341) (lf 64327135158341)) (node (lf 8255332403) (lf 9298140903429819285568) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570453523) (lf 94568939282476) (lf 5570453523) (lf 5570453523)) (node (lf 11289920813158002606098) (lf 1080987068958376032) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725987057749) (lf 9150368779262130241576) (lf 68725987057749) (lf 68725987057749)) (node (lf 140754200477928) (lf 134149546344456) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 720660063086346376) (lf 1116999920173121560) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12550774941) (lf 9297942718657935556624) (lf 12550774941) (lf 12550774941)) (node (lf 6778560549) (lf 9297978762848117375020) (lf 6778560549) (lf 6778560549)) (node (lf 8657969217) (lf 115458653700116) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1105927) (lf 3195187) (lf 120959433146436) (lf 1105927)) (node (lf 352291) (lf 819750800632234030) (lf 352291) (lf 352291)) (node (lf 120959836651660) (lf 8264961083723387158552) (lf 120959836651660) (lf 120959836651660)) (node (lf 16980484331) (lf 8855301946572114755638) (lf 16980484331) (lf 16980484331))) (node (node (lf 86321394720907) (lf 3260771) (lf 129757942218856) (lf 86321394720907)) (node (lf 102816082665643) (lf 1080969471201927232) (lf 102816082665643) (lf 102816082665643)) (node (lf 117112149942421) (lf 8264925057125391384604) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936103172250681444) (lf 9150666037728258162766) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10182981046451145187346) (lf 878297594512916496) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16443138213) (lf 7600743184681767469072) (lf 16443138213) (lf 16443138213)) (node (lf 16980386013) (lf 7822284270745919422504) (lf 16980386013) (lf 16980386013)) (node (lf 9298289549712696230074) (lf 6272640659568023879692) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627475) (lf 927848736091652124) (lf 12550627475) (lf 12550627475)) (node (lf 17248559265) (lf 9298023783451228373008) (lf 17248559265) (lf 17248559265)) (node (lf 7986798631) (lf 9150512896649229615148) (lf 7986798631) (lf 7986798631)) (node (lf 3219847) (lf 111061680865316) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 134154512400466) (lf 7305658333200028598407)) (node (lf 15369347237) (lf 1008913530592428078) (lf 15369347237) (lf 15369347237)) (node (lf 1071970524325265550) (lf 7822347312344609701912) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7449927727) (lf 9150593966940080570422) (lf 7449927727) (lf 7449927727))) (node (node (lf 5301723147) (lf 3457393) (lf 5301723147) (lf 5301723147)) (node (lf 59926403915789) (lf 1080977173353726030) (lf 59926403915789) (lf 59926403915789)) (node (lf 1540278906820018198) (lf 8265069172313467502620) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 139104664461525) (lf 9298276022413756923988) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10537312389) (lf 981874338628845584) (lf 10537312389) (lf 10537312389)) (node (lf 135252212596902) (lf 9150287701274697891856) (lf 135252212596902) (lf 135252212596902)) (node (lf 876645) (lf 8855392010868080934952) (lf 876645) (lf 876645)) (node (lf 141304224719085) (lf 8707664920497642422284) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537361549) (lf 774711499381112872) (lf 10537361549) (lf 10537361549)) (node (lf 11953940565910645915652) (lf 9150666003643397701648) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282160193960349040680) (lf 9298239971626505338924) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326221) (lf 8560280132286187012132) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90117) (lf 3178773) (lf 6567806593440074252326) (lf 90117)) (node (lf 10537312397) (lf 878304193193394216) (lf 10537312397) (lf 10537312397)) (node (lf 1630279) (lf 6420169582758764707864) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 8264961095818015064110) (lf 16175145191) (lf 16175145191))) (node (node (lf 22541666230281) (lf 3293509) (lf 127558113624156) (lf 22541666230281)) (node (lf 30239724199943) (lf 1135014320159031342) (lf 30239724199943) (lf 30239724199943)) (node (lf 184725470445646) (lf 8043735262827291246616) (lf 184725470445646) (lf 184725470445646)) (node (lf 16175194287) (lf 8855301948771138011194) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745239183) (lf 3277173) (lf 11745239183) (lf 11745239183)) (node (lf 11611234469) (lf 963886881576763476) (lf 11611234469) (lf 11611234469)) (node (lf 135254360342726) (lf 9150539909450900865052) (lf 135254360342726) (lf 135254360342726)) (node (lf 2023543) (lf 9150666047623862812768) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 1080971122617221136) (lf 1237015) (lf 1237015)) (node (lf 4362526745) (lf 7084306408210998558736) (lf 4362526745) (lf 4362526745)) (node (lf 106994141370981130044981282) (lf 8855401018067335692328) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16980549869) (lf 134149814779916) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1335435) (lf 3440927) (lf 97867943788586) (lf 1335435)) (node (lf 1237135) (lf 1080971124227833896) (lf 1237135) (lf 1237135)) (node (lf 127556637982856) (lf 8264898033328603856920) (lf 127556637982856) (lf 127556637982856)) (node (lf 7315742795) (lf 8855301942174068244526) (lf 7315742795) (lf 7315742795))) (node (node (lf 92919001391241) (lf 3227987) (lf 9002956971651933814852) (lf 92919001391241)) (node (lf 2751782949) (lf 864793393975787578) (lf 2751782949) (lf 2751782949)) (node (lf 133605092909203) (lf 6715371533333206204444) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153054011731837160) (lf 8265096213702441074752) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 720655664502898824) (lf 3539325) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 131403384971431) (lf 1117010368419266646) (lf 131403384971431) (lf 131403384971431)) (node (lf 990912328639266970) (lf 8043555127638289121320) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 9150697582724241866934) (lf 108860778528776) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642887) (lf 878307490654584856) (lf 14429642887) (lf 14429642887)) (node (lf 16845856947) (lf 8043555114444149587984) (lf 16845856947) (lf 16845856947)) (node (lf 8929278100447367282850) (lf 8043564137036567134252) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2023663) (lf 127553281785876) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9463472261) (lf 3309867) (lf 9003001993354556440618) (lf 9463472261)) (node (lf 15100813469) (lf 981891932693938220) (lf 15100813469) (lf 15100813469)) (node (lf 14832722117) (lf 7600842268271616311320) (lf 14832722117) (lf 14832722117)) (node (lf 68727060930605) (lf 9150593962542034059310) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624369291) (lf 3539291) (lf 9003002008747719229510) (lf 13624369291)) (node (lf 1044928033423917192) (lf 927847087293972544) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 64327672045589) (lf 7895981168451274506268) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443662515) (lf 9298239982621621616704) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 119857706909763) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 1135039058432458864) (lf 12550824083) (lf 12550824083)) (node (lf 15101305051) (lf 7822239234749645635624) (lf 15101305051) (lf 15101305051)) (node (lf 8255332443) (lf 6567707499954620760076) (lf 8255332443) (lf 8255332443))) (node (node (lf 1269787) (lf 774708756574732316) (lf 1269787) (lf 1269787)) (node (lf 2072769) (lf 8855256889685120040976) (lf 2072769) (lf 2072769)) (node (lf 16443613413) (lf 7600923344060025405484) (lf 16443613413) (lf 16443613413)) (node (lf 17249050817) (lf 6272640672762163413028) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2617434119) (lf 3391803) (lf 120959567364166) (lf 2617434119)) (node (lf 1466531) (lf 927837191689322542) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 7822257240352062128152) (lf 1695823) (lf 1695823)) (node (lf 16175177901) (lf 9150512902146787754038) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731940485) (lf 3228009) (lf 9731940485) (lf 9731940485)) (node (lf 129205167055019) (lf 1135014321366990912) (lf 129205167055019) (lf 129205167055019)) (node (lf 1098999269653364932) (lf 7822239228152575868956) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641320661) (lf 9150548947436481200212) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10268876947) (lf 864770297587589136) (lf 10268876947) (lf 10268876947)) (node (lf 16443023509) (lf 8855121781696298680336) (lf 16443023509) (lf 16443023509)) (node (lf 16980353181) (lf 9150449844055423057960) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672658419804) (lf 8707628891700623392780) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8043618171440365453450) (lf 981891931620196380) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 614467) (lf 8043735258429244735504) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 9298113870836938735660) (lf 15638257831) (lf 15638257831)) (node (lf 3318163) (lf 129753378816036) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155655) (lf 3227927) (lf 108862791794726) (lf 155655)) (node (lf 270363) (lf 927848736896958504) (lf 270363) (lf 270363)) (node (lf 13893165191) (lf 8043483061248158040088) (lf 13893165191) (lf 13893165191)) (node (lf 15638257833) (lf 7084387489496965791790) (lf 15638257833) (lf 15638257833))) (node (node (lf 9740061028098481635332) (lf 3227975) (lf 134155988795496) (lf 9740061028098481635332)) (node (lf 100617059377319) (lf 878307492667850806) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033618231379) (lf 9298113859841822457880) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911023) (lf 8855392020763685584954) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 3408249) (lf 11745222791) (lf 11745222791)) (node (lf 15906218155) (lf 1008922877850550356) (lf 15906218155) (lf 15906218155)) (node (lf 1108003719927611542) (lf 9298140883638609985564) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121147447) (lf 6051162634893771505672) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838675991) (lf 1135014318145765392) (lf 5838675991) (lf 5838675991)) (node (lf 8120623129) (lf 8043537100045640073232) (lf 8120623129) (lf 8120623129)) (node (lf 1876163) (lf 8855419032465845207080) (lf 1876163) (lf 1876163)) (node (lf 1056891) (lf 90169885884436) (lf 1056891) (lf 1056891)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 1392682) (lf 7158066364012550996100)) (node (lf 2214830097) (lf 1135014319756378152) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519692063694914) (lf 6420241640352802766872) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846266603) (lf 8265069182209072152622) (lf 16846266603) (lf 16846266603))) (node (node (lf 6198790635083801870468) (lf 3424597) (lf 134153572876356) (lf 6198790635083801870468)) (node (lf 7046766631) (lf 954870335869190202) (lf 7046766631) (lf 7046766631)) (node (lf 8929188018558074372242) (lf 7822176177757792567324) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753663525096) (lf 8043744292016778559552) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 87970662154376) (lf 3441023) (lf 87970662154376) (lf 87970662154376)) (node (lf 130853629149326) (lf 1080983768276009050) (lf 130853629149326) (lf 130853629149326)) (node (lf 1810525) (lf 9297933724652820332584) (lf 1810525) (lf 1810525)) (node (lf 13872528070710259515496) (lf 127552476479496) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13745439023113) (lf 954870333587488792) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581243) (lf 9297933711458680799248) (lf 1581243) (lf 1581243)) (node (lf 7047258181) (lf 9297942734051098345516) (lf 7047258181) (lf 7047258181)) (node (lf 8658067569) (lf 7305793440084505690132) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10000375941) (lf 3506477) (lf 127555295051826) (lf 10000375941)) (node (lf 12953329809) (lf 1080958476085461027) (lf 12953329809) (lf 12953329809)) (node (lf 14832722061) (lf 8855220865286147522584) (lf 14832722061) (lf 14832722061)) (node (lf 13429734148749317144620) (lf 9298276001523035996206) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 15944059559947) (lf 3440993) (lf 134153975529546) (lf 15944059559947)) (node (lf 1400875) (lf 963877535526600768) (lf 1400875) (lf 1400875)) (node (lf 12544308438262509879316) (lf 9150359765465805717532) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16846315699) (lf 8265096221399022469198) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161436819) (lf 734170311808974864) (lf 14161436819) (lf 14161436819)) (node (lf 133603213631667) (lf 5756068777307456864272) (lf 133603213631667) (lf 133603213631667)) (node (lf 139103053766869) (lf 9297978760649094119464) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599019) (lf 8559955859918876213260) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959644179) (lf 819744752848519196) (lf 3959644179) (lf 3959644179)) (node (lf 1417373) (lf 7600923328666862616592) (lf 1417373) (lf 1417373)) (node (lf 16443547813) (lf 8855301941074556616748) (lf 16443547813) (lf 16443547813)) (node (lf 17248952545) (lf 93469494558756) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 1654858) (lf 11208302727)) (node (lf 88255274378863047984037892) (lf 954858784151855150) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12322920480632667160590) (lf 7822284261949826400280) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 9298240007368016167084) (lf 9150539923744552026166) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11610988677) (lf 3195245) (lf 11610988677) (lf 11610988677)) (node (lf 8633859947400709554314) (lf 963883580894396494) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9003002017000365523092) (lf 7822284264148849655836) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662549) (lf 9150566961834990714964) (lf 16443662549) (lf 16443662549))) (node (node (lf 14295408787) (lf 927831143100301328) (lf 14295408787) (lf 14295408787)) (node (lf 3691405335) (lf 6346382602065745772560) (lf 3691405335) (lf 3691405335)) (node (lf 141302345474209) (lf 8043708250025619996712) (lf 141302345474209) (lf 141302345474209)) (node (lf 14020088513050675347548) (lf 111060070252556) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10477894764999764770828) (lf 1080971123422527516) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1663171) (lf 9298113855443775946768) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 8855419034664868462636) (lf 16577781927) (lf 16577781927)) (node (lf 3211529) (lf 8707745998485074772004) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3522841) (lf 127554489745446) (lf 1204357)) (node (lf 221199) (lf 981877088682983464) (lf 221199) (lf 221199)) (node (lf 8486466157489704943750) (lf 6346436649659320827928) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899561) (lf 8855274920576303972398) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9731907719) (lf 3244363) (lf 129754318340146) (lf 9731907719)) (node (lf 100617059360903) (lf 954870335600754742) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410953392339) (lf 8855446045267516456984) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129856946281) (lf 7896134310629814681664) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1187857) (lf 3539321) (lf 1187857) (lf 1187857)) (node (lf 130303739076749) (lf 1080980471888609364) (lf 130303739076749) (lf 130303739076749)) (node (lf 12765561280206010400794) (lf 9298275991627431346204) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16712130791) (lf 7231790284410349322248) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546404981246148614) (lf 878294296514854936) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8120508441) (lf 9297915697060171284496) (lf 8120508441) (lf 8120508441)) (node (lf 1892547) (lf 9150593959243499175976) (lf 1892547) (lf 1892547)) (node (lf 1007727) (lf 93468420816916) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 134151828045866) (lf 2483101701)) (node (lf 4362346521) (lf 837764099630121004) (lf 4362346521) (lf 4362346521)) (node (lf 15772278987) (lf 7600833261072361553944) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 8265096203806836424750) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033517067) (lf 3424599) (lf 9003074065242245660740) (lf 5033517067)) (node (lf 57727112224777) (lf 1008908582051905594) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132995625029) (lf 8855193845887406506012) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679251) (lf 9298122889031309770816) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570207763) (lf 89619861889040) (lf 5570207763) (lf 5570207763)) (node (lf 32439284424723) (lf 1135026963804553306) (lf 32439284424723) (lf 32439284424723)) (node (lf 68725718605909) (lf 8043564134837543878696) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153058410315284712) (lf 120955406614536) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 84122774184073) (lf 981891931351760920) (lf 84122774184073) (lf 84122774184073)) (node (lf 1532077) (lf 7822203192758487072784) (lf 1532077) (lf 1532077)) (node (lf 7315693605) (lf 8264961094718503436332) (lf 7315693605) (lf 7315693605)) (node (lf 8658034785) (lf 9002902902068126203924) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13221666949) (lf 3506479) (lf 111063828348996) (lf 13221666949)) (node (lf 1335331) (lf 1116999921515298860) (lf 1335331) (lf 1335331)) (node (lf 15906414733) (lf 7084369463003828371480) (lf 15906414733) (lf 15906414733)) (node (lf 139104396091627) (lf 7822284278442500816950) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 24740957888517) (lf 3162467) (lf 9003002015344788996178) (lf 24740957888517)) (node (lf 58827831894059) (lf 1008913531800387648) (lf 58827831894059) (lf 58827831894059)) (node (lf 134705007206611) (lf 7084333436405832597532) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867123) (lf 8265123242996786741326) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 46731190542357) (lf 878294295977984016) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466533) (lf 6715299469142098378768) (lf 1466533) (lf 1466533)) (node (lf 15101305045) (lf 8855274917277769089064) (lf 15101305045) (lf 15101305045)) (node (lf 16846250203) (lf 7231862344203410636812) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 864780749122306076) (lf 10537361547) (lf 10537361547)) (node (lf 1135012671697289372) (lf 8265006115321614434320) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 7986815079) (lf 8043708252224643252268) (lf 7986815079) (lf 7986815079)) (node (lf 3162371) (lf 97867541135396) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3473729) (lf 1720402) (lf 11208417415)) (node (lf 11342749829) (lf 981880387217866798) (lf 11342749829) (lf 11342749829)) (node (lf 113813011087502) (lf 8855301930079440338968) (lf 113813011087502) (lf 113813011087502)) (node (lf 7449960527) (lf 8855419040162426601526) (lf 7449960527) (lf 7449960527))) (node (node (lf 3154255887) (lf 3342701) (lf 3154255887) (lf 3154255887)) (node (lf 24741897609229) (lf 1008919577168183374) (lf 24741897609229) (lf 24741897609229)) (node (lf 65426781003799) (lf 8855301932278463594524) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641205973) (lf 9298167936022699835476) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10268876933) (lf 954870333050617872) (lf 10268876933) (lf 10268876933)) (node (lf 65424633159703) (lf 7822122127965194256400) (lf 65424633159703) (lf 65424633159703)) (node (lf 140752589652128) (lf 9298086847040151207976) (lf 140752589652128) (lf 140752589652128)) (node (lf 139105067180253) (lf 129751768203276) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10478164980977407000588) (lf 1135014318951071772) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1459212463387459588) (lf 9298140877041540218896) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66528037642341) (lf 9150593961442522431532) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244301) (lf 120957285662756) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 107763280150566) (lf 1204359)) (node (lf 1319063) (lf 1008913530189774888) (lf 1319063) (lf 1319063)) (node (lf 15637979273) (lf 7084306412609045069848) (lf 15637979273) (lf 15637979273)) (node (lf 16175145129) (lf 7822284274044454305838) (lf 16175145129) (lf 16175145129))) (node (node (lf 9731907717) (lf 3457359) (lf 111063828348996) (lf 9731907717)) (node (lf 8486285992611741450374) (lf 1080963977066709046) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120410819158163) (lf 9298239960631389061144) (lf 120410819158163) (lf 120410819158163)) (node (lf 13577380161132323242088) (lf 9150512907644345892928) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10035172900632860393480) (lf 3391869) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1360112928808026126) (lf 1135023667417153620) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 138003542139091) (lf 7084324435803647606824) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577880247) (lf 91268592222216) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429659287) (lf 878301993096364056) (lf 14429659287) (lf 14429659287)) (node (lf 1414197357163462698) (lf 7084324422609508073488) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1925283) (lf 9298275998224501112872) (lf 1925283) (lf 1925283)) (node (lf 2105591) (lf 108861583835156) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 8117450191423830261802) (lf 4630618117)) (node (lf 6510092321) (lf 927848737165393964) (lf 6510092321) (lf 6510092321)) (node (lf 15772246155) (lf 9150359763266782461976) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 8265123225404600696878) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624254603) (lf 3391835) (lf 120959567364166) (lf 13624254603)) (node (lf 128104447402121) (lf 1116994973108994106) (lf 128104447402121) (lf 128104447402121)) (node (lf 46734814781461) (lf 6862963500321660567580) (lf 46734814781461) (lf 46734814781461)) (node (lf 7718199347) (lf 8855446067257749012544) (lf 7718199347) (lf 7718199347))) (node (node (lf 10134659219) (lf 107214866432035) (lf 10134659219) (lf 10134659219)) (node (lf 11289920815357025861650) (lf 1117015865977405536) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332555767837) (lf 9297942731852075089960) (lf 53332555767837) (lf 53332555767837)) (node (lf 140754200461544) (lf 6051198665889813790732) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 87971199107220) (lf 1134996726496591896) (lf 87971199107220) (lf 87971199107220)) (node (lf 16980074669) (lf 7084369458605781860368) (lf 16980074669) (lf 16980074669)) (node (lf 15906709733) (lf 8043618180232095678508) (lf 15906709733) (lf 15906709733)) (node (lf 8657838145) (lf 8117513229723985657876) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1543577607) (lf 3277107) (lf 127556503011396) (lf 1543577607)) (node (lf 417827) (lf 878301994572759086) (lf 417827) (lf 417827)) (node (lf 129755929673868) (lf 8855256894083166552088) (lf 129755929673868) (lf 129755929673868)) (node (lf 15906726061) (lf 9150449851752004452406) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731940491) (lf 3309923) (lf 134156257230956) (lf 9731940491)) (node (lf 96218878664843) (lf 1080971125838446656) (lf 96218878664843) (lf 96218878664843)) (node (lf 134704470319253) (lf 8855220867485170778140) (lf 134704470319253) (lf 134704470319253)) (node (lf 13724918087124272316500) (lf 9298239990318203011150) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10182981044251920580612) (lf 819744752043212816) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16443138197) (lf 7822104113566684741648) (lf 16443138197) (lf 16443138197)) (node (lf 15101304989) (lf 7896071247040891846696) (lf 15101304989) (lf 15101304989)) (node (lf 2072701) (lf 91268860657676) (lf 2072701) (lf 2072701))) (node (node (lf 14698111123) (lf 954852741669879836) (lf 14698111123) (lf 14698111123)) (node (lf 17181450400) (lf 7822347307946563190800) (lf 17181450400) (lf 17181450400)) (node (lf 6912794663) (lf 9298086849239174463532) (lf 6912794663) (lf 6912794663)) (node (lf 3227907) (lf 115459727441956) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3178821) (lf 1802332) (lf 1122313)) (node (lf 8412490009117514285188) (lf 1080959579020197934) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7584096335) (lf 8265069170114444247064) (lf 7584096335) (lf 7584096335)) (node (lf 7449731119) (lf 9298167919530025418806) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154239495) (lf 3482023) (lf 3154239495) (lf 3154239495)) (node (lf 1351104630041640972) (lf 1117005968225271886) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1540295949585891350) (lf 8855364982673246896156) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16980549861) (lf 8855446081551400173658) (lf 16980549861) (lf 16980549861))) (node (node (lf 117108525670533) (lf 981891930814890000) (lf 117108525670533) (lf 117108525670533)) (node (lf 135252212596886) (lf 6346436645261274316816) (lf 135252212596886) (lf 135252212596886)) (node (lf 942181) (lf 9150539916047970631720) (lf 942181) (lf 942181)) (node (lf 17249050869) (lf 107761535320076) (lf 17249050869) (lf 17249050869))) (node (node (lf 121506572230797) (lf 783718705078321192) (lf 121506572230797) (lf 121506572230797)) (node (lf 1745093) (lf 9298239956233342550032) (lf 1745093) (lf 1745093)) (node (lf 13282196222757368004648) (lf 9298276000423524368428) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375377) (lf 9003001990056021557284) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 8707628905994274553894) (lf 155653)) (node (lf 14832345237) (lf 864783498371137576) (lf 14832345237) (lf 14832345237)) (node (lf 12027736546106338197510) (lf 6715317487938654404632) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132506789404841) (lf 8855256906177794457646) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 79790579942186610048679940) (lf 3342661) (lf 129757136912476) (lf 79790579942186610048679940)) (node (lf 56628540203047) (lf 837769597188259894) (lf 56628540203047) (lf 56628540203047)) (node (lf 184725470298128) (lf 8265096191712208519192) (lf 184725470298128) (lf 184725470298128)) (node (lf 16040943823) (lf 9150449853951027707962) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892722831) (lf 3309941) (lf 13892722831) (lf 13892722831)) (node (lf 95119232770189) (lf 981901277938794580) (lf 95119232770189) (lf 95119232770189)) (node (lf 118211594469526) (lf 9298113862040845713436) (lf 118211594469526) (lf 118211594469526)) (node (lf 8121147507) (lf 9298240000213807661152) (lf 8121147507) (lf 8121147507))) (node (node (lf 1677910035) (lf 1116982327450206224) (lf 1677910035) (lf 1677910035)) (node (lf 8120705079) (lf 7600815242275805528080) (lf 8120705079) (lf 8120705079)) (node (lf 1892581) (lf 9150548923247225389096) (lf 1892581) (lf 1892581)) (node (lf 16980549853) (lf 9003001976861882023948) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1597579) (lf 3473695) (lf 107763548586026) (lf 1597579)) (node (lf 87971266216078) (lf 1116985077504344104) (lf 87971266216078) (lf 87971266216078)) (node (lf 15570878600) (lf 8855193843688383250456) (lf 15570878600) (lf 15570878600)) (node (lf 7315742763) (lf 9150449847353957941294) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268844169) (lf 3277139) (lf 120959433146436) (lf 10268844169)) (node (lf 22542605918217) (lf 878307492936286266) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605361344659) (lf 6862945485923151052828) (lf 133605361344659) (lf 133605361344659)) (node (lf 132507124990184) (lf 8855392024062220468288) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 79724123619464) (lf 3359103) (lf 79724123619464) (lf 79724123619464)) (node (lf 131403384971407) (lf 1135024766928781398) (lf 131403384971407) (lf 131403384971407)) (node (lf 1126020867820241050) (lf 8264916056523206393896) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2039929) (lf 111059801817096) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 927831143637172248) (lf 14429905047) (lf 14429905047)) (node (lf 12550758555) (lf 8264916043329066860560) (lf 12550758555) (lf 12550758555)) (node (lf 1876069) (lf 8264925065921484406828) (lf 1876069) (lf 1876069)) (node (lf 140754267586798) (lf 129752305074196) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 10000343173) (lf 3375405) (lf 107764085456946) (lf 10000343173)) (node (lf 10805780625) (lf 1008900880973791267) (lf 10805780625) (lf 10805780625)) (node (lf 15906463941) (lf 7822203197156533583896) (lf 15906463941) (lf 15906463941)) (node (lf 68726792429613) (lf 9298167915131978907694) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13624500363) (lf 3318163) (lf 115462277578826) (lf 13624500363)) (node (lf 1044928033423917192) (lf 927848738507571264) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 64327135043605) (lf 8043555121041219354652) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 9298276011418640646208) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 123156241842243) (lf 14161207443) (lf 14161207443)) (node (lf 16308986035) (lf 1135039060579942512) (lf 16308986035) (lf 16308986035)) (node (lf 139103322218715) (lf 8264961092519480180776) (lf 139103322218715) (lf 139103322218715)) (node (lf 8255266907) (lf 7231790286609372577804) (lf 8255266907) (lf 8255266907))) (node (node (lf 1946378259) (lf 878296495806578716) (lf 1946378259) (lf 1946378259)) (node (lf 12953428125) (lf 9150404794865009737744) (lf 12953428125) (lf 12953428125)) (node (lf 15906676933) (lf 7822284272944942678060) (lf 15906676933) (lf 15906676933)) (node (lf 17249018097) (lf 91270471270436) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4765048839) (lf 3473723) (lf 127556637229126) (lf 4765048839)) (node (lf 1351717) (lf 927848737299611694) (lf 1351717) (lf 1351717)) (node (lf 5302214727) (lf 8043618169236979400728) (lf 5302214727) (lf 5302214727)) (node (lf 16980484325) (lf 8043735279319965663286) (lf 16980484325) (lf 16980484325))) (node (node (lf 10537279629) (lf 3309929) (lf 10537279629) (lf 10537279629)) (node (lf 129205167022219) (lf 954876376337989667) (lf 129205167022219) (lf 129205167022219)) (node (lf 990909030104334484) (lf 8264961085922410414108) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712114419) (lf 9298122900026426048596) (lf 16712114419) (lf 16712114419))) (node (node (lf 117108257235091) (lf 864780748316999696) (lf 117108257235091) (lf 117108257235091)) (node (lf 134152365310100) (lf 9150269686876188377104) (lf 134152365310100) (lf 134152365310100)) (node (lf 9298167940976811344028) (lf 9298023796645367906344) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 14020102025499227619436) (lf 97865930522636) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1286173) (lf 1008895937198424092) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 8265096187314162008080) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 8265105209906579554348) (lf 16040911047) (lf 16040911047)) (node (lf 3326211) (lf 134151425392676) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375385) (lf 111061815083046) (lf 77978150488493595035746308)) (node (lf 270359) (lf 954855490918711336) (lf 270359) (lf 270359)) (node (lf 15503909063) (lf 8264843990133075312664) (lf 15503909063) (lf 15503909063)) (node (lf 136905372803301) (lf 7822257252446690033710) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9740061028098951421958) (lf 3293511) (lf 134156257230956) (lf 9740061028098951421958)) (node (lf 96218610196615) (lf 927841589735833654) (lf 96218610196615) (lf 96218610196615)) (node (lf 63227757764691) (lf 9150548914451132366872) (lf 63227757764691) (lf 63227757764691)) (node (lf 16040714415) (lf 9298113878533520130106) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706439) (lf 3424633) (lf 13892706439) (lf 13892706439)) (node (lf 130303739125901) (lf 1080980466318344227) (lf 130303739125901) (lf 130303739125901)) (node (lf 1794139) (lf 8855446047466539712540) (lf 1794139) (lf 1794139)) (node (lf 7986798647) (lf 76974940848136) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691175943) (lf 734172511369134104) (lf 3691175943) (lf 3691175943)) (node (lf 4362412057) (lf 8264898028930557345808) (lf 4362412057) (lf 4362412057)) (node (lf 1876131) (lf 9150566937645734903848) (lf 1876131) (lf 1876131)) (node (lf 1056887) (lf 91269397528596) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1089541) (lf 3195173) (lf 120957688315946) (lf 1089541)) (node (lf 4362346525) (lf 783720904101576748) (lf 4362346525) (lf 4362346525)) (node (lf 12175328513094792527882) (lf 6715389545532692463640) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726091) (lf 9150512897748741242926) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885787659) (lf 3539285) (lf 9003002007648207601732) (lf 2885787659)) (node (lf 57727112241161) (lf 963877535123947578) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929206032956583854226) (lf 7895963154052764991516) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1990771) (lf 8265105220901695832128) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 3473791) (lf 1204243) (lf 1204243)) (node (lf 130853629116558) (lf 1080983770423492698) (lf 130853629116558) (lf 130853629116558)) (node (lf 53332555817045) (lf 7600842277067709333544) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905775554793) (lf 129751499767816) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1677910037) (lf 963859940656201752) (lf 1677910037) (lf 1677910037)) (node (lf 12953542829) (lf 6715398548333900709904) (lf 12953542829) (lf 12953542829)) (node (lf 7047258149) (lf 6863008545114027376684) (lf 7047258149) (lf 7047258149)) (node (lf 8658067553) (lf 107762072190996) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11074117765) (lf 3359023) (lf 129754318340146) (lf 11074117765)) (node (lf 15100813457) (lf 1080958479508570156) (lf 15100813457) (lf 15100813457)) (node (lf 15906463885) (lf 9150368770466037219352) (lf 15906463885) (lf 15906463885)) (node (lf 13429788193594314407980) (lf 7084387493895012302902) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 15944059559941) (lf 3490145) (lf 120960372670546) (lf 15944059559941)) (node (lf 32438747504683) (lf 981890282822516800) (lf 32438747504683) (lf 32438747504683)) (node (lf 102762974726246480931749908) (lf 9297933718055750565916) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16309182643) (lf 8855392031758801862734) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 734172510832263184) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133602945163411) (lf 6198790635077291409424) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733455517) (lf 7084387486198430908456) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980599003) (lf 6272631652368769122316) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959644171) (lf 878301993364799516) (lf 3959644171) (lf 3959644171)) (node (lf 2072749) (lf 7822284257551779889168) (lf 2072749) (lf 2072749)) (node (lf 15369543845) (lf 9150449846254446313516) (lf 15369543845) (lf 15369543845)) (node (lf 17248952513) (lf 7453250307880231714852) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 120959835799626) (lf 13355786375)) (node (lf 10773348921001831055364) (lf 954870335063883822) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 113813078204559) (lf 7896071238244798824472) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 9298113876334496874550) (lf 1957999) (lf 1957999))) (node (node (lf 11611119757) (lf 3244397) (lf 11611119757) (lf 11611119757)) (node (lf 8633913990596238000266) (lf 963883583041880142) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1098999269653250196) (lf 7896071240443822080028) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104933028069) (lf 9298140914424935563348) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86321931657349) (lf 927848735286345744) (lf 86321931657349) (lf 86321931657349)) (node (lf 3691307031) (lf 6420169578360718196752) (lf 3691307031) (lf 3691307031)) (node (lf 17181712604) (lf 8265069178910537269288) (lf 17181712604) (lf 17181712604)) (node (lf 14020102025498824900700) (lf 1146892) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 85837127537679366701088780) (lf 1116982328255512604) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1728707) (lf 9150548910053085855760) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 9150566939844758159404) (lf 15503777959) (lf 15503777959)) (node (lf 3293449) (lf 9002893903664964468772) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 129753513033766) (lf 1335429)) (node (lf 188431) (lf 981877083783847976) (lf 188431) (lf 188431)) (node (lf 15637995717) (lf 6420223625954293252120) (lf 15637995717) (lf 15637995717)) (node (lf 15638241449) (lf 9150422825756193669166) (lf 15638241449) (lf 15638241449))) (node (node (lf 92919001325703) (lf 3293515) (lf 7748524331441874059332) (lf 92919001325703)) (node (lf 127005875364007) (lf 981884785264377910) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605092925651) (lf 9150593950447406153752) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584211053) (lf 8043708263219759530048) (lf 7584211053) (lf 7584211053))) (node (node (lf 1140973581) (lf 3187075) (lf 1140973581) (lf 1140973581)) (node (lf 15906218125) (lf 1117009263874179107) (lf 15906218125) (lf 15906218125)) (node (lf 12765696388745191374874) (lf 6420241649148895789096) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16712130775) (lf 81372987424776) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893331) (lf 774708756306296856) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 6420241635954756255760) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 9298167911833444024360) (lf 1892515) (lf 1892515)) (node (lf 974959) (lf 93468420816916) (lf 974959) (lf 974959)))) (node (node (node (lf 4630585349) (lf 3326245) (lf 97867943788586) (lf 4630585349)) (node (lf 6509830169) (lf 864785697394393132) (lf 6509830169) (lf 6509830169)) (node (lf 13893197963) (lf 7822194189957278826520) (lf 13893197963) (lf 13893197963)) (node (lf 16846250187) (lf 8855392014166615818286) (lf 16846250187) (lf 16846250187))) (node (node (lf 9597722763) (lf 3490135) (lf 115462009143366) (lf 9597722763)) (node (lf 7046766601) (lf 1008913531397734458) (lf 7046766601) (lf 7046766601)) (node (lf 64327672045651) (lf 9150341751067296202780) (lf 64327672045651) (lf 64327672045651)) (node (lf 7852679219) (lf 8855419045659984740416) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422740499) (lf 89620398759960) (lf 3422740499) (lf 3422740499)) (node (lf 11289668611578869858322) (lf 1135026965952036954) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 51133398294557) (lf 8264925063722461151272) (lf 51133398294557) (lf 51133398294557)) (node (lf 140754200477940) (lf 127552476479496) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 88520954912905) (lf 1008913529116033048) (lf 88520954912905) (lf 88520954912905)) (node (lf 1532061) (lf 8264925050528321617936) (lf 1532061) (lf 1532061)) (node (lf 7852564549) (lf 8855256905078282829868) (lf 7852564549) (lf 7852564549)) (node (lf 8658034753) (lf 7748542319452104507412) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13221798021) (lf 3522863) (lf 115461874925636) (lf 13221798021)) (node (lf 303139) (lf 1135001675037114412) (lf 303139) (lf 303139)) (node (lf 15906611341) (lf 7600878297068635340824) (lf 15906611341) (lf 15906611341)) (node (lf 16175177963) (lf 8043645207327418089526) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887652990688889487364) (lf 3195235) (lf 127558113624156) (lf 9887652990688889487364)) (node (lf 90068884478223274941366282) (lf 1080969471201902627) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510330785941) (lf 7822203199355556839452) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727597867109) (lf 9150593980134220103758) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 46730922074117) (lf 774708755769425936) (lf 46730922074117) (lf 46730922074117)) (node (lf 1466517) (lf 6862873421732043227152) (lf 1466517) (lf 1466517)) (node (lf 139103322218709) (lf 9150422822457658785832) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846250171) (lf 7748371178268217606156) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550643867) (lf 878307490923020316) (lf 12550643867) (lf 12550643867)) (node (lf 1581121) (lf 8855301925681393827856) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 8265069181109560524844) (lf 7047274567) (lf 7047274567)) (node (lf 3187075) (lf 107763145932836) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 3506497) (lf 120960372670546) (lf 13355901063)) (node (lf 15369314469) (lf 981891932828155950) (lf 15369314469) (lf 15369314469)) (node (lf 130855776895118) (lf 9150449835259330035736) (lf 130855776895118) (lf 130855776895118)) (node (lf 7449960495) (lf 9298140897932261146678) (lf 7449960495) (lf 7449960495))) (node (node (lf 5301739535) (lf 3285391) (lf 5301739535) (lf 5301739535)) (node (lf 59926403964965) (lf 1008919579315667022) (lf 59926403964965) (lf 59926403964965)) (node (lf 65426780905495) (lf 9150449837458353291292) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712114405) (lf 9150666041026793046100) (lf 16712114405) (lf 16712114405))) (node (node (lf 117108257235077) (lf 963859940119330832) (lf 117108257235077) (lf 117108257235077)) (node (lf 135801968418983) (lf 8264843985735028801552) (lf 135801968418983) (lf 135801968418983)) (node (lf 17181712544) (lf 8043735271623384268840) (lf 17181712544) (lf 17181712544)) (node (lf 16980599021) (lf 134149814779916) (lf 16980599021) (lf 16980599021))) (node (node (lf 10478164982626875768844) (lf 774711497837576227) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1459221259480481796) (lf 9150593946049359642640) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642281) (lf 9298167914032467279916) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260685) (lf 129753378816036) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 108862791794726) (lf 1335431)) (node (lf 1319055) (lf 1080956277062172707) (lf 1319055) (lf 1319055)) (node (lf 15570878660) (lf 7600815246673852039192) (lf 15570878660) (lf 15570878660)) (node (lf 16712016041) (lf 7896071250339426730030) (lf 16712016041) (lf 16712016041))) (node (node (lf 92919001325701) (lf 3211601) (lf 9002920942854914785348) (lf 92919001325701)) (node (lf 8486322021408760414342) (lf 1080971125167358006) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133604958691475) (lf 9298275989428408090648) (lf 133604958691475) (lf 133604958691475)) (node (lf 132507192107241) (lf 9298086860234290741312) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 79724190736521) (lf 3416479) (lf 79724190736521) (lf 79724190736521)) (node (lf 1360147563759878158) (lf 981902379597906006) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 121510733439131) (lf 7600833269868454576168) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781975) (lf 93467615510536) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 837759151089598488) (lf 12282159251) (lf 12282159251)) (node (lf 1414197357163462682) (lf 7600833256674315042832) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1990851) (lf 6862972516317008347180) (lf 1990851) (lf 1990851)) (node (lf 2105583) (lf 111060607123476) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483200005) (lf 3326247) (lf 8117513241818613563434) (lf 2483200005)) (node (lf 10805813401) (lf 954857689941966892) (lf 10805813401) (lf 10805813401)) (node (lf 129207314800843) (lf 6715398552731947221016) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941613) (lf 9150566940944269787182) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 3440987) (lf 127556637229126) (lf 11476787339)) (node (lf 128104447385737) (lf 1116999922454822970) (lf 128104447385737) (lf 128104447385737)) (node (lf 64327135158293) (lf 7084324429206577840156) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896691) (lf 9150593972437638709312) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403094675) (lf 105564055560256) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 1135030262339436640) (lf 12550856883) (lf 12550856883)) (node (lf 68725987057693) (lf 6863008542915004121128) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056315) (lf 6124985642184786214924) (lf 2056315) (lf 2056315))) (node (node (lf 84122707067016) (lf 1135014318682636312) (lf 84122707067016) (lf 84122707067016)) (node (lf 16980074653) (lf 7600878292670588829712) (lf 16980074653) (lf 16980074653)) (node (lf 16443580645) (lf 8264979109117012951084) (lf 16443580645) (lf 16443580645)) (node (lf 17249050873) (lf 120956211920916) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2617319431) (lf 3309875) (lf 129755526299716) (lf 2617319431)) (node (lf 1351843) (lf 837765199141748782) (lf 1351843) (lf 1351843)) (node (lf 129757137682572) (lf 9150404799263056248856) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175177957) (lf 9298023804341949300790) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537246859) (lf 3342691) (lf 9003074085033454960744) (lf 10537246859)) (node (lf 129204361732267) (lf 1116998271643877440) (lf 129204361732267) (lf 129204361732267)) (node (lf 134705007206597) (lf 9150368772665060474908) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724936101522781798484) (lf 8043744303011894837332) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10182981046450943836164) (lf 878301992559493136) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1351829) (lf 7895891089861657165840) (lf 1351829) (lf 1351829)) (node (lf 139103322218653) (lf 8043645199630836695080) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727732084845) (lf 8707610877302113878028) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550627467) (lf 954870333855924252) (lf 12550627467) (lf 12550627467)) (node (lf 1597507) (lf 9150512881256066826256) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 8265096202707324796972) (lf 16040927463) (lf 16040927463)) (node (lf 3260675) (lf 1343524) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13745036271623) (lf 3195205) (lf 1900648) (lf 13745036271623)) (node (lf 1368103) (lf 1080971124630487086) (lf 1368103) (lf 1368103)) (node (lf 6510206993) (lf 8855364980474223640600) (lf 6510206993) (lf 6510206993)) (node (lf 16175194347) (lf 9150666024534118629430) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301985295) (lf 3506545) (lf 5301985295) (lf 5301985295)) (node (lf 1351139264859291684) (lf 1117005970372755534) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1540295949585793046) (lf 8043735265026314502172) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16980549845) (lf 9150593986731289870426) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295474325) (lf 1008895936393117712) (lf 14295474325) (lf 14295474325)) (node (lf 135252212498582) (lf 6420223621556246741008) (lf 135252212498582) (lf 135252212498582)) (node (lf 827427) (lf 9298113868637915480104) (lf 827427) (lf 827427)) (node (lf 17249050861) (lf 115458116829196) (lf 17249050861) (lf 17249050861))) (node (node (lf 88521223348365) (lf 819747502097350696) (lf 88521223348365) (lf 88521223348365)) (node (lf 1876165) (lf 9298275985030361579536) (lf 1876165) (lf 1876165)) (node (lf 13282196226605860044840) (lf 7084369475098456277038) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3408145) (lf 8707908128071660404772) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 286725) (lf 3293461) (lf 97867675353126) (lf 286725)) (node (lf 14832345229) (lf 878307491728326696) (lf 14832345229) (lf 14832345229)) (node (lf 14430101703) (lf 7084252369413516525592) (lf 14430101703) (lf 14430101703)) (node (lf 16712016103) (lf 9150404811357684154414) (lf 16712016103) (lf 16712016103))) (node (node (lf 9739988966106397196292) (lf 3162439) (lf 134155183489116) (lf 9739988966106397196292)) (node (lf 56628540137479) (lf 878304194132918326) (lf 56628540137479) (lf 56628540137479)) (node (lf 184725470445584) (lf 8855392002071987912728) (lf 184725470445584) (lf 184725470445584)) (node (lf 16040943791) (lf 8043735281518988918842) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 3252619) (lf 11745222795) (lf 11745222795)) (node (lf 130303739125925) (lf 981901280086278228) (lf 130303739125925) (lf 130303739125925)) (node (lf 135254360342678) (lf 8265123215508996046876) (lf 135254360342678) (lf 135254360342678)) (node (lf 8121147495) (lf 9298276029010826690656) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910023) (lf 1116999919636250640) (lf 1677910023) (lf 1677910023)) (node (lf 3691323417) (lf 7822176171160722800656) (lf 3691323417) (lf 3691323417)) (node (lf 1925349) (lf 9298122875837170237480) (lf 1925349) (lf 1925349)) (node (lf 16980484317) (lf 90169885884436) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1335443) (lf 3490079) (lf 108863060230186) (lf 1335443)) (node (lf 1318945) (lf 1116999921246863400) (lf 1318945) (lf 1318945)) (node (lf 15570862216) (lf 9150341748868272947224) (lf 15570862216) (lf 15570862216)) (node (lf 7181262891) (lf 9298023799943902789678) (lf 7181262891) (lf 7181262891))) (node (node (lf 11342585993) (lf 3342675) (lf 127556503011396) (lf 11342585993)) (node (lf 57727112241189) (lf 927843788759089210) (lf 57727112241189) (lf 57727112241189)) (node (lf 8929206034056162730178) (lf 7084306414808068325404) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140753663541484) (lf 9150539929242110165056) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 87970662170764) (lf 3383707) (lf 87970662170764) (lf 87970662170764)) (node (lf 96218677297294) (lf 1008926174237950042) (lf 96218677297294) (lf 96218677297294)) (node (lf 1126020867820175514) (lf 8855211866882985787432) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8121147509) (lf 1114120) (lf 8121147509) (lf 8121147509))) (node (node (lf 7896026202252887867526) (lf 927848735823216664) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16845856939) (lf 8855211853688846254096) (lf 16845856939) (lf 16845856939)) (node (lf 7315726437) (lf 8855220876281263800364) (lf 7315726437) (lf 7315726437)) (node (lf 2105473) (lf 134150351650836) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074084997) (lf 3391789) (lf 108863597101106) (lf 11074084997)) (node (lf 12953329817) (lf 1008900885470511148) (lf 12953329817) (lf 12953329817)) (node (lf 13624713357) (lf 8043564126041450856472) (lf 13624713357) (lf 13624713357)) (node (lf 13429788193594314408036) (lf 9150666020136072118318) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 8117513259410799607882) (lf 7453250302387237781643)) (node (lf 127554691580040) (lf 954868685058244672) (lf 127554691580040) (lf 127554691580040)) (node (lf 12544308438262509879364) (lf 8264916049926136627228) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880243) (lf 7896161339924160348238) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013756563) (lf 136352529055779) (lf 12013756563) (lf 12013756563)) (node (lf 16308920467) (lf 1135043456478969976) (lf 16308920467) (lf 16308920467)) (node (lf 123709890977949) (lf 8855256902879259574312) (lf 123709890977949) (lf 123709890977949)) (node (lf 8255135803) (lf 7748299120674179547148) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959660571) (lf 783715955829489692) (lf 3959660571) (lf 3959660571)) (node (lf 16980123821) (lf 7084387473004291375120) (lf 16980123821) (lf 16980123821)) (node (lf 15906676901) (lf 7896071249239915102252) (lf 15906676901) (lf 15906676901)) (node (lf 17249018081) (lf 6567788577942053109796) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 129755660517446) (lf 9597689991)) (node (lf 10773096719422698307588) (lf 954858784151683107) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7449731147) (lf 9150422813661565763608) (lf 7449731147) (lf 7449731147)) (node (lf 15906676909) (lf 8265096208204882935862) (lf 15906676909) (lf 15906676909))) (node (node (lf 11611021453) (lf 3342697) (lf 11611021453) (lf 11611021453)) (node (lf 6862972516324592599178) (lf 954876381639639118) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1098999269653364884) (lf 9150404801462079504412) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664576213) (lf 8265123246295321624660) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10537312403) (lf 864770297789153296) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 9297843639466133225488) (lf 1499191) (lf 1499191)) (node (lf 1843297) (lf 7822347321140702724136) (lf 1843297) (lf 1843297)) (node (lf 14020102025499227619420) (lf 107761535320076) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 15944730714125) (lf 1008913529384468508) (lf 15944730714125) (lf 15944730714125)) (node (lf 1614019) (lf 8855391997673941401616) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 8855401020266358947884) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 107763145932836) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3408153) (lf 1359910) (lf 1106053)) (node (lf 270351) (lf 954870334661230632) (lf 270351) (lf 270351)) (node (lf 14430036103) (lf 9150287705672744402968) (lf 14430036103) (lf 14430036103)) (node (lf 16175145189) (lf 8043618181331607306286) (lf 16175145189) (lf 16175145189))) (node (node (lf 9740061028098951421956) (lf 3162443) (lf 107764085456946) (lf 9740061028098951421956)) (node (lf 100616656707719) (lf 927848737836482614) (lf 100616656707719) (lf 100616656707719)) (node (lf 63228026216531) (lf 8265123213309972791320) (lf 63228026216531) (lf 63228026216531)) (node (lf 8855513644349823500462) (lf 8265123232001670463546) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892968591) (lf 3449251) (lf 13892968591) (lf 13892968591)) (node (lf 11611185293) (lf 1080980469741125716) (lf 11611185293) (lf 11611185293)) (node (lf 51133398278219) (lf 9150593952646429409308) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986667575) (lf 6051198663690790535176) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838659591) (lf 878287699444989976) (lf 5838659591) (lf 5838659591)) (node (lf 8120705065) (lf 8855193839290336739344) (lf 8120705065) (lf 8120705065)) (node (lf 1925351) (lf 9298140890235679752232) (lf 1925351) (lf 1925351)) (node (lf 1056879) (lf 7231871355800711905300) (lf 1056879) (lf 1056879)))) (node (node (node (lf 872488965) (lf 3227941) (lf 127554758180906) (lf 872488965)) (node (lf 6509830173) (lf 819749701120606252) (lf 6509830173) (lf 6509830173)) (node (lf 12175328519691862294538) (lf 6862963498122637312024) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15906726059) (lf 7896161322331974303790) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033271307) (lf 3359063) (lf 8707908145663846449220) (lf 5033271307)) (node (lf 2751766537) (lf 981886984287633466) (lf 2751766537) (lf 2751766537)) (node (lf 8929206034056095482002) (lf 8043537106642709839900) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986913395) (lf 8855401031261475225664) (lf 7986913395) (lf 7986913395))) (node (node (lf 1543675923) (lf 3506559) (lf 1543675923) (lf 1543675923)) (node (lf 1071952929991475342) (lf 1117012565295038554) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 68725987057755) (lf 7822203205952626606120) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956283625) (lf 134149546344456) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1677893641) (lf 963877532842246168) (lf 1677893641) (lf 1677893641)) (node (lf 12953542813) (lf 6862972500923845558288) (lf 12953542813) (lf 12953542813)) (node (lf 7852630117) (lf 7084369473998944649260) (lf 7852630117) (lf 7852630117)) (node (lf 8658067521) (lf 8560172037099036901396) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221601413) (lf 3408175) (lf 134152364916786) (lf 13221601413)) (node (lf 15101075617) (lf 1080958476085649452) (lf 15101075617) (lf 15101075617)) (node (lf 15906611397) (lf 9297942723055982067736) (lf 15906611397) (lf 15906611397)) (node (lf 13429788191944845590572) (lf 9150422830154240180278) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 24740152582149) (lf 3514795) (lf 129756465823826) (lf 24740152582149)) (node (lf 58827026571307) (lf 981891934036115520) (lf 58827026571307) (lf 58827026571307)) (node (lf 12544308438262509764628) (lf 6715398554930970476572) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9224480056519836713138) (lf 9150539936938691559502) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 878287698908119056) (lf 1220629) (lf 1220629)) (node (lf 133603213598867) (lf 6346364587667236257808) (lf 133603213598867) (lf 133603213598867)) (node (lf 16980353243) (lf 8043618178033072422952) (lf 16980353243) (lf 16980353243)) (node (lf 16846315739) (lf 90169349013516) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 837759151358033948) (lf 6107389979) (lf 6107389979)) (node (lf 2072733) (lf 7896071233846752313360) (lf 2072733) (lf 2072733)) (node (lf 9003074085041038983332) (lf 9298023798844391161900) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17248821441) (lf 93469494558756) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 127556905664586) (lf 11208351879)) (node (lf 10773348923200854310916) (lf 963865988708352046) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 131405532684431) (lf 8043645190834743672856) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211023) (lf 8265105215404137693238) (lf 7584211023) (lf 7584211023))) (node (node (lf 6346382602072256233604) (lf 3260781) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913991695749628042) (lf 981897979403911246) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1761367) (lf 8043645193033766928412) (lf 1761367) (lf 1761367)) (node (lf 139104933028053) (lf 8855446078252865290324) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10537345173) (lf 954852740864573456) (lf 10537345173) (lf 10537345173)) (node (lf 30239992635415) (lf 7084252365015470014480) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101296800) (lf 8855364989270316662824) (lf 15101296800) (lf 15101296800)) (node (lf 139105067245805) (lf 120955675049996) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10478164982626875818004) (lf 1116999920441557020) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1613893) (lf 8265123208911926280208) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 9298140892434703007788) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326217) (lf 111061680865316) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 134151559610406) (lf 1597573)) (node (lf 1288047087359016974) (lf 981891932425502760) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 13356277897) (lf 6715371531134182948888) (lf 13356277897) (lf 13356277897)) (node (lf 16712081641) (lf 9297996778346138517550) (lf 16712081641) (lf 16712081641))) (node (node (lf 10268778631) (lf 3342667) (lf 108864805060676) (lf 10268778631)) (node (lf 6715398561535624495238) (lf 1008906383028650038) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 118211795902611) (lf 9298167903037351002136) (lf 118211795902611) (lf 118211795902611)) (node (lf 7584194665) (lf 8265069192104676802624) (lf 7584194665) (lf 7584194665))) (node (node (lf 1140973577) (lf 3219847) (lf 1140973577) (lf 1140973577)) (node (lf 1062944631225090188) (lf 1117009268907638868) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12765696388745191309338) (lf 6715389554328785485864) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16712130743) (lf 90169080578056) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893319) (lf 878296495538143256) (lf 10268893319) (lf 10268893319)) (node (lf 67623924949035) (lf 6715389541134645952528) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990891) (lf 9150666016837537234984) (lf 1990891) (lf 1990891)) (node (lf 1720445434587955310) (lf 97866467393556) (lf 1720445434587955310) (lf 1720445434587955310)))) (node (node (node (lf 1409392645) (lf 3162407) (lf 7453367404769078444074) (lf 1409392645)) (node (lf 4362346513) (lf 878307491996762156) (lf 4362346513) (lf 4362346513)) (node (lf 15772377291) (lf 8264916047727113371672) (lf 15772377291) (lf 15772377291)) (node (lf 16846250155) (lf 9150539919346505515054) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403029131) (lf 3539287) (lf 8117513257211776352326) (lf 10403029131)) (node (lf 92919941079177) (lf 1080966176089964602) (lf 92919941079177) (lf 92919941079177)) (node (lf 51132995624981) (lf 9297915703657241051164) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986896947) (lf 9150566950839874437184) (lf 7986896947) (lf 7986896947))) (node (node (lf 5570224147) (lf 92369916026920) (lf 5570224147) (lf 5570224147)) (node (lf 11289920815357227327522) (lf 1080987066810892384) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 68725718605853) (lf 8855220874082240544808) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905708437736) (lf 129751499767816) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 720660063086346376) (lf 1080971123154092056) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 2072763) (lf 9150368766067990708240) (lf 2072763) (lf 2072763)) (node (lf 7852564517) (lf 9150404810258172526636) (lf 7852564517) (lf 7852564517)) (node (lf 8657969249) (lf 111060607123476) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 7231862348606289805445) (lf 3162419) (lf 1605700) (lf 7231862348606289805445)) (node (lf 319523) (lf 1135014320024813612) (lf 319523) (lf 319523)) (node (lf 129757137682628) (lf 7822239225953552613400) (lf 129757137682628) (lf 129757137682628)) (node (lf 132507057873069) (lf 8265006136212335362102) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9887652997285959254020) (lf 3228003) (lf 134155183489116) (lf 9887652997285959254020)) (node (lf 90068884532266470469812234) (lf 1080969474624847936) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 134704470319301) (lf 8043564128240474112028) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867093) (lf 9298167932724164952142) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182728842672787832836) (lf 783715955024183312) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 2007219) (lf 7084234350616960499728) (lf 2007219) (lf 2007219)) (node (lf 123709890928797) (lf 7600923341861002149928) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846119099) (lf 90169349013516) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 927831143905607708) (lf 14698127515) (lf 14698127515)) (node (lf 175930450911264) (lf 9150449830861283524624) (lf 175930450911264) (lf 175930450911264)) (node (lf 7047274535) (lf 8855364991469339918380) (lf 7047274535) (lf 7047274535)) (node (lf 3195139) (lf 108862657576996) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 127557442535506) (lf 13356032135)) (node (lf 11611185285) (lf 1008901984982138926) (lf 11611185285) (lf 11611185285)) (node (lf 130855776862350) (lf 9298023787849274884120) (lf 130855776862350) (lf 130855776862350)) (node (lf 7449927759) (lf 8855446061760190873654) (lf 7449927759) (lf 7449927759))) (node (node (lf 3154239499) (lf 3408241) (lf 3154239499) (lf 3154239499)) (node (lf 59926403964941) (lf 1080977171206242382) (lf 59926403964941) (lf 59926403964941)) (node (lf 1540295949585891398) (lf 9298023790048298139676) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 16712114389) (lf 9298239993616737894484) (lf 16712114389) (lf 16712114389))) (node (node (lf 14295441557) (lf 963877532305375248) (lf 14295441557) (lf 14295441557)) (node (lf 100617260679318) (lf 8855139796094808195088) (lf 100617260679318) (lf 100617260679318)) (node (lf 843877) (lf 8265096200508301541416) (lf 843877) (lf 843877)) (node (lf 16980599005) (lf 97865930522636) (lf 16980599005) (lf 16980599005))) (node (node (lf 86322065875085) (lf 774711505823563816) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940565910645915652) (lf 9298167898639304491024) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860044900) (lf 9150666019036560490540) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293453) (lf 134151425392676) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 127554489745446) (lf 1597575)) (node (lf 1269911) (lf 1080956280485314600) (lf 1269911) (lf 1269911)) (node (lf 13289160840) (lf 7822176175558769311768) (lf 13289160840) (lf 13289160840)) (node (lf 9150666052579048063144) (lf 8043645202929371578414) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10268778629) (lf 3244369) (lf 115461874925636) (lf 10268778629)) (node (lf 8486322024707295297670) (lf 1135007172595253302) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605361377491) (lf 6346436651858344083484) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303419347177) (lf 7896161332227578953792) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 88520417976457) (lf 3441021) (lf 88520417976457) (lf 88520417976457)) (node (lf 1360147563759845390) (lf 1008923977362178134) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 120410684874907) (lf 7822194198753371848744) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577781943) (lf 97865662087176) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 878304192119652376) (lf 14429642899) (lf 14429642899)) (node (lf 1414197357163397146) (lf 7822194185559232315408) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1990819) (lf 7084333445201925619756) (lf 1990819) (lf 1990819)) (node (lf 2056439) (lf 1212436) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630683653) (lf 3162411) (lf 120957688315946) (lf 4630683653)) (node (lf 10805813393) (lf 954870334929666092) (lf 10805813393) (lf 10805813393)) (node (lf 129206509461643) (lf 6862972505321892069400) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727060930667) (lf 9298140893534214635566) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624270987) (lf 3473755) (lf 129755660517446) (lf 13624270987)) (node (lf 92919873962120) (lf 1135009371618508858) (lf 92919873962120) (lf 92919873962120)) (node (lf 64327672045637) (lf 7600833263271384809500) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846332147) (lf 9298167925027583557696) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013707411) (lf 113260637044803) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 1135030264486920288) (lf 12282388627) (lf 12282388627)) (node (lf 68725718556701) (lf 7084369471799921393704) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615707) (lf 6272559594774731063308) (lf 8389615707) (lf 8389615707))) (node (node (lf 87971199107208) (lf 756694358065217564) (lf 87971199107208) (lf 87971199107208)) (node (lf 1581229) (lf 7822239221555506102288) (lf 1581229) (lf 1581229)) (node (lf 15638241477) (lf 8855274919476792344620) (lf 15638241477) (lf 15638241477)) (node (lf 17249050865) (lf 129752305074196) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4764803079) (lf 3326259) (lf 134153572876356) (lf 4764803079)) (node (lf 1368227) (lf 864786796906020910) (lf 1368227) (lf 1368227)) (node (lf 1062970471896088716) (lf 9297978751853001097240) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980517101) (lf 8043708257722201391158) (lf 16980517101) (lf 16980517101))) (node (node (lf 11610988683) (lf 3178857) (lf 11610988683) (lf 11610988683)) (node (lf 129204227498123) (lf 1116999922857476160) (lf 129204227498123) (lf 129204227498123)) (node (lf 121510330671253) (lf 9297942725255005323292) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724936103172250566740) (lf 8265105231896812109908) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10182981046451145187332) (lf 837759150552727568) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 2007205) (lf 8043465042451602014224) (lf 2007205) (lf 2007205)) (node (lf 16980353237) (lf 8265006128515753967656) (lf 16980353237) (lf 16980353237)) (node (lf 70926889558125) (lf 93467883945996) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698111115) (lf 963877533110681628) (lf 14698111115) (lf 14698111115)) (node (lf 565315) (lf 9298086833846011674640) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 8855392013067104190508) (lf 16577798375) (lf 16577798375)) (node (lf 3285391) (lf 120957285662756) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13745036271621) (lf 3227973) (lf 1933420) (lf 13745036271621)) (node (lf 30239724216359) (lf 1116988376039227438) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583948817) (lf 9150512885654113337368) (lf 7583948817) (lf 7583948817)) (node (lf 16175194343) (lf 8043645209526441345082) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 3539313) (lf 9731956875) (lf 9731956875)) (node (lf 1351139264859291660) (lf 1135020366734786638) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 135804116164807) (lf 8265096193911231774748) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443547861) (lf 9298167939321234718810) (lf 16443547861) (lf 16443547861))) (node (node (lf 14295408773) (lf 1008913528579162128) (lf 14295408773) (lf 14295408773)) (node (lf 1107986125593821334) (lf 6715371526736136437776) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 876647) (lf 8043744278822639026216) (lf 876647) (lf 876647)) (node (lf 17249050845) (lf 120955675049996) (lf 17249050845) (lf 17249050845))) (node (node (lf 10805813389) (lf 878301994170105896) (lf 10805813389) (lf 10805813389)) (node (lf 1613957) (lf 6198808653873847435288) (lf 1613957) (lf 1613957)) (node (lf 13282196226605860028456) (lf 7822239238048180518958) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3457297) (lf 9003074047650059616292) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p40979 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x91409452378db60fdc482c883120948d60988d48a467201c48252318bd6178c399473b80d61cea917c0770bda104a916c10b020e00aa1fbc3df07ed48ae00b858b04f548a62c9801f0535489e38b922583320dea911c7bb0ad115c62aa8570a4431eec29d81531a7e45a490a521fa3fa1a8280cd019097a12e47d650199f723e46262909e89570fb42554f8f9f1e3e4426290189f1f12f425c8f8ea43b14ec8f0521b8206194290cc25d008e47142c2827aa42f09742f19173001e0a7290ac22d2427071c0f7521181fe0892906c7b3240a122c45c88bb124e247446388b1241a15a2907c1c7240a122c45c88bb124e247440a88b103de483610684faa4171ecc29d8d3f045e4826468920783de207643c881ca3c308ec8f05205839e1d1c901c48b0a29480605291ff848a06da8fec67f0cfa168a8fdc19906ed2436487890c9a7f08bc29d856898a7314c69f8c1b070a305a69fc391071634fa629c39307120e3c6294a07a3f6264c1c88a06a3f70e4c1c789a2a3f33a94757848b1d6947de2f1861ea3eb01ac8f9c045015547c62d1861f22c2452a8cbc5cd232d3f067e090ad0976434a8f7c79b0f3e1e226a4c3df007e056c8cc83f689571b342554c5d9a9231728f6c3ed07ce13a28f5c71d081a14228f4c71d0a11479e82f8fa7097641e28f2c249037512ae0a584aaa3c71efc8a591c30b45289e5138adf071a26e28f0c7bb0ad245541eb51df8392122c28951dd87d618e42d151db809a0c4c13d51d98b26007c14e51d784921f042b851d58432087c0db51d3808e01ac0554e5b849215c26a4ce5b071a0e0c6a44e5b9ac60e1c72d4c5d98ba309c1c08c74a3a3050425651cf802e007c05551cda38647128e5c0450302472600d80aaa38f3fc42598fe6a38b01ac14e51c38bd6179c3d2433984b60ce28e0c23d036d46fe1f681410955452e3df914aa37b0fb425551bb8baa017c2fd808b237323943f6c8c50fd946de12281bea13b282c4d3838d158941c6834846520e1426684c8465213946d612f85e3053146ce079831e8fcf176435b83710b060a243f388dca36318e406282eca35f16ac2fd51ad865246ae34586870b450fce1ef83f2a3531f2c2ba51a78f9e0f6a8d2c79f0f321ce28d1c7ab0ecd46860cd85068fc70f8c31387e304b202cc16b4883918a220a8cfc219043e06fa403c8c5100d46761c986daa3370f7c0f483f922864666442880990d620228cbc05504f5465612187992327156c2b951918b1e16443ac50ed8bda43b28c7c7a1080e11c28c6c5bb0bc645828c5c7cf0ae5462633880f3063923de48d891d11ed461e0818126a30b1eb411d83d6a26702b489951838b66189412c80ad223a0b548c0d0fd105545fe0958802a2fb45843de87a4a2f709348ae51798f9e451242bc0b305a904ae48a8856824b04ac10e81249fdb041409141c1838216dc2d990b283833fac2d78fec837b06f410d81c0a2ef052c2574087806a0fd404391758fd621f28b9c5c104f545c601a83f4a2df0fa4038810f08250d3601590f3069a0dea8b6c04d04f545ae436884d924e21328b4c8c922cf247440b5165848e458e0cd81bea2c31d2c3a485a2a2bf092c8aec103025109ee12e827a8537097c14d50ed84be43b28adc7c907b545661f4824b025201c40828412a2af19c413f831ea1f3043c87c515590ea233646788cca2a7012c882802aa2a3066412381bea29f1d1c0e7839ca29b1d548a5c67d0f4945263ab87a4a28f181c3985145849e0f6a8a1c4c5026205728a0c5ad04d944fe152826b227b022489dc82d0fd7245c3f551398d061a9a39dc07708451cde39d879b0e6d44de3df8788a26b23b4417480d915e249c4065133805e046406a51318b0623a448a88d2a23b095401c911ca25f1a5c896c6230c9544ae31282f70c9544a611e81baa24f44641019105023a03ba892c0ef03ee07f41125123874a0892890c3f50c9e447e43f88ed920e23b288cc1ff023e03ba41fd119107d1f7e3ef89030db9447617c826ea2371c840d2837aa233245443d5117836a06cc11243f98b6a00fc26283f8a22b12f4099815ca22716dc13751118e420694283510f845e085c2b4881f124e231a886c15d221720c4402c8f51009223e44789150fe14426396872f0f49441e34086a68d57087410d832d0f460df2328c6830659193605c80ee8af319442bc864c8d4b1a943ce86aa907b15fc2fc4007800e001441e5105827a04ec112510390ae245448050f98d1a11d2004c68d08f1000e004800321f120f635a83388fcf1f9c41e510190762236462888c910f245444747d58faa221a87fc887122a237a7e6c6250c463f3287ec915107d22264448890a1f7066c11250378c4a188c81b48a58fbe2292470c5fb0fb31f64470485b8fbe216a444c7d9111143e6311842c907320e448b88588fc710b43f18842a1ef223c48a88e8912b245c41c47e38fc6225241bc915106d210648388408fff23ec3ff50f5833e068c01550f38342067401550f1832e065401550ef8d4e16ec35450ed80ee0a72875c43108e943a61098741073e1da4873c861124e2462872c0d10235438e7af82f9206143867a78fe305ee3f2a86fc23d033206fa135c25504d53c3e826869720953c2e037807304493c267858f09005e00cc79d4f099e163c3c01c8f089e1700c401b803d1e15) (q (ReplayFast.packedGroup 6 0x4cbe40d8874a5e34bc41fb532d8f96450a995c61b0d024c42994c187030a0ce442d87dc83a307440e9802a91e7076411247f98ff223ca993c7190f491b1e36387a4a64b19ec18e53238bf64c863ec882ca63f20ac35a8828a63b1ebc1eb531b838e1d041cf53198f9615ca98bc62f05d14c563e59192a6271ebc98753118f9a1aa2987c3d70ed24c36481886ea61705b40b0802aa6131efc93e5307859a0e7a982c61b26070fec2135301a45e10c408681090a46126c015455d8f82157297fc1d725494bf6074817b04114bee3ec88eaa5f3186c8cd52f78f82156493a52f5864e0cb434382eca54315643e092a0a5e716e402083f104da4bc641a8884a5df0b7431d52eda1e60df2975c7570a514ba6341861b0d514b9e053915ea5cb1c3c0c884fca5c7198c352470d8e82071c29e87ad045e231c464886122ce240c1cf839d03de07c43b48767226602b431286b50262192c47490fd025620a416a83390e1a19e446b52e1848a04821a7c751069d4b7e0808128869f07641a783a885b30b6419552dd9172205296dc1e10a4d4b668b38820a5af198c96ac61b0d494b4e3b492d1903a248a967c0a702494b3630d9182a597041409452c9839e1d1c1cf52c787f6107a28bc1cf0a2d4b161778316a5870b2c18b52c1843a088c0dc52bf83320df295ec0a524714aee20485a2a57301ac14d52b785d60ea295ac2f520014ace33686a6a563178c14d5289a5120f5a2aec2430aba15ca91bc801103648da957c5590ae548de91b811aa55b075c29352ab8442048a954c1c90a6e4a9e39f8516a54b10c429352a38f0613b2950c24f0ae54a7e11e817104114a7621a80c6a53710c487c529981ca049a874c7410ed243a448c884d0639464e1219192a52f10c494ac1e10eae149a949c40708e54a460a981eea51f101c23b87a30a11204e0d8881311854a36116928b8f720f5a944c80110e94a1e081832a86030f5c180884910e54a163dd83d6a507199437c8788a50307a47d1527fa2d207c293ec65f220d49ee0819270920b071c0f846df920a1b7a93cc74d0a4d49de3c583d691ff21dc47f5275849a15ca939c1c90e7e480a938c683065549be346832aa3cf19ec18f5019a032479a452c8a5110149b639f8514a4d722cc27d5269844606fa933c5690ed2499648188c8a4c70ab47f05261849215d292fc0e5041149761fa88831049496e46b88c6a4b309041ed525780ce01a411252558b76187a929c24707b5494610b88daa4831a0423b5237842607c2907c019015548362da9236a3c716ec8fb51cd81ba00aa8cdc6810d4146362038508a3071a0435451719faa16d47f2514b8f5a451e29e85689e1b3c3479682f71e39450e3319138a2831a0c194513f81920492899c7670b5e1da240bc22f102d449e12f91e2a24b14d490751218096449288cc3df2241444e0259126a1cb097c9204c5d8e1248323f3c2570fcd289e12f91cc810f0f7c0434a07806644fa498c7b30ad124be11590e4925b1d2c8a547e381661f8a495ca07144d24a66298c5c924f097c8c6491d85f2460a48dc3df22e1245e01f919a90af189c42b491585ee44ca487c7cd0d4d241e3e5914491f700f488948cf84aa4502462c0432231230601f914290f31c4c8a3433584b60cd2133c25504cd0b5e12c82d685ab096416a428984ae0a22216c3e3085909b612a826c84d30954134426f84aa09ba19dc25b06750cde12d833687eb0f7c1fa43f187be0fc2202c3e10809207e43c881e90ef21e443b486990f221a242ac87910a9204e43c8812842f233c10b481b919e206a435c8cf118120064678800801b21ac006483590d620d23fcc86b0ff11fbe43587ee90bf21ac42f47e1918a1f82450c8c511411fde46287f691f323ec47c489b91f6226a428c8fb10a1212647d88489157243c45548b3921e22ca481c91d123522ee48e88ba915324744544863923a218a423c91d108d235e49388d68fcb249c3f248b9924e22e2457c927115d2266493889890c3249c43048f591ea240a44fc907113d224e48388928fe7241c3f9489d922e2272414c91510511f4e48a87d28f2f24b43cb492592621e5a46ec9290f2d236e497879691b324ac3cb48d7924a1e5a2c1c8d90b05235646b858291a723542c1482991a6160a413c8dd0b05209646d8582842f209c10b4823904a085a40fc829042d202e41182168fcb207c10b41939016064a006c7e500191f863f0800c8fbb1f7400647db8fb600323ebc7d700191f4e3e9800c885f0f8c217442b87c610aa248c3e50921488e11d9222a4330adc90c52178572485a8e9c2b723a5471612f91c4a3bb09848ee51d187da4742927c24b230d45de366917687f30f7c1fc511d8b664472173c26105cd0bae13082ea85d30984174444187d61102253c3ed094d0a7612f829c8533097c14c429f84be0a7a176c26105d912be1f684ae89530fb4254429784be0a5a1a8c26306a10bbe13082ee88270fa420944ad87da12b2917c68121d5476e1f4922ea3b3171c8ed51b184c246c22d0c5a123b149362a98e5aa497247448d8766a4931a0c354524782524916037829a902f15a4464891d102e071c88781f101e203240904811921e2042921c2cd1f95490614b829d0bce0caa91fc3270216040c05548219042085a0aec15d247b46641fb48b5919e22d291dc1032473) (ReplayFast.packedGroup 6 0x8b4998549182725242a49c5b9008209ba978c5b900824bc2a48c6bb0921523ea2588daa91b16e402083f48c9f189432748ef91ea23baa45c33b104f217c41354898b0e521e2cb8700a90b160419c543f867250fc42e548387ee447c32553ff80ba0a949ff542d808250b2042c05d035e021261ec385072230f2a40c7290db551fe17c826aa8fb239c41a8268a8f709a4a3cd1350c9551be02f946ea8ef1754a3ac6970bf151ce0449471a37217e245bc81f116e4fa2a37c465080951b62ea85f891132224216546b8d8246f2a34c03507ee45d4044542ba85609aa446c88d10491fbe15a8035110a21f43f787d901160e2c8d7483f907e0fd2469c6b511a5519e1c583911b5d5196007827aa8870ba4a2182e6a8c70e0473547818b861e04380546191021ad4a2fc8f50db548d62629234a84f0104a13826ca8bb00f40d782af27fd136e360814109b646f2a13c82d0fb2509aa2bd45704d9516e02f81af0115516605680d4a8af20cc441891aa8ab18e406282eea8a700cc4675451a64217e2a27c62708594c8e2d69323119d51362db826ca89703f410b4b5396a60e145ab54498bda01dc14f5447835e5002a22c6170e61510e2c78019053d1fde4158833105e221c3fb88ed085a035423f864aa87b16e4020943ca8834cbc0f752f1a5e209ba217c0b30c4e10baa1fc88307ed50f6a15826ea87737f41c58c40a8731b04380543782961b341a852c381924b0aa1acec107163962a19c8551249208e4288822a86306bc8dd49019b9a0e0c6db48078d6a04c4a18833910ba04ac403890102b60e4436d5431870a0e0ca18519d8d6a04c4a19833910ba04ac4038901233a056aa19c387071250c60ad92330db5035e05680d68fe71fcc417542f88ea104aa16c26d285720cc44183f4a85302e417354278baa46baa12c0a9037d508e13786db11ea20c2a10c06b052d507e3a088d6a83b098412f8328a837128c28546cb8f9a494a363c6cb0d8d50663a08768a82f0d1c0a686c106c94d86015922d26c1505601e8266a8271f2c93a54118f3a15d2a07c24d2351503610e8474a81718f435354099006056aa03c63d08b550163cd87a30d45500e05f80b508b5500601982af0b6e4ffe045913ba27609b29fec05d006a022c8ba83f2a7f707843ab8524a7f31ef43778734a70f1eb49c353f78f8e1cd29fac0ff020200aa957c2490f824aba9f9c1c727e31d041ce518b849e462a9f7c24d0ae94fb6125915aa7970b3498d515f8496040c8af93caa7d714f40f853e983161c2427d53e788f630ca9f2c53d1af94f8e1578fe0a5cf3f8c1589088a2bf092c081924f01724b9c191826122be042c1ed879b07560efc176859901c64f86879802b067e0dea973c3ab077e4bd28afd2e7249e02e408183ab077e4bd4176858f238a457a8a9c0b904c2454a9efc5370a6a3bca9eec22f039214c493fd27f0ad14e8611793a0a7b73dc417c8fe09bdf4f6c6f7853119994f6e297853d19894f667ee907f05f23db29ebcfdd27ab0ac483e53d3834a142a608c52f182136c60c4818b1b614f460a4814504494f3e9128199279b0d540dd53cb86561e741ed53c98e7e14cc8d153c78486155c2b7533b821a1a0499d53c583ae10dc29353c38f321d443aa90ef0b454f06767847d17d14efe110840308da13e42448522a68b14e48f04ed982e206e276ac2eb0d0a4d125fcc0e502492f765ee8f0317f211f476c4bdd97ba120423f8ed497bb2fd423d8bdca77b1a340878476a7634ec46fb529d83a6042494e52c9859a4b229ddc417082a0b229dcc39f276a0f5a942c23b059a1d1c0e79285276f0e7c9dac86310dd4ece05c93aca76337cc2408ba8a75f029c09453ad8c5e0baa424c671059a0bfc4228849109a21cc18e820f25154eae8b5831ca75308ec94245178e8e145a9d3c2cd05fe2114424884d10e60c743c783d6a74b03447a753a38e8e4da29d0c1c70e8e14c41cf936b03e14aee1fd855f0e9a10c495292830a42115c11084990cb24aec239410b82160a4c196539f82ca05d4015539d808603ba9cdc4930a0d4e6602e8288a72f126c272537d8d1a4df29cac22306fd4e4e31b82eca7231cfc3b4538fa6d607ba9c6c539046a4e1a9c5c1a50a114e260cd8508a70f15a49328766a70b0a3497a50e9859a43a29c1c2cb24dd4e06916832ca6ff0fb41f58522a6fb043c1965369859a46249b4839ea5fb0b348c451cd8ac2087c0cb8195253e4bf48e6537ba1f246c493753798872077c29353778aa615ba9b8c43126e14dd60c8870f24a14dce0ed8224a6e31e643ce936f8a4e088423a53578f361e749ab536da5a207c294bc549252d4dae40d8866a6d3218c42752d3838e1d0496981f0a6cf012c3265365a5a21d9a9b1c04b01dd4d8616d832aa6bf066c8c6535d90c21f941ce818306620dea9adc1c90a294d66110852691a71f64469535585160ca419387a326a94d5e145832d26ab088c1be526f821e49ba421c2d700ba1f8442153538bae17ec9a8c7d910f94c661219318a69f03947f6534d808a495c015534ba4ae02aa9a4d2650ad14d1e1108128a68b18e423a52a58e9a4a92330c6610d4d4d0e2058472a68346d48768424a67f06640dd52db85d60b9c31c92daa67b22cc465533b881611da99cd1b108ad4cde0a981eca66b22ec464533389161442998c3d703e2))) (q (ReplayFast.packedGroup 6 0x168a524ca471492168ab0cc34106f5585e2a18520ac2b0d0491256138e8e073c28a561184c2097caa4560fa1ea1422b06c4952341582e24a8502ac13125488855e7abce389ab03c249235158160eb84acac07075c10456018e8257fe36b8766abfb02a416455fb845e2dbaafcc54f0a4d57de2e28426abeb029409255f383364e6aaf8c4890a5156b628495ad0a0557be05e82eaabdb1cfc0e495eb8ece57a696881eeabcf389436b8e1aabcb4f2c0e3886310410e6e3a0839aa6934d24a0c55e38c1e574aaf0c60f0d49491e95c9246abbf054c0f955dd83ae154429355db90c24f2aaecc3a105d1575e45584caabab008400d8110aba7197435255d1867a446aae7c1a506fd34169a48d04ab9b064427d55cbaab64bd2ae4c79d0f461cc2ae3cdf3071636caae2c48108f62e72ae1c23504622e32ae0d1690ad156fe3d98d96ab7b0eacaddc35106c956e60368472a53308fc94c55b78f5a14e42b455b58a8615b2ad9c2190a4956c624584fa9cfb0e441c18e7cab5f154c2b655ad833e12b2ad5c28b05811fae25585288faf02243f587d6ab5308bc48255a78a4e14840ed91bcab4b1c2427e55a380be5564a3655a181c643caacfc147044956760f081d90959566e0d2837cab330104136542b808250aaacbc21b0a11565610d8574ab2722ec437529f8ac24a7aac8c47b1a491fce01c94590fe609aaac7c1c926da4e42ac6c03300ba44ee89d808883eb0e841b241f383e6082c0fa558b88fe3472ac4c4c525e145be8ed916f064d561e77a8ea5070a39a2ac2c0a51251560e6b083851a8d560606d93e0970b2e3c5c2957f88f62e32abec39318e555ee039829caaf330946b083831a8d559e05b9566aaef125c01555758a9e1e22ab9c1e1075155c603b829aaadf0174aa5555b820e556aab6ce9908fa3aeaab5c5490926138aab4c70b03124942a5dc00f2975559e0fc80eeaacb00d488c47278e4e235aab1cde107223712ab0c385185950fe35a8131287d557e1c583931a2d55762a9918aaab702e4193412184460482aacd1b90111555e12583daaaab017caa555538e52436a92dc74724b5554601080eeaa9f157c3c4554d85164afaaa5c0352a95375e23e8dd6aa9702248bad175123555260818326aa8f040c11f8128aa8b00fc26286b52419550e8d8845aa95f52bc1fa55418bae17e29a8c13129c90f961f29350a8f716cca3d5361a83a4d829e1c7a127850d362ce834ca2270084889552d8e3254b2a40c5a92901529e01c94a6810b0aa404254758b4e51d2a9fc03b07e9509e2d59426a7b74f6c84453eb845e4faa9c6c7ad2719473610d91ccaa2b1774a8a49af845e26baa77c53129dd51fe01c947eaa7b00f413654778b4e51da897c5a7225d3b6611e8ed8a7bf14c49ef52838abe4a0a939c53524e5477e29a91deaa771f341ed550f8342543aa84c0472a11506e38c941aa78b15449e25539845a4c72952c54f254954de1249162a5ff154497f485784b2215aa8fc0472a3d4ece18693b2aa6b041492055338432088409341d583aa0ea2a98c5ab123554be2da83f6aa5b167c2ce90f50056103c284552b886a0424239538b8e424e2aa94c5dd0bbe1e92a91c54d2a45549e15f85c1058d151e2a39318aa4b02e405a832aaa47124ca8e55218d4a114c092551f857a45caa8ec1d70a49546e121856eaa33087c10d8208aa2f18c422055158c5216ec2d155138ac21544256551180e20892a87c28f06f94f8e15a93e2aa1b03f433d846aaa173c9c08c8f6caa130af41e59172aa0f041411249af8a6215a24d6c9ad135e168aa82c22d046e08cc5a555038a763ef2a80c6850b4553fe2a1843126e215cc10c821d0a4e1e8423a5331845e1eec99854fd8d861c02a7dc0b905d953e63ce87a10f1153de3de8730a9eb1f2492954f3849a049a9a7c23f269d53c637b8736a9df0724a7554ed845e07baa75c22f03e153a61168904a9cf0e141c18c94a86316a4394919d2861539635a8338a9c7080c05c830926c5538636084aea21b00f4886826ca94f0be4a534cfd99fa33faa6fc7b327b946067668eef08fa2f9a47dc25511f6460442b545b8062516aa6ec20326c5535615894d4a9b70fec27454d986560a7aa29c2b328a5535e05c82eaa9ab16b4a1654d3a93a10729a8c1390d76522a8d7d351235d281e02e8a06a9a31194a6354cf8c5e0bb2a66ceeb1de214c468154cb8c5e19aaa48c50f29215326395890d11b1531e03285db080953163ed88932941530e2d883f08fbf1f7c44054c18b2e12ba88cc5b1223152fe0628639088152f63c28564a9770064077523382b648cc36e54b986f60df41a08c8f8522168a605cc0b2972323c29e8c90a97314c429b8c96a96f16d46a4532581fa4c929d5c0fd0cf64eaaa5ad30d0ecd45de1f69176a96708142b24d058f5a1db267ecd050a5e33f2987c7af0e7e4c3aa41c5b12905304612f825d0581302e6058c11181952c63e28738a2ff04c435a815b22fe0ceaa57d3510bf14aae10c92aaa95b1f1c93a47f7815e188c3fb47f5900a1fd2a55c74d0a4152a6175858f0535529e2d39477264209aaa52c31707660bba06ac0af01a9528e0eb8528a94302bc311842ca8df1754a37549f8baa17ea9e9c72127a55276209806d084d229645283f6a93716dc35a826d06725266095882aa92f4c743f2886ca92b) (q (ReplayFast.packedGroup 6 0x5c46b969710ae5f3c6c1518f16ae5b3c9c80782a51fb95a7e159913aaa0f59449a381292a0e040cb4f572b8df65caa893c7a10f4648a4893572b8dd247f2ac1d5831b2d5ca68f08d60ad671bc4a7b468f814e1a3c092568f870a3152a1ac633076e0ba29c2c05d2e491a3e053879d01c6036c34782a102261e843d1943504be4e143c4968f0df61ba4b7b96af23565a6c02c8f2720fe5c947ee5385879a036ca1a825f01c611449a39651084e0ae430a96f7083e01dcb59878502064e12b4ac3232d2950d634794352d1e0afaa1ac68f0542044c2288f2720fe403ca1a9056ae4f1e743d19702ae4b16cc89d4f8b835e3e2a89dc03322755c8e87881beada3098cb68500b80be017480556cf8d9a5b3a789c03d1e255c862d9826cae3f16c40e0571d8f421e74aa7c6fd2a9d511e793906121023f747cf805f288d23ee17a88faae3709d4b53c6fb0b9d409e7eb82f5204d303660696a6ad1f1e843ce968e92032404618571990c24b22b8bc84d26495c560e39494add30974139802aad630e2c72855619202558461d4c05980a5ba2432c86510a24c92b53d6b12d4d12a69e884a8980b0e4460256e5859a4c92a73d4e72dca0e4462c564da0c241f482b94271fb94bd60e4853129d91a3e34781032c22199433480a7024a4d1cb28845301b6038c21396f723561ba41db92f5051a0ae49c2c7a10f4646ac01593850d9e55be0a094168d1f197c053964d024a114cab7965f0d1e5454213556f814e049422684530f4618a432f964d0cca5944a5c82a102260414239840b2d365c5412e95010dd2403c82b8f27210216d4ab757158f4618a432f964d0cca029cb2894b9024a1134082847308165a6c22982a102265c42b89c6fd09c55c467ee900f20ae3c9c2dc956e8fe73db483e8fdd205616b43f94e6f8e1239bab87d05728563f72b86ce770706324ab85d07d0e524202b84c13f03015c1e12f825d058948269048568aa07054ca81570584524cda8aad15527515c0e378873491ff1ee434d88ff25155c06b5d86ceab43036cad054b9ac8252e2647d641034a566cb0c8c8e8fe70bcc3f956ff88061224b7d56fd85e63fcab7dc70909ed5be61f483e708455bde1f483e7083d3036b588233045a3032b7ac0e708b55bce0a584e8ade31cfc0e485370a295bbe0e181eaaddb1e84b75c1d902860ea2af4d5e90ed15ba66738383181d5b9e07394f2adcb539c73c4e4f98ce0e0c72755f1838657c2b71c21f0446031c87856ad8c660bbcb5680bd0449152e2a58788adc31b5c29c9386adbf198cb5256dd80ca0a22948c53f2521451e3d49146adb71c24928567bacf64c6a8f5d1eb0b455b6631e92d2adaf08cc1148b6eadab0e4462156d38a5e33bab51c0a92d455b460a1802aad9f052c25656cd82de4702addc3b32b75565eacb8574a85716e4a154b53ad9a2d4c1c8838b17755b365eb8b6507062f12632c73f0e823192b65c55308ad5b2610c8572ad8f114c20f4bc18e122f02b62c549095e13a2b61c14109c55b0603b8424ad7f102c03c56bd84360df2602cc07070a3012628cc61070a31427a4cf8b00723d229a4c53d2691050e0a1959ead5b0304b56468f8b2a166c347564d87d25932b5dc14103015ae62f28412ac9b0facb2696b7820a11cab5ac7b30f6a3aeaa4dc033293550d62d8956e98b7316c1c28c729cfb39f4a1a513d806644f413355558b625552b59c3e90f460afcb5780772d355ac611d822f046a301ab57d50f27c15ab631982ee8243086c090569f8b0a5a7ab55ccf70a623ae2b54d50f0699583ea33960eaca3086cb28501d8bae4072b53cc71045233c2b43c6c32d0d5a96130825d062d5a8e13882c8ad43039c092569f8b0e1a3a737c70b1cdd5a762d8954aac9b164cb26569b8f421e74b485699816e02d41125697809e03bab4ac63305d55a4e0608224ad23470c14f41b7a1e206dc015526b91961224935568f86be1e22b46c35307515a2e5718acb15922a943d486d70e1258e2b44d6410b455a1eb1084e8aaef0fb4abb5685853e0b02b41c02103014d1e10c9346ad0309841318acd2ae62a8ab3fc5490a4159f6b208a88acaf086cb2b567ba1ce5062b1ec48b2c79496e92d89aea75f04149d7567988960492887c5310392443ab3bc3ed27f62cd2b3ac21b06f5570629e95c127d559ce31982e8ace322d443a566f809a19329c2c59f0b3a0d1c1a293850055589e2a69626a417054c905468b8d0e1a2c3d183ed2c4246ac12f837eacdb0494b35c453084d59a61a09658accf02a4b29566588a61a920dbc163036d598e12f825d057d598622a86a4acbf16442cb868eacbb086c283565ba2da09ec0238124acb30dec1bc81a10535595e1118126892b125428355eb8a7e57aab2ac6f70e69594e0bb81bcaca3088c094564f8dee4fdab26c5990d1d0f9612d83e4ac970fec27656498112591e3f6885cac8b18a43355643814e0b1ab20c25f04c60de2b1fc63329ad58f69f484cb115222c2b1dc40307de108ab1cd41f0e8258de48c8766ac6b49cc39f963391762372b18c5dd0c3d58be05382c8aa031a24a80562d8f3a1e8c30e8730ac571b949fb5629849e456ab13c4992a395896145834106f1588e2278426a8cf0fb41f485029203519c480562184c60fb436685a2ac3f0a2c355561d8c3a1ce24cbc995132e168ab0dca5114a6) (ReplayFast.packedGroup 6 0x9242b757ad8f3a11dabd5cf0b053d4e4e1d39392a84716dca11538f838e4e3c98d41078032041c14e8650af531b2436287a4af4f178c14e50e7a1ce0e7abd2c7a90e824c6c873876690ff227c43f57a38d7e1af43d257a1845603440f8579f8e7e14cc3b1579d8c2e1a82bcdc7c52271479e07e91e6af3319ec13f91b2901b203427d57978e261c442d157958c364c42bc9c7c924b1469e12691a68aab15542b647318e2a1cc2bc8c7152f1f101c8c6822308ed5e3630b94b0911f035444794a0af171a04bc4c7cb0d5156960c595a4af0f181cbc355ad8e9a1d243cf94f70dde1bb4ad6840d22c15e1e3089160af0b1ef43c4408f880e4ef2046c7150a110006047800101195e0e3e3856caf030ac41558fc4aeff18b4220577d8bd21e92bbdc1191ee9074e0b68161245a08940e9930aaef35074015922d00d60cb2bbbc25f065d538627694e109c9442e11b83d682af00f4136910b02ad5dd62ce9774a51308dc944811aaeeb167ca0b802aa90f170ca43866aaee70fac1f385990b1619ac22b57718d82129abb7d73120ad5d562ad951a9f435d5482c9087098a3e82bb6c5850b1e19aabb5c5330dae3f0283ad05920ea12ec7d0576984560344ac757678c5619aabb1c7a10f321a8aba0c6030c1e4582b93c7990f3e1cc2b8fc7a10f321a9a9dcc14f2429083e16687b90ce25c7c18e820f04264ee2b8fc84f109a218c436839f04164a2ab8ec24902bf1f1c2ba41598c321f14354400582be00140ac56d7843e088c0635281a5023dc262cc38d07023162b5ac7b70f5a3b0ab13c2f3205d02160188084ac4b16c4a9f4c5d8a5a31727fec5b91ff9586631e971eac2b08c4b6b44958e321252b06c7b12d69582e38d9618ab371c6cb1255818e32582a2b8c2490ae151fe2d9947eaae31f1c9f7548b8e365852a1ac74f2c4d506e38c960ca78b1c84acd53298bda55c2980c19f28354b9e3a993c4a3e3096ca45518783124ca2870d37f26011a3e0bb84ec8d171e0c1b245a5879a16922f3c38d071e32222eec2b11ead16963d185a52e4e1a3c1e180a5125256042ee91970836179c049965706fa5ce4a1a83191ee65d1497397411fb917761e685a52e4e1a3c1e180a51252024c3d195810bba0d4c1bc837b0436461a2eec7a30b4a5c9c34783c3014a24a4b20892b0bce024c34585dd23e21694b93868f0786029449480930bce24acac0809b0f4659049f083b70df60f3c010971d08b606048d890e08d171e8cb5397632b36446c88881a52e720d0434555818786169405297270d1e024c04d892b0f4624a4b209580a3e358c48f886832cd15d8e3d19641083a5a9c2f2949d0d1a59a4a805689a23e0fc2889c647113a23aa2f3c6690cbe1a3c2d297270786179c37d86e92c62444c31480a50f465a242299762ad131e8c20e83e90bca5a2449451138b4a5c9c04980a507861a3c12f9739125646aa2f3c68f0bce177492a45e7a2261a3c2d280a507861e8c2f39763acae23ea2f3c665222618a42d2868f0f421e743d1825f144e179cb2b837b2c320d542d183e70eb65c2cbb14fc985560ac47e451138b4a047c08e868f21c6026c04980a507861e8c22980db083a0fa4b688365222600acb208928a1c7011cbab50e1a0ae3f74b98973525e13dce870973f21c60bcc7b9576596422cb42458b12aec742047cf86df20ad5d86203938aaebf3f7483e82a7201d5d760359738aeb7087c292542d8b7250b2ac8d5911a4d461e8c397388dbf16d401f84c50dbd5d667b882a71eb55d5e2e3827aaeab5d547d384bf1f315d5626184c120bd5d4e1c78c94aea30e146a1574f8392071c6a7573dae7a0e041c78e78ae9b179c14c574b9cae0e1c63857499a3634a4ba3c3851a2d5d1668d8c13072234a2a1ac32328695d06815891d1ed95cfe87082f521c55646ac88d1cae7b3af41c48e56ae23357c6a283851b255be61588fdca89f02cca2745a58b4a049236fc6df07e9449e6ef8ddd08f637422d2c0e72df2169434787a307861a9430b912707ce5c44b95964106c25cfab88d6f92e8a449ab81c38f071236baaf0c2af1e35449e89385a52df21a3caf09710a24f1a3c2d296f92bc2594435286830f46449cb0c91b4adf3197c2d2c0e72df20f9c2d2868f0f460f0cb8186e90de20d5c1b0973d2e815c0eb7c97032e8b1e843ce84510f115d0e2db908cae830de4b9fc1bd12515be62d296f90d1e5c468b681132e215be6347973f0dd21bc41ab96312df25cf2b9fc5e70d1e1e743d184270e6a187ab9ec7a304be179c8d5965905313ff62d885ab1ff95cee2d685b30b7242bab9cc5e705355cde84684c51f495c0e2d2868f0f3a1e8c22984270bba5c0c30f558d854e4c8a8b8d1710b6e16e482f45a5879a1692a83c2a52b1916961fe85a4a4c71a5c79645a58f461e7437d85a50b821ccc1a9835d07861a3cb28920106f624a22d2c41f0b0a1a3c08985a52ae25c4247dc37d125116963329507048a59442c383b729f61e743d086fb0f120f3c2c287a306321a348b7844b0a0e498c2d28f2d1e2e3cbc7928f1d11f63c422d2cfdd0066161c1db94fb0b4a415c1fa8885106a09bcb9ad02b05ea41fab98d081098a3e7a931c04b09aa5aea159c2b31e565cc478b42b38566498c7e242b385660a9480957339e560ac478b4f91897a3e42b98c2b3054e3c6a9c2c2a52709)))) (q (q (ReplayFast.packedGroup 6 0x1bd439b58bfaf5212b2c5ec3bf04f562ee2a78440b173030c22047598a361d62314c6290c561e92c5bc6670cb6168a479c32111e6533a9e7d3cf048e1e6c1ed58b5a356168c317832aaa0736446bc8c252a0632cac59c7990d9d03660e8823f044a049c06c90f2b16314642b258af8c5218bc94358ad8dea173ac55d0f93069375e5d38dd71be162a69bd9834b14f35bc23e8d90b14b052c888573b8ade15b410e879d0655554e2a984e49ffb1f1c8c94feb8d8212b27f4c7a30f3a1ce221fc109087d1bb6b9d8ffd1fd6169c7f446e18dc21bb42d150d9aaa64362c51c163037562863e49846b13f10cc31d41d3847a074c0dd4f83892e13a27becf7d09723e0ac4ec5e90e2a104ac4dc3630e6d62662af84ecb12f1c5c1bf56098f8a605a05ec62f017948d62da9234881b0fa420696090b45506e1f4840d2836168ac4ac04704e202aa251c3e9081a067c2515893856e09eac48c6b50675128e28384a30b45623e3df86a8ad8b5b14276588d8d822272c45cb83070a2dfa635c24f18d562263cd87a30d5102f6a6782e9017a0cb221fc43f08e9621ea929778861b18bc186866ab10b4ca4876926f2236476a0aec03f0982057263ec47d18f94f3e12393ceb1071f349245881a1da0cbac3fd5712e3a02aac3ec6812d7161ee081832cb0f30414be758778c5e0c34a7d58758f8a185c92448f791ee1a6ac39c1992af5609635a9824a47b48f400255cf8e42573a8d7d1af2a6161c620397ccb0df42347ba82f7206561b63aa83a8b06b60d48ed45cb8b9609eac35c29d236a01bc195542584920664a1258698e2e4afac33c33d244d619629b958eace70b9c0849672a58b004402180472589618e179943c850f04ac12b86b5026220a43e9828729c961663df865f30b161860819298b0bf03249f5585d8d8e0d42c2dc7cb0cc61a9aa79c10329e61f2ca0984550d4d5b9e08196e6b0b3186c35158578b8e0b22c25c105251e101c090841f2ff7111cb5b57b99cfa32629dbcac514160e3c57e527d808a5ee2454c189103d133e2b484cf115223228c1c7af039214dca4a5145a51a071c9db424fa4fa612c5ad824f190a451464389a919121f2423e918318f1578e423884ea4fb451464389a90c2e3222127c24f1352456c6445145b0962d6c4d48c890f9212048a28c849907120464249a9b0962d6c1e08c09077e30d4068822b135226ac93e8c8b0f52615c64387cd22f2321429e847d18f21a0488395e30d5218f432a860325a65da42d18c6319061d44bd497fab0af612c5ad83c11812190c240847f190a31e4a7f98572ed2320a93ed84b16b649f4643848130b149f63e1985b24fa31e2c2dd84b16b611f4c2cd2a11909615e295918ab0ab5db492a5851880e5adac25d84b30a20efc61a5853814e5a82c28d84f190e190c1e08c090f56457caab8c450f9e19c464283ab0a7a43a4631584f8f9a555ac26c2e72d2702f4b49584b8786322ac24c6f10e6d611e38b8738b08b122c9f457b782725edaa4cc13929325eda309c5ad04d1182630486130b45610e22c977f08c15586b8c886c9203558448058418c864c3ac1fd4670a0e08940a093f4a1bb16c42d585b521b955f61c7957cb07b32641c68ec0b077163c2c3861ea16b42d484b58398b26162c30f58378b2a163430f577784c25ddac1ad11121d960ce9c59329278960c630c94b0ab3f0674acf982f8e2e0deac16c33f06ed60ae05481bcb05316cca3c947eaac30f54ab050cf9f7e42a425d90ceb04f08cc11b8b60afc71bc4bf158258bae0da415585fb11be20dc095828900160ce28b9c05122e5608e1839756a183096405687d28feb1fd40ad4d058f5a341285ad0c1097242d2c10c53d045e4e1ac0fc53324094d6e29a935ab03b086c1ed478d8f1a1e2c24584fb0a2a606e45d88b0b0331bcc37185a2b02f47f4354581586c206ea93fc22f24fd604e1ab911aafcb602c2e4856f0ada08643e397e530231b0426b8700b01f053cc06c19b23c9602e3e085450ad960263e395b4afcb14943cc856ca96b52d4a9c41df83be5f92bdfc0432f7d601e38a87c90e716016bfc8764b00721dc1eb536da6da1d9ac00c5532f5d5ffe2a997fd849a15babfdc4312fed5fe698683d6afef11c4bf08474afeb10c42039358afe710249ac57f18862115a8c6c71523195fbe10e8574ae1b5c3475d57ed8b1a167c38053658a7e4d9494857eb8b7a1c02befc4072fbd5f5e1f597d6913b0fac2e1889caf1f1e743cd978eafd3101c9af87a308e15f9e2048689086211c2bf2c1db00555f8e3de8734acff10dcb3f57e1844211b429457df8a0a140c11187a308ed59760af87152cb95f763e085590ad915563e08554afb710243448476afb30114b5d57d78866168abeac47108e61e8c111850aa6b311c423987a126b14bae0f092eaafa7153c29057d18e9e1d4c2d157cf8d0211d2be6c10508ed5f2e00a802703015a0e0089682af93177c38c85a2913f0134077489d8c5a168a445c89f1115224644e8890af8f1f1435057c580360602be1c06d08395f0626a91d0af7f02ec01557bd816a02ec23a57bb856254f2bdcc141005547ae1f383fd23d50b5e3e5856c816343f405882d703961f4abdbc6bb06711fbe2eb805d10f61fbc41b9398af6b1f1c72d5673ace6515423a53af84964ebabd9c7170f495ec63418158af5f) (q (ReplayFast.packedGroup 6 0x3e46278855915c52a961de8aa495bf3e444b44a8b92d213c45718a8b0ab23e445694a8b89e22b8c40fc65f103d13c656f863d15162b4c1f383eb1f2213c44b44f91890211f456d94df158913c622d84f11f1f03944ea4adf9f223e3c56d8a8b15a61eb427889d52dce0f9c1f483eb29be2b1423e896901ca116429587691232235cc7c8adf2177185c20e4f8f95162b4c7c783e907d611ecac74f8f890225a2545c4f113aa1d6c51bc3e707d6156cc6b8458903f0f9c1f5845689e35b9c51d8a6107ce0fac7c78adf31f21ea47c898e311ae237448c8863279628dc278822b12d2039cb7a84590c7a14ac3b444f1b1c63e3c56f87a92dce3e44c7c946715a6237443193f3066224940e396c907d60fb440f92e91596062c0c889a3151613c456785430a421e7c91244f19f1e2b7cc7c87a92dce3e44a338ad3124a638c0e396c9103e4ba456588db10d60e543ad83e90a6e1454b4584f10aa642eac71d8e30452268cc7398eb1595639ec7182271f1e2b7c3d48f9131f20fb41f58aa525d62b3ca338ad32c6a4ddc56458e3adce0fb41f58aa525d62b3c0e48f8f15be1ea4c7c8f91124a519c56996c9103e4ba4565818b2c6a268cc008ac8a5d3060c9745831951606244d156e787d60fb43a098e2a8cf3e447c78adf0f5263e41f583ed045e14f42b488c7119a236ca0f98e29f2328ec53083e907d619b433d847115893e3eb648f9115a61eb429e8f8f159e1cfc0e49467159608bc51d8a610ad2443c463818b032222e44d18a8b0a2a1c5c95f84f32452235cc18867115b55b2651d8a6107d20fac07980fd12d2563eb5b8ac49f1f3e3c1f383ed0a92642a7c7cf9115a614f411787ad1476007c1f3859307d60fb4564958f25d62a940e387410ad24e1c46388c910c2459c9f9929129da0cc44d1814f244e0a7c54583691f1d563e5648f9115a62b3c99a946715954cd629e822f0f5a49cc99a85689f23563c56d946715965b9c56496c9159e3e44ab88968ad931f1c2a196c926fd5b9e2a9990c9f2314dc39f81c904563e44939558f947629841f383e907d60fb4a6f971d158a268c07e82292ae225a4c76852b0a8663bc2a98acf08b62b240e480c902a607b440a88b90fca49cc0c498f0a9bf0fa41f598da947728ec8af94df15b66384562958f2dce11ec569558fb24228ecc73915f07a6648451d98e722be2b8ca6f8adb0f566384562866f13aa162c2cc83e707d60fb49758acf03921cfc29b83b3146e19ac32193911242246440d845b019253acac78ad30452235c4d198f92e3a2b7ac7bc63d31ed537ec738a3b3242457c4ea94f315a608bc93d82cb15c60fac1f6987515be451c463886129be4c6c56792eb1549537e11791471192240c29e87ad07ce0faca6f80c931f553ce34194f2b2036404c8289f2b24328ecc9087c32aad6486c928ad332426384562990f8cbe643ac94c0a70841649697b8a3ab24328ec97b83e707d66484564855f08ad6486c9180c915a6639c4ea853b045e638456283e707d6115c2a78acf29de459c464893115be61d4c87c47b15b5639ec308a3aa2870f9c1f580e50ac6117a51dd8e71476450ab6cc0ef1ee5450e8a198e122f20f044ec847d13cd28eec73990f32420efc51d52e987d20fb42824a3ba2864ba42ce858b0b32164cb6c98e108fa28eab6cd17914914ba60f28025002e03bc8a198e107d20fac068917925d25b6457a8f6b08ca3da2b6cd22b01a20794012801701de08ac295859908fa2c043d683ab05da2aa4b6c8f72a5d364943e692e8b24f26cc975899eb24b0794012801701de162c2cc866b32470f9c1f5845ab2430f0cc735337a5b24cdac8fc3e907da06240c5991d953264669e98b1ea287450c8bc897ea28764644c191433232260c3e680250b320eac1769271323708741ed5919b1c211ec4b659178c865062c8ac94f31b225eac87d8e70782643ac89d91316761edc5a059138f621ecc59c591187ce0fb40be84e4b21f639c0128017319e0efc0775905b20a2cfac86c3e707da642e37b84e2a2871f348a1590988fa120457c5907939a4f4c4ef59058a622cd2c81c3eb07da52aac80d9010a6e14f4594590193ce14bc4f158ffb1fe14fc29e8b0ab1ff277429c89e6b1fb19a422b58fba80e4e427c8c3e707da230c45c881d123207bc7c891a2b1f30fa41f6870b0e1263c654593d31595639ec73896931c22b14c78847d15a563de064845aaf3b1f14bce58f58abe2b22c79c0ef08b563c64b487cb31da44e4c77c55915c6150c567873f262a27540e48553159214ac01483e7002e18f43318455146e5da406897a10f52205440d8adf11722484b8e85150ed6060425e84b91e8963b698a802507ce005c1f5845708b2198c07758eb87d20fb4c74c19b0a09639ec708ac515b611fc4b454678e2a519abe9c3eb07da1d34be958e58aa26362c70c68d31c1638e552873f25d62b3ac70c3e907d6043c23c58df87ce0fb4852d0cd214a12e486b58dd81da117ac6dc68108e163660eb937eb1af4c540769772b1ab0fa41f6818903166332004c10f0011634e31e8456b1a30cf4c1758cf87ce0fac22c58cd95264f4c581521f8b0a1644300921eac6f1cfc93987a90dae22e4b1b58cba1da4df2b01c23d2c0563261c9838f18ed544ea898208b18f150cbd758c5833606eac61c5c3316921fe43f8484b183) (ReplayFast.packedGroup 6 0x23c444a82f12dce19acc1c80ef27b113ae1f583ed324d07b64d981ed138a29848f693b9147613c429e87ad045e15a4463886109d629d41d58ab127960efc52144eb8a7a1eb411785691192459c1f383ed0a9213ac9bf814f038607ba9dcc53d0f5a08bc2b488c922ce0f9c1f583ed07222cc49758549157a4ee427551eda80e053c8f658cf87d20fb454793d315d9501e29e87ad045e15a4464916725e926ce0f689c50a7a1eb411785691192459c53098cf280e26cac67c3e707d60fb49758549133e13ac0e396ef829e07baa03c73f1f5a032429e87ad045e15a4464890307ce0faca0387689f5b1eb49ee49c594c20f9c1f689c51f5a263a4e2ca6107ce0fb44e28fad13dd27160f68a610b1600942cc8391072628ec27883c113925bbc4a795570f9a27ac1d583bf13a20bbc4e2866b059a190c81856ef93922704012859907560efc4e882ef138a0b3424089eb20661ca430d902e9f5b05f42b084ea83db07b4acc83eb07da3eb40e481c7166a4bac5604fad937a08d45a487b303da14ac2b488c7137a2b145a482351f5a2a0cb3bc39114753eb63f280f301fa642a0f6c9bd169229841f383ed09d6053c0be89f31f5a23248b381ed319d2b161f483ed0316062456241ed93e65bbc11a80c92cee07b2b77c1c303924dfc59a5677819227cc2b399012dde4dfa7d6c7b3046a0f9c1f483eb07da26bc59a967726fe14849ac81c3043e1e7c39e8b0108ae1164285847d08f661dc592898b168a062c384927b291e2a0a4ead4df13a929867d68b49137a162c012859911e20bc41c88a3b09e20bacc908a610cd563be3858ac49f5b3eb4c8a98ef07da053c1f384e494e30fa41f68a5b27a629c2c83c3e907da1c243859906a91f19eca4758ef8da214ac8f0852b09e21524c8683ab31dd6486478889509216456368856131b264542978b3113660e44c875915b22a488cc875915b1b21eb44648903322a643c1c88fef16616456c6c89b30e7e1d9a7d6cfa91f59643e1e084f09f53138421783571f516436c109387046a263a7d6c3611f590f261e484f0b217262c56f8b00b20b0f9c1f584572ee60c5422c59038c320b12a48c3e707d25242c7ec7bb0f5e2cfab73d6072dcd60e61f383e9083a107c0539838b1f7279ca748ab4b1f3087c0dd58f58622116ac78c10508f163be3a0873f1561639e0c887e4b1c70bac7b958318cde19c4b9fcaf531c229e2b73c3e707d2503c20f841d0c36473aaccc5610abe27caac7c55b13dd524620e841f015260e2a33d26103015106a6f8b44a76f510488550bb87ce0fa485d53b590ea54e28e3c67115f13fce38b87349fe308b40e481ee9fdf1cfc3d787669f9f4ed49f948a7a2f213c2451c0d1292916864528fdc89235cd47ee442f8b421c942ce858b085e12443c285610e01124644a8fdd0b421c94217852b11e20bc42ce858b004a16642488701114619ac22a855329be22941758a3b07d20fac830906b23c2119457a48a5a0560bcc7b648a3912a23c49ec852b11e20bc4b7b80250b320fa41f5939d2d6e154cb9a906120d60bac2328af523c228ea248c785085f431444a88f105e200942cc83e707d60fb44528fef1fe23fcc09c86bb0a1e471c24888a71146217c449833b085e0e541768fce914b22941f6907b096641ca452d07b2b1e0fb483980410b7222927bed57115313dee7be8f7a9f6f22541f3803f007a3f9a7d6c3e707d60fb47d684e51f6e3ee47de850f0966519a452c8a52921168644a85a1276e509e7ee82a3201d24ae8fd968b12554ede2d082a10662007c2c983e907d60a7491498e114760f541c6906b20c211944d39227276d168686288952dee0fa41f68fdd20e641842dc94272b3241f4415812b2f6e0d9c1b4900f05761682b45c71706f121661b488592f6d2256b7b88f105e2547c8ba485990b222545654a3f806e201a478d6e72d1623c41ae88f1159247b41888a3eadcf0d7c478568bad160324c9156dd8b6a16bc854568b91e25a2c7b6830f24555b2625d9072ad1723c4b7b82bd22e9563e1f5906aa8cf0fac1f68b0732064dfcc6c8521163608643cc857331fd4cde3d6910e91e34314a1e8fdc800716c4311864b11d223c4443888300060fd28bac3e707d21072862c3e720ad3e3e3d695c095c716949434adb8b62246a569c3e707d60fb484d84b92189022e8ba808a959f1e7c3cc87349597176cb6e4ac987ce0fb480c4ac595424f4c5924aa58ac6115a545c52b0a7a14bcc8a4a61a9be1f34aab83c31316275623e8b00934718f4b9f496985ee1c32278ca8b15a625a42788ae3147629841f383eb15be2b1407e8aa5159e4ba44ea822f321e3e3c22b845b1596157c06498eb15b62b2499b89a2a5d35f4c01283e70ac60394c214f8f959e519c46392e8959f13c4571802512d22b7cbe98acf15162b4c1f3852b0a623e3cc2152e995162b4c97489a3031625a456f8aa509e22b8cbe98acf158a0f9c1f5990f0ad2115c3c698f4a8cf25a456f8aa51476298456280fd25d21f940c589a2954b13c457197d3159e07240e78aa513a94ba64b48f91814a5bda56fc3e907d65ada56dc3e907da4f4cc759830951725a427892f715c525a62788ae3004a0f9c00b83eb25d225a454598fd01dd2a2e56f8ad309e21574571496995162b6c4b48f9109022b4a974c4f115c62b7c5698559319d))) (q (ReplayFast.packedGroup 6 0x537c5368973162608ac0798671154a2494b1c881d10aa21a436a81f12426462418f93f3015a00dc09782d3050e502253ec9df12d2207c3d48741038e001411498d514fa29b4a478ae9154a2b7c0798972954b0fa41f584710cda494253ed677103d27aeb3b8a6c93bf07942ce858b000a251c380802907ce005c1f689df030240624efc0050b3a162c4a38701103e277c1f386d70f521d043b3891910c24fcc1988921103660840f2839507d60d944f583d529d20f4c06498f493d707942c580250b320f9c00b83eb147613c41df86cb0cd627ac3e7955731e527ae2ce858b0b32164c53c93cb1491277e002859d0b16251c3808741103e1ea436b97a50ece248440d814f03e60d7447882f31fed251ebe98946937358cc902498387ce0fac33498dc92d3207c00283e907da26e24a3c9470abb0f9c1f5855908b2157422b4947903e251c4b48b290f660f9c1f5865f29be2bc423e897b08b6450c22b80c913c614ac0e3927e92d3251c40f89692152197c3a387bf072a0f9c1f5845708b614ac2b180c91a0a1ed4c7d88152566235a4b4c65f103e00141f383eb0f6625a44c189dd08b6263e06493dc9307197c1f383eb154925a632f83e707d62a94296881f18ba1ecca6f874707d20fb44b4990713b2277c9e989cd070a28ec4e4867b11ae231c498823531d6263a4b4c969243a28ea4b4c65f072a00942cc82ef3241251e40f800507d20fac1f69913128e2c4c59c8b2d18ba2c849e98a9d12d20e1451d8a7d0cf65f5457c496987d20fb462e8b2127a62a7438587470a5a0fac92d88d713d6231c49882392faa4ba44c14947928e2ca423d8af115be12044bd4947b226207c00283e907da1d1c4a390a9161660c446d879710d621444b48b1715324f4c58f848b26b62af258bd9133062207c85488db116a001458589ef163e2bf6c75838b13692af64f38af525d211fc4bf49ef891657324b4c59d0b1616641f3859307d20fac1f698e115be29e44bf9189059a292433497d508ae2c7c2959204928f207c0028481128e2b7c4b4866f0ce22ba45328c5d14760e14c674969b22612044a3847b12d126e6384870b3199261e1f383e9325125a656f881f000a2ba462e98cf0e16496c97489d8928f207c00283e907d60fb44b98c5d12ee11ecbea896c914f19bc33d8a7c903f229c59d881f168212044c3847b15be2bf240fc8a71676001458b894707ba0fac1f68691103e4bacbe98abd16921eb44dc855113de08bc69f81c7118e4d24ae0886112d24c6a4dcc8a71676207cbe98b490f5a0fb41f592eb157a0f9cc6c89ef045e634c9a4481fa9be2bf44538b3b000a2c5c01283e707d62cc429689b9103e2d243d6873f3086115c31e8b231242233469f847d13de03944c34b23914e2cec3d68768903f207c4dccb31137234144538b3b000a2c5c29691e094a7119452949b9914e2cec0028b3129be2bf42b289b9169200144538b3b162e14b41f383eb01ca116c31e990f14c31eb49119265272126e623e8986914f00142ce858b114e3ddc2ac85430e022cc453089b916453ddea0998ec94c3229c98a8005162e00a400b98eb03022b22529c3e707d23ecc25c8faa9373229c98a89ef000a2c5ca6f8afd0f96122c5298a6102a649844dc4a6187d20fac1f68fb508ca3ec2529c8a7262a1f2c0028029002e519a453c8a71eee15645a4854316621cfcac7852b168208b45308a530c864c4a530cf772b1e08b42ac8b4914c2150c598873f0a560f9c1f596f50c7a4c4a530cf772b1e150c59885591692298429583e707d6261c7d4845b0c7a5da44784fa99eee563c2a18b31039215645a48a610ab614ac0128017019203bca4a8a429eef0f9c1f5845708b264142aec025002e157497b866901dd19863df86609a0b0f0c27849b38f86494a002c0050abe0fb400283e72e2515c63e08570900b0fa41f598f08bbb1ecc4d7442f87d20fb438498ee87e716742c585990b260fa41f687090e1626b49e9899a83db14f48f0400587ce0fb40f681772aa607b4b33842f03da63ac0bb802507ce005c1f6800516922c9451587b30e125bdc478889509ca13a405282f10a561b444c582390ad2232cacc890d03ca034439580ef0bb900160f68177035212c41f383ed136613942748fa91f6e0014402888107e643124d9c42f03da05dc4d94a43877e13c24d9c53d045e00942cc83e707d60fb447884e905e21b449c38d050e7e18f4c9082ed05d64bac51d8b31071e285a217c1ed02ee0f9c1f689b32dee13a4052842f11e20bc44f38025002e25fc07780d106ae3dda4d9c5613221155e3e6925883db07b42ab89b313ce158452150a987d20fb4384870b3239290e0f68557136664444f345578aae154c4e245579366290cb7384b10b161664b7b88f1239e0bc4150866b2152190c2ab89eaa15322541f38ff59fea4bcc8544a618f561ea45a04a43936627cc2abc557322126ce0f689b3167e154c4e298ed32092716a098a60936707b44d989b5167627144bf967714f22b7c57a80fd0cf6290a530c3e707d611640739772938b271452198311672537c57a867b2cee29e2521c7a90452647c1f483eb07da290c594854926fe14840e1821f0f3e1cf428596db163d290e3d48229323e0fa41f6873f0392085cab488db15321c24c8c49c581ea03ccb9f49b383ca162c0128599002e) (q (ReplayFast.packedGroup 6 0x14380820b103e0fa41f583ed0a72430c86984650daa537cb5b97d52eca12044b0886987725dca36ac8a709162bc2369c3e707d6116407280ed31ae262cbb989d5167d156e105855b103d11a6105881f08d2156e36b83b5158112ee1f6907888d316742c580050e020fb486885510ab600a4217859d0b160014380881f097611a4434848b0da911a61f48465040a3eca014c0290da615443698029085e16742c580050e02207c1f383e907da23c436b8b350ab62cfc234909508ca2c0456f94df131612045a244698dae0fa41f583ed097a122c59297d508d2294c58048f18b3a162c002870107ce0fb485180290da60fac1f4909910d2122c40f855b0dab1b54a6f88a68dab207c00286d5114f633c576838b31d6269a36ac3e907d60fb456f97d512ee1b5458f4869800a0fa41f583ed15e2156c56f94df2faa2ca44bd86d589025d92369c02931b20ed42ce858b000a1c04105881f07ce2b0455886d70a6642b2014c3e707da00a484f467395be537c4b08481157100a61f3859d0b16001438080292155142e1f483eb07da13bcbea98eb319e0e2c4d34029885e16742c580050e02082c40f8029002e0fa41f583ed0dae12f456092eb166a122c59297d531d62c040c08a5288d30fa41f693d3154205bc369442f95a616742c580050e020fac86543f387d20fb455693d3150d0836a0c92652445082e4a3820b146e082c1068947072a0f4c143c2f111e108360028029002e1f3ca338287000a27742ce858b128e1c04564420b841a0a1c40f842f13ce00144ee86d731fe1ea43a083f32dc21d9c10590e687e70a1c40f842f13ce00144ee8941147619cc4e4420d885e001410698d907e62c2c594853310d10fce10698d9085e207c00283f3160e14bc2348a93070a643a1f9c81f085e16742c58005128e1c041f383eb07da1b5c29c8fc104061162106c52b103e10bc3d48741000a1544234820d07e625a45858a93070a19dc51d84f115d229b433d88db119a15a411a98eb13510fce2958551041a207c217874107d20fb436b88690daa1c0c285819b271a0fca36ac9411476154429586d5114e29d433d867115e2537c59648a7928228ec1f483eb07da26e4bea88a7238e29924dcc1cf128213c4295874129be1f3436b87a92dc21d9c11c892110d64a9c233955712d925063a0823b2dc121a640f820d08d22bf454c46d58f521d0446b89192c010836234842f103e083436a8b1f21522ca454c89ef3036607a36ac42f103e11a410687412dc208ecc87420d903e10bc3d48741000a25a45858b0716062a4c33b81cf15d2083446d867b10d229b2234c81f085e1ea43a0800507d20fb49e9846912d22c2c5838b03039e19dc574820d10ce236c33d8a6d14760e3c1cf8a0f05964d52106c8cd116a21ac2b492a7041a119427e467795be537c4b98481162511a61f483ed27a6207c21787a90e8216742c58005128e1c041f586d70cee2c7c8548b29303e122c43590c92172236c234983115ea537c59c4677885e207c36b83e907da4f4c1b387a90e8219dc58e81cf11e25b843b3823b123228ec430930714e119de217881f18ba1c2436b87a90e825b843b38239047624644bd8a3b283e2b7c53a867b15e110be1438947103e00141f483ed163627cc21793d3164a28dc59f8c5d31ca2cd2217c947050e27ccc728947050e27cc2179755167d19ce16688f0885f251c59a8aa1050e27cc339881f085e001458d87b30a5a31745928677118e235c36a8869870a28ea36ac6d5150519de498823531d626f2339c3eb07da1cf43a394a316690a1e4a08287128e207c0028b1b0ce619dc59f822f0f6615a4464916707da231c434873d07d61d1c59a8529043e071c0f881ef2416053c4de92011316290c0688a569283207c4a382870cee2cfc11787b3000a2c6c3398569118e21a439e83eb07da1d1c59a85291192459c9109215137a0e3c0a791d5015228aa434c8610f6610bc0e388d70daa2a0c51d8385073e0e3c55082cb26aa28aa36ac67b0ce251045804677903e251c1438005163619cc0e383e907da21a433b87b10f6a2d142788f770a862cd436a878d158a1b2c4de486987d60fb439e87472c2e2cd233bc81f128e0a1c0028b1b0ce610bc1f483eb07da19dc58098e129be53fc5418b452faa2cd433889b9164919de40f8947050e001458d8673085e071c33b8b451eee150c59a8869150628ec34194f31316228cc2d8a5690d3071c1f483ed0cf603f449288db10d6481459293d331d62a844de8229115119de40f8947050e001458d8673085e0fa41f6866f11b621ac33b898b138a150c59a92050dab2c949e998eb15421b4e1c589bc8cef207c4a38287085e19bc34881c7045603d49288ac5292226f2339c3eb07da14ac29a853b166a19cc59f428783ca00141f583ed050e14acc7f85370a7e2c1c339d37f0a4208643cc8572850f277c0028287045e08b41158b0b09e2469c4b94287850e277c0028ae912d2207c3d48a7d14da28ec36a866f0ce619dcc01800513be2c4c51d8941103e1ea43a081c707ba234449185690ece44cca0c8b0b0da62354a7988ed12e6228c32546d58f521d040e389252c72207443486d503e2484c51f93f294fb1d040e383e707d619ec49288dd103a240c0f898f728310a1e53e89df12d2207c3d48741038e00141ee98e115be) (ReplayFast.packedGroup 6 0x25fc57a847f16710fa644a9229284d08361f483eb31c24184835990908ca25b200bc017000a13c47c8899313360e0410644f1800a55c400287170b262b7c7c884f10f8a61d430b873306ae5962278c017136a269c23d89b6841b4fb4278401f81920c5a00bd6f7002e007c0d4800527da13c41c6957115be029c84e85631406286c38b87bb08f6288c30b94f12d661a945078a2b0c7a14e4106456387060e344ff42878c3a0b1a00bc287002d0f9e0688025859a3d7a00bc00503525bdc8e7861d002e2254002872507ce0fa4b26401783520014012801705420e341c391cf245628ec27892290f920f6c10d8241079203bc4ae89cd14624e942adc2a32bc113ae443944e897709c415f43dd800a18748ba401f87ba007c2c986d507060e344ff84bb09d60a7c002861d112a0b02275c00531c22a3c27597b1153913ae23f895c89771b541c183dd000a3df436a838307ba2b7c547838d13fe12ec275847b153912ee4ff8005003e164c14f84bb153a1864b2144bb95be2a3c002847b1ef911e646883ed90ee4a2a1eec0050daa0e341ee847909761c5c285800507da0fac97585630ab625ea2b1c005076e63440c182330b160edcc7e823307da0fac97591550ad214ac29786d3320112ee00298d103060edc1f683eb25d6285c4a98a2b0f5e12ec50d910f076a270225dd571000911e600281a9022611e419e968b0516473cb7b447988f20f7436a838d07aa0e5425d82330ac611f400283b731a2060c1f683eb25d62ca42c5cb3f09960ed44f34563800a157638b850b8f8e587223cc3dd0daa001401283e907d6634419e821f04465a2c2ae850b08f1157600298d103060edc1f683eb25d608cc5788b0109960ed44ec44cb8392525a1eec6d5071a08cc1c1800507ba638426580f5151e282c145833d2d15132e36a8383071a001426589ff12ba156e30e898689d75ec400244cb83521b541c18233071a0f74c7083d5000a0cf4b45828b213a254cc3a8005067a5a2c1458a23000a55c423d8a1a87bb0f7427583b7099513ae0788005004a16641f483eb01e603d453298d1067a158a265c3dd09d60f740788005004a16641f483eb099615744ac98d1067a156c2b1c21f08f21e841d992b68abb00141ee8adf0ab655c453c455b8f5e001438b821307da0fac97580fd15ea2bc4c67964f15d214cc245926d3006230a275c005004a2a0c4c580fd31a20cf4580821f0ab65a2a265c4cb09d5156e402850b8f420eccb4a83a889d72a2c8f044cb87da0fac97584cb07e629d2265c0fd07da0fac9758adf15e20fce29791e087bb296c07980fd12ba2b7c54743c98e2e0df2105c7ad0ad100a607992d92f41001640f83dd0996001410589d107ba00a440f83910791001640f859d0f660f74014820b000a156c5558d3f2fa6232c55888b3071661141f944cb872200a41d884f087bb00a41db83dd00522b7c97497d309d6082c40f800515562ad44e88ab1133e142c55487b31a7e63ac46588c7155a22cc45c870909ee11948ef43dd80525f4c275820b103e00942cc83e707d20fac1f684cb0ac6260c2ae858b12762ad45588961133e142c17687b30a5a08e4c7590c7216e428481e8931155a189c46588c70e1222cc45c84fb042214543a183dd098a05bc7dd458b89960ef4014455d8052082c00283bd1555132e01497d309d60014265855d160e27742988b0a8abb1574296853b13c515764f385351651132e01497d3103e132c2ae858b0b3b00a410584eb076e2ad22c5c7b3126234fc11c894e8abb13ac40f8005160e27742ee8b0a8997132c2ad850b80525f4c105800515562ac44cf848b31d62ab2265c8c922ce231c45c88cb116600a4be984eb0416207c002855b155624ec55a89d11562267c3d9935b31d61e443a18745155a13dc1ee850b098a4bd21eec90d1156207c1ee872b0996131c2ea85ab007e49722adc3b70051022e01a808a8a170f9c1f6909e89d7157401444bba452280c19e892a88d3122c217c4fb042249b2014c20b103e00141f383eb07da00a45558b1b25d61ea4583842f161619dc574846913ba15944c7845888d30fb41f592eb160e14bc1f3847d12e6039422d863d14c20ebc278442f800a00a458d8a3713ba00141f683eb04162aac9758b0703921cfc40f87a912d219cc4d598d5045210bc574948f13d510be11498d507d20fac23980f1154900a62ce858b000a1c0440f842f0ab600a423485430976119428586730416207c4538ab110d213aa453c59d0b16082c40f85990b26122c55689ad10d30e4436ac3ab09e119ceb03949089770f9c1f483ed216911a62ad8469085e16742c580050e02082c1f383e907d60fb42b292eb156a19cc4348aa8805300a42ce858b000a1c0425d402988d2207c36b89f307da0fac1058ac125d62cd40e480050ab6159401484b9085e16742c5870107ce0fa436a886988ca42d236ac9f307d20fac2858b01164a5adc2398471131603c43ce822b24c226f456288b68ab700a42ce858b000a1c042ad84bb0966637a2adc59d0b16001438084bf31bd11a6014842f0b3a162c002870107d20fac1f684690ab61b5412193190ae61e74238886908ca42e425990c290d3082c4348aa88dab11a436998d90b3a162c0028701103e0f9c1f583ed0daa2ca422c82032ed51b5623486d30ab66364217859d0b16))))) (q (q (q (ReplayFast.packedGroup 6 0x8b498948f791ee4e424cfc9cf01a2257a3f3c2d30fcd23c600e801511e1266e0cd808c93331e74c8d499385e209740118261002a5b624c7c0ed2d49262e3358f728ecf098c12f818306de0ddc5174397872e0dbc1b8925087d30fa412f826122821d9a4a7d419261e253a4c3c3fb08b5260e011859b08b662ec230497f8e060dfa3b6c7af22151d9e1f4876d2c221d9c4bf898108fa2bda3b3c3e92c221d9c59b897f8ece0fa43b6897f12e725cc4be497f8ece0fa43b6897b890211fc579497792aa1204523497388f625aa0eac26304c207524b6c1c9292925a64df8a1f140a27dc5148a13045a61024b0c98112ca25344c4896f130a257c946853f261a58024aecb0513b628f45638b1912b303448c1495784460cba4a7c9790b16257a3b6c10f0d1a5dda3b3c3e9283a097c13083270e4f0874a0843e98ece271c393876d07d2297c4a78a77243a4784534852b0a620fec539845908c210c432f8a6308f629ea4a7d7dd0e4d1d9e1e7872795020fa452f872714ee1d9c9a28a688ecf2a044b08a730b1629743a083e9129e154452f87af12b20f5c43789030eda05f41fd84ed0da21d9431e84608e4f2a044b08a730b1629743a083e90ece253c2a88a5f0f5e25641eb886f120621b4516931512ba53fc53d895714c621a4a56866f0e4e29fa4b0c94f15022584297853314ee4f1c534496195020fa452f8959129e1d9c516930f0c8629ec98a91e114ed254e2b0817d2c95253e3b383e914be271c54083d30b1629cc29b8959129e18f4987494f8ece28b43b6825d04c23dca3b6c9590ece0fa44b0876d12a6162c1e9476d8ece0054011896101de0fa452f92f714ee1db48b3886f27511db63b380150046258407792f714ee271c4a780c929de29cc3a6858b0a9e2974ad4853b14d21bf43b6878892c30f3c0728957040e253c4ac895312ba29dc23e8a6308624bfc3cc87a112c21a849ac841508ad25864ab848114f5257698a94ff14f611fc531495987d2297c11d822d14ee5d544e34953950229cc1f48a5f01921d9c51689530c8629ec4ac9183138d256653983e914be4c541f98a7692a70fa452f87af019261944e381ff261e14bc2998a7726ee29a24a7c0c90ece0fa452f863d129e2a043d78953138e0f4c116858b30ca29ca4a9c3e914be253c54087af0b1a166c3b3866b089a115431e80c901ca4c544ab8a77046e442c438887510de22cc400890308fa298c340847508e203c4111811b00f6101c53783b514ba5064297853914e629a49df8ed9031626624a7c94f079e271a4a7c76707d2297c32f8a7b0f061df43ba844d08a611540648023002a0794116928d01de21d493a881b14ee53bc539858b2bf229740e195a903d614ec0a784ed14d123c6b0380aa8ecf1d9c1e68a808ecf23c433183cb138e0fa452f83b314ba071c4a78a770a7a5a94064876729d5253e1d98a5d11e21f2c1f48a5f0f5e198c1e589c72d4a0324b8a89478a5615b23b3c81d0ecd24ee1fd84609247185c8cd48f1879a0f2c4e38a8111e20fa452f826304ba097c1b2893b13320e441c1892314fd24ee1d98a5d038e053c1f48a5f045a098c12f817723f629a452c853f070a07bc53f881d0ece5c7453b48f191e20f2c4e34923ad162962478c3cd15021b441f48a5f11e229cc49188b691e30fa452f8a7b079a2a0436887b90b1629743a088f12969248e491892b90ee54e2478c3e914be14fc53486f714fe23c41c28a5891e30fa452f826304be0e448fd8998916f14dc7f7483981925a921f4c3e9077e28b21f4c3e914fe22dc52c8839071626621f4c8f113f64fb44ab825d04be0fa453d82f1116e2964131858d0046166c00a83c32f262a0433589c701de190c0688f5d06d23de2478c839133222dc1c38a58916f098c12f88a786f20ddc3cd981c9073098c12f883923f62962434c7ab0c861d9241cd4f5077e29fc123953b14f61ec441c83ab14ba0f0c5408741145a190c3b2891910c216342cd866b07820eac52e825f138e4fcc1b49014907320e41e089c6907320e41e18a8090730eac52e826304ba097c41c88b7133208a4478814f2d160efc52c8a2d10d2484c40d8921114e29ec1f4838713f523c6368826304ba0d9245bd4f51071229e3d5991690731b44131825d14fe1b5c5348839133222560bb8364907320e4434c53d22f229da41cc22914fe1ea41d58a5d0e82071c131825d06ca0efc0a78a2d242657a48b38643119229ec8a3890714ed139e2a984e68ecf14f43d6892304c60974a9c8875103620e40a783650da23fbc3b38a730e8229742c5c1e10b1520e629e822f24264bd4a768a5d14e6070c2c5476da5ee29dc3df8a7b08f64dc453146878d0e0cba3b5c76d0f161daa40fc22927e614f4402c867119a082a19bc05d00662014415826d0af615dc19b88392731201641b812b0512160419b47458b72541a3a1c5e30576471236ac03f0b6a4672369c0050dde1e7cbc394f68cef4624af182fe8ce7175c2d682a70bf517762dc85ab1fc1167638985ee8b3314d429f853b1dfd164e117822d04562f4a2c5c26304c21d5c1d44563845a08ac4b244f18a7a1da21f5c1af1e4d0fa630c82c087bb1f14a22420d86124e4a00bc70f13dd00161ee8005002e08343e396f724c2473a106c017041a42ec002420d841a254c50d8481144508361f498e1041a) (q (ReplayFast.packedGroup 6 0xeee1b98023002a0f041df83ab01de0eec4b083bf0786008c1e0801501de0f441d5837307d2098423e8907148e2acc1f389e487a309742c6859b04c2262c52643bba1422a9a1b9c3e912d60eec4c4837307aa0f444a68a8107562554432895e87a30f041b9c96113020dcc4c7837312ca0eec4c4896b12c226041e8823b262a25f21e8c95512ca1ebc1de895f0b1607544bc87990f420f44295852f263225f21e8c9650f5e0f5c43789032816253a1b9c965077626244b583e9129a158c1b9895507a6162c4d6897910da14dc8c1897b261d0dce1dd896b076625344c489650f5e0fa433d837312bd0eee4b089810046166c3df83bb12de197c2af83fb08ae110437e854a87770f0c4b597dd12fa25844c0865f138a0f441dd895e87a308ec3dd865f077a25541e8894d0a76071c41c9494877b0fa416693ab07ad0eee12e802304c200541de83bb2db225524b0c973134a25ac4b097dd131125861f486710f5645e44b290ad12de25844c287c72e3a3ff42b6894b129a26b4295854302a621d44bc881b1fe142b68bc826304c24f1cad79377129a1e6410c83730752257a4b0c72522f21b5c4b097551299258625889650d221eac3ad81e52a722584437858b12064f244bc49a588fe5f7457f87ab134a45e456149a5afba2bfc885887510de206c48190b5215a269285ac2492eaa5ebcb8e937713ae150c57d8ae715de1b5c45b50ad87222bec3e38a5f232615b457389d70a56150c0a98ff115dd0dce0e383e901fa098c12f856312ca0f5c43a886d28962134a0f8183063e1c0c1b9837f12b542a60688a47254228d2851ca330b162902432c2cd10ca4f2a850c3e904c2275c1f38a38a13b020c788498f8cc6263a54dc98113d208ac1f4867b04c6097c3d789ad10ea21b4a2588d703061c0c4db837f153542661db8ab6a12b0f4c2c583e901e616342cd8a411386295451c8a350e7e072411595390cf61ebc265886d0306235c38189b7160a28ba4bdc84d05ee4c924b9c97b12e541e61f48965159a27ac55141b9954206e27d5c55103ae3eaa81ec5bb0cd53fde24d816909c93f062a880dd087211627ddc0752a213ede30886070b453ed629b976889330fec3a686ef0f7a152c43c84e32506196424c85a29f6707441044fb1818a18e41754fab847e497a7d4c10d00553e4611c96e09f1f4dc455c4f7d8752089419092449ef311fcabf488d911a10127bbd3fb08964baa7aec73f0a5e235c77fc8c704153b6626a91be8bff15042b9821b2735048e06d812289af1b0426b91bc8bfb178c12f85bd0e5e4424bd186370b4515de2ff85770bf934162f2977c991f15840eb8a2d086203a422c4005800a58220e9c00503a5301600298b481b3001406c4b49800a630a370c0050dc12d1600298b69683001490f4b3f800a4e0259dc00524f91826002860896730014c0c4b35800a5efa598c0052fa12cb600297c883bf00140ef4b29800a605a592c0052ef1074600281d096470014bc34b21800a56b258fc0052f2d2c7600292ec96370014ba04b17800a5c8a589c0052da12c2e002972a96130014ad04b07800a5b8a582c00529712c0e0028c8e96030014b744afd800a5aba0dbc005036d2be6002950095eb0014a8a4af1800a4d82576c00527e92ba600293e095bf00149854ad3800a4e7a564c00522a52b1600291aa958300149e14abd800a473255cc00525752ad6002934c956300148fe4aad800a46b2493c005124d2aae002917c955300148b04aa5800a43ca550c00521e12a7600290f48057001401545a3800a168a54cd533018d2a4e002809b310e049a2bcc7610af12a3e12e825f2ebd2a2e81782a720012a0e01e8a82950f26844e98153158d2a0e35a942295030efc4b24a7f8e2a63141b0873494fb0f0c52a4a7b932e0f3454f8a791375248e3e28922932f167c2c6859b0b2a28bc4cb8a7984c6097c8fd4a7387d20b345428a75076a162c1d589cb152a29cc54440878b62021a53bca9712b611f45464a75950a0edc54f4a73845a14dc8c182f7261d29c654b8a8d08f62a6a537c27f13a124ee2b0893a94db1494c214a698c2e1c54a584a658f421aa2531c26304be625a51ec22f147928ee2c48a3a94c308bc7c747ef85521fba2a5c74d0a95286e2cf8a1a869b167c1a64a5f8f8e56ba52ec74d2bf1296e3e6913894b316b4bdd4a578476609a529c19d3059290e3dd96b4841b02e4106443f8d0a10fa51fc00506320fa49164a3d8f5a4d2251dc5912d0d28de29b95ec9463096c8c34a2d8a924382515c3d51809288e114929094371c6cb54434d8e360d3250bc229228d283e08696be94171c44b154a03a4de45ba4ffc2cd076a2aca4fdc17d041127ce1e08a3493df0fa45828ac716124a1451e49eb839e4e8a4f3c25d04c23f2a4f1c10508e9277e131825f0312062c4fe95cf14212776131825f03060dda4ecc0c90106046a4eac23711fd27469d489cda2d60c7a4e4caa3038e274a4e3c9d30a7a2b424e2cad112ca11f456149c1938a14f44e049c593c214bc4f249c18a6e2c9a4deca8513562aea4dcc73d0e7e1d04b4049b790da213443a80f3046e46cc4dac373042d26b63d7910b2a7225323f3c39d0fce0e7a4d5c26304be5a2a47bc3e915ae2b3433888f693532afc2978aae91331c2446b44f59132507c3f284f508d523de3d588f6934f) (ReplayFast.packedGroup 6 0x19dc068867915a23eb4566467986e6098c13087af2626228c31e81c307521e6497c46778b3e16342cd8595146a0e6e8f08a4883ab1a4401484630046005498a94ff01de075451a89c3148208dc3d783d7230614dc39f887510de4c4c4358903255244cc33c41d58f9653fc98a868103aa26e44e98acd045603440e485372f42205445c92a9085211d4167821d15ba15cc3d4855326da1b5c56341d58eb60f4c131825d04c208dc3d783d710de240c0ea89e10736228c32281c30e7a0ea2322c9a30ed10e6e3e5894683ab08dc3e581d5128e4c3a0eac25d04c2268a03fc07d0eb600a41f4826304ba16342cd82610cd601fc7b989930192080c10381e50c8a53fc8c991950f4e075433b86710c860e6c7f1904d1f4a421442489d502622abc2d68533221919de1f48ad716562adc11b956107ad19160f283e901e6098c12e82610cee2b5c59b83b5046e2adc16693a71f263f2c811902d0c8a04c429c910c8cef0fa4321848113fe19da03fc029149a28d44bb83e9046e4a2c43687ab0ce2167c131858d0b36097c2ca94ff14821cfc46b870306f228bc385850b2c3501f641c807f00fa28a241cc83913ee0fa4131825f04c229e44fe884f137e0ed450082cd20020da4811484f94f227f403f8a29107227dc4a883e904c6008c12f8261002a079406880ef109e0eac50082cd1ec20da47ac407f907227dc4a883e90046098400a83b7079e280407783e7137d01f64a889910462277c00e8015015620e44fb83e901e624dc12e825304c2218c4df83c1076a2814500876d059a21d44378f1d1f96085c423811900fa01fc0e681cb05fe23c63f088332e41218e4a8823113be20e44fb83e901e6034442783ab2bca2802427c1e50eb628141e991830b16284a41cc3e912a203cc01483cb079a0efc1d989bf1452281450085632a72071c43a886d10d620e4427899113be1f92427ca792fd227f4c738a10907310a421892a914251d961f4895104fe256a35dd32b005119e6a5090f7225917664da89248a9708e4baa8ad087cb1d34aba40d78fe2035a1e8c7150e690ef62a9964a877719ac4c9439ba0f228d21b9c2390456279219bc43108b90b3e3e397ef08e900a61dd896100522bdc56b82cf149a0f2c1e683b313d22d0c55b8741038e2a6a167c96106e62bdc23e8b3715ae08dc16783b523262adc3d383bc859f0bc41b9823707d203cc4b0825d0b1a008c2cd8261002a27a407780d113463dcc9d390990cd500a61dd83e906e603cc011801500520edc1e683cf01de0b3c4eb8ac3154e28e411581c701a24e9c31e89832fba2bcc998853b07f62b9a167c7bf06e60fa423e833707360b34992885310360b3c4e289c913a656bc957822b21522a1c0f542cf86e611f411b82ce87375f745594337afba291a167c3e9077a0b343c59325109e218c98392c9038e2784c0589e480530eec1b98029076a0f2c1678aff15c22afc52a847d046e0ef459e87a723250b3e1f4837301e60b3c5618aa714721d043b682cd10e221b4459884d10c20c7498392c90f2a0844577854715e6154419b87990f8a547457d848912822b9ca9184fb15d50cde1b983e914720b3456180f30eda21b4426831b127e097413080cf14120bf61518fca819f0fa416680f30eda21b4426831d0cea19e43368861073621bc48188470e821ebc11b82530542186c350863d274e0bf43b280cf0b6e4c7ca2642cfa62a0dcc23e89c5148e2acc11b87af077900a61dd837307d2167c131802704ba008c00a854b0052275c4e989f108fa19ec3d789e5135a1f2c96b886d10de56bc1e980ef212a213448189db072a162c8f3932513c212b4167873f0a664e4446b913305ee0bd42ec8f5107ca3d52014c3bb0a960dcc1f4859f04c6009c12e802304be098400a802915fe252423e8b3d0f964b5c30d96072b5e0f4c077909513762c640c083950b1603440a984ad1e7e3d1c79e8f431e763d2c16781390d76175c2d691f080530dcc1dd83d10a960a8441c83950b160ecc478885310ea26b4011801501de0dcc11583bb07d203cc131802704ba271451a8acd0f96034429b81c92c0e56bc8f397a1005226845438181103206247a18f3b0ffe0cdc49748f190020fa4079825d04be4254497807b0c360b1241cd2d707a50f461b9854b25ae0f422a5c3e906e603cc2a583b31072275c5538aff158608ac3b681c710ea085c40d818311e2198cc2d96a530be2bca478c76d10da1ebc1f4826304be1e8c336837f283e26dc546483986e6152c1f480f308fa20e4478823713ca27c44df89ad2c0e198c43a898d2d4a20044ec48f186e620e423e88f1167a28a4b03838d137523c61b9822b0a960ecc41c847d07d226b443a886d109a23c45598a19038e5e64a2589dd14ed23c62a586630d4a1f2c131802704ba0054b0395af0c2e0604bf6836490730dcc0138015138a281447887cb2c0e56bc4d08181150e42722a5c373004600541e980ef0b160f4423e854b146a29544e18a47148208dc3d787cb2c0e56bc29b81c9132a25740a993b68a970f4423e83d30b16097413089a30a9627944f089d313e21f2cad7873f046e4c4c299895c8a97008c2cd844107d203cc131801d04be1654130822b01a23d7c7b28f5b1ed611947b484132b9e29cc13f836f140a28a42658a1287a30f4c2c58a3913ae2bfc561895915dd))) (q (ReplayFast.packedGroup 6 0xe7418f961b06d226ac517436f876e28cc0e383c3079e072c1f480f300520dbc5268671251a21b44268861063e25dc10b94ff0ece453c520436f8d026162012c07d001a0fcc0d583c3076e0f3c011801501de0734012837306de21d21b9d10b27521ed45598abb137a5c741c1899c86df0fa40798801125e01ecb31402581a20fcc0d583cf0046005407783e904c200920e6c1cb07d203cc131825f04c2033c4e489d315460344166854b1ec23d6410b836f03060ddc54441cb846e08ac4e941ab801a06ac11b822b15c20f044f841ab87e6003452a807d0b1a166c0e58abf0b160ed41d583bb166627c40e48a5501a22b841f480f3039a24bc03d837310ea206c10b81f103d653bc29a81ab167a25744dd87cb24990dce12e825f22161ed4c818b46839b2ccc4f881c914aa034457087fd0ffe459c43981f129de442c29a8b3d0f6a257452f8b4683970fcc0068a5507d203cc01482cd0732070c0e381cd039e072c4f88b3307822b841b985470ff61ffc4268873063a1e3c885437380520dcc5a1454787822b841f482cd129203cc1298547167a4ea4436886f109a211c18d85d9274e046c17d803300ba23c22ecc59f004e032421892ff0aa2148c22c83fb231e46f21ccc3e9059a03cc2a5826304be085c0c1839906ee2a7a1ccc36b0731152e1f482cd10a6219c278c31d0f264c1a1ccc26304be09841cc900310ce0db61b6821687e7003403e802907960ecc1e68371157e27c41cb8b430d0205641cdcb47070a0dc4178839114f50e5e0e3823707d203cc131825f0ce21ee4946887510da213443091b323120dcc599914f0e8e085c1cb88d7030625fc54f4373a9fe120459e4371877e0f3457040cf94fa28d203fc3cb13e5003603e826304ba003403f8981019e2a041e583b3129a26b44af822d10ea21bc3a081c71036240c33b818d805214f40c642678e8200a42789419031b25f429b94ff12f1033e03f89810eb60fa42c6859b04c225543358643132640c41da82cd12bd01fe35d896500521d6c2cf807f019e03240c6826712f2162c218922f07a6088410e855125fe0824291918f02fa46fa133c3f312f9063606780c900fe255435d89650f5e00a412e8261262a53fc4a689ad12f221bc39f853712061912067c6bb12ca00a4067897d262a53fc4a6918312f1033e03f895507d21aec4b2918510de211c43a88cd047600a430d80cf130a56dc4b7966707f6252c50b894d23c20ed42b0852f12be25e4166843131a60bfa067d4f1268a25ba03fc0290d022a041e583b30cc626b44a6895f30b65a9443a81c712fa032440d93ea801b01f403f92d7019e01fc178802908c60f2c1d9800d15ae27a455b82370f5e0f5c43a88cd031a2caca7f8b370a7a488a0c6c7af07ae21bc481887510d61d0429b918325524c4c899912d21ee0e6a006c07f0052033c1d983cb05e2118c1f4800d139e2a8c946848110ea21b4559886b109a53fc8c48aaf0fc64aa2006c7ab07d219c403f8029019e0ecc1e582f101e6118c131825f0e820dcc0068237251621d44368877109a46cc0c689e1039e085c46b85d903061c0c1bf89ca831b0fa43388237251621b442691b310ee21d43a087ab01e6071c0c6826304be085c46b85d903061c0c1bf8a94831b071c945886f120621b4430887510d61d043d583e90ce214dc26592a911ae44cc03183e30fcd00363d583e901e6098c12e825304be24f44e989c9159a08ac29b8371103621ac10b890524264aa4936812f019603341cd889710be20d4006826700c60634bdb8fc68737513ca50967a86e31d043d583e90ce2214c43388db23664fcc38183712cf90dce01483cb29fe0dcc1cd88752516152a1cdc029079653fc1b983e90ce203cc2a5928b073627322a5c48115a10e6e01483cb29fe0dcc3a087ab07d219c4079928b10ee12044f281c7042e17644ee8a96819f0efc03fc07d00fe0f0435d802907d2033c1d5839b0f5629344f48ab7045603449e5936b12090e6e1f4854b073653fc402884f13d22adc59b80d127964dacad4484f87d219c4321848121d22aca402c59f0b1a166c2ca8a4d090229222a5c3e901e61cfc2a58a4d138628cc338822b0392213c8a78805109a1f943b391b2900b098c12e88151009213e131825d10ce218440d8805923219de0f791a3029e20122a5c3e90a963ed40e486432f422adcaed88148a970fa44f489eb139d0e6e1f48b2b155e29040eac6710c8643a2067c023002a03bc3ad80290b1a166c295918b138210c49b8845d259a19aa03fc07d0eb600a403f81d50736033c1e9858b1381033e1da852b07d2152c4a28a4715a22acc06782370f5e0f5c9b8886d2e322c9a2a5c75b0a5e14e42a58acd148226a44a189ef019e599c3e289b107222cba2a5c52b26e24b321cdc07d00fe075401486770736162c2a8843126e2075c97f85230e7a213c2a58a34909f00a411b93130c7a441a402c6d106c9152e1f4859f004e09741308aa3059a463c7e891bd285a0fec81d439b87d20e6c51a854b13722b4456683b51546073c402930687370e6c8f08b26907302a433cc16f03790e6e11b87af07ae21b443083e90b3e16342cd8595076a19e4964839a8cf34784559467783aa00a433b89d323c2279233bc75b07a6162c13182610cee1e2c39e89b90e7e0ea452081c3114519de3ad83d30b16) (q (ReplayFast.packedGroup 6 0x7a40ae4399a98211021cbc62f0f060c2c33543738072508a1b8c16b00550dbe30585a286db0e3ca31408181023b2a1b5c7ef2a610cce29685330a6a344432f8d0c85fb11f474842a5807a5632144c097005509b65f1853917e5099e23f8eca84a7157c37791ee839b1e8c3ce86890d0a01f439a41cbab560a2cacd827304ea294c5628b3e83572484435891f116611a20c6c70f2b9904e60eb8a2d0802323a08dc6550cba168a07bc5a50de21ef43a68789019f1e94065c6590cca2c7a040c47d08fe3bba03fc043269501f637a86e50b45016e3e697a88053613c4944025861207fc326401582120434569400d801a016c00a83bf07662a8c03f8a79071a267200ac05b001a01f412e802304be0054012808100520eac1e089cf01de06aa040c00d04ba097c130811a8053009400683e900fa0a8400e825d04be005401482f31f8a09fc5398a79023204e2014c02900b6003412e802304be005404083b501de033c7a740819546267453c807f87022a12014c00d00fa0a8400e825d04be00540d480830101009602d83e900fa03cc012802908c6098c130893914aa28cc85183b50756270c0e58a35230614dc0e487af135a132c06580cd276e21d4437886b12064aa493688b70fc612f43599023146245fa02dc00d07d201f412e802304be098400a805b00fe079407783e7031a01ec041899704fe03da0c6c26107d2003403e807f0046016c00a81e501de0f9c012839507a60a8400e825f031a09fc78d80ab29ea0e24528418d84c20fa4006807d00fe008c02d801503ca03bc1f382a1003a097412f899703520206055972e80ff016c00683e904ba097c130808100fe0b3408dc2fd200101fe03f89c28103003403e805b01020fa412e826100f6020c08d827f054a490c4cb411b84ba097c07bd5e11f89020602d800d07d20a8400e825f04c2005404090011e360b3405581a90702265a040c05b001a0fa4150801d04ba098400a827f01023f2c78b82cd015606a44cb40818546003202dc00d07d201f40798025077e0f2c0e5805b13e2274c4d688751002020408d80c92d4a18f433189e90ce223fc2f88a8e8103020c4c68a790702272a02dc07d077e0f2c0e5800d07d203cc014846304a6097c0e380f706e224f40c680c9039a241440a881922ce218445c87ff10424c6c9f9811b026a0b4402d808301021f6c4d0889314f2513c54492a904fe2b34218900c839b271c29b94ff1599063607b96a50c7a0efc1b8800d00fa00a412e825f0cc62b5c2408ad129fe2b3429b978111ed03de03e83bf0796072c00683e90542165407b96a50c7a06343a093130a5614f454785f10cc64954bc18b370ce223fa0c6c0f72d4a01f40128029072e198c5a140f780fa0efc1e581cb004a00a418a80f7072e2d0c88387c5073503de06481c7001a0fa403e80f304a61ebc4d6949510ea21b4295853d0a7e206c40088610fca07ac08d931b27e604d4018805b01060b440ad88030fa624d4bd7894480fb00944c4807d15020ecc1e587af135a257c4a6887510de08b440d890304ce18f4b5280c9031a241203ec07d004a26241f4825d0046098400a8955059a257c2c583b5075625e44a680ef12ca1cfc29b89a3134d01f600682a1003a097412f8261002a03da012c3cd004a003415083e9003a097412f8261002a0edc1e789c3139e0b348008fcb04fe0a9403e89ca804b003412e802304be00540f283cd07860edc0778563004a071c4af8a330357267c06793a4804b003415083e9003a097412f8261002a0f341db802512aa257c16680f7a0023f2c3b282a500fb29e40558f1c804b1d6c1e683c3076e0094400802303ca0054077800d07d2098407b83e700f904e60558f1680fb0f343ad807c81ef0fa4079802303ca0054077800d04ba097c519899f274a24bc1528f5a804b008c0f2801501de003412e825f004a01f49d280d1019f0a8c7ad407d819e0e341c08a7a804b21d443383e912aa259407b895e801b0fa4006802513120f0c1db83cf079a25944af894d12aa08b40e3807d10ce21d407bd277260d01f6012800d13120edc4af826304be206c45a80f700fa0ccc09c895b2b9e29e44d5897512964fa44c240f7804a00344c483cd12aa0fa41db895f059a098c130902280fb094c012800d13120f344aa83cf129a098412e82631266008c00a80ef0786259411683e9076e257c16681c700fa03ec07b81ab01a61f8442e883b0fa620ac12f81cd05125134136857b06720dac1b4900486d700940068989079a25541f483b712be0b34130878320650a26012800d13120f344aa83e9076e257c16689e6839b097412f826105f23f0c1b49485051106ae7a68f6103d6053c01e81310d161f4c7b1882b2e4101f6012800d13120f3c4a683b712be071c1e183cd12aa152c1f482cd12ca08b4131825f04c201f44ad81ab06da400a0d5c36b042d01f6012800d13120f3c4a683b712be071c1e183cd12aa152c4b2822d04c6097c1bb8183042d00961f9800d07d203cc03e8029004600540d583c3076e0f3c07781cd004a270c4e782cd06de442c436884d10c20c74964879313c24c1c0e192a486df0f3c3dc87b513d227b430c9848804b01f400683f303560f0c1db83cf0046005407781cd07d203cc2cf858d0b3616540128a33038e0dbc429886710ea442c3c5878f0f6a) (ReplayFast.packedGroup 6 0xa927a5cfdd1e8f50b482b4f43a04a3d9c17b905c9e7f51c40004f3da59e4b5405384530c36109a79bc03f1f0d3c661bd8c5b0f361e8c8774e7d8b665d0a72bd69929b9381eb4194dc9adb18b423a4c8f8756533a62dc9d906f52ff64ec922497eb088c10e81ba97e75a341e94bf1843a3eca5f6c043241e23145594bbfaa3e2dfe1ae81bc96f318ec2d14b2b96560afa5a3c4970a0925164a29854968754b42519300966f16ec5664945928a4952599c09325bd2cbe91c810101fe06dc9604a87809606f2516c5c122d91d56072865f07a616ec3018ae7145a024c54345b98b6a16e4b0c8ffe8ea30ea43a887549657178cbd541b782e606da593c33d07a52c6620d845a96030c8c15f4985930a58fcb764afb8f461e7439a4af78e422bf2579d8a522352bbe2f091e894331e948a68a1895d718ec5964ae781c628b45174add8ea20ea255fc79f157d2b5e891984c81834eb40609210929f53744a74ad38a7a5b4a568c7830b862b36314866a958748c43998717053d2afe31d89d895771d5cab94ab788b6118421b85648e271c4c14f4ab38086559c03f4aaf86a60ea40ee81d916012aae332865913b128be06d80e500560f4c0ec8a2e8b1b166c2c6866a954f3eec2094aa3af5246f254fc3a907a52a6e21a847494cb1e645324a97a3b6109254acf0b052d2a369a38f0a95131e7c1d1837e950f4d1c1d44a81843a2a02542d5a7094d2a06af7858f2f5529f64ec87a494f71e7c1d1837a94ef0cf47be4a7380fa1cca52ac06f053926162d283d2868b0d141d443a5852a0c641f483a105c20e945528f7c930700644c140e181c22612528c7172d65292694c83d2948f0c641f487a5065a27642f5829c947328e45a64a418d060c641f487c5163e1e9251cc38316fd28d61c18d4a824f0ed411f9877024d28ce8e1829c94631e948e189d9053928be1a183a8945b18ac50cc7510b45260e007898294274c9c38e85a2900342ac84790a71002406a508caa12ee928261b09700934326847624a01979a2fa41c28bbe93ff2fb45bc8bfd17e24cd45fa49b99cae26e475e426d84da14b42978bea93f708d45ab47558eaa168a4f9c34f07521d5c25349f1a362117a4f7cbdb08f62f924c9c9931e6d20ee2cb883a8a331464a5f47318f7a1cc24f6d3d1237927ae018943093d3081c32649e7b162116a4f2d1b108b9278611e820893bf3a9464383831cd127767788ef90a7a340a4edcd130a72343a4ecc71f0e36168a4ebcaa10449275659889d383be149a4e7c59706a118d631a87a493970c641f483a105c6272603e8364938f18bc4bd49c5817a0ca24dfc71f0e3618bc2d149bd8c9e0d92060c3a50182533a4ddc7750efa1e924dcc38b18e126d62d29644936318a433585a5132926b67d8845a9353381c1c18c4c934f1f1403e89a5963e1cca400c7291001268e0e38a60816f02dc07749a19cba0e2c63b499f8b8e532a4ced89b305526564bd866a932706bc7df498f8d8e0dd431485a2931b013405380db089a114c210944915fa1e8c39089e323b5262e1128aa52f55262606d8afc930b0a740e88aa50449260e00d8b2490ff16c443f891a9303125c250856480e702e4039936292ff02e431c91b11eee1102445c88b090901ce05c912103fa01cc56441a7834e08924bed0ed084125ee58f8aaa92f31de4bd149778b5652ba4bac05d0bae51ca4b9c61d2c5d25be03e95c892d752c439b85c3163d25960e8822492c304fc015495facb61704ae944f79196231c45988b909ee13e43c882110a292576498933d2df5256e0e4873f26d9256603395b892ab0884111814c92a31ef4554878891832cc4460494f801a03bc4a6caa122510d261a482e585ca00aa4a5cb9b172e0e145d44949876e0e9c3e89528928f077c29249458eea54a24a1cb310a4125063cd87a30d4d24fe73e8c5b2f7124f674d83831cc524e68139066926f3f7c81682f5210924d62db953c8fef1fdca3f457991da15e2499ca9d0a0924be06d802a92432484a5298e292435294480491f818602fc88b48f7a0f61d8484043e78cfa0f9a3f8d45921821fc2478c9fb07a5230631a84408feb2cc429346b38c460f8c2d786b3226244b206ac0370fea035244bc1dd03b200aa439c7d90aed219e0ce814c90c70664112485f82c605cc51f4853848a040c112484f965a583a41dd1dd0c5e116a410c4932cfd20662e28c048e8f14fc3a347fd8dae14fc3b5433b947e0cba0f3c47b16c101862da803b0d6a0f8409884c507f248d43fe887b110208a490681e7025623d49a8833b0dba06243a087a90ed259ec48190c100c22082402c2b528b520062d498248fff01a404980672241172e02385ca8ffb131446091992a5d1fee340847521f257ba3f3c5e30e861a7c56085a30e361e923f0c10f24811f6e3a098208f1f1c5439c478b9f163c623b3c5b304d11d969f197328e8f1ea4aff46bb963e1cd233bd0f91da9193e1d0833d29b119161db87008c331b141bd457f9f624a52216c57f0859176601d920c8b2b01ac15d92b08b1705bc0dd4563890235b2275c4eb1055152e20f85e10c3d151e2c4861e88d300cc9ff43f38d6a0da49a8910329010f9e32a86a6872f170c1cb439d87f221ec095813107390eee0d794b6873b1ad49a885b507f252dc440838b28bd0e6e17a864e83d31784209415d8262)))) (q (q (ReplayFast.packedGroup 6 0xa2cba24a13931a613c0148900931b61d44b7c98d0c3625ba4c6c6a51426097c4b780a7059226340924a13ac8625be4b781210052304c6948029309e04841c88d1a92df048401486170f8a1aa44b78c1113ed265e50987a48d471f145a0460180d62a32090c2a1204e41b430081210bc61a8a090d06d204e613c09081a9005236dc1b38997048a57d495e8bf52ca22cccb4c804b12c20dda7adc2991eb60a5a300d06d204e48ec80282a1265241b48144121a0da409c150907902421804351d873236d048683c825f20da409c15087650d46476409050798c2e4012090c1212eae01448ff506d814a409a513c25f0f3e276451350638f3e284a81fc60f0b45409ec27902692bf257c6e45031a652107a814d5210841409e014900311114046bb7900d9fba4bc482b500585421a94baf85c72cb5400e30b8ae0985b0e341c08c2ca003059c0bc802a9fff01ac2ce4aeb8f3e2baa7e8c17302c600aa7e3c6c3156136deb818dcd070236da7e1c44b0c753eb62d896890c9522264448dcd071a30ea444c38f072630c20e8c1d111113dde68d8c130706345a4b7c67d0cfe25ba7b5d3fb09562aea517d1c30531257e61b83911be500a61788f3d12be00a2206c5ed238a476cc1a85a3081a127c2b2452383be148a199ca2f06663d7e9f28caa86670ccc29c8d8e9e77087c0638aa49a9f12ac80c4d0b8b861c021bfcaa5005608940a3837e968f1c5c3148a72967b4044816906d0c4e418a57fcd65070e3972573c7ad24cd03061da91490ac900a601480c115c31f147f486a8800b1f14c4480050b861cca553cc231abe0e0c6a24a899ab20e0c6a14a7ba5563fb45534a75a20a06020d3d257034d29be1e98a49867a4892523c53b0a7232da517ca2f066616646834a2f9de63b9c2978537066633fa514cb09024127063a08d4e90cf0064209485387a629ec4ba402980520304a9084268fcf00fc79d419f833e2d1a33dd03f2dfa3dfa0eec0c703a207741e94029814a19ec06d811d023e010c0608f3d0fce097c035802b220a4f44014931101c31a0cbae402981b600ac07080e50182299432f8f3d05e20f4c51783a103b2219c01447e7b09e038433d921b2766039402180c13112299432f8f3d05e20f4c0498a2f04c60ea410f837d005119eeafa867a8eab35041c28d568cf7595c06098891e7a291c33d86832eba0df233dca470136024cb2b80c131124c4433d837c8e8b4ca420e467b84be038432f82f106f62ba419e80ff14910836876841c8183185c07080c10d3e555a060c0c101ca03841788f3d0182342c10680a5268e5944429923902024ac49d982452596113407885bb02260f4c1ca845308aa504c94a860315ce0fa453c874513822bfc5148a7515c22cf433d8a6e8e8b41647948fdf0e8a4042106c0c101ca342c06080e105e20f4c3f393472ca20834523833d0eaa0ea412f8a88948f3cf4014420d81c2030434f86550d3a16ec79e93b3041a040c90d8a47052600a23f3c2f107a6038434881130832113432a87e724f616547be47e78d3a16ec13093b30fce486a060c0e105e2595c7af924f049603042d04f5f9a163d7c2d04f699ece3f5417990249ebf595c7af80e105e208fcc3080c09ebf03842dd862f04c23cf4092869d0d3e0bc41e983a70f4a276405280289a17197c070c0e10d49328e5ff8c291836460c6104a9f996a328c1c28ca69123080c4484a878a5a342a03ac0750336104a4c0d10527a213a24bbc3d312eb0cf41d449399eaa6132496d2b51f890a9e02085d7054e25da44bc2ad12e922461aa8a9e911730746b883911aad222644b83d290ff16142c8870081c3185c070455b950e2c5a070d07f0ab63cf40709329083225047af86832a4a49ec03b841504be183c30186910226222431c91dd01c62d0c20984631e4e21fc82b48898ab63cf4070932922721efc20c95471ebe1a0ca9294f300ee105412f860330f2104cc1a80e308ae2604015448587260e3467a40e185e23d7c7bb82f11e7a3d7c51684910b66156c7af82f101725a54070940f2a6a1a4408986a701ca1efc223845107f641ac830907b0c4611947b4842b0a5e4f7c67c40e18ab6038420f442b890a224421540e185e23d7c05c9695121e097c3018f3d023e04742ca89831ed6250407094fb125a0f4a2adcf5f0ab63cf420a893911160bc45168fcb0c4a111c444488ba4360bc479e8a2d0d22044c7d88fd91f8a222c7eb493985ea156c79e841505e23d7c516869102263eb480089391116111c8144fad8ab6105490d82f10d22044c7d88f7da01e4184445906a8ab7156c7af82f11e7a28b4248455b8ab63df27c5c40f00553df67af82f11eef3cf45168fdc91175344232888a8ab709847af82f10172486ca14963f1ed63ddc0899385006616cc804855b12353dde7af82f1243658fc13080b928523dac7908041291a156e44288350ab65c827b5c90f1ebe3cf4021811f023a0294049802b03b20894552892891133f1449c88891fb1189e31388889ed3444c24248898166119444494d0922f2a8401591050375018648b80609ec7168c4ec86c72cb13d86ba98c709ebf0bc4092951f27b12c667d88b188d471f145a094050d461ccc33e807c9eb71614a324d4b9a9635941c28d9a9eb30d4c1bd4f55867a0dfa7a8c5df0e450ba608382e89e9b186c16442a58bae) (q (ReplayFast.packedGroup 6 0xcf41a08b4507a53d5e1c78bdc9eab004c8e44c05a2e230126a7d3290bda280a602cfdd210241247cf90572ede00f4a1f4b4995562c662d289ba881b12c46a7415d9e9200dc7ab40e180c20384222815c81c3038402d988914ca018458c86550cba00a41a2840d275a533c3418a410ca24c441118f5512511036070815d0697105c313415d80b6038458c806121c61a4415340e180b6018458c90e300520d148fa806b1ec602ac9d694cf064201240708449081a490420490ed02360d2c7b6907d20f63f748248f9f20ae16b40ae440d80c23e54070c02900d602ac024805b01c20d1458c80611ec64eb419094cf2f12195432f865d001a116423a840d083920668208818869309841a447ff80321ffa0d5c53303552a6607f8a98899708b42654b3fa0823012540d0411691289e3cd8a2693d30c244f449b586422a02366c029136918663668618873716cc1cd454d8a9a3fda091c0ff02451b5626286d49647507459f4b2196462c82581c721160528ee2cb8a3a955b41045564305860a59ba84ac22f229520863a98820933f0c1c4cf50938f6634fa08dc11b1427284c0065041ac22003281cc0a10132029c006802aa06b08ac9db501b84524d92058c25901613efe29a96369f5b011cc5e42f985f260a2574d64115d110361da840c9f2b00a403580ab07fe016c1a2977f083a00a400685ed23b660d424f811a9ec700a403580ab07fe018458c90e31517168444448c19ed250b4bac82f315150a9e83e8fdd20ae0a9c807405b80522c645f680290836106430180610d3a16ec34f8b1921c60d140068f6307b6086410d821d2482046c1f3805b0d8e3c643a1865105d623047c0c5a114db2a348508a10918311244608a6c9ec700a4301861700c21a742dd869f1632438c006811b07ce3d8c4c197a30d8e02ac02283649ec73d8c4944b198cc601824f3c20103f601fa313d061205641ac313900e935b0e4c5eb4069a2360a54b10406180c201a43df91390d4e26b4b1f86a501c2547c20d8491214d26b6352806100d21efc35380e12272547c20d845b1f6226b21a2c011241d01a635289e700d2027c030860f0c060d124a7c49111110d1601495672e3e253c05c80bb13821b2c05c971f01ba0d141e949e78d4a279c030951f08362c647b988889633018458c86a493cf1a944a0806900c2296c4f34ab79f0e3e9417c8f4093cf025c3018029001a42d43a1987303a629ba034c06100522fb403448899fba50f482b414b91125d12034c6a500c2547c034841b029616544d6cf73214d052e35280612a3e01a47b9841b128200a48a0927123ea1d0c111837b06ae4042034c0610d4a106c4d686a500c2106c30786030c2e00a43418a5b130602ac02295432a3e003417185a327b242544804061879a052c1ae814b061e01844a086a5029601a430796070836180cb8f8029001a0d4ca84835f08c2279c3678ab70b4501860a5830f02960d7c352841b029610641a9830309620bc434890571f0201843128f9520820e7481a4f81a0ae3eb4030cf8121b6424c85f80611f7d2a3681c909b2036189c84b40698d4a2a342ca814b00526254034894106fa185c1df8928951b052c02386a5128200a4006868313062bc40108ae90e860c0c8a04a119fae3f647e286271f95052e84c86cb21461a9485485952132025c04f841b005200340a581b50366058cb4c802a82970c241e583b32c0e0bc4352860f0c06185c5fa80df02952706014800d1519052e0648941257e5c7c014800d0056245c113821914222ac42d186a70c761e9c21b814b06ca1b44a138d4b2e222a7cba7853d138142de80482a31fa9052e1ab814b203240321b6c36d1ca60e2475349c192b627049b650a3862e1a94854841b214542a6352894121321a0c04b809f15e200a400690a90e8642d632890ad90be2fd2854c02115d142661df9098a14f415c7ee90a1a84e50aa84cd0990d4a185c4945099a1424262851c3b328aa116a84cc6a50b2a106c3078603128200a41bc837d043e086c03f934b062e426441d92c4a1431a9420d860f0c06185c4a08029001a1a0c4c18a5b0156010c18b82dd0b46428432888fb844623ea850c983015601143a182f1212b0d041b286c120ae3e7cb64900c9507417c8228fd515063e62836c54908c13af61bd96411549028e75e906c805300a407380a298b7316c12f837692df00ac5768a98814725bc0519657212a25041bd464991de192284ac02901ce425284ec391194d42661d08316a12b25bc13180a30052595c09289410d4a0df42ca806b24f60b6c04d8ae8a11f35ec6ac8391183d41e61c7838d18993d861c7838d18fd3af67b0838d07263af2836cd5f1b260e446114f3d8a523b643fa4b1dac822c72051cf3d014526e6a7389b8992f325c1c18e7aa0c70e0c73350299af65d446ac502785be0c5a802c6e10e69048620795768147028c0904a899512307a051d84f0146561269ec38d0702315a399c7c50e65304667a838919c12de66a68d3d070a355257fcaff18ed28d651a8c2896834cbc0f94b33953a141a597d06323412a365588b788947009c2514a138052039cb6f496f8cc600a2090d6a10051028e014861725c500a6014896f0146598c1228b2e8053048401489f712de09140528b2e931b266c0cd8419037d25bec278121005225bc90d898d1426) (ReplayFast.packedGroup 6 0x10c50283a493fb010c497471f874a3d8c016915f0e3e0d7c0218093140a5084baf8f4a932328944c8838b13f92816aab879b15191c7e0168f63074a457c1e183bf0782555c3cd879d075650a4502811d023e024c0218a8f04ba596c2c280db2aae1e748bc802d023a047c049804300564f4480c84e90e3e112cb8589dd20f52a3e1b280db16252a3606d8ae8940b047408f80930052010c8ec858d2eda113406d802b2572278c9e881432ebe2ccc1b28413290e284425892f315191c7e07280db08ae278ca6993d1153a4dcc27491790ac919de280841c874b3d8c01680e712523d8c049802d0086036c57483a514a6281401543a58e3e1c843d1879f1ec600b406d811d023e010c95c9287074a46c433b94d2940b2a3c50250e981ca00b2502ca2513220e4450241fd808607dc0fe934aa1cf046c33f85ee9ec700b40218f62a1c31f1cc2350db89d213b49e88549095d434e2e186290ede19aa865d0b92a91432694090829eeb150ca564295852a2d1231ac73715f63dd2318c6310c69431e6808b73090233fa85fc549272d42ee6bb8d7909022e1a01dd0bf007e00ec7a050a38d2e41fa4ccc473133211c284dd7b3146519ce835900f20fa3f7483094d121fe19ca5acc13f2de5079e5b181e716b142662398471277a087411196ac9fff1f1c84d4fd3afba615269ecd3d173d3ddeb858bdc87ef45c41fb4f4580823d1267dc7bd1349317e1c6838118bd30b6c6593bc8dab3f4c82d908b1f461b548254a35946a2bfa1cec4c507390b7616e90a293971c5c574483b985a3dda3f9cdcb18720e3469345f78b1e161c41d40e18e3e4ae2016c9cb082e106c01680e10e4a1cdc83e8f6d20fe41842d385d50d2e17dc4738835223a0d7c7ee40e19ffe272c20d802d01c241f4089915f0496595c1df83ab309a465cb7c87f281c341fc20b841b20fa1a5c8bc804901c202ac0358067201e33ec15591970ac60f141fd84732396110ca814fff9396106c01680e120fa41fc34b8fdb9fb6309484c8d609fb755f4c1e4fd38556401c8048f8d0daa405a4e5c9cb1f030d747bcc35f06a65dbc82b8f9f20920e748404f7588325f32618c697056255e2616cc2d1b5e0e1c6184b27964e0d927b1d7c301551f9e01d87e69e8b00e401e8f4487ef2a0c97883f71fca51847e94d419fc60a9480a420d8e86083269ecddd0902377a67dcf6d20fe41f4830975f294e3f72367c7a30f421b3c57c4b4793b20df2592cd2515332dec2408d26888360ec2204a8b8aa613b2544cb97090236ca28cc45b0a321182504cfe5098a3e1a4e5c02d27b222222a3c5910a8d271e25990d092df30746a083831aad0c1e5448d3d1ca60e1c63542efae122822016c2ef005a0efc4e385c5082e106c02494f11fd21cdc8d2844f0dca196c22284711396024ca9996570a4e0234bb890bb04ba0c1c1b18359029a25ba4e5c00d01563ffc2d149c7805a0c4401688c185e22222404c59514d91b368409057097e41ea2ecc4811d450dce1b98f4f1fca17647ea4373a87a3d9c1b9905e824f1204133402d81c200b42dd84190836438c1778607024e1b344048a8b04c2271a404d0e30cd6532c31698af25723e02093c02d0b76106c87182ef001a049cbf18b1f0c5e2a2a093c02d01c216ec20d90e329962a2a06cd6b32ed902f62c4866a805b0bbc070802d0f8e15b42ba821d2fba5db4224844f0f1e3fa423a94d2813711d4c4e402d85de612487182ef01c21634bb6802d2cae024c04d94f127da0364404862f00fa5724c3d80bd275a57bc0fa81272d0520261e490e30e4a2024baf8a991eee3da446085dd1e9e3f149a9953e81b34fb48e2829b31a2040c06c83d2805b0384bb6858d21c60bbc1a28f55005a272c31793ad299e01f40fa95c9008a2c924e5d0e31516202620b8cfa805b3d541a280e12eda163487182ef23ea01ac8e2829b168e02ac3ce87c9005a012440489cb299d2026937832b1532088410e82230ac660bcb0582b11faa17741fa888510123e1c7b1835703ca544c7ba91151fb5323ebaf856285df323c17783c301c20efcc2a90e322be0eac98b976d25725d7c08987f29a1b343464f4cfb888a189a647c2ef077e0bbc64783c301c233eca43985521c63de2647c345191d3de68bc8f789eeb3f948198f7530c6417a7bcc0e12e1616849d84d0d9a4a34ac51e8d1899f70bbc8718345191e0fec5454b85913a116254ccf711fc2589c54c4b7799f62ddc23e8d0c8ac72e14c538b851ef2158a862caf908ed430e562832ca17f3d9c01b8f98991f0efc64750998722365a84bc10b15e112e67f284b91fb53fde8c891c29533416ca1e8fe085df24a40708a9924aa178c2ef841b307616ecb18837d06f2087c10d82232cae0cf49a5832d068a011c1778a8a953324a484c8ff72cae01242e2960b088a42fc12e9823232e2a645a2865b0e3e425c0358ae8a17f3fdc84c8417088a5adc2228417217741f47b68fdd20d64184158803908ca17549918d57072230727fbcff7125142e60359421020643927fbcff70b8e438c12e90990cb6276485c965706f942e620e96570bda582c5a250a9a85a3f72851c2950b45426684c8929009202ac03584170b8a0d140069097214318b43178626a137113c2b650999fee438cbe19894a12f276458e4ff7a0fa415ca6a8fdc9f2b0de438d87009ec7))) (q (ReplayFast.packedGroup 6 0x403c82b88a520fe16c47c089490fde41f27c0cf8127b1252602e82a9145a3f74248913b0172252408994dc8fdf1fbc48d4b21a2be2c82452cf7d2136465c7ee89951e4e00a4006869120fa514c41687d90d4a114c452862f0b8a465c7ee907d0b5a17e4a3685770ba2175c830970b0b46403c36084450855426e7be91971fba26547938029082a418402f909108a6542c5a6913b07d616dc7cf83612101424602f8fdd2e6a41fc9ec80b90b665374a2e8f9e9f7745cc7bc4f7d884e3c2e82b8f0b1ec745cc7cf83eb22e63e7c1af8353210248d48244f0ba0ae3c164ca90a8866b04c419a4201969a2e441c88b8283f752ec22b820103f63eea781d2f31e2d3b6e2f1986a9daf0d94647c4e909da15248bb4c7d9fbe0abc79441e38032078c7854c0593b20de25fdca9100f92fb6b2c91b497bf16f4396872f0de22b32590d32908492526c1d94fb075607d44a48b098b7a187a563c64319392a4e7db8a918c6618dc884497fa71625fa1a8c14306a12a1e8cb8426940b281421349e793ce4952541c6430f563ed253ad4cb018d29c60e697cc86e305fc1b84a0d888e11c2502d1970ec927f6692959109025f345bd463587f618d24f3c5e1083d26c608d979c932b3c9c1578fdc930b2be44f1497fa1da55ec0464503a22243b428185050bd655ea4b4d833052e4ca414c81a323d1254e06894ee929f040caf7494588e211cc3d19394925b2be423847ff9b2612045c8471fac1a3c0a350c5990a722a1a343c1310266424205ec597017919ce2a984608c6b157c230427f9cb2358413f8e2285fb2f3417e8ea28b371c7c2cd8bf708fe3b5a2cdc47b09022f7a28fc7150b4a1ef459087a48a1f190c9c843f7998e071c6de437f8b1e471434341fd8b76181c4ca41a7b0fa1a8209ec32f0d1a5ae208fc4092fad030687c91da80b70bc402d409395060fdc9788f3680ff1e742b6406183be14a202dc41b111100b60f3848118f9008e0168023061e018420d88c100470184016805b0836010c516813d023e01fc130825f0046231406080930e5e1cb41ed8b1d15a2124441d4093aede456c4d580928183080cbe54093958e28341c08a9080ff00b41bf8a050126018409e81a70e5e1cb4016807f0c0e184402d807d0de21b944d8863113fa567c3a190c307b6018409e802d02be047c20d80e508ae0f4c4c280c0834f2814049802d00fe0184516804301b600ac882814306c9047e030813d0c0e106420d802d034e086c08f808d001a0d147aa939d03fa279ca7084ed25ce2ce20d3c13d0dee00b4030841b027a016c51686730b36251408e89810ffe057c20c915b13562a344968acf0c6a253c0d3850f089662e428f84e2929f098438a808d27f2087c448492d87d2167c13096c509da55ac295844b08aa157c4b4847314da29c413f892d202919ce0168945023a024c030841b008619ca4a2c02d068a254c9ce47ff80c2106c016804300d6165403f80ab13022bec549413d805a04f41bfc11f17d904f6030802d00b660dc2a380430ffe01fc09e85bd0e02187c8fb85df128a024c06d83c306fe24a24a2c061005a016cc1d854700fe60dc09e85bd23ee430ca6b8419218a010c1a2939d2696189c0eb98b8827b00b4030805b307628b420d813d29ae253c0a3d83b0b7625143be866a827b00b4030805b00fe010cc1b8a050126036c015841b08324f44072813d0ffe151c91f93bd2b960cb44bf92eb0f3a2bd49f784570b4a159209ec02d00c2016c03f9837145a106c021806b0e8602ac1b38b0901b60894015813d028e301203fc221023a01fa3ffc02d0ffe04740498a7500c2016cc1b85473076106420d804301b600ac88293d1130213942de844b2186535c31347ff80c200b402d98373076010c1a28f5501564e742b084190836010c3ff925709da075c2de884f29c129d6030802d00b660dc20d804300d647dc2ca80ab0b7a040c339c981125d0186339802d01ce01821d2cb310a490a9634b908480c300b4339811d023e01840218bfb29e229d4030802d074a1c94c60916d1f3e403c83e82a51fb930c6553957908f625ba5fdd0e90ce52afe34b8fa48ce70e940168043015601840368a050e4a03b47b184470ce60c1431341f983fe07e41124a8d8dee254a1d2c061005a010c03580ab023e456c016804300d602ac07383a4885762ac99443a580c200b4021806b015600a41d2841d232e1cdc7f491a50b92426c3de842b2172532c83e8fdd186241fa215c06100d600b402180ab023a047c12f959f125d0e9608e811f00d6010c8769329074a06747f48a92874b4ca412f9699044a00ac0ec8149315101861d280610856044c20b8a8d00592a3e851907c8857097c215802d00c2047c04983db0f362a3c016811d023e010c06d802b02863af2547d15f28412a36223845320fa41fc34b8f7c885724a40168061023a047c04983a5082e010c9c580db07f60d344f6842a8a1f0984313442b8226111c228845320fa41fc830906b20e641ec34b862308ca143c2154a0597da00b2030c3a5005a111c030802d008602ac03584170612189a030c02d008602ac0358345232e114c9ce8061088e5d544ac8c8e93231e8c55f471f97f63c1423e8eda874b0e940168f6301261c7c5029421023a047c882835d2ebe26444fe802c940b047408f8ac921950e960168f630126) (q (ReplayFast.packedGroup 6 0x1e2c1cb923921361b861b0970a8c7306f4091842700a62c5a2adc247162d06b608386a482db066c9c591e90539041e0aa878b2472055408381ad02da156c3c581bd001a0d8457d84750c5a07f2199c5bb0c5e532c58f87bd0e6a434ca9486e082db06b40aa81bd22e61e2c1cb816d06664b844a4433382aa1e2c91c8155020e156c0de800d066600349b181cd2f79156e0aa878b2472279a199c23d01ba156a0b6c155037a1e2c130833314b618e411e816d162e031428c81550666279e0d683970ac518e6083861102aa0ccc08394f5035a09841cb856313ce3ec431c937d0d1a2c7c2f1897b14de30b24f3c155037a0e5c0d683330f16296c2b1851988e6105422d44c784c22fea0d6c617020f041c0a381ac820f00a40838155035a06f48b98397098e05bc28c85a113f914663c580290d3a113423a94bb03d25b1a263c155035a1a7434f85bb03362bbc014800d023619544fa41ad820e279c0aa81bd22e60e5c26391b7033206b2263c4c7020e05540de83970a3125267b98b248a332c948b98490898f041c0aa81bd22e60e5c34884c7205641fc7ee85191ed9131e0aa878b1292437c0de84c712824afa4a4c9e7020e05540de9173072e06b228cc62505f106b62489748820f05540838333028e06b2199c2610f1606f497091b7009602e455041ad82aa1e2c0de8a5b1409041e13081550c06183c0838199035a18bc34f869d0b461b1c62d41ad820e05540de894106d5041e0aa81bd02de05548cf860f0c06098401481bd0f16296c28c8a050d3a1a7c5389241083e06b422787f50c5e168cbd1869122e60e5c4a491b5020e0bb40bb83b7066641ea4a4c1a9129129c634e90ed0ca24eb47d8801908ea07a2502c155037a45cc5024a5b84c2012c05c8aa1224128161cb93d913fb542c5bd4519805205540de878b22c608f49b385190c1e180c130862f0d3e1a742d189f5af522cba28cc19b251e250428491a1082a14624f3c155037a45cc0d4824722a206fc1ed81970f9a1f0cbd3854702ee5fac4a4d00f1fba4204793805d28011e2e10e92688ba7622c5c844cf881e01e2263c029297601cc93892b0872f28140aa81bd22e626521b5c355244906b6a5f91b123ba110cbd493fa82ab0dac1cb894913ea279c69287370dee347c60986f11a4e1edc368872513fa20ec54382351a5656dc46588ab116614e469387b7084e0fbc26784c7029e05540d781ad09121e2c79a9111264634842ea85d309f927f639b86f71a3e08d43788d2b2b6e232c45985390da26284bc987c91a2e327c39c878f0312054c3818d21099e58ec27e49f586d6052c1b589e71a520dac6928c131292349c3db83972abe0eac68c89f50786457c6958d1530661d043388d210e12236445995a5080610924fcc4811a4927d61b58d2512922a624f3c397140925261cb836b13ce1f147f491a52f66252441d49e786d6052c4a4c691072e0dac1e083c3075628144fa8d2513f2327c6958d1909f31c3484a439786d613e42dd8397024a596c2298888872f0e5c4a4836b0fe6279c8b983eb13fa30da4f3c94906d62654592439793ce252427c8bdf15f62b3c1cb863d06d60f041e187c92f660eac76d892f1a19279e4a484f906d661541e1814a9293185c27c802906d625248ec91732a160fac5a7494989f218f41b5899502960f041e183ab1a1924be79382a9201d0fae1f58f9e89f30dac52d84f9232e10544ca89f71a4a2a644978a712b2124be69385bf13cd13e652d836b083e100c2f0892f04ba28b48b985c1024a542c30f8b4f174a2e9c22d8461046a1edc295847b0ad22e744658407086610c44598ba100fa2e8c0c584f90912122c2748b9e925f107c52d836b132a3494497894927da594441d83c931a24ca49bd95909293265454c492f86d626544fb8a5b029624bc590894894b70dac0148a5b232e10544ca8d2516f611f4a858d1d0d02283252dc6170052107c52d8a2d2a162dec5a783931751296e0a58a5b2652429a7b1cc3727ce30e2590c14b083e4ca48af8b2527620e4c61b8c3913fb12045a74949ae5a0dac6938d29129216fc20a89e7ac6227f24a4c36b1a4e304c692841f0bc2557cac8848114a6102c5bd824b1292038c091802a925f107c2039590914b0494071892e86d722941b5872516421cdcc6086f11ec6532c4f384269ec73c9c83e82b520fe3d8c8cb8fdd00665c8441687d91f771a5c2bb4f639e4e41f415a9057285a3f741b18f7896430dac45287ef17be0e5c59089e7a32e279a590d0571ec6420482b85b51e4e00d44ca94571fb90e5e5ef8afb04c20e5a3f7cf270fde465c4ca8fdd20fe1054830805f2122044cb9247ef8fde3eec9ec47ef8fde415a53dd5290b45252653d841e872f18bc0fe436b914a3c9c1b59197132a25247c08b2108a616841cb970b024a426e3ff8d9696430dac8cb93d9009e124405c907f114a3c9c4ca89491f0241f434b8fdb07822c840774f818b7e47da4a4d1971fba403c4a485c5028e41f42eb9453105620dc9cc836712520f0ca6589e788a616824a4d00f232e3f74019907f27b25c842d98949105a41f43ec85d728e90dae79388a520ae0dac78291e313cd3c1682b8f271f021fbc4f3d07d056a50b47ee835f06ba5c2c7cf83eb184d1fbe5168f0486d71fbc80790571e4e0dac83e47ef8fde22944f347ef9e4e) (ReplayFast.packedGroup 6 0x66c283879b1cd53b4e2998bef1a233b4c23f8efa9a0f34442998d069e0b003cbe24acba2022b2a67ccb7716ea11fc67c4e6b8f3e1e8c4cb4e4d896a427a682cd050b4535061c78c0e9a1b3d8414cce9b07260a624f3c9e70c95339e67f80d117c930465988528953f304454f436d86da40a2670c53f1961325e1638106982330441c7838119cd317ea9c8d568eab1d546b84c359d46399c1c28ef097f714e42968f008f671ecc3954b9d9b9237cc1c28db280f32a8403c4b8193b24afa5a0c2bf020d2cbe1e9835515752c96009955083f711840fd845a95af57bc56b4b2181d203745504b1dad324d8a0f1c1e3084d2bfe1c58e4c90cf10fc43341e38c36078c199c663020d0806199820083c74b540f14aef9cd60e0c7534ac987160e447294ac198020e0c65c4aa58f5e601254ccc971d7d2a1e61b8dc9070636ca53accc716d611f465f4a3994722e0a306c6250c1929c678a84c51e71296ea168f4e94673e947c982f71e8128ae5c68b69172628f45c049399272349250cc0d1140b28ac6708c07071633d24fac625290527a61f294be93cf447c1fa49bf84463cea4d6c1af27f925d65cd8ba907222d3a49cc47d1a3924be55783d29123558c61a485381da24ea3f9c9090e551fbe29b8efc8df31e1c95141e383c61a92370c6e70df2168a351c7cb2b5d173e13c85ce83c7185c0f187cb005200348bc86a30b7e46a4b03821b0d4e24a4b058ab08d47078c083932d03c645e48d4960704362504494903106f918362d9947904dd179e84785e718d60e4c7534397af52129a1b5d7a32fd50cce199838d13590cce5ab838f16c90a667b08c6883c70e5c19981e3072e178c0de835d020e0ecc1e68941037a61cc0df823d044e053c365878b132a0dac14c8a9f2e22352c938853d05964e3c5bc43978c2e24bc0f181bd02de053c08383cd0d9600a44a092bf153e5c446a585930a7a4254464916724260ecc5bc41e38c2e078a199c60d0052003435187c52f36250435391b52cb23f1c39a41e38052041c1df8333040224a4301860f1282542c3708415009e4e2c1cb9659067e0cf4027800d07f603b406f844708a212ac1288b1d15d2250c0f146e19252041c370841e8667041c4ca8277077e24a4301894106660e5e341810b072d1b8607580df15d201dc58e463981d6015a1cbcae900422bc2199c3532cb107ee2188564835b1424b6b960e82ab04448824107835a3df40838fff035a041c0fd96071fa605520d6c107072e1f1c93081ad0666041c1cb917921c220ea1cbc333072e465c3b281ad1a52041c8bc8d1b03f6467c3c5824910c65d1a28cc01b03c511a66db9748872f109c199cf0b020e0ccc0af821d043645e430b95712e3a5e0c7fe81ad07f60ffc22884430a321fcc41d982f2e120fac619847f169d0cce0d681071e1645e48cb83331f025cb468d8d290b7e187c1fd97dd10fe347c69586d70722423479790171fca16cc2344333820e45e40d69607029507ee0839179029606b608381ad03f63ffc2138107035a5c740d6810703f655c4006861702be0ccc10d82192f063ff48bc85bb0f8e1e1c566976707a6214cad787150e5a0ea4183835508190b8e57f8c5f146907ee08381ad0f8e49843f78107035a1cdc3e38a870eca3fa4bc49179234a438439281fb05c64f6cabc86f106c228d455b86431a823cb47f18a330b5a0164a2e42e388a25e0a0fdc7ef084d06b60fd81ad020e05540fd81ad020e45e4213863912520e5cbaa85c5089e5f742b783d32ece08644ba41fb835a041c0fd9607028d07ee0d685bb020e45e40a380290f961a7430191a9001a464c16b82190f0e0f4c5608a19125226fc4bb41ad835a06f41ae93d9035a041c12481bf032e1e2c8cf81bd22f22b24bd792610ab21e6444841ad835a3c148cb93d8835b06b40fd8a87092107ee0d6810722f224a417181fb08a215ba171c10722f206b4494810722f2107c2f081fb0aea0b8c3cd8355310a0de20fdc2190436090cbee8852835b041c8bc8261017206b42138425009e24a455281fb049a4fbc8bd879b265224e20fdc0b903f506b605c8107035a013c37081fb93d2546c07741ad8172041c8bc841f0bc21b84a6e892905c608740d681fa85c728b48d485750ade187c3e082070b7a2c9a0d6c0b929ba28b413091790436090c35583232fba0f4c17183a11e3206b20fdc0b91f6260cc76a81fb08251b86014824d025245ecc1d95ee8c7318e43e087870ad918e62e294cb072f113c16b41ad8bc2187c2de8b2703ea62020aad6232f5d041e0aa81bd020e25240d641b78caa25aa0d6c1ad0cf205520d6c1ad072e34a40db8d1b1a4a05540de814f193e05dc68f853b21262324468916710ee485468c9539076e34aa0d6c6e10c7227d40d6810702aa1e2c1cb87870f064b8422989e68dc306b431c8783020e0e5c37089fdae16426a4f3d70b0d9a35ea370c6390cbe06b231cc1ad020e05543708029048a18e2370c155037a05bc0db8107072e05540de814f0dc2279a4fad65302a9279e6c98cb51722358c6cd80d10a7a2d049d441b7836e0f0c0148155048e06b408386398b1a18e20dbc9e7001a055412381bf032e06b4083878b037a467c1e181b713ea109c2e2844514e927d60d681072cd5279e3658154835b041c0aa81bd035a25261b08736835b05540de81ad020e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa84178865b07f601f42e880810b363b4c7ef912921050c2ea828c068073016c01c830b06c260aa185c31100b6148c9dd8663088a00e42e18315061600341df83570cb6113c1ff8cf9221a24fc5a9807f08fe445449e826bad1e31a201cc2f106220c2c18a805b0542148c22293bb20563db48408fdd20d641842db803908ca09aa2f0cbdd0b3b166c36b80808a470c4402d82a10a4505b68cf878b018d01a60e395ea80b719a4034831100b605b214ad143170105b603485bb001a0a5430b816d0cb6297c58f914f27ed05b603482950c0e0c5418583110c7a003432d8b450c0e00341d983cb145601f457d816c852b01a418a830b06220bc400682950cc649548f185e1211d0a562dd90ef2e5a195c301869d0b4605b60b6871b1db505b60b68edb0656088cb05416dacd246d2034c669001a05b44b780230e6e170c32d8b1f2e3a3fa404f80970cc60c54185831100fa01a420b8445052901a600680690bdd0a567f4873700fa16745838357302a455410e90e480d3008c20e820d2652353c0348efa82db25bc011809f012e198c18a830b062200340b697af24c21e74224844f21520a540b183612ebe2a6cb858f1882db0ecc1df896f0046027c04b8663062a0c2c188800d0fa2199c0b68a47088a0fec58389fd06c21c04c0a8219043a031cbba4a47801a0c44185866312de0ecc1df87d102da148e178970e82db199c32d8023013e025cbaf8295082e11141fd844f02da148c8568a470655148ea108e4d17fa12ac2914295883a083499482953109291e562948b21c928e63d1832a92df19a44b78311062a0c2c31e83b3079606f4212842706aa113cc4297af145528d65238ce11b2925be1e583110eca198c18583cd077e0ecc8b5835706c210942139885088a44747f4968b065255e451a8a390f560fac23f8c1b18322ffc60a8c1712de541424081c70e8219c40799375059e101c6c0511d862a11142e1830b001a24a432d83ff223945ae1df83150e6e37a2515d50b14554586bbd8f2e8373025c0dc408d953a02328aac717220517be2f7975f0812158a8a7d14f22a71b947db514f90fe49528a6c17721e52dc63cd8b708ec71ea43b1514b89a605328a4c87f287230428a3d87d2621450e4c78bfca2831154bd7513d83d2107a62cc7c70e71255e62c974a852b199c32d895706820a52898c44918221592197c32f12aa0cea5bbcb77010144b654e8504919f233c2d69450a25316b4a3e85faa247187439b512198f2321c23f8b5aa22f3b3c5f4847f1de90556b41815503013b4e29c8ed2927b445c49e50c3a082430a4f9c4ab13e504e65098138839741040e5511f821a4d0a79ec0dd25391b2631586c8936b08844da46339fee5a82192c633064925861318960961f00340148b0e949b00340148a4c943f00340148a1e83bb00640ee4d0796623cf25a1c589168522361f0888c91e700844794aeb8f462baa002c0050d49256e29b895a9317097c4c5498f84c6263a24cc54f093103de2a780f680d301a49e24cfdae7a5c424f9c14913e51a8667e86a11a0d37a6a8582009a2736342988d929a1f37d46f48537198d0d1e4968473068e3cd24f7d039083d02068c0808113dd34266eb8a9a8fdf1fbc6878d130a5e342288ec9bf168d255e1a089d906fa2b144ab511787225ac288acb53127e11fc49e8c7e935326a47124dd7881641d26eacdd72b8a2e9423f8dd4953b087c1118a9c99f327648814b778ee614fc2cd477396ee33e42408b770ee633e2889ca9b082502062408080967f5db405e8b3ea21f3864b6a8e2ca21b26e45a98481127d05ee159856282d305ec0b4802a8fdf1fbc29e85311e014416316903ca20726fc1bd4325864a57ba880d67127d143fe14593c4a1ef164438d9658a1eb28fc562832a8513027c14450f3883a109c03691f2a1e3008c3b250ef8eca47dcb96454b8a96109a507c099051e068450750e993b2168c57c860b052210242f750cd847257ea865cce31a060e1467550b983322c164ec8b04a1570e3c1c48bbaa15347940de809f160d429e0cc91e4a14b2c1c0df509f88121a24238509b9f3e4204261907a9e7743e49948f3aa1333cd4848caf908e901fe03f8470a11f3c9ca858fdd201644f27decf2902323dba4eecfbd21ae12f4866426d84da2772499c14112652b76556832704422b7283acf3508ed2a6e0158f35153540a682f92f11fc9324e6498bd49fff3cd459a84729fef029c7e9c0a500453f1e3e092749f533e1c9788f989efb2ab41a78bfa89a7134ca1c4b2d965a4e22515d72d14553d86a2a90989927324c5e9407180e20442783c6c7272a11d277ed6c309d901e603c802a948f291c7854bfb947e0c9a4eec9dd17c91fbe3f78f0697ef2fec78385331df92fbe6cd8d930a7a32d24eecbf70a662fba4edc9dd13b614ec29f8f069ebf129c80c40c1818210827a7d075096741cc25990569e7711cc238810d2e713ce662480831a691cee39d829e9d2f28fc19544eb9fbe50ac82c426b89d609aa649c47b09022f2a63dc47f1d2d079e0f38c7b08fe324a79ac1091f5139ae037847696e31e742f7477388f62dc23acce6b0a0d1b263b986c90eb13c665c88d7108fe365a54ec0c715393c56a9492549d3b11fc74e4e4d9fee0a6a4e3d7a9237d12fe85289c7097e39324e3c9c721553c2e7af8d769df7) (q (ReplayFast.packedGroup 6 0x171c7be975706ba0edc4cf8605058e1aa45b884171ef11a2634488d9076e61da344d1d90b8e270ca928a750052114c44f8689076a271253ac5c723b202f4a6584530d122ab24e1c6832c892366571845323b20f3c44f955b0d130adc15c84268b97172c08346358da21cda0d3c72b122222d4435842e814f029c60081a7198e5c746659179197a0e3c64f8385284a32e20d3c0a7180202945b58567034e1204664452d84960f76081916a836f10a44c340a78a5a332405388d9198e0f74240847b16d632fc0db810521d637ba296c8d9034f00a466383dd1386069c53a83ff036e4cec54d8b250c69029e2968ccb014e45d2296c0a7193e14b41ee89c30f7a1b4cbd983871971029e05383c31979029e344861d0a5a330405393028a5b14b4660cb6b11b2331c1ee848114ea33240db917b0c6914b646c8cc10052332466383dd08f632fc0db81050a5a43ac6624cc381062ce60118f269583448c539c023020d236646c9179197a06a41c88ac10aba332a46ccc9f22f20e3465e44f7880e5e3cbf7847687bb0f740528a7309ee3324b038a7489ef330c1eec79d09ee0f7485e47e18e121cfc24593e9116623621eec3dd19922ce427b43dd980213dc1ee8391120e32f21eec7a31386332c3f0867d0cfe01f41ee4cc3814a2dac6618a738f464d7c53947e199921f846654b399672330e23f8cbe8fc313dc3f08cbf167332ec53947e189ee55c423f8b6a89ef331c27b87e1199129ce3408cc91672331c27bc48116d602946008a7309ee45da59cc79d24c230046618b39199542f69f78b6a96730e4459c4cc399861e749308c0122f25e0c65e85432b5e3314660848b20e60e34bb8962d193d32ee203834e967345e465e4a738ace270c3f08cc908f6073465f47e180521a0453a44f78052332423d8cbf275e32f427b86898722332a27bc029199211ec65f86850d1218743ce87a3138629ca1a7c79d0f46565a0dbccc7036e10c4662843313860d3c0d38cc90f6e12045b580a52f9a61c460084030812330c11a818b0ad2232c27b88111166122424595a51982332c59c84e9029e06c403d84fda246041a1a7c44320f506de66389e308ea11c45b58109090233240d383ff082e03bca8541a7998e00a453a84fd18021a048be81a70c36041c20c8471085210c4219834f1989069e99d86811386109c20e80a9080e102464f81a7199606dcbce41a79986100c0148b6b0472270c49888cb11664b941c78cb9197a1f340d386550cba0a521a7c68100522dac11c89c30c2e186c301860f1996168c083809f083241d423b87e12bde0d3c4988cbb217a231a8bec681005218d4bde936313634e740de44fd805229d45b58cc722f618d434089b10c364c4420e8cbd0806101c661818b2446232c45984fd2b4a1c0cbc68cca9363327c4d8841d0c2e0e4c66549b1993e1a044e184090726332c4d8979d0c2e165c4b5517b8d02044cbde939d01de0ffc21386170c3645de66591758726327a31ac52b0d02270c31a9173886211649b7909f07fa2cc231accc51bde14b432f8635198145be2449110812302940488022a25302949679128a2d702940118128a29f453c3db95bea29f36443d88d92a27b44f42135143814a44a60118124a23b073423b5115ac820de436185a2a1a71e6c86950dd95f658c2869c0cb1e291f9e7a287e69f9f3f3ca9c50bd9172145a802c7bd0196196480250b3814a00a4b8650b1ab8e30da785c7af0ed128d651a8f0aa03f44442838a39289117fe2a084930bfe15cc3cf95b2828b46f48df8145037501ce19080729cd75124735829e8223019c088501da03e407485e44118822142267cc22119f142beb9b905c811302248dc949ea1531e6cc5946378c6e0baa847c24d25953b5605c8ed4948f1df43ba8a46868700841a194cea1070edc2d29877250d3d8e05280291ec540c601891ba8faf0f8402f87d6a03f17542ed901ea04300bc01b8f109ff316bc2d3908a8d8b13fc2f486c50e4517eeaac85fa95bf2b7c0dd44b989723f9a206c19531450916206836481c30ddc0709224814b02941224f6988a2426a122c2452ca206fa689cd1319692a8e1108aa29ecf3efc6f54b2b96560b22666cf690a7614e466645b99ece3a8a0e0c5b903812a8e9e88aa29fbf097c03b802a9ed337d429f8cc69ecf3a4423d8ea4954727b4b2f8aa29e330d5c3a84f038e9a569a77dd0dd1df642c42d790ae9df7169c2d490b29da714c49984e7b86ee0dec2f5924684a7094c9fc47df8b6a1f7a726c79f0f32434a672ce7b19ca14dc73849cf8742273caec4d0f9ff20a8c8104a579bde343a2f7ca570bdd31ee52b8c7b04622f4a5e0c70b178133e6111814d1e69338629b853d1b11324e2ca903096372c6cbb14c7b94ae17bc6384ad395a65aaa032c0650d6a223260cd47b215d305e83694bf130d17762ee8fd50b5a416a599c021092e2cca60acfe125e6416a5fed05f25e63f925a2c2a11e9528467b492f31421296e145937c948f19644cb4a2b880e24b24feca5b1ecd27ee150896faede16da333cc932ada120463d465788c6120a2f7c23913f516de82b92f31fb90c4618890588a473c0c7904311a5e63f7a0acc79b24c100e6334803880b7003c00d8dd680730c4402d8523277600e430e8fe902b21114238800d0e6e0b24050844f234a02644e997830e4a) (ReplayFast.packedGroup 6 0xa842cb826101c62bb40968ccd023a0edcbf590811e4e526c82442b382060bc4248894f01fe26d4173810105650b0e081810505e2124407f82551f620b9c16581010446087407880a51fb20b0c13e89b507420324c17837b22361e6c0f482fb07b63f5c4228465109a0c6c88742c3823a0bc45a042b381c60d2212ac491023a032412a8fe31fc21a5c07f810302020bc415982cb020a00a468882fb0586211469b97171add09562d6825501fe040c08e810105e21244159894f0c423ec417382cb020a00a408988971e5a3cac792869707c60e846888f1f05863c6c69b8d6f0bae5504992846711be239447188551052228447686b90d6e121c32387ad124916b62d985ad2111225e1788491129e163c08e821d18fe225c579805d19ca4052579caf318fd225e08e803302261a5c44b82f1201e34464a7858f043a33961648d1098ff03fc081811d02020bc424882b3129e163c1738105074231fc02f805d20ca404c209911b13690ace15094a9056531fe089913a95e7044cb4f493d95e63f7a057c3e3015e5312135c93d04d631fa185cce52c2a0c2a2fdc095013a00aa2d5c05d006a16ac2eb85fa9f6711dc3b94bed8bc62fb2013c0270036059c7d94d4f9e6a11ca281c5031a9d1f7e01480a5184900fe01f84c50fbd1926311864898f3321c63c847b190912de4ee84c3096e4342055cff701551f7e3ef952e8dbb422c35a904a8113017c04446498b5e192436e5041905221eca614fff88ca188c446454b8a963fce2e084269047208c8ab4fc98062568a7c5c671063d3df67fb8106865b42b41964def8b22522c14e4dd782621ad4919459f8b2e167a4b5c29512d534461ee9246935726ac6f740b5820a02d253cca792171181629a860494eb284c53a401d803a375a4cec61d133933367fb92c698f73fdcc2546378c6e4b6a344c5391a210c4e189868888231c7420847e787de1f9a2f7cc7b0ace17ba091cff7024530360148ccc83bb08ec2b38c0d014a4332008c01103b907f630b81fc868f098c1a34f5d854243ba783d64122051c6e38d8f069687010c7ff459f8b3e2d0a4dbc7ad1eb91e563ca89b69baf003c6eb49a5a08243d2288c73f0a5e14423e2c6810f8a5e8c4d24f79982602945bd4acb9596531a780c43113c539d637797849bdf1c5c57e47138f8e1ce487087129a2308d410547978f521c2c3cb4d0f92824e221b7c61506dd3396114822b045a2d5a666cff70c66332ca6583b730ee0492665c5bb2bed332622a912895530b349d041d58f5607524cbc6651552265a663c2a10045331608c8f2a9983029c6668de30a7a377265fc23d1f651bce37986110e6d32f60eb84312fe61fd265dc5c3007219aa136c0810b3614e42998d1104d920f61b281f5286d1fe63fc912a85f316b434b883d05f1233e2eb88ce82e305c4c15499f8fde267c6054ae78e7e14bc5734a5584420874104498fa81a3eca216d11b131e4f12202c8870faa017c232842d080905a6111837b14a902d6006821d044602d40868169163932468ed837895232a4464841a183420dda65cd1f73076301264fd09d1969320e06f800d166f025c7e84af19322489255ac52723a12a46780838b1ce9298e31980388d3b1e743d1869d166d26ee3e5924889833e7c260907a832f60ac4dd8737037a0d7c7fe80a5001a08f40dd809f032a065c7f4933f1476298c20b90750d8a5464227975f28422bc46ea8fdd05624f6a531c73706be0834baf4a3b801a34242b149bb937608f40dd81bd0e5e181c04f80a517ea003455083cb29ea1cb4378807d0c622a4459081dc937719e45fa823d267e0ed4052841b08323ff457d84772a125dbc1b2808114760d4202bc3ff00ad249e8e086c5814a00345904523814a003455a8b16864b11c41928472858b0b14083405980b23fdc98140598cd2016429183fb0abe3fdc96384e3020e169430e86c51375148e32c85bb1fee00a4b288523168e298cc1b4523acc62d1a02cc25f1692485c0148ff704be0fec49385e30962044c0928b192106434c14f82a100b245c4291913b2a963f52630c29d0b220d4244ac895071a0e4c742489598ce0e3c6304813868243da363c7c91fe51a7e0c582290a6a18140a98812852b186c14a8603005200e430b869f0d3a16ec00681072a3e106c0118097013e581c365865f02360744bd486c72f4622541b2836d02de44c425f42958c0600a401c869f0d3a16ec006810700460f9c14a4c59a10241cc25a907a8fef41ac2d987f6980326fc4c8837c96e30174089969c82c302940b08b2485bb097413c827705b60d3416e49e78b62279a2fcc5a70bf24bec8954b3396663e2a5b5cc8719062d6a591c27112511e263c48add0e961d243044ae38582008a56ed7270f1129ee15090f094eb0fec3408407083a11c4ac0860f0c065f5a520c213022a07c24e2c0450375270e7e48d0e933f0e2c67249798592041a329c7bf0b7a1dbc329869d12f229ea27bccbb09ed236662c98c1163d18160e49202894b438c08343438b8e41041a189c5158a270c341937d0dd21e1c1ae879d0ada426cb2580808687171c1a1804700aa0d4c1db81e3133e2b721a1c5c706860edc4e143438b8e3df43178b23065a07641a18223076e267c1ae835f076a0e9c0a68a410c0a046c25297a9093a1f2c34f856520f65c2c84d94cc8c0b))) (q (ReplayFast.packedGroup 6 0x1b5212bc11f212107ce0f480470542008c05286a500725d5a0f4c1e9056a0aa480941e99e360aac7954193a89244448ed4183942237520a6ca6330a904de78c83d282674ef47d88324825f0be4990947e821f16c441f885680c70ae48fb405bac0e45e4031971d2eaa600402d8d0319d649843cd838f21965534655405b825e018c957980100b63aa477b87b908fe3b44bd794ff21f2043c346852b1dda10a40e488a31bc604cc43a886b0a2e0b647464133a51a3aa202dd80100b604cca9c8ea48267016c097980108fe54e47489801025e016ca9c81330a6e1cfc0e48063049243e421492a9118622e440e8919011e3a7c3d5822b148207bc3b4814f0d2a4cfc0c9413380b604bcc00813708fe0534a7f95391d41016e0978063014a0034b8e8249300204cc09b847f029a53fc87c868d1d423bac21a805b1fa24cfc0c1414db002631c7644137b002631c774413390de240c43a886b103621b4b8e80a503921cfc29b92a72de25e8421490f9222e1ea40998b0d1d4a3b3445b84672722235c38386b28267122429b822b08fe2b9474892611fe21e6c8c1930f148200dc09991a1099602bc0c78ec6825f4abcbaa9801014a06a45b98beb17ce631c5f19179179a03540528beb16e602940a640d58a6e1cfc0e4822d10ea21bc40d886b12063fc40f892a70a2a3c2c099864301a9018e95797553002029409b8b7317d62f9c4b88bb303d219c407e91792f5e2f342958543045a54e45f1887510da132c8c1930f103621343218ff1063a0c7c01b812f00c61fc209bd71d255e5d54c0091792f5e14ac2a181371a0633ac1c28ce3284a0e3c6554137ae3a04dc7548ef71c723be4776847f251a3b4427b8ee5039203cc1158875042e06447369425071e35f209bd2610f361e9cb8e81371dd23a847188eeb08fe54e43388ec910da13dc76e8709283e3a1c5248183870a399209bd2610f4e09240e481371c6a3a9407990350996053c0c181ba826f11fc39f822b24c21e9cb8e81371c6e38a470d84f72a724c3c717886d0d2a226209bc0f3039208ac09b8ecf162a3a9c27b928d23064c3c81a84cb1dc621d4066812f031e21ac05792a6826f19c4079873f039208ac12481a9026e205443681ef2a72053c74884f7267e3a7c0c9d3751ca504de33880f30e7e213445c87e511ae46248d992a70a2a1c24385944f00c604dc449819283d34abcc0080a517b62faca7f8be30e7e07a427b8be083d360040528be7176619c49578beb2e3a2fa43d4975516e61c2446b886d22f20536a9c8bcc823b014c025846081ff32cc0688d2681130a345fd406581ca017c026825d15da0d74187835300ca0884111814d08a207a41af80ff014a047404491ef1d7a2402044c30f088e1144244821d03e615bc044411d861e465c1af8101023a040c111982f050e18744da8ac32e4e1ef449741f3843a0f4c94a856f14ad07a61108223029a12241e19557078245e43cc84470a4e295c044c0a707de041401480c91ec60fec8938153099207cc40e88ac80cb09740268aed06ba08841118353029a0c3c02f811d020a087405280c900ca28b415c837701120f0c8ad9557078245e41d587a7014e3d8c858825727ba071c0f48cc124fd095e6178dad071637020f4c0a7092e126c6d88a57102e36ea044c22306a60c3c0328a2d05720ddc02f811d05720294143890080cb0474213405f8226040c082811d05e207a412e804d15da019412b80ff00be476c57b932880bf044c081811d05e207a412e804d15da019412b8223043a0cfc73d835d0542088c0898103023a0bc40f4825d009a2bb4032825704aa0cfcc17836706be022402f8f2b0baa3c8a02fc11304b6422c7d19065209600c49a8805f2c91096e05280290baa419c8348f9b0d2e06bc3948c988113095404486210566096c2be904720960a9478f42b385860acc7968f231e5e3c7c7fc947707c2234a161d08921161b747d1906520963fe49a883e1104d0ace1598ff90b524232159c2a520ce3e6c34b81af1e7d0a96152908d1f4a06bc3949030854b1a5ca3a95a311be00c40958fa7000e3e5a044d4d7025a022212bc35f04aa04b410e82211eb626d4bd59449054217441ae8353011302247968f2b1e463cbc78f8f1d1ff218941f0947704b6234a044c2571df60a9415980891f323e94aaa8f9a85674234834955520bd022601882b320a21ca404442b3898a0eea152d08b1f46412c1ce905a84af111c228825720de3e8c832902f016600c412c87d684af095c34b8f0f054a42347d29067098627aa12bc257211a3e9483385a91f91095e7fc94751e7e237c0d787d51f3a51bc7cd4255857228b2032c1e906be09540f4804d05e20474159827b05420b1c1618415088e095c032906a84af41a4838901704ae413a032c0650b5e0d22032c0650693419c826901508ca095e1b48aca80cb188c12b8f231e3e3c6c23285db04b6019212bd00b201e41842ed82571ffe1ad482442c385e207a4026811d04ba2bb452982b304f60b1c30582870586107a173c2e71592315c1c28c6a85cf2bbc64442c383d209740268aed0202047408280a508260b0c7c183eb2ede315c635838519110b0e1ae81e8856717347f9425586a607a6178811d020e0afc0818105023a0bc4248894f01fe09540838223136a0acc080911b03d260bc17383670586) (q (ReplayFast.packedGroup 6 0xccc46981cb262e170c402835706be0b242ab8029001a0f3c32a8c5b04460674a8c8449002240e2402c8d306660d7c1648029001a010c06e988915f916462c88029001a1bac37f8ab08b23164434183330f421e7446987ec8b2300a44698333000a19f41b0867f0d020f3c2c88d0b0d491fb61af86b88b231e8ca8783670b121b0c3608b03222a5ae4824907d1f3e418483997b710ba216c3f68831100a296479391d31fb900164698029001a00142c885970b12269a002c029001a234c002433380460ccc470c8d30d49237ec648c2907223592469c61b00460f2c08348ad92ae2a9a44cc18b2b61068614781a0912f26a461e943a89e3071c16684f091271e4c18e4859815218744ce82c890af091c4c6980690ab0864c7c4845aa3e041a41fcc0d250d0bce8218f8505e63fea413c247267d205e08980390e4a1a441508147102d207e1fd9486902f17d415080231e5633147b891d927c51fc616b861f08491f5e87281e88fab1e743d19654898312c44f6901885db130482b42e985d20bb23e2c029001a2a6a3d3c0df204d1ace35993d88bff2ea42ff8b968f13423417a90328ef700cc7894771886e250a3b7c24910c51ace17886b326ce12423b3d4990ecd1da6822905520122164828473381724e72386c43312590a6e8e1829a8dbb00a40068ab087d30c641f48ac48dab4decb3946bd964206ea329c76f0ef2194c78a46b985820b2403596908d6f1dec3b887a48d67080c9ec46ab8dd21bec57c46a18d423cdc7ea46a1808200f47cc420992c23af204ec23d04125464110809d23a9191e3de87888c47041c30e897888bf117c8d88f728bff0e2c5a745fd8782029a2edc1911196231c45987e52be206322ebc29515c117560fc83d28ba316f4bd185a28b73092412196ba8b67170c3bc86591a090c362ff879b0f320c322d6c5b52a5e483443e858111c103662f580d88a2b100c97241b9801e00640dc41578b5a055a264c0a5001a28fc16d89d680cf08f4052800d0446019c0848ade813b0294006809d012a0a92261c4c3188a13240478bb307d2145470d8383071a37fc69787170c3a142c719848108fa16cc71a8e290caa19743e290e88a2b023c5d984c907d245e471984810b66145471a45b38992023c5d9848108fa38d44918e288b17066c11e82a5138a458a261c08f1766162c71a84c92e3a130a2d4c61d020d166651781e88b17132430b86a509920fa428ac65512d513262648e37011e2ecc28a8e1b07220e3c1c28c451a5e37fcb03861b0152437c7198cd508fa38a4340988f03da38e228ac4c90d22299c535808f17661f342c58e33078649641d58e3919aa383484a851501a21c322c5c907099114561e183ab1c72268c70644c99c6e023c5d98e350b16132470d450f81521092264c391071e0e146228d2f1bfe5094261c4811c650bae48f8b3a811f18cc0478f7c85b33fdc5fc405f80be04a2143c02b0942251a07bc7172fc5023e04783e901ee0a1c7fb81250afa0f5405282e70dca1bd437882eb05b10a1e04780f71fee0294143828b09850a1e8ae83d5014a1aac14382e689870f5489182e68207418c64240f781ee614c6d040f7820603dc04780291c6a1ee40528c450466130c9458e3310de240ca568f7525ee14ac718850f1c71130e0148e35014a311404783e91fee0e0c6ff871714a228a41bd8e3931a20cc4706881f08f633549a78e288207023c0528c45072238da07bc08f014a31141c8861d1c6d023e28a84c32ae20fa428a84c327da386c01484c90b723a8c2cc868d2f9a100c4f1843301ee3a840148ea50f6e040c047929908123a7c675897b135e18444658a5111664b9472945999d461a340148ea51d52190c0528c6b046a2b9c7808ea08993145426193ed0991145628a802922be162e71a83bf1b420f048bc83c319aa38cc71c83ab0c8628f470645158a2a386a2bec1030516566c0e5987b064e430c7fb85c11601145639280a50bce3fdc0818725014a0b9c145959b2a4e430a264c6331b89130e753915f1c6d12de9e08ef0896b240450c8b528937029c116822b1735121e25b89dd1f4e12d47dc43e383923b4a186d39b09265d6a175c2eb06be0b22175c30907c20c3430e97eb0d7a1afca44861b017253ec17583b506be5a5c580915d07c61e92186c3e10c3a0c321f1c24d04961f42186c5bd07c2186c18697eb0d7a1afca1c9489068602e4064830906c20d7ca7d82eb16020ed41d5959b0f4a1e9c3e883e30a56150c4808a05127e0b9c8678643152225b44d044679dd23bdc75291831a010f8ebf59489061253ec1f080b905d60eac2de94390686566c1b08f4f05cd0f86184810687771b941304323864617f21a1c309068509861308a9286931a849ef85991dda14f4773434384c20d0c11e8b210b150d0e05280b926ce26c2192d4f5244e1c5c1ab83430e660c921a1c617064b489c1aa871703323d641ab81972fc62c9a17cc2b706850b665629286858745e4930957106150ace37486fb0b450aaeb498916854b08f44b2425b8332074a0f9d2c3263507a6baf835f2e1607cc15081e90046096c1af873706ba465c181830f008e105c052800d054a110c58391e517ba11cc10e840d1e690a9615081e90046096c1a991fb0b9a0d7c39b835d1f5a0fec84d836c851b2fa477a84811de1096e1ae835f06a6) (ReplayFast.packedGroup 6 0x150c2b584ad082611d41e9822104460ea49e68648895b07642a1855300725d54008841d2ece532cbb684b50e6e45e420384ad043e01d432444ad83b2150c2a980392eaa5d9ca6580bd002212d439b91790a0e5f0425681bb0292192225ad7550b86076401c800d002212d4bee8c970d5a6224bc482d723521f2cbc583e70e7219fc22784d304361d64a6946adafba076401c80bd0d5a12d4008835f15c51ab6b8e98011a1512d6bee85c303b200e48bc80110ea225e403583d3096a0d5c72694cb017a1ab41d487c704324ddc685475183b200e400885cb056e10942138077096a113cbc1881e8d5b076465d862d0072170cb2280110ada15d456695af089e0874a43809b083912d62e181d9001a0044c44978923521f2c4dd862915625a6c10d86c318b50d1e25a8f7b05cd004600881d999925ff2008c347089e150c2a985bb052a5f7401c976729965d548bc81d930aa0044110864901521e2a324c039290e0f4c4bb83a906aa5b3c80c82e683b300e430e971d14e50046bee85bb052a00e4b2294cb065645e4335862d08ea0d1c227855308aa5d9c05e800d2eaa6154a4382a10bd215d43cd8649043e19341e9801103b2567481c8507227a3c1426088028c9b02a48cf46498072031c5f983d312ee5bac81c8b2a8bd300e410c824917e625dc2e9c4b513f90d1ebee975522f25ebc2b697830ade1e6c10c821b043a00e42dd82952c8a19ac316847530aa0d1c15d837d0a332d4c49f847f04d50d1e01c85bb052a532cb22866b0c5a11d4bb698552ece0d1ca5d8bf307a60afc32783a8868f0a5401c85bb0cd618b4bb394cb08b20fec1ff881f07a60ea4b8488368327476c27f819285df16ecc2b425b8ba642ac2f440898b7e013c20a841b04b602241fd844708a2114c07380db01ca0bbc08393470c16598c3fa96632ffa41ec1a483c323de2bf4052906b20c2119413542ef8112039c20d84fc81130fec28c860b068e0f2c22383cd001a106c2df845101125ebc8cf87f50a4102262df804f082a00341a3831506120f2c22380df0c92114428c861d0c16186c1df830f079a096c20d80890ada1e6c3cc879d0c760dbc17794468113003412887d101120d242f0c5e121ad02263fa89d51286076c0448aa28a3310541a38309088e1464313464995d6583a28cc5bf009e105420d83470796111c1fd8451079a00342f187510a322754290c34920f514662df841508360fec2f18751009e0d1c18a83cb061e0c241df844708a2037c32683b3001a19240de897f04a21464598852109560d92324c5bf082a0fec2f1804f068e0c541e58309088e114406f864d05e23e04348971f13821ab484d907b210241fc83587610c911d4622897830fe1193600683550c4e19347828af11db65d3434190dc8c9b5e9c4c88208868f106c0838347040e546c101825b07f6426c30d8080868f111c027825b083616fcb4b845308a20fec1a3849d0c9a186c15f835d177e20da326c64d0c36182c59294bb2ace00343a8982b106f426c401c3eb22411d461aa81810ea22bc41e9829f29f2549224ec41b020d0d1e1fd845108a6013c32684472ace096c20d85bf020e0f0c8bc800d0c36182c3fa8349068e0ae449b8dd4868f186c15f835d177e0fac84d8b6a84b7127412d800d082a013c2df844708e20d1c6a78473125a1b3c11082232add127612d800d082a106c02785bf06ba0c3c1a98107224660ac12a8803088e25142388d4f13321b3c228849d21360b9a401c00d082a16fc223892c8fd34ef47b0425b882a5fea0adc03106d206bc098815b04b6200a1f0c7e904b720dc09594852731042e085884b0f7e1f343cd8683005200341f08983216a1d0c448825b14dd224608590ad0d060f844c1810b10961e6c93882db0e86027c57443e18216212c3e6879b0c3661d4014878b24e20f84a858107060606f44ca8355244a174a085c61b0046041c44880eb0d062244a92861b10961f343cd98750215224630d802310961f34c3a80291bd1042e494810b15d1217630d802303c5212e14a9138906353d401142fb81a20bec91b884a8bd32e445eb8381178917464de83d287f3588462d4333852a1aa2166c72d0c6217420cecdd918660e446e14005800a234c9714005833a234cb8588e10c7a00a42ab800507f225d419988d3059a0f3c1da81cb001a30ec6fd8dcd1b52370411887af221603cc3a0887510da4c4c466852b3112299498c935d12be073c3448ded11224ab40be86550cba1134a8c8b0487f30ccc46982cd033a0ed41fc82c10522072c2f4834102361a922f4c36504064f6498b85a087f30ccc46982cd076a00a4006827304ea0d4c0d083f90b22109415b8379180a1954a024591a236104c2f48c9087f3072c014800d2ce6622479e8afc859b0ed416680050aae4c544dc802916a64dec40242cd800a155c98a89b90052234c352890116a6067419982a1001a225c23e826b076a4c5c79e933b20020b342c886a500520034348902f20663e4c2bb88e511ce220c41a83f9126a40947e58445089e01542298bf12f9d0b3641882cd205e1ca4819483198a20e4457f4591859a393c742419d91a61a940ce80050aae4c544dc802916a6164419988d3079e11f4135835f05820ed49bd94491cd6636c23b887f089a1124110821d11e1201623e826a833b0d8446986a5076a)))) (q (q (ReplayFast.packedGroup 6 0x1412470d7ed2291234e1158a40918b1ef456e48918cca291a070c19901c121ce7e98ab2900b2d4c40289b890970cf41bb4837982a1ca45fe47ffa0320db23e1c4311e75145e05e976d17090f766f78700837f11d43d092ac80eb091c03a81be827304e46c9917907ba145c09c97551b25145e42581392fba364a1eec13910e6364a09cc7c30272365c0148b9108fa234a09cc5171b3604e465a88371a521eb42b38bef045e190c3ff847b049635c409183dd1fee04147f68ed51a72032407181d530ca35546c684311576447c5894837877e1f0e6b181390ace20dc28bc3b70ace22448a78d97027232d41178d55038e145c6bd853b09022e440528c2702a6482228bcd551122365c512855f0f86358c9d4887510d60fec28b88c508f635c2462c55f1f1d145e09c8cb50ace363468983e30a2e032421484588f8735541e68d291122365c09c8cb50ace28943e187ff08f6092c6b883dd1fee2ae469c8fed1b1a0324554489180522e44984847d1ae104e646288e11b2e00a45c8847d1ae20f046b1823b263a224443a8139119a3634297820a91c3159c16c87fe91a735c43e681f6918b0f3c6cd4891912221ce98a8872912335ec9a28d9290e71f2c43995b51b1921ce43997dd1b3521ce65a9607184e21cc4838d6290e754e443a886b045a072429b930f2552460c401863d085203246bd855308b9212e4258d971b36358c65a887317222244a9c824910ea21bc40d886b12065ebc9bb88c50a5635ec6c696f11fe212f445b48739096366c6b18cb52a7221d440d80a5184e3fdc6cd8cb52ffe35ec29f8872912322446cb48c5a9fe11fc6b848919ac654e443a881b184e08b44488b9108fe35c427b94ff1b0a36340c585371482132a448c24d112214ac2b748919ac654e47fb88751036309cbff8d7b10e744fcaef484b9ac620de6c98bef23c1200ea9c932f14451fc6466909480bf017c09242ff81a20bfa291c78b24810cce05c969683ef1a04199910682c303b406e894d047a07dc0b085228ef309cc0238106896712cc83d471f846e08c463946e387ae4a2c38f42618dc609823b0c53f271d1d6614584ba8da71b4c2af8e748ea3439419346c38f3e1ab61aa837a8d470ff420e467f8c0640fa33ed85d06c9193eb5b800d1a9d192648f8fd0819f1ef4067463988b2116c3c3856482bb1b04542403d9e9200f40ae46198f7a032c1f240379e8a3d4c01b8f8889e3213443084f08bd3297cb67965c8ba308dc2bf40c3a806030c11245b9a78a24f4b07426b937209ac23d893e8123006400788c50122559c92b45ad8f6a1ec46e5457f8f5e5fe47f74575a6525d3423b413f88e2353c09f86ce8ad70874bd6454190e623aa281c9911e0d13be0f48562896b24b423986c10d8633e2256c77302a600b200ac01517e9128e39485ac887b3fdc8e9442b8d2e3fd2060c4210182512216ec1dd0b2633c2149c29305b9079e0239892805b00b40f34401880218e2209c10b25610fa615d802287470fa4195434b88625fa21a3cef51d4a0e3cac383911af2321c1a394251ddd0d1eac38ef51d4a0e446438199071e35e45f382370f6a0d1c77095d10e4243fc9e28e8b098609f415d80f32d9a34040e3910b13a221b43c9935c868f3bd427785671d4a0e446439587291606641c78d79161e02a41b796cd1a024784295853d0a62020477b8ee9087a3c0a186cee90392228a17dc07d1fa21cdc20c81bc85c3150418642ab8aa22aec1dc857e848712ac9e29436844f01940944149829258120ecce4d0ef25e8c2d9401185560b5c2248011096a1cdc15591a90486076401c97892e160b5c22a821d04360864113852b0cfe19f43d087a313765e2c3e59607001a1974351811b089e109c20e94d300f6008c3ac84a3014218642dc90390d725dbc06382651a062fa46f082cb05f50aaebee9755002212d439b81d9007245e400680bd0696171466585c7083a01b417084550aa6150c22482ab068e008c57180a107a60744324879f0f321e841d185751e0e08741959448868f1cdc00682490152027c58381bb2e165f04215841285570764170854300720d2c66580110b8a1074036976d2eaa12d439b800d068e0924054809f2e160aac209c1e9196a365c6c68b911a522a0c6cd42abb0e64ca419082aa868f076417085430aa600e4baa845500220d2c2e285c7199602f425a873722f2008c57180a107a607d4be0968303024eb409d88f32c3e0d1a170c1d900720d2c66580110b8a107403685c72eda5d5425a9179001a5ebc2b6856f15c629ec3cd87990f3a086410d821d07a61744327837b075251241708b3b097e16da1a5c1d92eaa004401c917929965d9c1a5810712f2109464b8077125d0d2e0ec80390cd618b4a6580bd001a00441a58413089e11542a1841d095a0924054809f160e06ecbe08502895b076420985430aa600e4baa844f069601acbb394cb002212d439b9179001a008c05081d10c91104e1a5806b03b200e4bb394cb2eda5d548bc856f2e7608644bb829e8697076401c866b0c5a532c1a581d90072532c8bc801103d25d9cbaa84b50e6e107403684ad08aa104c2f48574895b004420e806d03b200e4335862d2ece532c8bc97af0ade11640118ae30436087455785d488271e6c008841d096a1cdcbaa81d9007245e4a65866b0c5a5914bb3976d0aa6) (q (ReplayFast.packedGroup 6 0x241a249c33d255e30e21d8c3b107a3377c24980a707a248746e543d187860f42249c3cf07a10ec61e883cf07a2157c05384f9067a30e41e884931bd61b848d084890e3a62640a792f5102a459c45c886f2c264ea46df83b11b951c7637e83d08dc30f44526879b0f3e1e8c38e88e72a9d124e19e8c39149a57cc249871d2956138c21b86e089f30cf461c83d1149a0f3c05385311bd657cc410956b0e3a1b821e8cdf907a2029c19e8c39149e292c84a84f911a236fc43b95d12a7236d46e5885722ca37dc05483891a4d0f4619e8c39047a05bcc62433d867a0f446fb83910782372a3c7c19f07f627ba1e8c3d10c3a1e3c41885a907a11e3e30e8d27071a372a1e8c3d11be253c46ef878f0f7a1f246fc93451b950f46baa833d867a372c1e883831b690f461e8833d2ba20f4a19ed179067923ceaae8dde867b0f446fc8df1014e23cc6ef89271bee285c4638861067a0e2c6da433d867a446a493c7150dee1f2439a48f3814e0f446fc853d04521a240a988c922ce484c46743d191e61bc43de83d0920f57446da48f39bee23c61c883c31b950cf6198833d27e636fa476ca4f149613e446748eb8c3a53c2467c3ab1b7d22c61e78df88ccb0c1c316803910e61992183c03910e611c434283070ccb40f420e430788e6088c10e8873060e1e1c01c86f91cae1162183c87300720f3c2388473043a1e741ed878700fe088493c810904464ef400686650c7224b472b889f273a3e84960960b16560c1a439c039001a1714222909f21f211cc496810907fe447c239821d044204cc1a697ab0c4d219e2e38acc908b32645638c3a90872c7c39c47ff96c62d9c5a78b5503aa2d423b7d19703c5155639f869e8a9305f406e4441a33e1e2c3b743459eaa0d14024806b005508b61df8441079a08b2220c03910a60fec240844108525b2c22b8d5f196215242aa8d888883120401c88530d220fec22085631abe32c428a8d890fae0f346ca47d7aa72564c954455587f6261c22b80c90abe460c6ca45158a925fc2220c03910a61a441fd84b1001a016c9bb95af0aaa297c33996cb043208743cd87990f3a04e406480df01d614543eb844108062ccc65187ff2b4a361c65691831ab51ffe45888bb0722329c9548d64888311dc220841c8faf30841c88d5c8a2b297c09c84b100b6154c23f94ff05c2149460e85151ad21224880422d8072214c2588b830fae08b402d8a5f169a0fb61c88138845b10a45c18b69045a1a442b1843117162e0c5b48b9325520fb446147d7970600e44298b6907f6261c22b80c90abe15245c9918317151c6e21898508a2b35cc62f8ca8823714ac28a85490a9e1f5c064811b22862dea08dc7d7019234ac69280a7045e120449c8d2708621f0c84f98db0d02100c2038d210416232c46888b310ee4b94a9c8d171a361f3438d811b233610540fd47d79a563494053822f04162324468916710ee2414a9c8d190756346a3c4d1b310860c72296c6050f22226228acd250a5614548f08d1a8a2b0f0c69180a71a4a08bc2958d2b0aca145495488b91dfd14560538d2b07f6145469289f70852120449c8d272f9e078c00a80228a2b1e246908d25045e14ac5bd85151a2e082c46888772a7214b468d47898f122dec0148c7b2b211e266928481127229d4693451583221c3c692822f0052349c23d820b136e4cdc68e88cb0cda03c4459851508ed14b669280291a4e044c7bc852d1a2a19c43c481390e7e608436886c68f1308d450b89b7118e1c2438588b91a42345c8b796f08d7b1c5cb2746878a7a13e406889048197032c8f74651a34263a420a94048b1f3edc8d2458b814a086410f8b1d23a91626052816f047a003435e458585421f5a260c58f10cd0d4620f808908490ba6010893284f73d34083415786f20d048734057878209ec1e783b517ea08f40dc80a5001a162c20681bb01524cfc02b819702ae0d941a88c610a8e07960f4970b0271055e0cb81e5014a06a41ab946b291221fc65d9873161207a47ee8f9f0d0e055a02bd003047a06e413d80a9079e015c06e83b509821a441038bf5014a00342c5933f0b0a522443f82e90b1207a47ee900f20fa00f44674589852a3dcc234458597ea194420681bb267e02940068365139e12ac58384430ffd13065fa933f0e860a7463085850bd60d94a5883dc84f7015c11e81b9267e0294006982b17ea162c8cb827b108a172c2c498c109820f041b640dd814a003402b823d037232fc06e894c80af027c1e5877900ae027c49341b9814a00340dc43e1af560b1a189c43508b507fe042813106d20f82088c1ff02c221cc083404d82221e2402680290d4a4c4453286a906261efc9d988eb016e2fca475c0050052013400681608f4f1e24b3241118f125994341963f0d021e843c4804d00520d741af95670f4e11542eb8fa10cbe04445f9918b09da1f9eb8584b68f8b2cf44cf85310a7a2a42088c00501ba1a0c340802906ba003459081f902224b023d3c6a50f13186c5164035806a010478b45ab8f123f92267c65b0f4d0b0e34087c480cf019c3c5419782de065a156c7c70585068e0d184ce804f0ab42d540138026009a38cc29517bd167e38c859e806f1f9c01b477b80821dea031c5c100c5007600d801c82ab3c140aa48e78cb2265a472c5511979238ec1b8cb880b31e0c02c4505a03e) (ReplayFast.packedGroup 6 0x15c60a791e48a6b172c09c80b51af21b5c6cc87c10ae2172c09c80b51af21b5c6cc91791ac21ed42a48d53038e139c5c78d8b0a6a228c2c745e78f8215c62a28e5a8a9315c42a48d908ae315c46cc85391b06172c09c80b51af209248bc95831f7e0664524884b1b161e7c2f581e114ed172eb8e8d910a92354c05a8d792e3a36442738b8f144228742c585139b320f0c289458f879a349a2c5c22b212a45a434345398a725c7409c84e7171e08ac29c91791ac215c46cc80b51af21b5c2c598c71b15162e3d7980f146d15c695785398ae236646c883c30a7115c66c884e7171e28741158a21212a23248b386871aa615261d58539816a35e4289c53b2e5102d62898d910a72366405a90951192459c2a484e7171e08e45108a1d0d0e0eac6a94549816a14e46cc8d610a2607b46c840b59966158405a8549184902d62b88d61016a0fb22b8c3c1196514561fd8514816b15c46b083bf016915c605a85391b32139c2898d910ac600e41fd88530a2a32cc6c593b5103621aca7792a9036f03240db40b58ae2144c6c885391b321eb42738b8f0472287c2b183fb0a2a362c39f8a8d196603fc8c181c929de256c6b088150da222e436396f12552351c244842909d2261c88f90f9016a012c5928a9b1a6e4a4c33680f326ea360a2b8c5391b32139c5c785131b2208e431e85710b16362c297930f2f2635822c5c63d0ae214e497386f30cd515c60ef85131b2214e46cc87ad09ce2e3c11c8cb301fe14f47da847d25a6362c6b792971aa514e650f85390a9b1bbc3de86d310f2401229cc55f0a7230940bb86fd2c9514e60d483c31fb514b6ac9876c8a27154c8c58a5f2f5e3f6a27dc3cf268a366227cc1c91005139e3ef8633035229ca07bc1a9078603dcabc44bfa4c63caa24ccef1071e35da1e8cd67071e3b3a1d8cbe9179a0e3c5c3436d80b63fdc17385e707620db4348912108fe445c1c88e908763026405082a107620adc15d842b00220f42215cff7001a105c1fe952b15d20d3438689d887a310ac60a43b181423fdc0068a531a121e8c3ce959506f90db65f48b5b07222f32173c2e706da02a41d88b7f05cd0ec6173836d01520ec4ac38f4d06d90ec61d88c3505ce02942408a008763016c173415982b24e221bfc5870b2e18b449643518c26524ca0a8fae867b12c4b5d84be86531d3c3a9858e84c7472c0834229813e025c052800d15422cec0dd4215864a041c04b82151fd20ca485690e4842b041c1928743042a2bec19442158c0e041c192800d215a0dfc03e40e181c25082061c0c308b501661ff859f23d5006e00d8ff72cd9006e11486691fee16a41148783225208a419e8cc900b2098c7e385a51fee11344f1808900520edc1e785a50f361e7c78a883f0bbe029400d835d0429006e15f829f00363c1433e433d963208a2131c33d045202941e78b1900b22aac12e82632f960d9219ec78304533fdc01486332eda1a742c6912901c6036c2d49255107e08a41af833d0496555c9a3879b15fa2caa19ec0290c663fdc2dd82292eda44a4072858d181a4d1c09b4229805218ccbb68ff72252036c071845308aa163405283510452092caab9651268e45643cd983f1666093e7d0823587d6093a114cff722520d4400886330d3a00a4bb685bb2ece16a492a883f01ca44144f18c0d0fa22b340c9934717e60afa10ac0a500525dbc1f58c7883bf08a46e581df1bf208541e88df0845308a411a41df846a077c4788c38846b08d46fc8df707860cf211acdf70762029c19e81df187208546f882350f5a425429e88c7119221848b38903119e071c3a093f30fb628f4482931b144644cc35a86db11de44aa1d8d793067b0cf410a8df11b9647841d88deb0a5e22c21d8cdcb03be30e410a8df123c20cf452692e7079e37e429c8ddf286a3edc1c683fb2606349c2a68fc120710cf610a8df1149a029c19e853b0a7a14c46ef8df9093237aa19ed1e11b950856bee8df9067a37dc7fe91792f06029c6e58543042a37aa19ec22922f2372a114c1df072230e210ac7af03be30e411483d710de240c43a886b103621c4459833d1bce072429b88b70a5a5bc40f786d11bbe12240a784e683bf08546fc81df1be25c746fb9755014e0ec46ef833d1bce5ebc2a18f66842b077c9578df083bf0ec46ef80a5174e08e40ef8df92b6e234443b876d07a2372a0efc0a50ace375452683cf014e08546f5854f08624a9488f81df013e0ffc249c58b08b108561d88ddf0a7602942b38dd5174e11f419e8de70472072410a8df7064a36d40c880170f1a22bc4638d3e842b072419e8de7091614ec849870918ba257446588c7080622cc42688b9277a13ec28986051b4e08543f18892876360041d88df1078637e41e8c3c111da029a12bc25721890ec66f88dcb275221d44668177014a2e9c11c8a4d076214ac4988dd51bee2fd40de911d083253c21d8c177096260acb2583fb0b96403219ec33d18720ec46ef83d1092637c21d8c3fb067a30e40528ba7076237c4baa80a7045613e46ef857105c237e46f581c90a6e1b846e587af0afe40d4368814f15151b861d88df111e613e61d88df1067a30e4249c493231614ac3e780a5174e5d54053822b04920f0c1d58df9301a36fc53f814f0e82484c6fb92d10e8d124e19e8c3909265c746fb44939b96124cbaa83d3070a))) (q (ReplayFast.packedGroup 6 0x26410d801b001a0a5432e97952492026c160960b2d35031e1b0807794c6091c539807500ee0fec01d964b06be0f6400d800d00ee298c1238a7300ea0fec01d964b0b8600e427286c101360f0c160821d167e5db439d889d04321fd4b228241085a12bc592845881371f34594407794c6091c539821d04360f0c00d800d00ee170c01c809b0f9a2ca4532924906be582c35c409b8072170ca438e4d167e1f24c5087ec80ef45e453183c3048e0904539807515820a8403b803b1e960af4b8589db20f501de00d9179088a106c22784172e16426c4cc84b680eb01d4177801b14c60f0c213841f00720a54882869d017a532c03b809b08b2031c12781218406381a063d66309da3bf41ae83550406012c84c8e97057e52ec2c89448813701d42138039054201444b7801b00ea109c01c829514c60f0c03b82ef29965d9c05e869d220a107c8bc82b9155a026c2958455028a08d41f5802d08ea101c1108c8f0752542c3ff409bac96093a03bc2ef037a091c3c5919f22a20d7459f8b2a80eb0f0c8bc8075088a114c22783ff07f601dc04d80c680ef0a5403b409b94c60bbc05e9767299601dc20a809a818f298c229812505de45e47a693bb10e6532c7a681250b42375204dc60b2cc60ae41e08b3d06921fd44e995a70442068a03bca63024a25e464b842506ba0d7c1a980772136098a03bc0770f9a1aa496692490b225a6a03ac2ef2cc601d432d84fd06be188a03ac1750072059201dc78700a21124531809b0076008c42a8bf50d96091c0dd809f21f60f6c0ca879d00e900ee01d83db043a031a01dc05100360034531878708aa1e6c3e680bd007600e481e85bb2a3e106415d819f0bee0dfc55682232baa0df4ade403b8f0e298c3e6976d0f3a1e6c050809900a20a84224809b003600340a2917908aa107409094d3222643e423a83d90442088c01d85c306ae452a01dc26316b20decbd5803b10024204251907c835b12048584121883a1f343cd80a100a2112404d801b001a1e1c0a2917908aa101c0d6862f1976098c274812107b219dcb4941ad801a2a742838f770b86134a0cfc7cd017a11243ce84750f36028400d800d00a205148bc8455007240f420c85f707b206b486d8080818f0284224809b00360034531878722f211541ed9259074e086414a903d08320aec05e85f70c52031c81c819f14a63d420cfc19f225a128431c43a78f0e298c8bc84490136026410d8241075e1254bca80bd2eda08640508051028a1074a6983a70f3e13fc39085290aca139c27443a78436086400d800d089211543d28ad10a0e098c3648121074e031a24ac01b001a1e1c22484550f461a7420e96b90a0e135432e8b29092a127c31c44d595a23dda1d7c4490136006c531878700a205148bc899903ee11d494984190f46219c5688ed704c5026e3e4883107b6026430e821d083a1ce47f4809a83072bd47f441758f92210a028ca6300a105963e486ba80a30144270855f09aa05148bc844908aa059400d8ac114e60a841d7809902ea13ec20e8295207a547c15d85f7030513ee20c84fb228e5db4a4e44fb883245e4888835d15c65124c418f7682eb011400d800d213e266487c835d08322b8ca24817507564c5a0bac9bf0d5a1e6c3d1817507b50ebe0b28a73054201442af845519964c14a65835d0b425c3a0bac07704360874282942e82cb01442af84d502ea53d4365824702ca0f6c3cd879d234201d6bb680a5001a112422a8d0929a640f40a685f701524292028c14522f211241df878700a202940b994f50d96058c00683612eda02f413185bb029a42640548075083d098eb85828c828b1e1c8bc84b1075e0efc22483c10aca01440b994f50d96494c9e7824706c202f43cd879904c614740a29165271243ec20c90ad01522a540f24263814a00342948061012e467a028d1790782159478296832f960144aab83db06ba0eac131821904360874a6784fb0a521e8431586c32f2a0cac81e976d2d0913ee59d851b05de09ec15f9645159a2cfcb488721138d01461e097cb2d063c148bc85650f361e643ce87c90f9a13ecb5d8b3b00a2041c1778f5d1e9513ee29497f700c2087c022850722790ebe5318787096245e422483af0caa284c4b5865d0aae1f342b283db2ede086447043af8f0e0ebc3e483db043a163405e976d2ede170c56882570e321c54a6944e786be2a0435c43af8f0e12c4a43976e824304843c7403986be2d1430d801b001a00e4305861d103e196415940ff980e35045ff40f7844208745fa934a816b03dc1d78c25016a35e407f83bf07960ecc6b08cb31aa6071c40140ff81ee139c5c784fb07820eac65980ff1aa645e40e38a611b2113ee0ef80f709ce2e3c1d78c25016a35e46b093450eda364443a881b09f632cc7fe83ec89f714fc06895de81ef0ebc6128d9909f635841c880f7027113ee1e18d98875f144c65983cf1b320ebc27d8d60875f02d46bc851319665d546c884e7171e0ebc6a987411f22065c09c44fb816a35e42898cb32eaa13ec6c84513816a35e42738b8f1442287411585cb027215246a985351b2214ec49888c922ce1a1c28945358a92354c29c8d830b9604e438480b51af245e4ac181990a6a362c2b891248a6b14d42e591792b06066409c8d610f6a15246a981c709ce2e3c11580b51af2179c6cc87412bd6) (q (ReplayFast.packedGroup 6 0x2bc643808121f25fd42618ee101e6062c04740af94ba153ca55874d2bba004c5f38b0f08fa3b341a59371223e05744e983e507fe027c3348492811f29740e1880a80bf03a458781608027017c0098ea5014a05ac643401381a60f3c069823f01ca02bc2a88fab011e077c0528c871d4a08cc5878ef7263a21b442680fb1d165b9400981791d9a3cd421881be81f71544047831905564fec07e84aa81a702bc0ef80a5190e3a94119808f063234040698ef7263a21d443688cd10c24f2c74580fb1f624a542a190951ddd03ee057808f03be34040698ef71d4a02946438233263a21b443093cb1d1607843ab897713bd034e75281df015e023c97b874d0a9e3bbc9bc93a910da21340698ecd2dca3a2c07e810081a7169478040af9d4a3ba416c8d01015e4bdc777853123c102be7748d0103923a940ef808f014a321c1198b0d1dee119c98e87d70a6e034c43a886d261e206c42682f703de4c940a880af030e03ec10b4101811e0c6408086371ed504060808ea481fb03f47fb81232cf204b2091c52b2ffa048c77740fd814a321c02f8ea501fa377c0b5d853071a02d207ec05f1d4a03f4080c52b0a86478477740fd80be3a94047871b1d9a03f458781012ffa4a546808eef1d164ea4278886c80bf092c00d8ff700be18cc6ef412daffa2c3c08081751d4a34040528c871dde488c0b588c71dee21840964175961e040468097f51d9a023c1e18ef7077e0eac0ef88651d15048e00d8ff7161e040468081750a7a092c77b83c700be077a080c23f25323eac0918101200105d6680853d1dee05ae75280a5190e2c3c28f83911de904d61e68dde825b06a44ef911b2ba20cc49f98e8a82570f3c77b410f838e0edc74540e7877e3a92059c3cd1ded021e07980f50986296c7664041879634041ea8ef5068e561c1c88385190e072c0cc8be709860f3477b808723f6212c1988040810f3bdca9c886d109a21d440d80f305e208dc5868b1104fa0c6c18f87930cea0ecc7458fcf038e0b449ae82170e4204d4770818f010e033486087dd11d2216c19c94e50af6192c5524087838e4fac02d8eee80833f3c7454035846e1d043b68033a6ba21b2003c00701120f2c1e6831506120c3c0198691006a3fdc0068023036a06ccb4c8b36806b07041788fa10d423ea4814816b04de562441790590af24172019c0430046022417880df03523fdc00681c1012e5ebc22b8fd100561a3c84d812d01023ea46a4843106924162003c44b01ce003406f80eb061e0c5404481c107960efc18482f1000e01040438319006a008c0358fd1006500d601a943d1fc63f2c0878fd8810f16549948035287a3c5c7e58fd91fae0fd4059840510f50106020841914d901061ef81c1006a50f478b8fe31f963f947ec8fc512363f3412c80b3021e446402e887b13ce1d7c3ae80b10fa6221ca27847f010e552cb0a81850502523c3578828800f0c3c18a808903820c241788fd520ba40948298007206e1834059826f105643f444382d5289e0c6423f846520a210649948f21140e4022019c74300d62ba41ba8364800f0c3c04486a100820c3c18a808903820bc41aa8175054209a4415812b00660aec822905f20120da40034033806601040448f2082eb022401980411e423fdc641802282d70bc47f18fcb13ea3f520b2c62f1f6257bcbe74145805a199c1c88bdc818f101c183409b8c5e2b5a03bd11f131d01d63a587490c125c9a037d71d0101014634a875d124900ee616829700de15d201cca6301be1172004d1790036298c00683c300ee0f6c3cd879d0f921f34bb6803906c20d5401d80750046028400488a706f60fa409d8d091eed002601d807707b61f243e683c314c65db401c836100ea008c04c80a107821e6400d800d22f2002488285bb08320aec20d94cb133201444e98144801300ec03b83db0f921f341e18a632eda00e41b08075004602641ae8ae3053e01dc1ed87c90f9a00e41b0803b003645e4b85809b088a105c0048f76813700ec03b83db0f921f341e18a632eda00e41b080750046026415080a106ba0f043cc801b001a45e4028833d06221fbc4ed937906e101d69e780a924aa47140f2403b94c601d4083403980ee0f0c53183db0f9a02f4bb687c90f3a006c0068039305606f442a8bf5104e103492a90e3013e43ecade8d09103e534a01cc3c10786298c03b83db0f9a1f2400d800d14e601d404d80391976521c40f803b09ca107428b939d2d321404260409b94c629cc03a809b14c629cc03a83c300ee0f6c3e687c9003645e406381650b8e19ac316816b00763e84131416b94c629cc03a807707b61f343e4801b22f2105c4cc8f7682cb031c5318a7300ea028404c83c300ee0f6c3e6976d0f92006c006917906ca059422285c5089e275413196cf090d05965318b4514e5031e5318a7300ea0a84a8f841b1e95026e1fd803b2c9501de531824700ee026c1b08ac081370f0c10d821d048e298c539807500ee0d541ec809b0482086400d9179018e44142dd841905761a7420d84752ece532c1bb80510a4e05163e28772818f0f0c10d821d048e298c539807500ee0eac1aa83d901365db4063835d0132090400d91790582051414f937b1eed05165318a730142026400d800d06f61e8c7bb8d0908ea10ac0b58449067a098a04dc24714c629cc03a807706ba) (ReplayFast.packedGroup 6 0x3ddc35298890012055c4024133826a17340f384170266189a09ac5cd03ce4df420d8fb1082e11140f4907d20fe3db4815901d0d2e17e2093c56d0ad615ba091c56d0ade1e6cb3a410f8e6e0792081c77b04dd021e043976c820315b42b7879b2d7903ee34284748197398c1c08e9a81670ec406580b281cf14ac38094390d7e1494bd7834881cb0fec29040d38b2e10cc51540cf8e1a0dba066c0bb113d032e17e847d093102ce1e88e90811f53f47ca4087b06e194a020c717236900d689a826e803f00d41e7801e806b007c0438e89002601047518be5046e3bcc3a080cb190a00d410981cf1dce023c2a880cd0da22a9431e80b2819b2b3c97f8266811f1db443789030e821ee4064808f08fe4a243688ecb010635dc30e972725fd023e43480ed1bb900d60438e891de6010400f87411d462f943b6886d10c20e7c1658013079600d4261847f011d032e0cb801e81670cdc093408fa4de3b2a00fccff010e3a240208ea300262f94946886d10c2023c77993f310ea206c3a0886f12061ee411b801f0a56033200fc0411d462f940438e8919fe004c946886d10c2023c779931b05960f4c5318875103621bc4818237001a032c00f80b30da21bd445b8ee716625f9c040401f838e053c1ae801f03d5032e065801300823a8c0438e89011e0f4c67f928d10da2184779931b0596298c9f9833110de240c00680b30da20d7c45b8ee701021b9437a843115f2149cad3863b043e10444e440b3a51a21b443093f3066202ca066d7152426468c89980cd100d032e0208087011e0f4c531835d19fe2f940208ea30026021c744928d10ea206c0e38237029e07ac4368861011e07cc77940b386ca09c46bb838d070232149138e66811f01047518013010e3a245f28cff038e1ee400686f1079a377467388a308fe14ac765808f2f0a18f406788490d1a130a047c0130e7a083c8a293830985021e020808703520ed404783b71de5023e67f8be51d46004c3ad953910de211c1d98ddd0c862a0c17f8ee705961d5c0f089770205021e5f280411d4608dc0068013190a01bc1da8cff30ce0734733801d010e130c079808f021e11d2047c0fd1dbe064421884351dce3f440e4982b104635da043c1cd003a4ef487c8409086a10cc17d4041810e45e402083bf1bb901068bc9793010e33fc020800d0026049c0e6808f09860f0c7798a831dce0ca4218936f0a5607541d58e88811f45e4bc9808719fe010400983c31de62a0c773847f25363b2a043c04100bf1204009404180820efc5cf4041af262dcc8bc8be507862fac0098643075628f45e4403597ca4da46ee4013806a02d40208ef50712010477a8035016a004c1c98c86802739a40478ef700823bd40098be700be3404059816b05e2034404380cb0f9e14ac72d40cb80be34041d58e8b038e023c77b80411dea004c5f3822b03e220548b3886111924fc419892250f3624c49308eee81673a9401a80b500820e3c77a408f8082023c01a80b5190e0e341e18ea4808305e40208eef00be34040808035016a0e3464386f1161e0394057c0cb2fc501063e39261006a02d4643838d22f23a9201ac05f1a02004c5f3803503be034402080af0f8e02cc30e98492b6a119a059c0af2c520102057c0af1dee017c680801317ce00d40ef80d11dde02cc75283e31dd2010458786f10c3a1864b5940b3824602be777805f1a021d6c08081788083017c680801317ce2c345888041015e3bbc29e858b23c23a2c1d58ea4815f02bc6438ef522f20e4475240af806a3bd4020805b010f017c68081df00262f9c777853d01a602bc752916710de1db2020cef500be34040098be7006a077c068822b161e3bdc04383c31d4a1ed488588751036010477780fb08fa3ba4766874d016614ac95293790386076c2fd81eb029e4752059c05f015e3402020c04123ad021e77b83c3026a3a92020c05f1a02004c5f3852b0a8a0c3201ac0e702a201041ea805f1a02004c5f389df010e1c5c1d98e8b038e00d4059415190b2010207dceef00262f9c02f8d01045614c407d412bad325a4c18b405faeaa3bbc09581511d4a0614643805f0aa205d20c2c15100263a942b38081230a4784438852b0a5e22cc77497f508624d6477081bf03164efa0bcc1511d49017e02f83c11d49017e1e78ef72eaa3bbc02f8175832e3ba42978ef500262f9c11c80fb10ea1db202fc16f00be580a0b5c3bf1bbd05461e18ef7078234048bc801317ce2c345888eef0b160eac74541359dea0e44643412d8c3a6122091c3c31ded040677b87ad00262f9c08088752215040629e8100821f04247e88bf481fb066c8c6408f81ca4abc77783cf1a0203f4298808e8203233491140fd9dea0f3c68083c31d4a4abc77787bb00262f9c1c780b50082043c45181de81f7233449840e580264abc1e78d0117ce0f0c7528eef0f7614ac2a78ee90392228c09a40d381a60f0468040d380b63bbca7a80d30a5614f42988ef7011f023c77440d383be016c77794f51dea034c057c01317ce034477795a91d16020411594eb12a608440e18ee90eae02bc2188ee10a521c24935893081a7459c464801317ce08aca7a89311de902be009834b010101060098040811f004c2b380811dea023c1a5843126b222cc77096ff2955023e2b38013011e10c4040408f8a9e004c5f382390ace))))) (q (q (q (ReplayFast.packedGroup 6 0x2c0c40240378542013401b8f9f0bba03141fa9056818b221441a953d1fb9023620e804d87f61114014804d00aa0232026c663020e1954014800d12d63d34026835d3055013600280090cc63d34026861b058e299432a865f00520d4c21384252a16067c222892f16a61fec2c8408d80ee02341b080dc811b01dc32a800d12d60a54046809d85820792046c077011a0ffc32a800d12d60044227829514c6067c13d8a65082e274cc6d87e72e162fdc83d408d8cbe01de1fd8a63088a01dcbee85c508a61964046841b093a105430e887317ba0f0c3338385072200b4a85906120d629e42328bbc811b0234439841714c6041c04e808d277621ca046c09d011a1e743d180772fba031439c8bdd01b202a401683910786199a06cc3c30269031616487650ac5027604680770cb2298cbee805501b2027400684250bca0acc7bb409d87fe171453191970f42113c22297dd001a1e0c88f80c7060e274c237835306ba0f3c1e186cf30560944254408d87fe01dc32c8a63088a00342e2808d00aa465c04e90f9223e427c23a81090b46088410e834d07c1027603b97dd14c6196404680d900aa003421281d91eed023603b878300ee196422297dd001a171467d808d082e11c47bb408d80ee196400685c514c611143ba877d112229f40df842480ef02340088076811b114c2278a63017a171433597672c8a0ffc1fd8445001a02348b9911f01a611c421f8011150a105c20a80c5013a207c4e581bf06c60d64099409d89fa435486b8f7f1e661ca408c89ff05190236008809d14c63754073835706c2023204ec01106be0fec040859b0ee614fc531844f0bc2448c8cb40778b8a298c335964507fe114c2278445001a057402a919706be01dc1ae809d078213f40a24077a23e01dc21f900082bb1714531964507fe114c2278445001a05740738dd51a12059c03b415d888a17145319767089e4ab41ff83fb08a6003431e86d1103e5e4c0cb83b502ba17145319645088a05ec1ad807682bb17bc0cd859a81cf0fec22285c505e25d9c22780e7255a114ca65866b2c8a00340ae8475087e04348008a5482bb18f4040859b04da0bcc2ce8bdd032e5e4c1da85ef0cce4d14989930f0329039e1fd82f1089e1714bb39645088a039c1a4936f16ed039e2e282f12996113c229867a811b0d942e2801b14c6003406e84451c9a0614345881f017a532c38c86f70022113c22983ff22aa0234ad381bf02ba1094073826d1679023606e868b00360ffc2298a630b8a207ca658445001a023420b8622833709b404086670afe2a949a281958e823a3a0c2c0dd0d1605ee5318445003600342e28cbb103e532c1bf80d30e32114c1ff9155037d039ea6596452eda01ac14f8b3f12aa3a5a072c42503260b1206eca6304f60374c158099052a298c13d8049089e2994008801b001a111432f89d3000a039206eca6304f60a54c44802310aa5e3422785c50cbe0fec06e80e720f5036612e85c7163e5acc335403986c20d7401c81b509fa298c0308737082a0294bda823d224616fc006860712a2087457d84772ca61dcc2b1859b00de14fc63e40c587f60d2201cc17b244e0184bda80a5001a065c0c281b9305606ec0de81950336012402a841b0e6e3fa48d284d7128e031401c83fb147661241a489c32842471406c82150686117201cc0c5030a06f402481b900c202940068bf50072245a062c185037a01240dc8061083602940068bf5082e3fa423b891700aa05ec2238445018a0c5c0de982b2f6a029410a80e109dd06164a480a5030a014c0bd800d0b7e181c20d878b22c62c5cb298439087612a458f8fb700fa42a439a418580a60184052800d1292187420d849d00722c5a0bdc35506ae06140de4061814a003403086170b7e1054303841b032e5c744cd81bd233e137c221823515f605ea11ac4db182252f20bdc17b00c2106c0de8053014a185c30e971d02c6265451d417b80c2106c5bf40618e6e08d403083632bf9018639b823506c60d6c9138fe9089e5e74221971d00c202943c5842508ea43b40bd4061846a1cdc26e8053088605bcb8e91a5014a003404b84171336136c03094bc846b06f402a982b082e3fa42278bf508ee3fa4be3971d014a4f5c2b1421f8e16236a108ca711e61083e5048fe68407442458441f38dae4f220f8c6e7017907ae69286431b29076e05281db150d0786b4588e2804f42247969015004e41720edc0a52166190c54c41d5a1120ad479641cfa6fa52920e5c7b90b5a37320dfc417058a067c2f691db21f20a7a0cfc06b2d81063e044950a830f178c209861e830b106c39b4179859204e20bad1b512d243dc8de41698e5a1b941918169074505ae011816b10be008c5fa816b864e0e8ca45874282af4d1c8ae8b2a82a33fdc15f405580aa09c420d85cd06be1cdc5318ff7082e054412e86a50046025c1ae8bf5021e37bc87290c5033247947bb41518606015209ac6671eae158a099ccf9212101561af80550f4e3fdc1ae8447232e106c1fd841708a2448cb85909b04c601fc88b405587f6106c1af970b0e6e01540998ff708861114352911706ba426a02ac1331fee465c20d84170a1e04d48bc80110d4a5d54bee835f232e173402a809903ce0974891835307a614645298c0505ca300209ad1970b9a105c20d850f02663fdc0f3835f2246) (q (ReplayFast.packedGroup 6 0x45c4428f80022df213dc00116d109d60008b8284df00045cf426b80022eaa133c0011749098e0008b4e84bf00045cd425d80022ea212ac0011731093e0008bc6849b00045aa424b80022db2120c001172908fe0008bac846b00045dc422780022ec2112c001176908660008bca842b00045b341ff80022e1a0fcc00117d5079e0008be283cb00045e641db80022f520ecc001171907560008ba283a300045a841bf80022eda0dcc001174106860008b60832b00045ae419380022d920c2c001172505ee0008bba82d300045b7416780022d2a0b0c00116e9055e0008bc282a300045ab414380022f3a092c00117a504160008bd681cb00045ec40e380022e2a06dc00116bd03060008bd0801b000400640a5a7a2135a01ac2f5006a0e6a014cd6b195235cc8c18d56803710a4288400182c23fdcb318ff7024a00a40ab8167014a030400d826b0c66000406d844718f65adc20a81be81b700045a281608037006c0bd8219225205a43d189e3089a111cbe68143020a038c0b0857d02ae3424507861501b6294a00dd12902d23fdc514960b02c215f40b380010c66006c0a883fb088e0ff44c880e528521914044415182d21c8400081611fee0544147913c82f705a43d1879f1fee28a4b0581610afa055c0008633269e050c4f184331f6225dc5a486fb23de110c1b796a682d305847fb950f14520dec19f88a482af00040b08ff70496555c092966302ae1e6c071898882cf0584000897282bb1fac55d414382c23fdc514960b02ba2c1206dc1611fee5c1c2f6863301c6036c015898b1436050c0e885912e36095a0b2c2af1e4105863198f7c825360dcc1d91f7168d030600080c102523fdc126915d289244a412f9651211e5a648ed819301c616e2094d3ef0f3a5f343cd97fd049a44a40608ff72ca2180428484512279044e686888a818318cc7fb8b40810b5dbc83e8f9f201e41241f99080808301042f18168808301045f64065879a019203ac1c91d0d0196032845103c601d430786030c360f3c0148065001a001458d844b164a52ec3df80430e6610644e08597010a1a0c518833a810b186c958862680eb5984032c0050f7e00a40068b1b226e2c2c35340278a7e577a000c01b010a3fdc092835f061e00041e1835d06a6058409480a5022601948cb892918a6231422580c103d2059c0134065803602147fb812506be0c3c00083c300ca4d1cb288225049a0d741a985a502c20edc052802904ba09d403a82c682c33fdc0928a2d04aa022415081648253006c7fb812500ca4d1cb288225049a0004187835f010a0d741a983b7025245b4150816104aa02240b2c16502ce3e948268993246a41720b3c1651fee16bc0bd8f991f1a059c788417b9fee044c0bd8f21201207fc822417b82ca16bc7fb817b02ce06120b0cff7024a04a48b6825d058e16941e18ff7024a0294014807580ea4dec39b826a80eb0294014944928865f3403a826a82530f0c05285c104ea1cc4494407580ea191c7e18cfa810b000400d8ff7024a59441af830f06a616947ac911b06ee47bc12a844b13c62a5a000cff7024a006c0b0835f061e01947fb96510baa0e540fc835d06a60214094824d268e044c12e819503720a8413a800103aa587c0d08b0530da3b542c8842480033e94796904d211a264c09898912c8e00020eacff7014a00a47fc81db0e6e2814480893f097e3c3c34b86431f46422c4d08031243a201a0dccff72ca2465c0dc81d503b260bc4be41d9814a00a47ed814b0d2e190c7d1908b20b6237c36f41b99fee59440528029016a06e4c17814b0272436432188de837302940148f5b185a30c20cacff72ca202940148113058e07a41bb82e3232e20ecabc8c530c86009a042cff7145a095404482a102ca02142da817b02ce3c440c2c39d1e3d05ee7c6839d200d059e089805d16e242bca3440859fee044c8228f2120123e6409898912c8e02120b2cff7211a3cbc80b8b7120bd058600d8ff70496089c894415d8866261208ec45708c202ec2768efd09c60474015840b0731031606283cb0052003401bc23d02de00dc02b41458eaa032e0658389071e394202bc16f00ad04ce5d68381176103fe8268f6505ee408a073c45d09a2116a06ed6070189036600292d4818b001496a8022816700344e992ad297502364f4845a80ef03fc2428c9e80e70014352406d8e821d1a026c01b000a01da01bcabd0375001614a8663006e0014871876e800b198c01b8a653112013432a865d00520034213841d002225ac00482f900da02a403986630cbe00a4002880502ca24ba039c1e706a60de201bc6550cba00a4006808d006e02cc1508f4d01520b04050806d0bda168c0398a1b00420b0c58191da80e7195432e8029001a17b42d1866328921a0c06285ed00e654942cf8a02818b002432a8029001a25ac0268663000a174a059c0373112013433186550cbe00a4006842721e625ac00480b3041a0d8404e40b382de29ba01bc6910cbe198c0269889006e02cc004842714e60314539842714de083415340c590aa4a7c02b40b3806e023422a844d0bae198c532804d0caa1974014800d084e00440048a7305da01b40218bf513a60584be78b250166506ca704037811a013433186550cba00a40068f4d01520b04050806d0bda00444b58009006e001459282c329a6) (ReplayFast.packedGroup 6 0x2f431e86d10f02065c1da83e10335026e00283cf017a5db425986cd05da052472683071569012e002806701020134531809b089a11541be84b30d9a0bb47f58e4d009602ca04dc00500ce002419d830d14c60f64040804d0c7a026c2dd80a10a561e1c2b2834729964c7443789030ed61b44597976e8143013400284590d9a1e0c882409b800a002419d830d14c60f64026841d013612cc3668e4d0d8210ac255409b800a18f42958787068e4c7443789030ffa1dac31a82c280cf013453180050136019c06380a10d9a0a34b8585bb01a602f425091052ece101c54240d394c6026c0508005009a031c366828d2e1600240098183079e079c1a140a1800a0282063c067013600240268a63000a1e1c22480bd290e128487c80c701a63b64bb74067813600240268a63000a019c3c38449290e128487c80d32ede03ec213814d01523cec087414d94c629cc150835d1e9503ee53180050b7640f407d97672fc252ca069ca63000a521c31e828d0026130cb8581830ce217c481e80fb08321e2c1f088fe80cf026c004804d14c6001431e84b3051a004c1d7960d01a65c2c2dd818303ce0d0c1e79105029a0ce422c82a100ce03241f0905725e60c020f3c5f1000a004c31e830d11fe19c4261937d23c60a2c17341838bb20792069c00514c602863c19486813700240268a63000a18f404d80a10966004c00f848103ca08ec06986d10b861e0c205976d03f210fc552873f03cd034e00283a68143298c0028787089202f40c1847101420d3c39b40a18892298c0028787017a060c23a81090442447cbb684550b8639341ba91090c72109c0cb841314e60d5c05083de8137002400280d30f0e112405e90f903065e4423a84a7237a08741118551013627cc1e940d3800a034c1d3c737015e12841a7c41909f9034e00285c31c9a1e0c20586c10c5a034c5424339800a19acb228d6c85d7065c0b780c503790ba655f8fa285bf06f401c842284534ef419141a381be00aa0b6c16d0c3629cc00281a303c6105411487cb069e1a9a114c61b021660cc0b68a69030e0efc25441f78112078a0d1c61b004605b6307861b14d20014243810b12d207dc114878b03c6068c02984150ca24e241d382e909b260443cd87a3005662fc044843705be05b2114c097083206d4c749389074e08a417582df067107de00281f70379121e30d8005020e07de20c8d0e830f07dc243818683ef061c0fb807308322fd49204187830e01ca1d1d7bd0589061e0028681121e134c307861b000a248c340801d1252061c0f180ab08c1061e00e841507fe061c52983a289a7217420a844331b502ae02180aa83ef07dc340801d080a0424be78681003a07dc202891f090f078c269807283ef1a0400e800525aa121c0f181f70f9a1e6c49186a50c1e10540c388fb2481134e20d84150a45121e02280aa87cf0f9c243445f85e2117a268c2470152458a144c3fb2d95058611b8160806b1a847ea8035204900360068288800300042ff411d801a047201bc00d006d04ce0008132897f00048a6419b8002066a059c001016512b600084ac874b00341d240d3801a034a067c00d019d033600080cc826b000409a4183801a060a1bfc00d06fd01c6000807081ef000407b41218002048200fc001003d01be000806e818f000406344b7801a156a25ac0011eed12be006854c815f003405744ab801a145a254c00110090ba600682e88947000428c4059801a0162088c00d022112860008664893f00348a9422d800208b203cc00d00f10d16000800d0689126e0068502893300342dc4495801a192209fc00d027d124e00684b4890f003433f4485801a1c3200ac00d00290cce000833285bb000416e446f801a1aea233c00122410bae00682ea88a7000439942cd801a0b32227c0011c0d111600094e2887f00343b8443b80021aca216c00109350a1e0068286885700342d94425801a1aaa146c001051904de0068136854b00341524257801a095a185c0010615104e006900086df00341b7441180023eca136c00104d9102e0008cba881300344724405801a3f421fac00d19f50fce006911c87cb003446c43e3800216721f0c0010bdd0f7e0068cf887b700045e04155800205521ecc0010ccd0f5600689d287a3003468443c7801a30121d8c00d16090ebe0008d3c8753000488643a7801a2cb21d1c00d20e90e7e0068b428737003454d4399801a42621cac00d1e6900b6000802c86e300341b8437d80022c921bdc0011639047e006811e84b7000412d4379800225d21bbc00d17010dd60068c1086d300044a5434b801a24b2100c00104010d1e000859a86870004863433d800242ea0fec00d03f90cee0008772867300345754337801a341a040c00101010ca60008a88864f000444f430580020c12191c0010ac50c6e006894c816f000405b4315801a213a03ec00d00f9073600681cc862300347db402580020092186c0010b250c1e006988c85ff00046ea41d3801a074a17ec00d16750bee0068b3485f3003459842f7801a2c7a179c00d162d0bbe0008b5285cb003457c42e38002570a16cc00d15e90b4600093b0858b00049ce42c380022f7215fc00d154103be00080ee84a3000412842b380022d6a157c00116c50aae0008bae854f00044b3429f8002258a015c00d00550a5e0008b7a852b))) (q (ReplayFast.packedGroup 6 0xf8a180c0051eb90bfe00283d885fb00141d742ed800a0ea2016c005005909fe002827e85bb00141a342d9800a0d0a16bc00506790b460028fda859b001419d42c3800a151a040c00501010abe0028322853b001449f429b800a0bfa14ac005307509ce0028a4284db0014b18423b800a0b42104c0050585081e00291f8840b00148fb4203800a187a0fec0050fa107ee00282ae83f3001471141f7800a312a0f8c0051d31079e0028e6083c7001473b41db800a076a0eec00519e5074e0028e58838b00147604187800a3aea0bcc0051d0505d60028eb482db00147234157800a055a0a2c0051c2505060028e40827f001466d4137800a3812097c0051ce5044e0028ad4821f001456c410b800a31ca074c0051d5d03660028c9a80ff00147614073800a3922026ced108fe07e2012c03b0e6e0364024801101ba099420b86a307f6111c228804d2f5e2b8c0128344809b0014b858737096a0a34039909a804b0014228844722f201fc2b7856d0946086c01287990f3a18ec1d8403b8076053c02680dd04ca5c2c39b982b27ae04e2026c03b2e1603740088e7d20fe099453d953d105a1f647dd907c80775c2c39b80d9002241fc06e841707f6013422e803b027202a404c80e91f4604bc7a040e9800a012407482c322f25d542519709024503a60028435024e0bf462c828c8077001406c8011009a117439b80dd04ca0a8453d97af007612d2026d70b00220374132844302164f5c00280d90e6e5c2c06e82650022012420b86a3088603a4161975522f20fec09c80a92e125f640c084a302760d9c1d8862127b241fca3d804d1e1e1d9c83b410ba0fe09947d18ab71f3a0ac40e240e9a77a0d2c4ac80b300e654ac4cc8473069a2fd449040d981ba099439b970b01b1013602690a281bb3f7402a907d009a41fc34b87372e160d7400281bd07d6326206cc76502f1031600282711fb501e64808a53030101ce3278141027d00a600280b5052a12046c0400580e603a406c86cb0216043c4098137030e01e4a5f81130886106c1fd80e92c0e185c30780c50052001434886dd028a0d24380902d1ede421479480dd210d051608980d90cc2127209bc113082a03a406c849d0d96043c9c581990836467c0de83fb2c0e180c30780c50052001422e8137079a159209bc375066e165c1fc40798226110c06c810b01d2106c8cf878b037a10541fd83ff0c06183c1d28439086e0504b10817500f1044e08980e901b204dc0858c93257e043a089c6cb01d1043e07496070c2e061c06c8cfd04b611f40a240e981b229cc1df80e90f96185c06c89290216204c1f340e98c2e061c06c8112818b061c06c931501d20314039849d0c2e0f1433c811281d303140f140dd8b5e03a2065c0830aa901962f592b88053400c08780d9004601cc08784190836031406c810b192600a416284530176189a014c10f00e604dc20d80d90216324c95f86cb012e106406280dd030e019406482f1061e0c2406f800d080a29b422582ed05ce096c67e90bf08fa032c014410f821e185c570810f821e078a089c201014611f4089410f87f603640e981e3020e03b4223806501b21144039810f05ae042c20a818702da41ac83d906113b60d2451a84650712569c1c9881318a9074e0de836103ee01ca057c6f1015d04460a8827504020e1c38b817a81d31fe448a40bf81da03a4088820706be0f041ec83cf0542162404d8f4b20f60fec30e91a5088e57741364071817e01c201dc417277a025c024841b086610d41fe81e900764ae4513820901ee5f6a0e5c4432f05071634b8541225d035e342863a818f1ea43848899018e06acbcf88af0d261fca058c0b101ae03cc0e381c50f11066e0b48cf1032f11f42408ce9030e33ca02fc05f190905fe24592dd26b5012e02580c082ef3ce4112409d84ee02720b0c691039505360b7831a82931724c0840b38b0e02ca0a3c2770ef104de0028940821f0014b8f40fb801207ea069d4212681031e3d487e0817b1c8424c40b38b2e1212050c72f059902760bf840080cf0c3403340878c3a0fd2033c1dd02c20b72025c48b028500de3d8869a80230044004c04b00122d1401b404b87f6012a004c04b07f60d7402586f90012012c03380372cce001404383d901370b0c1c8802c80cf012c01b9667000a021c3e88a6307f602f4bb68067080e026c04e827310ce0f443918a53057210f4213409d809600dc1fd8b448137001404387d1009600dc53183fb05421e8c4338f4a810f00dc475804a806f012c5318005013607c4043809d29e200da04ec0050b861bf4b22403794c6026c002804b0b86027433594cb103e0284531809b000a012c0f88087083a170c5398107006e12fc04f8097058a0e8c1be8bf5134a130419198330b090286002976d103e170ca6584ab0ac21384539800910aa04da04ec09b0dfa012a043c0051c9a0b641019109010d026e5318005013616ec24e8a73020e437420c809d064a07f410690a0813b298c04d8005028d026e53184a50136012c04e8737027212c40268836813b1d940f48a7b012e05dc5fa8def0efa1dd437c91c310320a6a04dc04b0e6e298c002976d14e6041c04e800930e6025c95c829d03a605dc593406789420dfc205404b94c60014026806701020024025809b01420814bb740a1800a154453183cf068e) (q (ReplayFast.packedGroup 6 0x176a056c48b01b901768d9805d015a00bc05840f7a31a088c949401ba31a5f7c20382230912006c23940e7921224643d986970ec5037645788b9085d035e06f831281a306ac45e979f121a1a5c39540cd85ca545a064c0131d2211fc0f240c3820a0714a7f80b988fe3a6a04dc11f08ad021622b82fb08c1020601a8005004a404202ac41d041a04f201ac35f006a547cb8580352a3e1cdc002805504760d741de405580aa02041ae976e810300d4a8f8737000a3782023c05b010100d61ae80552ede0154187803506ba09c40428023008e03dc13c805b01020a34bed82032e15021601182eb079a5dbcb8e80fb00dd00d6181835306ba00d421e82b700d602e45fa809a806b015427484ed061e0bc40238011010a10642e082bd2a120c6c0f080e70ce641b42af80351f5a03dc214847706720b7417f83810fae397c738847b025d02e621e82b701c1026e19587510f46489204ac0df018502461b68012811b00140ef408ba146416a026c0b5111611fc100403588c202d4339893b045a046a018c16f13c100ae0ef81d508fe374a00cc1df04de11fc6e8400b86960202002c01100560bc401a8019096204840188f69001600ac1788a73277600d4223804f003212c409085c9092612441999755000900c601582f1011629ca00cc035001600c4178803500321144026800b005627ec5394019801600d400c8031888a124200cc04d006a01d4026800b005600644fd8022803341fc026802b003213b41f58030809b41fc0158019009a0d841f5803107f600ac1788a730542002c2db404d809a00ac011808b8542002c7a5404d806a010c01582f120fe006420b84470b920fec09080130926190c026402b80160bc401a808d0116010c0488021005602e42484021804205341be408b811606f2046d1410011022e00580110875002e1ae8011006a0d7c03a835320fe0bc4bb7808d14e60a8404a951f07d6415c7cf85b11a92002c098808b1e3d02560468019006a0d7c03a835320fe0bc4b858737010a0d1c21e83ea811b00d41af807506a60bc40de8bf5177e02a4042921901c216249128305147100d601a801127b1021e1838208806b0d7c1ae82f1011a547c0de83eb1eda42047cf9021002200d4b6e90572ede021c91e408d811a01541af835320ae5c2c84090492a8a0d747cf408d9eda004483f907d0b4e3c9c15a835f004a5c2c8409057235e58942c0888110fa23d43ec85770c861b62043c01901a2021c008907e810f085432181fa806b41fc1fd93d900320bc41328055232e0d7c1ae80dd0c3a0fac1a38031006a542c10a40358c861b5c8b081fa8063322c321801280330bc43ad8011003200d4043805506be0edc1ae835300ea117484d91b10061021e01a83cf05e20f0c04686f10df61ba4043837d088e013cbee8399007d021e1db801900220bc4043408d876e00d400c801105e201d4043c9e51ee500d600c8011011a021c1ae8011003202341788035076e27c201ac35f06a600d2046c01105e200641db9339003200441e782f1011a033422b408d80221242043c3b708bd01d60448024806341fc51980ff010e61bc78680310b5e375a01aca3301fe3d0c1ce986e8033006422882f1079e157c22780c90a9e1564295801120fe00d419383c3076e0234bde84252ede0b6400981830d3201d2046c2ff01361e1456040358032114417883cf0abe113c2ac803501021e14bb74035803203242a7855f0ab214ac008907f079e00d416c80130d320f0c1db818300eb5c5403a9494806b006422882f1079e157c2278011011a41fc3ad82f10f0a0edcb0c86d5006a13142d5408da0fe0bc47c382f5076e1b547c9403f81360bfa00cc0190ab200443c2877f06ba00fc17883c3076e0d4c04386d5011a0bfc1c89197004a18741044087946661bc07f81af073a3c3402a8f42807f00641ae87770f0a1564008875b05e200b41e183b706a61b5407f8a3330de1ad401f8f4308860ff41ff919701ae126c04382ec8033156400882f11ee61e1400c802d076e1b5200cc0111ee60bc41e183b70daa0bfc1c88ac10411003e0078019012a0bca019c0332515064623f8c80809b0134009415d80fe3a7407240bf83be3724240825e815f3f743fb8f6c80d30efc1e58b7f2e5a014454f81bd0766053cb2983bf2e5a0f3405a80511a960b9c12d813916f21eac3a086d7045601a2028c05105d60044b8e82af017e05746ca86f1015e1dfcc2487350c221c4417b8257016610643c5415d816a120413a818504a6487416b405185d602d4008971d00a2357c07ec48104e9014603380b50f561d6c15780fd005202fc946887510da21343f881d900a21f0c94d843130d234d46a2907f0ce203cc18e81910e1e07aca0f82170596235c1168d5103861cf40ae405183b202d4946887510d6206c43b87ab19c23624469857f261e132cb7884f300a102fe05a8cb1090209ea002c005017d017e002805e8137001404d42df800a0b7a114c005045104a600281288073001401c41e1800a07821a5c005095904d6002813480270014009401f800a007a037c00500dd02d600280b4869300142514347800a21120efc00503bd0d1600286e28687001438f433d800a119a19dc00516110a36002828c80c700140314339800a104219bc0050a950c8e00288e28637001486e4307800a) (ReplayFast.packedGroup 6 0x4cbee807f02ea1cfc8d084892de222e448c8746815b00dc05580132fba01fc02c81750e7e076c06883430216020c0568ffd02be077410d81c90d3e03a427b965d0bd207c424480f52de2230c454982f03a502b601b82d0815700dc52f980105a1016601b80d10a865e0cbd781c50726042a01bc0d101fa1eac01b84f729fe0164055975524c25c743cd80ad1d6e3aac67785f50dae1c24395890b120601b473f8a4901a20e2472a40ad81565ebc295971d2eaa016401b84f701fa1eac06880ad19da33d4384848b0bea1b5c0d340ad806e13dca7f805901565c7400884b1015a3ac424590a320fa41cc16184a6815b03f401b80590156034436b971d09625f7405688b9255210a479d81e902424202056c91903e502ae02c803729fe13dc07e80d1015602b4082815f043a02f408893f6815b034407e803709ee53fc02c80ab015a02e46378c750e7e14cc3e380111ffa5e0c1568c070392181445f88c31172214440e891901862ce40648c4120fe045c34a82a9063d0326258868d21f20e5c22196ef2031030e36893c88173330c06840ad81a200dc27b8cc318d902ae055839318d902ae36b85f50f561c241c9872b18de242429980ac80b302e402d803729fe13dc02c80c31d4e56bc1fd93770aa61e74008821d01561182061c03729fe03f43e38ffd14be057c6758ea1043a2a0c05e8dc50022030c30883fd0b9d030e12b859708dd02f637286f504ad016601b94ff09ee0344392881700b231acad783fb26ee154c339879d043a02ae093811d003a5f6c055833b084d01661c980d0806f00dc07e80d1017a3a4c02c8e9100b6297c14c4059aeaa33a43d580591d3617d41c987090dae31a439597af1222150c43592731d290166baa8ce904321c94b8e805918d2032c74a40bd806e5d5407e80d108fe05a40a180b90a7e02f402c810501825c7439f81c90c0a0c2c06a88c302a6481a05ec53f02861eac2fa87090dae1cac488886b24e603042a1907a8173079402d8a5f040100de01b80bd0172041205ec03700b25d5407e978314be5c740af965d0bd214ac185821b091204bc06480bd08fe33a463481c92de2230c40e982f2e0a394408a88a8817b05a406a81c92de2230c40e8a2280b360240614037806e04bcada87990a865ebc00880bd2716069420780f9087210dc143805908c203ac539412f818211fc74a40f98022150cada84570f320ffc1ea40bd806e02f423f817b071603e4bd7854308fe030207cc47f01a902f674a8e510a860e2cbd78c68806f00dc05e8e510712034205ec03701fa0864baa8ce91506370c008938b2222103c05e83fb0ce6125c07581a2817b14dc0e49111091249b445c891903e63a4201bc66f01fa1cfc28680d10bea0044baa87ab2fba11fc1538169053e14dc09780370c86190431f825f026222f445f88b910d622ec455889b1232087c0bd938b2222100c09e87050e0e160c41288d510b6220c4208149017a10a4a5f846b2a1a03e416a814d0962154c1f8903a829b07cc0f240bd88b603ac06f80bc8293122429b850d0e4a0fbc1fd814903ca5b3c36b806d099a0cd4827413d8cde2372098d75502d203f439296f10912444412d412f8e7e23f447c886b0f2e5bc48b7817a81fb5f740ae97dd01a203f4b8e8ec524c21e743cd801d0712397495f84411e76125485340fdafba039463b8231010603f476287c71ffa297cada8cf71d523ae40978eb303161a7c08d848b0f222032097d7dd025d03f6bee80fc825f13dc0ae40c78dae031a090c2c32fd5046e0c58153036103f61c98c7681a303f46af9755194e046c07e8d5f2fba359409085531ab21b5c0988d5d016a1ec413a847f1aae13dc6ad870901a249ca090c1311aba04bc07e8d5f2fba3594090811b04ea02d4bd78c1b08fe08b46ab8d5909ee1b5c0a9963d1ab504c607e8d5f016a09d4a7f847f1aad04be07e8d5f2fba359409080b5025e329c29f822d1ab104be1e58121800a346a08dc11b027209d405a84811ffa357a08dc1211a9a04bc6b287410236306c09c8275016a329c0e384811abe11fc52f8d571ab213dca7f8a231ab605fc6ae412f84ea02d4bee812e824302d413a812f0272602405a8275024204be2408d5e8243048465380050772346a090cd5d2fba359405a827515060ecc68d40fd81fa02d208dc051027103fe33887ab0e8250cc97e407188da01c207dcacf0c7611ba078c4811be9036e64e97dd1929035606a812f2fba085407d815101fe048407880db02ce0724936892b11850356097811b0566035407880db0912122cb2e8194825f068407d81510242478208dc0fb02a203c406d80ff02ce046c10a812f00121f5c0db9182825f297c06ac0fb01aa046c10a40d583f6054407f80f101b6059c09780d52a7104be07f815101e2036c0c9830b02421b5c2bf412181e2036c07f81670a6214dc0d097dd042903ee00280fa823700141e6826281e303c41df83cd042a03fc0b38151023607b40d0411b825e0f3410a80ff02ce046c0a8953903f6074433881213012064a097c3b30499046e08d81a10a86462cbc1820105de587c9ab8572824321bc481886d03f61eac07f816700da507c159870905c2065208dc567253600b207fc0050796098a07dc3bf04c503c6002826281bb0b0401a82c68163232c45992e5080611cc23880f10f42)))) (q (q (ReplayFast.packedGroup 6 0x11d418780eb0442088ca0b839480bf0354038805f130202741e840698c0e18443e382cf014210cc237401b81aa0004016801b2f061f1c52f95b50f5e14ac19e8c6507ae5dbc43786d12495004e30e81070606014c1dd861d077e000c03481bd0e4a00041f582cb000a0f2cbb7830906e607d400990291812318c358914480d3014c0de80050c3a1c9400084b104c21f54a6d8ac1013a0c0c049883d191e2d6484b983280a70d7400280011111013e53181b5012e06cc04a8404808318743038611000206f401a8419133601041b2976f191e01ba020c00106ae131c050804114d900be63a8c0f193a3f3c633400180020efc00c861d0002105420d802f06c206f402793bd0eb20d22027c41b005e0d840de83570002006430e8271002210542df8053062e013c2238451092600fc091834880a700bc1b0841b000200641d9827105420bc4008830928aa3c24026c0af20fd00be000841b00320f341d982710c3a004420a8089062e1fa4026802f2ca6021c840402f84e2004418b84bb07660bc4017404d84e2004418b84bb07660bc401782713056467c0b182490882014c2648b2a805f00443f482a120fe0d2414594551eda3c9c01780ae806f11fc6214019882a106c00c8069016201340de80bf017a00da05fc41b003216fc0008069016201340de83eb01aa0fec1e6826d03fa0dac0c740b1877e0002034c41b0002105403480bf07d602c401680d5079a0f2c0e68471141a110c2188c0b1f7902fe00c8001002216fcbc187c70886114418b835f063603ea034c019009b0004008836106ba022418b40198002004420a841b06060c2405f804d01620fec1ff83cb288e3c14b4189cb2f4e0062026c0010b7e106c14a8205009a0ddc034404d8b7e106c0008303060204e420a80c106460e843f483bf009903061df8c52817f00042df841b077609b4101820506ae177c0f086b710fe0efcb298928816300e40de401b8322036200cd50b2e5a41fc7938fdd20165c92000c41b020e0004c1580530c3a006420a85bf000a077c11d829b2a56033c25b8a1b017e0e1419440018036106c083861d003210542df8005053654ac06783ff01de286c000401b800a077c1e7841b0cf2041c30e8019082a16fc14d83fb07fe54ac05980cf08120bf418a8a1b035a006a00cd1792fba0044002907f003209ac12f83fb2eaa09bc053842d015607542a197e511ed02aea9c887510d6206c29f873f0afe3fc425e935a80335d54058800503be11fc20a841b003203040559782818302f46ec4019800a029c0ef847f2fba02f46ed83fb003214fc36b83910ba230ccc638dd2817b049c22180b988e61c9c23840b1800a077c23f9179082a106c6e1812701571144a85408381aa023403fc481186d01ee807815b20910006a85800080b3130c70e95e72c7a389202bcdf304720972025c39101a900de1688201009a11fc686401d9bf637343eb8dec8037077c13580d50372097406381d4802b005400d80bd0796015a00dc00502fa005411e933f0171005600283cb0295000e00a80050006006c24083cd03bd006e1e6825e80070054139803700f6019c00e8ad30ad2231c45c80590012034417f819b00061204153829f01ca030495496f1003610a40a1804b1e7643e42478183044e0fec83f900f20ae190431f82812081000e01b82ff08c601ec0cd801504e6019c00e8ad30ad2231c45c80590012001403f817525525bc400d820707f6415c001907e80f70054002807b090202aa03dc3cb04bd0076002807b0162007412f816901da3db200ec0b1003a005402c803701a2020c06182eb0335030e240810a816300540618037019202c417f8059003a0344041801509021f0c085986904fe403a058c0370161032600a853d006e0c3403d90951192459c482824f000a0ecc12f407b803a005401b8009000a00bc83f807b03b60bfc23d8431111e41aa061c07f0902039203dc119003b005403d801d032e016479382eb004501ee00e800504be05a40eb80ed0aa200c459c401d802a0074072807b212902c694d82fe80f700dc17f88cb1022076c01b830d00b20024218851501ee1f0c0c181430162046c0bd986901a9007601b830d002a016400480d105fe120494d85150f8610c403f81f9002607a407b909f2b6e03cc30880e905f2232c2ed881103a6046cc34810a802b00dc17f8037024a0164068801500f6020c63881bd039a032200ac037000a372402c80c3002a007c00e8c71115a0f3475f80cb2ec23ab2065c1530a7e0c3408d880f22ce484c1d98e80803b073400e81bd0193058c0b983d0803b027c00e821d081a0e5200ec3f30832630439b86e504ad005602c801d29e2594c00a841907e5007601b88ad2ec2016437b8037000a372400488ad039a0fec00e80d71396051c1b88ed6818700dc0028dc9079633c205ec00521be02e61e58468815b1cfcb7891a309121b44a6d405980b202b40ee8037030e076c00281df021e044c1e6807f0b160ecc0bc40ad80b20014055c3cb03bd016602c8481000a00dc17f820104b60664a4580b90155016601b82ff00b233f40cc960b015a02e61fe8257043a04240868405037502b600280ab9112028e01a833680b3028c01bd7dd006e01640ba80ab002602b4baa92612e3a1e6c0e280bd017203a205ec1dd1f7e01fa05cd75503ba) (q (ReplayFast.packedGroup 6 0x1b6038803700da053c05f80c10096010400d855326ee0ef41fd821d0dd6109c20e8099112e298c37f8257010a0cfc2c8407180da00dc0a780bf1882012c2a983eb0096010400d82bb0202225a036c14f006e0304025804100361af413886f729e2282c1b2800116b256ea025c07100da012a038c037013602ba036c00500e5012e01b809b1c4100de0028087006e02b46d2804b006e021c04a80ad011233640028da52a7221bc4818071098601b40744071817e01c2044c005006e021c056808880e300dc0508087015a312201bc0a1018602c401b83cb180500de05080c301aa01c4bee8c4f2a7221bc481887510d6206c04e803700de024a061c09d017e00da04ec0a1010e3134baa809c806f130c06480d9006e028406140378142035411b8071180602ac01b40d98192010400d9755284a0e1411f8ccf046e02acc638e0081935f740508c4f0082006ca1283851c11028604380a101925f741c88e4a8193021c064404b879a012a050c087014203261c88094814308cc07580a10e7e036429b87d701924c4a050c0eb00e2028404380e5012638f2072c0a1072201c404380e481d701c40508233010e130c06c8391015638f4072d4ff08fe38b206cc391010e00146d483cb19b90346296981e819310a431e82888143021c1c881be812711fc0494037988e53fc01b409dafba021c03881bf19ba392c11b847f1c5a53fc0688e3c812b0254721404b80963912043c0410036187403887b9000a021c261809d01ca032411a82410c6a0f2c1d9873706c2092c050982b038e1d0480d80d48193027406483cb000a3ff46d240c9813a039406c8237010e130c00280c91b4a029c3e395b50156368a064c0870986027407280d900e21ee4885886f1206010400d861d019218d49e487c72b6a335cbc1852b0f8e4984ada809d01ca036403887b9221621d440d8237010e130c05580eb188d032604e80e501b201c43dc910b10ea206c11b80870986336429f80c9189203ae0a9921301d30ecc05040e5800a5f741e68da481b301c43dc910b10ea206c04e8087098600146d58e450f8e0f2c66f97832b6a49842958e3f189e032e0a98ff0813b01c42408005048202741e68234813b001404e4087895e001403984af002201c43dc8a5f1c8a0894885887510de206c4358903019633640378e3b0a2a021a065c00514be02261e58da480df14dc7f8814f00dd01c60468071011a022406581f701b20e0c09b40d981b207b40a040d98082006c06c855d02d90366065839103ed032e020801b019604dc3ad80d9009650940a040d98eb60014b8e80730281032e020801b06ce02a4065838502d9032e30e82df28920372049c5532f5e5b542a997af29fe0e446234073813a024c039409d8136027406581f903da04fa065c4810136089c0f6824a8193010442c801a813b0f2c04e409b800a45e4063809b077e369204dc3bf0135031e00283bf03bd028606480c700963844050975519a1028605080cb187d028615580c71c2e0284705822b0192012c70880d1318e383a068c0ab3002130a065c0a11c1603241c88e1481430efc05040c9819238440a2848105550326bee91791c2e03247fe8cd081930aac70587c7046e56d4ad78e0f0156130a063c14505565f742408e10814300146ce40958142025205fc0412cce006a057c3cd018102b602580ad09020252056c3cd0119012e04a804b090201ca04ac04b046a00141e68240809702b402580050481012e05681bf077e089c02580ad012a02b41df82270082006cb33921d098502b605780ad079600146d440af815e02fc24081f7072207e2061c3cb016102fe05f80ac818300146cf40bf808220e400d40b1800a30aa057c3c1015b02b4240813e815b02b424081ed03f102b600283bf01390286240816c80830a8402083bf000a010405091791b490286002809d83be026e2408240812b0f2c1254093890208d2043c47f1c5501be29b80ac80830104043806f004605dc793406f810e0104001806f00360e040098e030e6e0d5c913408780de000c002801b010e09041c6813301aa489cc3383cd05d60cc415582351f9e092a043c481010d01be0208003003601bc1c78e4280df021c0378481037d01be0378002810f00140ef80410282000c0438089879604fa043c1ed00e30f34039406f871e006a020c003000a006c020806f071e36a2037c06f0035010600d804100df1f1c00990e1234a1662020d7dd00360104c00806900320ff401281e9033e0f72034d80100b65f7403482c319265facbb7804f066e5cb2034c74503d1017e00288888083000c83c801b80be34d400d97551941006e00d80410005006e02f8d352fba34eca9c887510d60a3c05a801b08fe34b427b94ff045a34c469992730985017e1478053890202d2020c3bf0037001468a40138c3a001400980230832025c00d8afb00a612545fa83f30081014e009801b15f61874011971d08320014008800108b611c4003829a8037004c30e8419006a001430880010e5e1cb424f83bb0c6205ac40440138c3a014c1f581bd0b520efc00883cb06160ecc00183cd0c0e1844000841f0036073403480130dca1bdc884809b05f21592009c5a9077e014c0de801100260f2c1e6861d00060ecc18583eb0002107c00d81cd00d20944937976f159e627c188805f08b6) (ReplayFast.packedGroup 6 0x118422d832524de10a400a829b014e5f742a1838f003900de60b8046806700646638031056200cc82d93cf0e8500c60188033800a50f2018c01904ca42da00cccc700320efc1238417000a45e4206829b2a56003200cc2a10032331c01881e900ca034c9128357004900c6150801903d209940108cc70022012420b93bd0062025c18b82db06420afc00682a500660a8400c8cc70042018401c971d059a0ac48644033854204d4124840c8063025c150800505365f74baa987f24c20f4c3cd8a491b6d00869ea82a300860a8400084190022004c00280230042037c15f8031025216f40034031800a0004106943d201100862c480970086008416280b7073e500c14d824922f2218c6db40298006007c014838d01a900a624080c70046000c046801f071a0354a85830f1329009e0f4801f8052009c00f80050bf9009e0198027000a34ac014c3bf003d009e00f8027077e001414b4027804e02d400289f90062009c171801f016a0abc240822d1aee054c01b8017008203cc0144041838e0eb46a84037875a49bc6a882cb0ec100a601380b5045a12046bb803105c619c45118815109a1f9418f8189031609f46a293c50051009e8bc801f8096009c029801f008200c40018033006e015c05a8233251621d443587c72f0656bcada852b195632bc39f847f195243e427b8429266632b202bc0310066000c00f804100a600dc01387c72f0656bcada852b016a08cc9458875103621c4408847f00ae35ac27c8d6680af08cc87c84f708521f5c6ba8d7f2bbe046408d4037996e02d4119928b10ea206c3e397832b5e0162013c053003e01043e38031000608cc0028033016a4a2c43a881b00ae009c69580372f060166ada8d7d0a56032c6c7402780ae005c05a800304664a2c436884d2312096443a881b10e2204433887c7000a0044ad795b520fe057c312821b08fe016450a8d751ad6200c01384f700ba046c6bf4059816a19c4436884d236609f43dc84f90e7e072446b87950792350a02bc7c70006001405a80a7196e00dcada8cab195e11fc65484f7195a0ecc0688ca480a7007c02087c70062000c1198033009609ec0028297030a000c01b95b503fe02ac071404b80823ff400f4041827200c41c88002806f08b405a401f8062000c1f68033006200dc0208d95000632c40028d25076635440e388030096007a020c003046602d402984790081012e00994f0808302d40028185052e1a2411681fe806f001405a803709020f2c14b4037800a0f2c6924033800a02d40198481079a0a5a019d7dd000a0f346924031816a03540188481184500c606a97dd185200cc8bc87c7000608dc01895af17fe307cada80ab184100c61e58030806704e405a97dd18521eac06a80330006442c43a886f103621ac481847f183a00c4bee8c29016a53fc61081f3183e0f2c0378bfe80670efc018c005182500ae187803506be00ec210401b801e298c00280b5151e0004051970e801f0014046800f2fba00c4007812d2cce006c0468005001e5f741e780a7005600cc240825f243a09ba019c017000a0234bee83cf001241fc03382671b9237cc07980370082012c3818791076e0fdc0198dbc80970014bee8df31b92099c0468161079e019c00b86710e5617c406e827d23662134436834480835f74033891310ee0d1201bd48b01521d6c394907d00020dbc3108f272aca415a007c01b006e20e4007402b86d212045ce400f8036001401b808d001e09ac07880051b9e02a412494250c9a2cac6dc899d070a37ea007c0170036001404680a7006e599c02080a90ce21eac025825f09023724124982b284a54dc93097af001e10340b98daf1b8e1e741cd85430e1e58d4015404b803600140538017011a00dcb3380410a7e10b4054953910ea21b440d884d3056053c0f782131f1609f41ae8b40808309bc240805b1bb900de0468005052e34ac01b8d1f090260046924037800602340028037014e0bac00a4037852e08dc24080ab1a4a631c691401ba2f20efc00d80b5000a00c66928481052d006e00d89b3077e45e4018401b877e45e400d803181aa0234002807e803753d41df808d0756005c1df9179003600c4002848104d500c600b9179077e006c018800509020952018c017000a00dc05484d10082029c0b781712d9a4754025852b0d8a00c2025c7410f6e19c402c823900ae09bc02586d7283e039a02cc7b70ce2082c463941f0902012e1ed825c808300dc3db867109a208bc29e81c73056053c0f78815090208ec1ed941e806f02a48a8401b81524544268801b000a36f200dc01b006e01046d98e791cde03fa020c0f30e821eac33880051be629146f28e6f043e1e5c45a88512cce3e2c8c48ddd050a0a0c16986d729924b940c685f3091a11fc4464037800a099a00dc0051be9005e04d804b002e130c2a980372fba389c06081f9044e00140208a63278e0fec6698461061e13ac29b847f1c3e145470c4017809600dc0fc8227002e13dc02c4017806e030400b83cb19a5005e01b8e1d009607e411380171882006c70f94ff00b311fc70c401b806e012cbee8e270a7e3874258806d0082006c02c92730916187445e86352bad005e01b804b2fba389c020801b2f5e50942a18dfd1c3e49ccc0d801680db01b4261814f009600dc020801b2eaa334c0a9982b1881))) (q (q (ReplayFast.packedGroup 5 0x4bc41088adb215d002e002943d02ca002600c800b001206a40068039000a02a420b802d016a006c9de8036801b002c00481b502c606cc0b781a900320994016837b001e0044006831920fe5a4c4fe942d123a4092016c00b001206d40b181b304ca0044095800c8013006400f800b005a00240238417017a00140ef9179007a0de423f819c808f006400f800922f200b400281df001601140089755008e50b4045867307d2187403c4009805a00140ef800900920004547404984ca017a023d7550022113c16280bb051100b6005802d008700041b08024805b002c0228019003e298c1e582650132010c01f97092d7645e42b3942d05e200b402383e908321da2023d42d04ca1bb420e808b04d20a7441985911142195a016c013005a1c4c06e404384ca002c0228019003e026401e8a63079600fc0218001082e0ff454783bf030204ec128829d2b560ec4059815480870994460403f94c60fec1b880df01ae305c18b403d86c2448a01bd58b052d002e0058011006e001454781de805b107400898ad0a16282cc4e811f21f1002e01b8081005a1724024800b2fba00641fd803d03520924c06982b012e21545fa92612e3a006c20683dd014a1e74a7e84c9065d00f60168417001602f401b808100920efc00c8265003e0264571803f069217241fd97dd007e53f438082f100220d3409180df088600f4026403f80220f940e58fe9234a4bbc389402d80160efc01b8019005a06a4124980d3056027c04b885517ea103499f80510036132402a402d80320bc401b8351105a1f6441988a104ca002c0408ae3077e159c1788011285a010c20e808b053a120c231981323b5002e00c804b082e002c05483bf00a202a400c81a90452006a005c04b082e012401b80810032002c1df82ed003e0efc0088265007e0ff4a95849300a6286c21880cc8017006400f80110796099401b8ae300960fec20b804901020efc7f4804700a600b417f800b07060ba40f1815708fa079a029d3bd2a5602cc50694a48097006417882652e1d011e4d58291099e01f2021c725285a004420e85ed011601f42bb862118310106008803f05da035c5299038806f0064a16800120ad00ce20c82bb00020efc1d98033077a090c80c80908067185401f82ed0682033a018c44b039d0086bee81010aa6023a00ec1a900021064009801b058608a4bee82492f5e4ddc02d81590a865fac7af40198542001400c8cc700420994018806b003a004415880410e86178c2ca80130832116c9c5833b277a12541228036803b00440188033000a0064663802104ca00741588041a87a416a00ec2a1062e000c00287430b2a) (ReplayFast.packedGroup 4 0x1fa409a4003800600561ae800a800700a4006801300060d7c2de81bd0602007a001c00d00260a54001827900c60d4c1e381bd1645000e00183cd07660f2c006801306ca0cc40de802d003d00361df800d004e002c138830306a66214015400d801a1cdc1b0800d305606f4028803527ad00360068015005e06a400696a30076006c3b281e906aa00da017c00d005e0056013827d002a00a6138800a802b007c001801500ee00a41688201071a0e3c06d867101e62734a9c402f83520034b51801b007607a4b518765006e0d5c040400d807a009c531800b061e2c8c062827904ee00bc13883b30796003400f800300ee080418583cd06a60e341c78d0d112a1ee494681c72236126c64e866f01ea21b4646842909e9009e06e8026807b002c01dc03516fd006e18c801a80730c6403440098012083a01bc31901c1005e1968016805f0a4c00b4019801212e2006d26f002d002e7ee80098012099400687650002002a006cf47008600bc006826500320d92017c02f05423d1a006c0370076003403a8037007200ee1ad801880730034000803a8033002400c4037801a00be000826500120b22016c38d071e00ba00cc1bd003100361aa8357001900660048265003e5cb43b2800f8b7a004c102400d84ca00440e080050012040c419888320ae)) (q (ReplayFast.packedGroup 3 0x4150800b20ae00d415c8f27001e0d8c1ac808f1f3e12c403d400fa01e002c01a8f27054200547cf973113590036001800506f2077c240895e8013004c003c003000a077c0088a8e80070efc0018361000d000e001800d000e16f420c803500260004531800901520aec02080210692049c05980d7006202e2004c003001a001c2de841900260004007802304da005c00e8bf508ee00e409a40078006001c022800d006a004c000800907d2008c04c83cb007e5f640c0801914a60b9a004c00d0002013a003c003006a0d940068013000e02a40194007800600d41d9800d0002002420c801314c6008c003805b062e) (ReplayFast.packedGroup 2 0x645e40004003807a002c01a835d000a0fac00140018002002401a800a80030034000800700150036000800f001a06f41b18025084d003e05480008007000c041400d800625e2004c003020d001e0018bbe8003000c0028009000e240400697dd0c2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40979 : (runProg 6 (evenMask 217) (s40979,get4 s40979 0) p40979).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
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
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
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
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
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
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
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
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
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
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h88 h90 h92 h94 h100 h102 h104 h108
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u28 := (R (R (R (R (R Z7507 u24 24) u44 44) u88 88) u92 92) u108 108)
  have u40 := (R (R (R (R (R Z7547 u24 24) u44 44) u88 88) u104 104) u108 108)
  have good : Claims4 f s40979 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3397,(R (R Z7293 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z712,Z4206,Z712,Z712⟩,⟨(R u102 Z1756 102),Z4905,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2678,Z5438,Z2678,Z2678⟩⟩,⟨⟨Z153,Z3637,(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),Z153⟩,⟨Z924,Z4366,Z924,Z924⟩,⟨(R u40 Z2050 40),Z5035,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z2840 127),Z5659,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3842,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1102 u24 24) u30 30),Z4648,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2230,Z5175,Z2230,Z2230⟩,⟨Z3012,Z5868,Z3012,Z3012⟩⟩,⟨⟨Z507,Z4038,Z507,Z507⟩,⟨(R u28 Z1399 28),Z4772,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u49 Z2515 49),Z5299,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3220,(R (R Z7029 u44 44) u108 108),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3462,Z7392,(R u65 Z28 65)⟩,⟨(R u79 Z748 79),Z4243,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z4932,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2700,Z5460,Z2700,Z2700⟩⟩,⟨⟨(R u100 Z183 100),Z3694,Z7755,(R u100 Z183 100)⟩,⟨Z970,Z4468,Z970,Z970⟩,⟨Z2122,Z5058,Z2122,Z2122⟩,⟨(R Z2906 u104 104),Z5733,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z400 u88 88),Z3878,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1167,Z4684,Z1167,Z1167⟩,⟨(R Z2342 u111 111),Z5202,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3063 127),(R (R Z6796 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4078,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1478 94),Z4793,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2539 113),Z5320,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3254 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3521,(R (R Z7482 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u79 Z787 79),Z4294,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1923,Z4955,Z1923,Z1923⟩,⟨Z2764,Z5503,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z237 65),Z3739,(R (R Z7790 u44 44) u108 108),(R u65 Z237 65)⟩,⟨(R (R Z1018 u88 88) u92 92),Z4512,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2154,Z5081,Z2154,Z2154⟩,⟨(R u113 Z2946 113),Z5750,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3946,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1265 90),Z4724,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2375,Z5239,Z2375,Z2375⟩,⟨(R u63 Z3128 63),(R (R Z6887 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4124,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z4832,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2571 113),Z5361,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3293 127),Z7169,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3589,(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4328,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u102 Z1976 102) u104 104),Z4991,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2794,Z5629,Z2794,Z2794⟩⟩,⟨⟨Z284,Z3794,Z284,Z284⟩,⟨Z1063,Z4550,Z1063,Z1063⟩,⟨Z2181,Z5116,Z2181,Z2181⟩,⟨Z2992,Z5840,Z2992,Z2992⟩⟩,⟨⟨Z486,Z4004,Z486,Z486⟩,⟨(R u94 (R u90 Z1333 90) 94),Z4747,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u102 Z2392 102),Z5265,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3194,Z6933,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z660 79),Z4170,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4883,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),Z5401,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3325,(R (R Z7212 u24 24) u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3420,(R (R Z7310 u24 24) u88 88),(R u1 Z7 1)⟩,⟨Z719,Z4222,Z719,Z719⟩,⟨(R u100 Z1797 100),Z4914,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2682,Z5442,Z2682,Z2682⟩⟩,⟨⟨(R Z164 u36 36),Z3644,(R (R Z7564 u24 24) u88 88),(R Z164 u36 36)⟩,⟨Z941,Z4426,Z941,Z941⟩,⟨Z2083,Z5040,Z2083,Z2083⟩,⟨(R u127 Z2849 127),Z5689,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3858,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 Z1110 94),Z4658,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R (R Z2240 u108 108) u111 111),Z5185,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u63 Z3024 63),Z6713,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4046,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u28 Z1403 28),Z4778,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u113 Z2527 113),Z5303,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3224,Z7043,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3467,(R (R Z7403 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u15 Z759 15),Z4250,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1871,Z4936,Z1871,Z1871⟩,⟨(R u113 Z2727 113),Z5481,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3708,(R (R Z7761 u44 44) u108 108),(R u100 Z187 100)⟩,⟨(R u28 Z978 28),Z4484,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2131,Z5065,Z2131,Z2131⟩,⟨(R (R Z2910 u88 88) u104 104),Z5737,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3882,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R (R Z1177 u88 88) u95 95),Z4696,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R Z2347 u111 111),Z5206,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u28 Z3086 28),(R (R Z6802 u24 24) u88 88),(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨Z565,Z4094,Z565,Z565⟩,⟨(R Z1499 u95 95),Z4797,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2543 49),Z5325,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3265 63),(R (R Z7102 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3531,(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),(R u65 Z65 65)⟩,⟨(R u79 Z791 79),Z4300,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z1958 102),Z4962,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2775,Z5507,Z2775,Z2775⟩⟩,⟨⟨Z247,Z3759,Z7807,Z247⟩,⟨(R (R Z1022 u88 88) u92 92),Z4528,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R Z2158 u44 44),Z5085,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2955 113),Z5818,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3971,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1273,Z4732,Z1273,Z1273⟩,⟨(R u102 Z2379 102),Z5245,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3151 127),(R (R Z6896 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4132,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1542 94),Z4842,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2575 113),Z5369,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3297 127),Z7184,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,(R (R Z7538 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R Z886 u26 26),Z4342,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1989,Z5004,Z1989,Z1989⟩,⟨(R u102 Z2799 102),Z5635,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u102 Z291 102),Z3810,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1071,Z4624,Z1071,Z1071⟩,⟨(R Z2186 u108 108),Z5140,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u90 Z2998 90),Z5844,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z492,Z4008,Z492,Z492⟩,⟨(R u28 Z1343 28),Z4751,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R Z2477 u44 44) u47 47),Z5286,(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,⟨(R Z3201 u30 30),(R (R Z6950 u24 24) u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z689,Z4178,Z689,Z689⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4887,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),Z5408,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3351,Z7254,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,(R (R Z7316 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z731 15),Z4230,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1808,Z4920,Z1808,Z1808⟩,⟨(R u100 Z2687 100),Z5450,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z173,Z3663,(R (R Z7618 u44 44) u108 108),Z173⟩,⟨Z952,Z4442,Z952,Z952⟩,⟨Z2108,Z5050,Z2108,Z2108⟩,⟨Z2859,Z5725,Z2859,Z2859⟩⟩,⟨⟨Z349,Z3863,Z349,Z349⟩,⟨(R u94 Z1120 94),Z4663,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R Z2316 u47 47),Z5189,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3045 127),(R (R Z6734 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4054,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u28 Z1413 28),Z4782,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u113 Z2531 113),Z5307,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3237 63),Z7062,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3493,(R (R Z7409 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u15 Z763 15),Z4264,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1899 102),Z4941,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2738 113),Z5489,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3718,Z7767,(R u1 Z211 1)⟩,⟨(R u28 Z985 28),Z4496,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2136,Z5069,Z2136,Z2136⟩,⟨(R u49 Z2917 49),Z5741,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3886,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1235,Z4704,Z1235,Z1235⟩,⟨Z2352,Z5216,Z2352,Z2352⟩,⟨(R Z3118 u108 108),(R (R Z6843 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z587 u44 44),Z4102,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u94 Z1530 94),Z4802,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2547 49),Z5346,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3269 63),Z7139,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3540,(R (R Z7522 u24 24) u88 88),(R u65 Z69 65)⟩,⟨Z810,Z4306,Z810,Z810⟩,⟨(R u102 Z1968 102),Z4979,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2779 u38 38),Z5600,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z261,Z3764,(R (R Z7836 u44 44) u108 108),Z261⟩,⟨Z1037,Z4538,Z1037,Z1037⟩,⟨Z2167,Z5090,Z2167,Z2167⟩,⟨Z2965,Z5822,Z2965,Z2965⟩⟩,⟨⟨Z460,Z3982,Z460,Z460⟩,⟨Z1287,Z4736,Z1287,Z1287⟩,⟨(R u102 Z2383 102),Z5254,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3163 127),Z6904,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4144,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1546 94),Z4854,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2594,Z5390,Z2594,Z2594⟩,⟨Z3316,Z7198,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,(R (R Z7545 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R u90 Z901 90),Z4348,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5008,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u63 Z2815 63),Z5643,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z300,Z3816,Z300,Z300⟩,⟨Z1076,Z4632,Z1076,Z1076⟩,⟨Z2204,Z5144,Z2204,Z2204⟩,⟨(R u90 Z3004 90),Z5848,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z498,Z4023,Z498,Z498⟩,⟨Z1356,Z4760,Z1356,Z1356⟩,⟨(R (R Z2503 u108 108) u111 111),Z5290,(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,⟨(R u94 Z3210 94),(R (R Z6956 u24 24) u88 88),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R Z695 u30 30),Z4186,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R Z1733 u36 36) u38 38),Z4896,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2647,Z5412,Z2647,Z2647⟩,⟨Z3372,(R (R Z7278 u44 44) u108 108),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3455,Z7356,(R u65 Z24 65)⟩,⟨(R u79 Z742 79),Z4238,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1854 100),Z4925,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2691,Z5456,Z2691,Z2691⟩⟩,⟨⟨(R u100 Z177 100),Z3680,Z7740,(R u100 Z177 100)⟩,⟨Z965,Z4456,Z965,Z965⟩,⟨Z2115,Z5054,Z2115,Z2115⟩,⟨(R u40 Z2873 40),Z5729,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u40 Z366 40),Z3873,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1129,Z4670,Z1129,Z1129⟩,⟨Z2326,Z5196,Z2326,Z2326⟩,⟨(R u127 Z3056 127),(R (R Z6759 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4062,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1468 u30 30) u31 31),Z4787,(R (R Z1468 u30 30) u31 31),(R (R Z1468 u30 30) u31 31)⟩,⟨(R u113 Z2535 113),Z5311,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3248 127),(R (R Z7085 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,(R (R Z7448 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u15 Z767 15),Z4282,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1906 102),Z4949,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2745 113),Z5493,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3733,Z7786,(R u65 Z226 65)⟩,⟨Z1000,Z4504,Z1000,Z1000⟩,⟨Z2144,Z5075,Z2144,Z2144⟩,⟨(R u49 Z2930 49),Z5746,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3911,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1259 u26 26),Z4712,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2360,Z5220,Z2360,Z2360⟩,⟨(R (R Z3122 u92 92) u108 108),(R (R Z6877 u44 44) u108 108),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R Z613 u108 108),Z4116,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u94 Z1534 94),Z4812,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u49 Z2551 49),Z5351,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3273 63),(R (R Z7158 u44 44) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z88,Z3555,(R (R Z7527 u24 24) u88 88),Z88⟩,⟨(R u49 (R u1 Z830 1) 49),Z4318,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u102 Z1972 102) u104 104),Z4987,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u102 Z2787 102),Z5605,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z275,Z3771,(R (R Z7846 u44 44) u108 108),Z275⟩,⟨Z1051,Z4543,Z1051,Z1051⟩,⟨Z2171,Z5098,Z2171,Z2171⟩,⟨(R Z2987 u26 26),Z5835,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z482 u26 26),Z3992,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1323 90),Z4743,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u102 Z2388 102),Z5261,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3175,Z6917,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z656 79),Z4160,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u94 Z1648 94),Z4858,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u49 Z2609 49),Z5395,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3320,(R (R Z7207 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z139,Z3620,(R (R Z7556 u24 24) u88 88),Z139⟩,⟨(R u90 Z908 90),Z4356,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z2029 u111 111),Z5029,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 Z2824 63),Z5648,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3829,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1095,Z4640,Z1095,Z1095⟩,⟨(R (R Z2211 u44 44) u47 47),Z5168,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3008,Z5852,Z3008,Z3008⟩⟩,⟨⟨(R u90 Z502 90),Z4030,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R (R Z1389 u92 92) u95 95),Z4766,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u49 Z2510 49),Z5295,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3214,Z6969,Z3214,Z3214⟩⟩,⟨⟨(R u94 Z705 94),Z4191,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1737 u38 38),Z4901,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2670 u36 36),Z5416,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3380,Z7287,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3412,Z7294,(R u1 Z4 1)⟩,⟨(R u94 Z714 94),Z4208,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1765,Z4906,Z1765,Z1765⟩,⟨(R u100 Z2679 100),Z5439,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨Z158,Z3639,(R (R Z7561 u24 24) u88 88),Z158⟩,⟨Z934,Z4368,Z934,Z934⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),Z5037,(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u127 Z2841 127),Z5660,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3847,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 Z1107 94),Z4652,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R (R Z2236 u108 108) u111 111),Z5176,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3018,Z5869,Z3018,Z3018⟩⟩,⟨⟨Z512,Z4040,Z512,Z512⟩,⟨(R u28 Z1400 28),Z4773,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u49 Z2524 49),Z5300,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u94 Z3221 94),(R (R Z7030 u44 44) u108 108),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3463,(R (R Z7398 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R u79 Z751 79),Z4244,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z4933,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u49 Z2706 49),Z5461,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z184,Z3701,Z7758,Z184⟩,⟨(R u28 Z972 28),Z4470,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2125,Z5060,Z2125,Z2125⟩,⟨(R Z2907 u88 88),Z5734,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z401 u104 104),Z3879,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1168,Z4688,Z1168,Z1168⟩,⟨(R Z2343 u111 111),Z5203,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3068,(R (R Z6797 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z556 79),Z4080,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1480 94),Z4794,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2540 113),Z5322,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3257 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3524,Z7485,(R u65 Z62 65)⟩,⟨(R u79 Z788 79),Z4296,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1955 102),Z4958,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2768,Z5504,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z238 65),Z3741,Z7793,(R u65 Z238 65)⟩,⟨(R Z1019 u88 88),Z4522,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2155,Z5082,Z2155,Z2155⟩,⟨(R u113 Z2947 113),Z5751,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3955,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1267 90),Z4726,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u102 Z2376 102),Z5240,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3136 63),Z6888,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z618,Z4126,Z618,Z618⟩,⟨(R u94 (R u90 Z1539 90) 94),Z4835,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2572 113),Z5365,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3294 127),Z7173,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3591,(R (R Z7535 u24 24) u88 88),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4338,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,Z4995,Z1977,Z1977⟩,⟨(R u102 Z2795 102),Z5630,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u102 Z286 102),Z3795,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1064,Z4552,Z1064,Z1064⟩,⟨(R Z2183 u108 108),Z5120,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2994,Z5841,Z2994,Z2994⟩⟩,⟨⟨(R u90 Z488 90),Z4005,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1334 90),Z4748,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u102 Z2394 102),Z5266,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3198,Z6944,Z3198,Z3198⟩⟩,⟨⟨Z669,Z4172,Z669,Z669⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4884,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),Z5402,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3326,(R (R Z7213 u24 24) u88 88),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3425,(R (R Z7311 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z726 15),Z4224,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1798 100),Z4916,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2683 100),Z5443,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R Z165 u36 36),Z3645,(R (R Z7565 u24 24) u88 88),(R Z165 u36 36)⟩,⟨Z948,Z4428,Z948,Z948⟩,⟨Z2084,Z5041,Z2084,Z2084⟩,⟨(R u127 Z2850 127),Z5690,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3859,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 Z1111 94),Z4660,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R Z2241 u111 111),Z5186,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3025 63),Z6714,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4048,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u28 Z1404 28),Z4779,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u113 Z2528 113),Z5304,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3232 63),(R (R Z7048 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),(R u65 Z34 65)⟩,⟨(R u15 Z760 15),Z4252,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1892 u38 38),Z4937,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2731 113),Z5484,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z188,Z3710,(R (R Z7762 u44 44) u108 108),Z188⟩,⟨(R u28 Z979 28),Z4488,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2133,Z5066,Z2133,Z2133⟩,⟨(R (R Z2911 u88 88) u104 104),Z5738,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3883,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R (R Z1179 u88 88) u95 95),Z4698,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2348,Z5207,Z2348,Z2348⟩,⟨(R Z3092 u44 44),(R (R Z6803 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z567,Z4096,Z567,Z567⟩,⟨(R u94 (R u90 Z1527 90) 94),Z4798,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u49 Z2544 49),Z5326,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3266 63),Z7128,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3533,(R (R Z7498 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R u79 Z792 79),Z4301,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1959 102),Z4963,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2776 u38 38),Z5508,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z249,Z3760,(R (R Z7811 u44 44) u108 108),Z249⟩,⟨Z1023,Z4532,Z1023,Z1023⟩,⟨(R Z2159 u44 44),Z5086,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2956 113),Z5819,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3974,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1274,Z4733,Z1274,Z1274⟩,⟨Z2380,Z5246,Z2380,Z2380⟩,⟨(R u127 Z3152 127),Z6898,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4138,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u94 (R u90 Z1543 90) 94),Z4851,(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u113 Z2576 113),Z5370,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3298 127),(R (R Z7188 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),(R u65 Z117 65)⟩,⟨Z887,Z4343,Z887,Z887⟩,⟨(R Z2003 u47 47),Z5005,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2801,Z5636,Z2801,Z2801⟩⟩,⟨⟨(R u102 Z292 102),Z3811,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1072,Z4626,Z1072,Z1072⟩,⟨Z2187,Z5141,Z2187,Z2187⟩,⟨(R u90 Z3001 90),Z5845,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u90 Z495 90),Z4018,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u28 Z1344 28),Z4752,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2496,Z5287,Z2496,Z2496⟩,⟨(R Z3202 u30 30),(R (R Z6951 u24 24) u88 88),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R Z692 u30 30),Z4180,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4888,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),Z5409,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3352,Z7255,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3439,(R (R Z7317 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z732 15),Z4234,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1817,Z4921,Z1817,Z1817⟩,⟨Z2688,Z5451,Z2688,Z2688⟩⟩,⟨⟨(R u100 Z174 100),Z3665,(R (R Z7625 u44 44) u108 108),(R u100 Z174 100)⟩,⟨Z960,Z4444,Z960,Z960⟩,⟨Z2110,Z5051,Z2110,Z2110⟩,⟨Z2860,Z5726,Z2860,Z2860⟩⟩,⟨⟨Z353,Z3864,Z353,Z353⟩,⟨Z1121,Z4664,Z1121,Z1121⟩,⟨(R Z2317 u47 47),Z5192,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3049 127),Z6738,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z536,Z4056,Z536,Z536⟩,⟨(R u28 Z1414 28),Z4783,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u113 Z2532 113),Z5308,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3238 63),(R (R Z7068 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,(R (R Z7410 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R u15 Z764 15),Z4266,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1900 102),Z4944,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2739 113),Z5490,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3719,Z7768,(R u1 Z213 1)⟩,⟨Z986,Z4498,Z986,Z986⟩,⟨Z2141,Z5070,Z2141,Z2141⟩,⟨(R u49 Z2920 49),Z5742,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3895,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1247,Z4706,Z1247,Z1247⟩,⟨Z2354,Z5217,Z2354,Z2354⟩,⟨(R Z3119 u92 92),(R (R Z6874 u44 44) u108 108),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z593,Z4104,Z593,Z593⟩,⟨(R u94 (R u90 Z1531 90) 94),Z4806,(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u49 Z2548 49),Z5348,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3270 63),Z7144,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3542,(R (R Z7523 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z811,Z4308,Z811,Z811⟩,⟨(R u102 Z1969 102),Z4980,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2781,Z5601,Z2781,Z2781⟩⟩,⟨⟨Z264,Z3765,Z7839,Z264⟩,⟨Z1038,Z4540,Z1038,Z1038⟩,⟨Z2168,Z5091,Z2168,Z2168⟩,⟨Z2966,Z5828,Z2966,Z2966⟩⟩,⟨⟨Z472,Z3984,Z472,Z472⟩,⟨(R u94 (R u90 Z1319 90) 94),Z4738,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u102 Z2385 102),Z5255,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3164 127),Z6907,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4146,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 Z1550 94),Z4855,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u49 Z2596 49),Z5392,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3317,(R (R Z7202 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),(R u65 Z128 65)⟩,⟨(R u90 Z904 90),Z4350,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5009,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u63 Z2820 63),Z5644,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3817,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1082,Z4634,Z1082,Z1082⟩,⟨Z2205,Z5145,Z2205,Z2205⟩,⟨Z3005,Z5849,Z3005,Z3005⟩⟩,⟨⟨(R u90 Z499 90),Z4024,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1361,Z4761,Z1361,Z1361⟩,⟨(R (R Z2504 u104 104) u111 111),Z5291,(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,⟨Z3211,(R (R Z6957 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R Z696 u30 30),Z4188,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1734 u36 36) u38 38),Z4897,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2658,Z5413,Z2658,Z2658⟩,⟨Z3375,(R (R Z7283 u44 44) u108 108),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R (R Z7357 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u79 Z743 79),Z4240,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1860 100),Z4926,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2692 100),Z5457,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u100 Z180 100),Z3684,(R (R Z7743 u44 44) u108 108),(R u100 Z180 100)⟩,⟨Z966,Z4458,Z966,Z966⟩,⟨Z2116,Z5055,Z2116,Z2116⟩,⟨(R Z2881 u24 24),Z5730,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z374 u24 24),Z3874,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R Z1150 u24 24) u31 31),Z4672,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2327,Z5197,Z2327,Z2327⟩,⟨(R u127 Z3057 127),(R (R Z6765 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4072,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1469 u30 30) u31 31),Z4788,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u113 Z2536 113),Z5312,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3249 127),(R (R Z7086 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,Z7449,(R u1 Z42 1)⟩,⟨(R u15 Z768 15),Z4284,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1907 102),Z4950,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2750,Z5499,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z227 65),Z3735,(R (R Z7787 u44 44) u108 108),(R u65 Z227 65)⟩,⟨Z1006,Z4506,Z1006,Z1006⟩,⟨Z2145,Z5076,Z2145,Z2145⟩,⟨(R u49 Z2932 49),Z5747,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3926,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1260 u26 26),Z4716,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2361,Z5221,Z2361,Z2361⟩,⟨(R (R Z3123 u92 92) u108 108),Z6884,(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4118,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u94 Z1535 94),Z4827,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2568 113),Z5358,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3274 63),Z7159,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3559,(R (R Z7528 u24 24) u88 88),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4320,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u102 Z1973 102) u104 104),Z4988,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u102 Z2789 102),Z5606,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u102 Z277 102),Z3773,(R (R Z7848 u44 44) u108 108),(R u102 Z277 102)⟩,⟨Z1052,Z4544,Z1052,Z1052⟩,⟨Z2172,Z5099,Z2172,Z2172⟩,⟨(R Z2989 u26 26),Z5836,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z483 u26 26),Z3998,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1324 90),Z4744,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u102 Z2389 102),Z5262,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3177,(R (R Z6918 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z657 79),Z4162,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1657 u88 88) u92 92) u95 95),Z4876,(R (R (R Z1657 u88 88) u92 92) u95 95),(R (R (R Z1657 u88 88) u92 92) u95 95)⟩,⟨(R u49 Z2610 49),Z5396,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3321,(R (R Z7209 u24 24) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3632,(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),Z141⟩,⟨Z913,Z4358,Z913,Z913⟩,⟨(R u40 Z2038 40),Z5032,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u63 Z2826 63),Z5649,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3830,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1097 u24 24) u30 30),Z4642,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R (R Z2212 u44 44) u47 47),Z5169,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u90 Z3009 90),Z5863,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z503,Z4032,Z503,Z503⟩,⟨(R (R Z1390 u92 92) u95 95),Z4768,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u49 Z2511 49),Z5296,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u94 Z3216 94),(R (R Z6996 u44 44) u108 108),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z706,Z4194,Z706,Z706⟩,⟨(R u102 (R u100 Z1749 100) 102),Z4902,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R Z2671 u36 36),Z5417,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3392,Z7289,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,Z7305,(R u1 Z5 1)⟩,⟨(R u94 Z716 94),Z4210,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1788 u36 36),Z4908,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2680,Z5440,Z2680,Z2680⟩⟩,⟨⟨Z162,Z3641,(R (R Z7562 u24 24) u88 88),Z162⟩,⟨Z935,Z4422,Z935,Z935⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),Z5038,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u127 Z2846 127),Z5661,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3848,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1108,Z4654,Z1108,Z1108⟩,⟨(R (R Z2237 u108 108) u111 111),Z5177,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u63 Z3019 63),Z5870,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4042,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u28 Z1401 28),Z4776,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u113 Z2525 113),Z5301,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u94 Z3222 94),Z7033,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3464,(R (R Z7401 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4246,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z4934,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u49 Z2707 49),Z5462,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3703,(R (R Z7759 u44 44) u108 108),(R u100 Z185 100)⟩,⟨Z973,Z4472,Z973,Z973⟩,⟨Z2128,Z5061,Z2128,Z2128⟩,⟨(R (R Z2908 u88 88) u104 104),Z5735,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3880,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1171,Z4692,Z1171,Z1171⟩,⟨(R Z2344 u111 111),Z5204,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3071,(R (R Z6798 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z557 79),Z4090,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1481 94),Z4795,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2541,Z5323,Z2541,Z2541⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),(R (R Z7093 u24 24) u88 88),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3527,(R (R Z7491 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R u79 Z789 79),Z4297,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1956 102),Z4959,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2771,Z5505,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z239 65),Z3756,(R (R Z7803 u44 44) u108 108),(R u65 Z239 65)⟩,⟨(R Z1020 u92 92),Z4524,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2156,Z5083,Z2156,Z2156⟩,⟨(R u113 Z2952 113),Z5752,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3959,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1268 90),Z4728,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2377,Z5243,Z2377,Z2377⟩,⟨(R u63 Z3138 63),Z6891,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4128,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u94 Z1540 94),Z4836,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u113 Z2573 113),Z5366,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3295 127),(R (R Z7174 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3594,(R (R Z7536 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z864,Z4340,Z864,Z864⟩,⟨(R u40 Z1978 40),Z4997,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u102 Z2796 102),Z5633,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3799,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1069,Z4621,Z1069,Z1069⟩,⟨(R Z2184 u108 108),Z5123,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u90 Z2995 90),Z5842,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z489,Z4006,Z489,Z489⟩,⟨(R (R u90 Z1338 90) u92 92),Z4749,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2397,Z5267,Z2397,Z2397⟩,⟨(R Z3199 u30 30),(R (R Z6946 u24 24) u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z671,Z4174,Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4885,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),Z5404,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3327,(R (R Z7214 u24 24) u88 88),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3432,(R (R Z7312 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z727 15),Z4226,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1799 100),Z4917,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2684,Z5447,Z2684,Z2684⟩⟩,⟨⟨(R Z166 u36 36),Z3649,(R (R Z7566 u24 24) u88 88),(R Z166 u36 36)⟩,⟨Z949,Z4438,Z949,Z949⟩,⟨Z2086,Z5045,Z2086,Z2086⟩,⟨(R u127 Z2852 127),Z5692,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3860,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1112,Z4661,Z1112,Z1112⟩,⟨Z2295,Z5187,Z2295,Z2295⟩,⟨(R u63 Z3036 63),(R (R Z6717 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4050,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u28 Z1411 28),Z4780,(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R u113 Z2529 113),Z5305,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3233 63),(R (R Z7054 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z35,Z3489,(R (R Z7407 u24 24) u88 88),Z35⟩,⟨(R u15 Z761 15),Z4254,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1894 u38 38),Z4939,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2732 113),Z5486,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3715,Z7765,(R u1 Z200 1)⟩,⟨Z980,Z4492,Z980,Z980⟩,⟨Z2134,Z5067,Z2134,Z2134⟩,⟨Z2912,Z5739,Z2912,Z2912⟩⟩,⟨⟨Z406,Z3884,Z406,Z406⟩,⟨(R (R Z1180 u88 88) u95 95),Z4700,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2349,Z5214,Z2349,Z2349⟩,⟨Z3099,(R (R Z6804 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u28 Z568 28),Z4098,(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R u94 Z1528 94),Z4800,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u49 Z2545 49),Z5340,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3267 63),(R (R Z7132 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3536,(R (R Z7499 u24 24) u88 88),(R u65 Z67 65)⟩,⟨(R u79 Z793 79),Z4302,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1960 102),Z4964,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2777 u38 38),Z5587,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z258,Z3762,(R (R Z7833 u44 44) u108 108),Z258⟩,⟨Z1025,Z4534,Z1025,Z1025⟩,⟨Z2161,Z5087,Z2161,Z2161⟩,⟨(R u113 Z2958 113),Z5820,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z455,Z3978,Z455,Z455⟩,⟨Z1277,Z4734,Z1277,Z1277⟩,⟨Z2381,Z5247,Z2381,Z2381⟩,⟨(R u127 Z3153 127),Z6902,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4140,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u94 (R u90 Z1544 90) 94),Z4852,(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u113 Z2577 113),Z5371,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3299 127),Z7194,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R (R Z7542 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R Z888 u26 26),Z4344,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2016,Z5006,Z2016,Z2016⟩,⟨Z2806,Z5637,Z2806,Z2806⟩⟩,⟨⟨(R u102 Z293 102),Z3813,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1074,Z4628,Z1074,Z1074⟩,⟨(R Z2188 u108 108),Z5142,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3002,Z5846,Z3002,Z3002⟩⟩,⟨⟨Z496,Z4020,Z496,Z496⟩,⟨(R u28 Z1349 28),Z4753,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u111 111),Z5288,(R (R (R Z2501 u104 104) u108 108) u111 111),(R (R (R Z2501 u104 104) u108 108) u111 111)⟩,⟨(R Z3203 u30 30),(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z693,Z4182,Z693,Z693⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4892,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),Z5410,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3357,Z7256,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,(R (R Z7318 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u15 Z735 15),Z4235,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1847 100),Z4922,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2689 100),Z5452,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨Z175,Z3668,Z7735,Z175⟩,⟨Z961,Z4450,Z961,Z961⟩,⟨Z2112,Z5052,Z2112,Z2112⟩,⟨(R u40 Z2862 40),Z5727,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u40 Z357 40),Z3866,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u94 Z1122 94),Z4665,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R Z2318 u47 47),Z5193,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3050 127),(R (R Z6743 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4058,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1447,Z4784,Z1447,Z1447⟩,⟨(R u113 Z2533 113),Z5309,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3241 63),(R (R Z7077 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,(R (R Z7418 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u15 Z765 15),Z4270,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1901 102),Z4945,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2743 113),Z5491,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3722,(R (R Z7782 u44 44) u108 108),(R u65 Z221 65)⟩,⟨(R u28 Z990 28),Z4500,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2142,Z5071,Z2142,Z2142⟩,⟨(R u49 Z2921 49),Z5744,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3899,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1256 u26 26),Z4708,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2355,Z5218,Z2355,Z2355⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z6875 u44 44) u108 108),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨Z602,Z4108,Z602,Z602⟩,⟨(R u94 (R u90 Z1532 90) 94),Z4809,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u49 Z2549 49),Z5349,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3271 63),Z7146,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3543,(R (R Z7525 u24 24) u88 88),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4310,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1970 102),Z4983,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2782 102),Z5603,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3767,(R (R Z7843 u44 44) u108 108),(R Z270 u38 38)⟩,⟨Z1046,Z4541,Z1046,Z1046⟩,⟨Z2169,Z5095,Z2169,Z2169⟩,⟨Z2976,Z5833,Z2976,Z2976⟩⟩,⟨⟨Z474,Z3986,Z474,Z474⟩,⟨(R u94 (R u90 Z1320 90) 94),Z4739,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2386,Z5256,Z2386,Z2386⟩,⟨(R u127 Z3165 127),Z6911,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4148,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1606,Z4856,Z1606,Z1606⟩,⟨(R u49 Z2597 49),Z5393,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3318,(R (R Z7205 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,(R (R Z7553 u24 24) u88 88),(R u65 Z129 65)⟩,⟨(R u90 Z905 90),Z4352,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5010,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u63 Z2821 63),Z5646,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3823,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1083,Z4636,Z1083,Z1083⟩,⟨Z2209,Z5146,Z2209,Z2209⟩,⟨(R u90 Z3006 90),Z5850,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z500,Z4026,Z500,Z500⟩,⟨Z1382,Z4764,Z1382,Z1382⟩,⟨(R (R (R Z2505 u104 104) u108 108) u111 111),Z5293,(R (R (R Z2505 u104 104) u108 108) u111 111),(R (R (R Z2505 u104 104) u108 108) u111 111)⟩,⟨(R u94 Z3212 94),(R (R Z6958 u24 24) u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R Z697 u30 30),Z4189,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R Z1735 u36 36) u38 38),Z4899,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2665,Z5414,Z2665,Z2665⟩,⟨Z3376,(R (R Z7285 u44 44) u108 108),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,(R (R Z7365 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u79 Z744 79),Z4241,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z4929,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u100 Z2693 100),Z5458,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨Z181,Z3690,Z7747,Z181⟩,⟨Z967,Z4460,Z967,Z967⟩,⟨Z2119,Z5056,Z2119,Z2119⟩,⟨Z2886,Z5731,Z2886,Z2886⟩⟩,⟨⟨Z380,Z3875,Z380,Z380⟩,⟨(R (R Z1153 u24 24) u31 31),Z4676,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2328,Z5200,Z2328,Z2328⟩,⟨(R u127 Z3061 127),(R (R Z6779 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4074,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1470 u30 30) u31 31),Z4791,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u113 Z2537 113),Z5315,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3250 127),(R (R Z7087 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,Z7475,(R u1 Z43 1)⟩,⟨(R u79 Z785 79),Z4286,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1911,Z4953,Z1911,Z1911⟩,⟨Z2753,Z5501,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z232 65),Z3737,(R (R Z7788 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1012,Z4508,Z1012,Z1012⟩,⟨Z2146,Z5077,Z2146,Z2146⟩,⟨(R u113 Z2940 113),Z5748,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3931,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1262 90),Z4718,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2364,Z5235,Z2364,Z2364⟩,⟨Z3124,Z6885,Z3124,Z3124⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4120,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u94 Z1536 94),Z4830,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2569 113),Z5359,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3291 127),(R (R Z7163 u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3560,(R (R Z7529 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4322,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R u102 Z1974 102) u104 104),Z4989,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u102 Z2791 102),Z5607,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u102 Z282 102),Z3774,Z7852,(R u102 Z282 102)⟩,⟨Z1053,Z4546,Z1053,Z1053⟩,⟨Z2179,Z5100,Z2179,Z2179⟩,⟨(R Z2990 u26 26),Z5838,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z484 u26 26),Z4000,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z4745,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2390,Z5263,Z2390,Z2390⟩,⟨Z3182,Z6930,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z658 79),Z4164,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1659,Z4881,Z1659,Z1659⟩,⟨(R u113 Z2621 113),Z5399,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3323,(R (R (R (R Z7210 u24 24) u44 44) u88 88) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z146,Z3633,(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),Z146⟩,⟨Z917,Z4360,Z917,Z917⟩,⟨(R u40 Z2039 40),Z5033,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u127 Z2834 127),Z5650,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3831,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1098 u24 24) u30 30),Z4644,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R (R Z2214 u44 44) u47 47),Z5173,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u90 Z3010 90),Z5864,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u90 Z504 90),Z4034,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R (R Z1392 u92 92) u95 95),Z4769,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u49 Z2513 49),Z5297,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u94 Z3218 94),(R (R Z7022 u44 44) u108 108),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z708,Z4202,Z708,Z708⟩,⟨(R u102 (R u100 Z1750 100) 102),Z4903,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R Z2672 u36 36),Z5432,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3393,Z7290,Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3418,(R (R Z7307 u24 24) u88 88),(R u1 Z6 1)⟩,⟨(R u94 Z717 94),Z4212,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u100 Z1796 100),Z4910,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2681 100),Z5441,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R Z163 u36 36),Z3642,(R (R Z7563 u24 24) u88 88),(R Z163 u36 36)⟩,⟨Z937,Z4424,Z937,Z937⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),Z5039,(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R u127 Z2847 127),Z5688,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3854,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1109,Z4656,Z1109,Z1109⟩,⟨(R (R Z2238 u108 108) u111 111),Z5183,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u63 Z3023 63),Z5871,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4044,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u28 Z1402 28),Z4777,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u113 Z2526 113),Z5302,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u94 Z3223 94),(R (R Z7039 u24 24) u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,(R (R Z7402 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z758,Z4248,Z758,Z758⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z4935,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u49 Z2719 49),Z5463,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3706,(R (R Z7760 u44 44) u108 108),(R u100 Z186 100)⟩,⟨Z974,Z4482,Z974,Z974⟩,⟨Z2130,Z5062,Z2130,Z2130⟩,⟨(R (R Z2909 u88 88) u104 104),Z5736,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3881,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R Z1176 u88 88) u95 95),Z4694,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R Z2345 u111 111),Z5205,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u28 Z3075 28),(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),(R u28 Z3075 28),(R u28 Z3075 28)⟩⟩,⟨⟨Z562,Z4092,Z562,Z562⟩,⟨(R u94 Z1482 94),Z4796,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2542 49),Z5324,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3264,(R (R Z7094 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3528,(R (R Z7492 u24 24) u88 88),(R u65 Z64 65)⟩,⟨(R u79 Z790 79),Z4298,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1957 102),Z4961,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2774 u38 38),Z5506,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z244,Z3758,Z7804,Z244⟩,⟨(R (R Z1021 u88 88) u92 92),Z4526,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R Z2157 u44 44),Z5084,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2953 113),Z5817,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3966,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1271 90),Z4730,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2378,Z5244,Z2378,Z2378⟩,⟨(R u63 Z3140 63),Z6895,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4130,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1541 94),Z4838,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u113 Z2574 113),Z5367,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3296 127),Z7175,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,(R (R Z7537 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R Z885 u26 26),Z4341,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u40 Z1980 40),Z5000,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u102 Z2798 102),Z5634,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u102 Z289 102),Z3800,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1070,Z4622,Z1070,Z1070⟩,⟨(R Z2185 u108 108),Z5125,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2997,Z5843,Z2997,Z2997⟩⟩,⟨⟨(R u90 Z491 90),Z4007,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1341,Z4750,Z1341,Z1341⟩,⟨Z2454,Z5285,Z2454,Z2454⟩,⟨(R Z3200 u30 30),(R (R Z6949 u24 24) u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z676,Z4176,Z676,Z676⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4886,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),Z5405,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3328,(R (R Z7252 u44 44) u108 108),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3433,(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),(R u65 Z19 65)⟩,⟨(R u15 Z728 15),Z4228,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1800 100),Z4919,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2685 100),Z5449,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R Z167 u36 36),Z3661,(R (R Z7592 u44 44) u108 108),(R Z167 u36 36)⟩,⟨Z951,Z4440,Z951,Z951⟩,⟨Z2095,Z5047,Z2095,Z2095⟩,⟨Z2855,Z5698,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z346 79),Z3861,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 Z1119 94),Z4662,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2300,Z5188,Z2300,Z2300⟩,⟨(R u63 Z3037 63),Z6731,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4052,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u28 Z1412 28),Z4781,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u113 Z2530 113),Z5306,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3234 63),Z7058,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3491,(R (R Z7408 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R u15 Z762 15),Z4262,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1896 u38 38),Z4940,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2733 113),Z5488,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3716,Z7766,(R u1 Z201 1)⟩,⟨(R u28 Z984 28),Z4494,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2135,Z5068,Z2135,Z2135⟩,⟨(R u49 Z2914 49),Z5740,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3885,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1181 u95 95),Z4702,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2351,Z5215,Z2351,Z2351⟩,⟨Z3108,(R (R Z6805 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u28 Z579 28),Z4100,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u94 Z1529 94),Z4801,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2546 49),Z5341,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3268 63),Z7134,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3538,(R (R Z7500 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R u79 Z794 79),Z4303,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1967 102),Z4965,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2778 u38 38),Z5596,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z259,Z3763,(R (R Z7835 u44 44) u108 108),Z259⟩,⟨Z1027,Z4536,Z1027,Z1027⟩,⟨(R Z2162 u44 44),Z5089,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2961,Z5821,Z2961,Z2961⟩⟩,⟨⟨Z459,Z3980,Z459,Z459⟩,⟨Z1280,Z4735,Z1280,Z1280⟩,⟨(R u102 Z2382 102),Z5253,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3162 127),(R (R Z6903 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4142,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z4853,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨Z2593,Z5372,Z2593,Z2593⟩,⟨(R u127 Z3300 127),(R (R Z7197 u44 44) u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R (R Z7543 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R Z889 u26 26),Z4346,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2022,Z5007,Z2022,Z2022⟩,⟨(R u63 Z2814 63),Z5639,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z294,Z3814,Z294,Z294⟩,⟨Z1075,Z4630,Z1075,Z1075⟩,⟨Z2189,Z5143,Z2189,Z2189⟩,⟨Z3003,Z5847,Z3003,Z3003⟩⟩,⟨⟨(R u90 Z497 90),Z4022,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1355,Z4757,Z1355,Z1355⟩,⟨(R (R (R Z2502 u104 104) u108 108) u111 111),Z5289,(R (R (R Z2502 u104 104) u108 108) u111 111),(R (R (R Z2502 u104 104) u108 108) u111 111)⟩,⟨Z3208,(R (R Z6955 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z694 u30 30),Z4184,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1712,Z4894,Z1712,Z1712⟩,⟨Z2645,Z5411,Z2645,Z2645⟩,⟨Z3359,(R (R Z7267 u44 44) u108 108),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R (R Z7319 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4236,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R u100 Z1848 100),Z4924,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2690 100),Z5453,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u100 Z176 100),Z3670,(R (R Z7736 u44 44) u108 108),(R u100 Z176 100)⟩,⟨Z964,Z4454,Z964,Z964⟩,⟨Z2113,Z5053,Z2113,Z2113⟩,⟨(R u40 Z2871 40),Z5728,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u40 Z360 40),Z3868,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R Z1125 u88 88),Z4668,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R Z2319 u47 47),Z5195,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3051 127),(R (R Z6750 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4060,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1465,Z4786,Z1465,Z1465⟩,⟨(R u113 Z2534 113),Z5310,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R Z7082 u24 24) u88 88),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,Z7445,(R u1 Z40 1)⟩,⟨(R u15 Z766 15),Z4272,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1905 102),Z4948,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2744 113),Z5492,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3724,Z7783,(R u65 Z225 65)⟩,⟨Z999,Z4502,Z999,Z999⟩,⟨Z2143,Z5072,Z2143,Z2143⟩,⟨(R u49 Z2927 49),Z5745,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3907,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1257 u26 26),Z4710,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2358,Z5219,Z2358,Z2358⟩,⟨(R (R Z3121 u92 92) u108 108),(R (R Z6876 u44 44) u108 108),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R Z612 u92 92),Z4112,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z4811,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u49 Z2550 49),Z5350,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3272 63),(R (R Z7147 u44 44) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z87,Z3553,(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),Z87⟩,⟨(R u49 (R u1 Z827 1) 49),Z4312,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u102 Z1971 102) u104 104),Z4984,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2783,Z5604,Z2783,Z2783⟩⟩,⟨⟨(R Z272 u38 38),Z3769,(R (R Z7845 u44 44) u108 108),(R Z272 u38 38)⟩,⟨Z1048,Z4542,Z1048,Z1048⟩,⟨Z2170,Z5097,Z2170,Z2170⟩,⟨Z2977,Z5834,Z2977,Z2977⟩⟩,⟨⟨(R Z480 u26 26),Z3990,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z4740,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2387,Z5260,Z2387,Z2387⟩,⟨(R u127 Z3166 127),(R (R Z6912 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4158,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u31 31),Z4857,(R (R (R Z1630 u24 24) u30 30) u31 31),(R (R (R Z1630 u24 24) u30 30) u31 31)⟩,⟨(R u49 Z2598 49),Z5394,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3319,(R (R Z7206 u24 24) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R (R Z7554 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R u90 Z907 90),Z4354,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5011,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u63 Z2823 63),Z5647,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3827,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1086,Z4638,Z1086,Z1086⟩,⟨(R (R Z2210 u44 44) u47 47),Z5147,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u90 Z3007 90),Z5851,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u90 Z501 90),Z4028,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R Z1388 u92 92) u95 95),Z4765,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u49 Z2509 49),Z5294,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u94 Z3213 94),(R (R Z6966 u44 44) u108 108),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z702,Z4190,Z702,Z702⟩,⟨(R Z1736 u36 36),Z4900,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2668 u36 36),Z5415,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3378,(R (R Z7286 u44 44) u108 108),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,(R (R Z7389 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u79 Z747 79),Z4242,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z4930,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2695,Z5459,Z2695,Z2695⟩⟩,⟨⟨(R u100 Z182 100),Z3691,(R (R Z7754 u44 44) u108 108),(R u100 Z182 100)⟩,⟨Z969,Z4466,Z969,Z969⟩,⟨Z2121,Z5057,Z2121,Z2121⟩,⟨Z2896,Z5732,Z2896,Z2896⟩⟩,⟨⟨Z390,Z3876,Z390,Z390⟩,⟨(R (R Z1154 u24 24) u31 31),Z4680,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2339,Z5201,Z2339,Z2339⟩,⟨(R u127 Z3062 127),(R (R Z6793 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4076,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1471 u30 30) u31 31),Z4792,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u113 Z2538 113),Z5316,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3253 127),(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3517,(R (R Z7479 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u79 Z786 79),Z4288,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1913,Z4954,Z1913,Z1913⟩,⟨Z2755,Z5502,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z233 65),Z3738,(R (R Z7789 u44 44) u108 108),(R u65 Z233 65)⟩,⟨(R (R Z1017 u88 88) u92 92),Z4510,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2153,Z5080,Z2153,Z2153⟩,⟨(R u113 Z2943 113),Z5749,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3943,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1264 90),Z4720,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2367,Z5236,Z2367,Z2367⟩,⟨(R u63 Z3127 63),Z6886,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4122,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u94 (R u90 Z1537 90) 94),Z4831,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u113 Z2570 113),Z5360,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3292 127),(R (R Z7165 u44 44) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3561,(R (R Z7530 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4326,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1975 102),Z4990,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2793 102),Z5627,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u102 Z283 102),Z3793,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1059,Z4548,Z1059,Z1059⟩,⟨Z2180,Z5101,Z2180,Z2180⟩,⟨(R Z2991 u26 26),Z5839,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z485 u26 26),Z4002,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z4746,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u102 Z2391 102),Z5264,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3188,(R (R Z6932 u24 24) u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z659 79),Z4168,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4882,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),Z5400,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3324,(R (R Z7211 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z152,Z3635,(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),Z152⟩,⟨Z922,Z4362,Z922,Z922⟩,⟨(R u40 Z2040 40),Z5034,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z2837 127),Z5658,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3832,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4646,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2229,Z5174,Z2229,Z2229⟩,⟨(R u90 Z3011 90),Z5865,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u90 Z505 90),Z4036,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1393 u95 95),Z4771,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2514 49),Z5298,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u94 Z3219 94),(R (R Z7027 u44 44) u108 108),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u94 Z711 94),Z4204,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z4904,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R Z2673 u36 36),Z5436,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3395,Z7292,Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40979 ok40979)
