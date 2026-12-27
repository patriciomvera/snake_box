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
private def s41535 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1121531563521933496) (lf 9932767252) (lf 57349)) (node (lf 14698373275) (lf 3277173) (lf 14698373275) (lf 14698373275)) (node (lf 66524816023577) (lf 8855274904083629555728) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832853205) (lf 9298086850338686091310) (lf 14832853205) (lf 14832853205))) (node (node (lf 7305658333200028598407) (lf 8658067577) (lf 129753513033766) (lf 7305658333200028598407)) (node (lf 352291) (lf 878301993096364056) (lf 352291) (lf 352291)) (node (lf 1441222253865320504) (lf 8043600154838469885976) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 9003074085041038983332) (lf 9150548944137946316878) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1171471) (lf 3522847) (lf 127557442535506) (lf 1171471)) (node (lf 128105521160329) (lf 954858789453594670) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906611397) (lf 7822239228152575868956) (lf 15906611397) (lf 15906611397)) (node (lf 132507057873069) (lf 801734198536060970) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 86321931657363) (lf 3244363) (lf 86321931657363) (lf 86321931657363)) (node (lf 11289668611578869858322) (lf 1117010368419266646) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 102762974726246480931749908) (lf 8855401018067335692328) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9224480056519836713138) (lf 134149546344456) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1204359) (lf 16846315707) (lf 91270471270436) (lf 1204359)) (node (lf 88521223348365) (lf 3383707) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622825) (lf 9298113855443775946768) (lf 16711622825) (lf 16711622825)) (node (lf 1802400) (lf 7822284278442500816950) (lf 1802400) (lf 1802400))) (node (node (lf 10268778631) (lf 3187075) (lf 9002839863767970807850) (lf 10268778631)) (node (lf 15369314469) (lf 774704902311346204) (lf 15369314469) (lf 15369314469)) (node (lf 1459221259480481796) (lf 8043708241229526974488) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15503777959) (lf 9298276022413756923988) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892706439) (lf 3375405) (lf 8707773031077955321912) (lf 13892706439)) (node (lf 96218878664843) (lf 1135007172595253302) (lf 96218878664843) (lf 96218878664843)) (node (lf 131405532717255) (lf 9150539909450900865052) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449927759) (lf 15838576735) (lf 7449927759) (lf 7449927759))) (node (node (lf 5838659591) (lf 3293523) (lf 5838659591) (lf 5838659591)) (node (lf 1466533) (lf 6862873421732043227152) (lf 1466533) (lf 1466533)) (node (lf 5839151127) (lf 9297942734051098345516) (lf 5839151127) (lf 5839151127)) (node (lf 16443662549) (lf 90169349013516) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4630618117) (lf 139105067180253) (lf 127554355527716) (lf 4630618117)) (node (lf 778263) (lf 734170311808974864) (lf 778263) (lf 778263)) (node (lf 12550758555) (lf 9297861658262689251352) (lf 12550758555) (lf 12550758555)) (node (lf 1876131) (lf 9150449853951027707962) (lf 1876131) (lf 1876131))) (node (node (lf 80396297311661228071944203) (lf 3440907) (lf 111063023042616) (lf 80396297311661228071944203)) (node (lf 127005875314855) (lf 1134996726765027356) (lf 127005875314855) (lf 127005875314855)) (node (lf 14430036103) (lf 6346436651858344083484) (lf 14430036103) (lf 14430036103)) (node (lf 16712081641) (lf 738667311078342668) (lf 16712081641) (lf 16712081641))) (node (node (lf 87970662170764) (lf 3522871) (lf 87970662170764) (lf 87970662170764)) (node (lf 59926403915789) (lf 963877535526600768) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438002440724053245970) (lf 8043564134837543878696) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856913489) (lf 1062960569982378058) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 31337759285257) (lf 3318163) (lf 31337759285257) (lf 31337759285257)) (node (lf 1098979476094877844) (lf 9297861653864642740240) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 8120868889) (lf 7896161321232462676012) (lf 8120868889) (lf 8120868889)) (node (lf 7986896951) (lf 108861046964236) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1006706695) (lf 1007711) (lf 8707908128071660404772) (lf 1006706695)) (node (lf 4362346525) (lf 954842291477438480) (lf 4362346525) (lf 4362346525)) (node (lf 16980123805) (lf 7822194189957278826520) (lf 16980123805) (lf 16980123805)) (node (lf 7852630117) (lf 8855401031261475225664) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740957888517) (lf 3277077) (lf 115462009143366) (lf 24740957888517)) (node (lf 57728185999397) (lf 864785697394393132) (lf 57728185999397) (lf 57728185999397)) (node (lf 12175328513094792527882) (lf 7822194192156302082076) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943787) (lf 891794096455729172) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013723795) (lf 3522881) (lf 12013723795) (lf 12013723795)) (node (lf 61026049810471) (lf 1117005968225271886) (lf 61026049810471) (lf 61026049810471)) (node (lf 5704933397) (lf 8043645199630836695080) (lf 5704933397) (lf 5704933397)) (node (lf 1990771) (lf 6789140484234552836104) (lf 1990771) (lf 1990771))) (node (node (lf 828750302635278472) (lf 3342697) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 135801968418983) (lf 8043555114444149587984) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 8043618181331607306286) (lf 120410684874907) (lf 120410684874907)) (node (lf 8121147509) (lf 9002893890470824935436) (lf 8121147509) (lf 8121147509))))) (node (node (node (node (lf 548869) (lf 8389615731) (lf 129752305074196) (lf 548869)) (node (lf 51129237020685) (lf 3424633) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953526455) (lf 7896071233846752313360) (lf 12953526455) (lf 12953526455)) (node (lf 16980353237) (lf 9150539919346505515054) (lf 16980353237) (lf 16980353237))) (node (node (lf 13745036271621) (lf 8658034753) (lf 101166478721066) (lf 13745036271621)) (node (lf 1400995) (lf 927831143637172248) (lf 1400995) (lf 1400995)) (node (lf 1153027620231119008) (lf 7822257240352062128152) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274535) (lf 9298140911126400680014) (lf 7047274535) (lf 7047274535))) (node (node (lf 3154239499) (lf 3260709) (lf 129757136912476) (lf 3154239499)) (node (lf 8560118005452542083208) (lf 1080959579020197934) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 129757137682628) (lf 7822284264148849655836) (lf 129757137682628) (lf 129757137682628)) (node (lf 16980517101) (lf 1044928579018416170) (lf 16980517101) (lf 16980517101))) (node (node (lf 10537345173) (lf 3408207) (lf 10537345173) (lf 10537345173)) (node (lf 12550856883) (lf 1117012565295038554) (lf 12550856883) (lf 12550856883)) (node (lf 134704470319301) (lf 9150566937645734903848) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867109) (lf 9002956938666584981512) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 1335435) (lf 9298289549712696230074) (lf 93469494558756) (lf 1335435)) (node (lf 10537312397) (lf 3506559) (lf 10537312397) (lf 10537312397)) (node (lf 136902151184537) (lf 9150666003643397701648) (lf 136902151184537) (lf 136902151184537)) (node (lf 843877) (lf 9150449851752004452406) (lf 843877) (lf 843877))) (node (node (lf 11342520453) (lf 3260675) (lf 101167015591986) (lf 11342520453)) (node (lf 1368103) (lf 864780749122306076) (lf 1368103) (lf 1368103)) (node (lf 1876165) (lf 8855392002071987912728) (lf 1876165) (lf 1876165)) (node (lf 13282196226605860044900) (lf 9150666042126304673878) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9346855575561) (lf 3359023) (lf 8707908139066776682552) (lf 9346855575561)) (node (lf 129205167055019) (lf 963872585778118714) (lf 129205167055019) (lf 129205167055019)) (node (lf 130855776895118) (lf 6715389554328785485864) (lf 130855776895118) (lf 130855776895118)) (node (lf 16175194343) (lf 891820484734795844) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268893319) (lf 3178841) (lf 10268893319) (lf 10268893319)) (node (lf 16443138213) (lf 7895891089861657165840) (lf 16443138213) (lf 16443138213)) (node (lf 103367511432038389123694614) (lf 9150404810258172526636) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712114405) (lf 7748371178268217606156) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 9463472261) (lf 17249050869) (lf 7453313358275015016484) (lf 9463472261)) (node (lf 1319067) (lf 756694357259911184) (lf 1319067) (lf 1319067)) (node (lf 1581243) (lf 7084306412609045069848) (lf 1581243) (lf 1581243)) (node (lf 1892515) (lf 7822347334334842257472) (lf 1892515) (lf 1892515))) (node (node (lf 13624254603) (lf 3293453) (lf 127555697705016) (lf 13624254603)) (node (lf 8486322024707362447522) (lf 819747502097350696) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13356277897) (lf 7084306414808068325404) (lf 13356277897) (lf 13356277897)) (node (lf 9150666052579048063144) (lf 9396019212) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1543675923) (lf 3309881) (lf 1543675923) (lf 1543675923)) (node (lf 95119232770189) (lf 1080971125838446656) (lf 95119232770189) (lf 95119232770189)) (node (lf 133605361377491) (lf 7084369471799921393704) (lf 133605361377491) (lf 133605361377491)) (node (lf 70926084153425) (lf 5460866824533992112136) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 84626873552489231146975240) (lf 3228003) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 31339772698647) (lf 6862945479326081286160) (lf 31339772698647) (lf 31339772698647)) (node (lf 189124053729304) (lf 8855401020266358947884) (lf 189124053729304) (lf 189124053729304)) (node (lf 16712130803) (lf 120955675049996) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 4764852231) (lf 115457138689183988937637950) (lf 6567806593440074252326) (lf 4764852231)) (node (lf 10805813401) (lf 1116982327450206224) (lf 10805813401) (lf 10805813401)) (node (lf 16979959965) (lf 6715398552731947221016) (lf 16979959965) (lf 16979959965)) (node (lf 7852564517) (lf 9150566950839874437184) (lf 7852564517) (lf 7852564517))) (node (node (lf 95117487743115) (lf 3408153) (lf 134153707094086) (lf 95117487743115)) (node (lf 10920940896786378440740) (lf 963864889196724268) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 15772278987) (lf 9150359765465805717532) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234301610) (lf 11006369828) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161436819) (lf 3227973) (lf 14161436819) (lf 14161436819)) (node (lf 11142328850567594819598) (lf 963886881576763476) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 46734814781461) (lf 7822347321140702724136) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896947) (lf 7231871349203642138632) (lf 7986896947) (lf 7986896947))) (node (node (lf 6107144219) (lf 3260781) (lf 6107144219) (lf 6107144219)) (node (lf 9076653869361651925142) (lf 6862972500923845558288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126020867820175514) (lf 7600923345159537033262) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8121131065) (lf 6789140490831622602772) (lf 8121131065) (lf 8121131065))))) (node (node (node (node (lf 155659) (lf 8255266907) (lf 8707691946493453205524) (lf 155659)) (node (lf 10478164982626875817996) (lf 3187075) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115288719513) (lf 9298023783451228373008) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980353181) (lf 9298122879135705120814) (lf 16980353181) (lf 16980353181))) (node (node (lf 9739988966106397196292) (lf 2105597) (lf 11409162282) (lf 9739988966106397196292)) (node (lf 55528357437477) (lf 963877532842246168) (lf 55528357437477) (lf 55528357437477)) (node (lf 680003) (lf 7822284261949826400280) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 8855401042256591503444) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301985295) (lf 3211559) (lf 134156257230956) (lf 5301985295)) (node (lf 32438747504683) (lf 1135002774548742190) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062970471896088716) (lf 9298023790048298139676) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980484269) (lf 13153894463) (lf 16980484269) (lf 16980484269))) (node (node (lf 14295408773) (lf 3211601) (lf 14295408773) (lf 14295408773)) (node (lf 16308986035) (lf 1135039058432458864) (lf 16308986035) (lf 16308986035)) (node (lf 121510330671253) (lf 9298275998224501112872) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724936103172250681428) (lf 81373255860236) (lf 13724936103172250681428) (lf 13724936103172250681428)))) (node (node (node (lf 7158066364012550996100) (lf 68727329366109) (lf 97867541135396) (lf 7158066364012550996100)) (node (lf 270363) (lf 89620667195420) (lf 270363) (lf 270363)) (node (lf 32439015923739) (lf 6346382606463792283672) (lf 32439015923739) (lf 32439015923739)) (node (lf 876647) (lf 8043735279319965663286) (lf 876647) (lf 876647))) (node (node (lf 6198790635083801870468) (lf 3326211) (lf 11946033202) (lf 6198790635083801870468)) (node (lf 56628540137479) (lf 954852741669879836) (lf 56628540137479) (lf 56628540137479)) (node (lf 12027736550504854511682) (lf 8855401009271242670104) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860028456) (lf 129755190755423) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 10035172900632860393480) (lf 3506479) (lf 9002956971651933814852) (lf 10035172900632860393480)) (node (lf 8633913991695816810658) (lf 1135009371618508858) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 184725470322766) (lf 7895981175048344272936) (lf 184725470322766) (lf 184725470322766)) (node (lf 16040943791) (lf 909835982755938374) (lf 16040943791) (lf 16040943791))) (node (node (lf 14429642899) (lf 3293529) (lf 14429642899) (lf 14429642899)) (node (lf 2007225) (lf 9297843639466133225488) (lf 2007225) (lf 2007225)) (node (lf 135254360342726) (lf 7896071249239915102252) (lf 135254360342726) (lf 135254360342726)) (node (lf 16443547861) (lf 6567806579146423091212) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 10000375941) (lf 16980549853) (lf 9002839860469435924516) (lf 10000375941)) (node (lf 1269911) (lf 819744752043212816) (lf 1269911) (lf 1269911)) (node (lf 2072763) (lf 8043537104443686584344) (lf 2072763) (lf 2072763)) (node (lf 1990851) (lf 9150512907644345892928) (lf 1990851) (lf 1990851))) (node (node (lf 13624369291) (lf 3440913) (lf 111063828348996) (lf 13624369291)) (node (lf 1384489) (lf 981877088682983464) (lf 1384489) (lf 1384489)) (node (lf 13289160840) (lf 8043537106642709839900) (lf 13289160840) (lf 13289160840)) (node (lf 7315742763) (lf 990868890211549196) (lf 7315742763) (lf 7315742763))) (node (node (lf 3422740499) (lf 3473723) (lf 3422740499) (lf 3422740499)) (node (lf 130303739125901) (lf 1116999922857476160) (lf 130303739125901) (lf 130303739125901)) (node (lf 8043744303020015894674) (lf 9150404808059149271080) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192107241) (lf 7453115184498247565320) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88520954912905) (lf 3424615) (lf 88520954912905) (lf 88520954912905)) (node (lf 65424633159703) (lf 8043537100045640073232) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357961290) (lf 9298239971626505338924) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577880279) (lf 7305739392490930634764) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 10134560903) (lf 2105535) (lf 101166210285606) (lf 10134560903)) (node (lf 12953329817) (lf 1134986279256612880) (lf 12953329817) (lf 12953329817)) (node (lf 516151) (lf 7822203197156533583896) (lf 516151) (lf 516151)) (node (lf 15638241477) (lf 9298276011418640646208) (lf 15638241477) (lf 15638241477))) (node (node (lf 95117487743109) (lf 3440925) (lf 129755928952906) (lf 95117487743109)) (node (lf 92919941079177) (lf 1116999921515298860) (lf 92919941079177) (lf 92919941079177)) (node (lf 129207314768011) (lf 7600842270470639566876) (lf 129207314768011) (lf 129207314768011)) (node (lf 68727060930661) (lf 990882084351082532) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 15944596496389) (lf 3162439) (lf 15944596496389) (lf 15944596496389)) (node (lf 855780147877691534) (lf 1080980469741125716) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6241820693) (lf 9150512894450206359592) (lf 6241820693) (lf 6241820693)) (node (lf 16846332147) (lf 107761266884616) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537361555) (lf 3375473) (lf 10537361555) (lf 10537361555)) (node (lf 35737953558569) (lf 8043564121643404345360) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398294557) (lf 8855301942174068244526) (lf 51133398294557) (lf 51133398294557)) (node (lf 136905775554745) (lf 9002749779680795328532) (lf 136905775554745) (lf 136905775554745))))) (node (node (node (node (lf 1204357) (lf 16980599019) (lf 8707745989688981749780) (lf 1204357)) (node (lf 121506572230805) (lf 3416479) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953526441) (lf 7896161305839299887120) (lf 12953526441) (lf 12953526441)) (node (lf 778327) (lf 9150666020136072118318) (lf 778327) (lf 778327))) (node (node (lf 9740061028098951421956) (lf 2105585) (lf 134151828045866) (lf 9740061028098951421956)) (node (lf 10773348921001831055364) (lf 1134996726496591896) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1728707) (lf 9150449835259330035736) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 9150566961834990714964) (lf 16040911047) (lf 16040911047))) (node (node (lf 13892722831) (lf 3162411) (lf 8707746009480191049784) (lf 13892722831)) (node (lf 90068884478223274941366282) (lf 927841589735833654) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028331806795) (lf 9150512887853136592924) (lf 61028331806795) (lf 61028331806795)) (node (lf 7584211047) (lf 778320) (lf 7584211047) (lf 7584211047))) (node (node (lf 1677910023) (lf 3342673) (lf 1677910023) (lf 1677910023)) (node (lf 1515699) (lf 6198790635077291409424) (lf 1515699) (lf 1515699)) (node (lf 1098995421161226388) (lf 7822203208151649861676) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104933028083) (lf 7453151215494289850380) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 2483101701) (lf 14020102025499227553884) (lf 111061680865316) (lf 2483101701)) (node (lf 221207) (lf 102265520676922) (lf 221207) (lf 221207)) (node (lf 11585104751532957843482) (lf 7600761203478323494936) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1892581) (lf 9298140897932261146678) (lf 1892581) (lf 1892581))) (node (node (lf 5033271307) (lf 3227913) (lf 129754318340146) (lf 5033271307)) (node (lf 100617059377319) (lf 1080953531236483100) (lf 100617059377319) (lf 100617059377319)) (node (lf 14430101703) (lf 9298140881439586730008) (lf 14430101703) (lf 14430101703)) (node (lf 15638257833) (lf 909801897895477256) (lf 15638257833) (lf 15638257833))) (node (node (lf 88520417976457) (lf 3309875) (lf 9003074085033454960744) (lf 88520417976457)) (node (lf 1417261) (lf 927848738507571264) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 9297933724652820332584) (lf 1728595) (lf 1728595)) (node (lf 8855513644349823500462) (lf 1062958370959122502) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7896026202252887867526) (lf 3473755) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1351829) (lf 7084252365015470014480) (lf 1351829) (lf 1351829)) (node (lf 1108003719927611542) (lf 7896134299634698403884) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121147495) (lf 9002776796880513089548) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 13221666949) (lf 1056879) (lf 9002893903664964468772) (lf 13221666949)) (node (lf 855771900466610318) (lf 864770297789153296) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1581229) (lf 6420241640352802766872) (lf 1581229) (lf 1581229)) (node (lf 7315726437) (lf 8855392024062220468288) (lf 7315726437) (lf 7315726437))) (node (node (lf 15944059559947) (lf 3424531) (lf 127556503011396) (lf 15944059559947)) (node (lf 31338833174537) (lf 1134999476013858856) (lf 31338833174537) (lf 31338833174537)) (node (lf 15570862216) (lf 6420241642551826022428) (lf 15570862216) (lf 15570862216)) (node (lf 16846266603) (lf 9932890132) (lf 16846266603) (lf 16846266603))) (node (node (lf 10134659219) (lf 3408193) (lf 10134659219) (lf 10134659219)) (node (lf 15906218125) (lf 954876381639639118) (lf 15906218125) (lf 15906218125)) (node (lf 1744981) (lf 9150422822457658785832) (lf 1744981) (lf 1744981)) (node (lf 132507124990184) (lf 7231790284410349322248) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 6789122479188201341064) (lf 3211625) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107957927) (lf 6420241635954756255760) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 8855256906177794457646) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577650871) (lf 8560117989505461846028) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13355835527) (lf 2023615) (lf 11140726822) (lf 13355835527)) (node (lf 1581217) (lf 756694357796782104) (lf 1581217) (lf 1581217)) (node (lf 1564855) (lf 9297942723055982067736) (lf 1564855) (lf 1564855)) (node (lf 15906676901) (lf 9150539936938691559502) (lf 15906676901) (lf 15906676901))) (node (node (lf 10537246853) (lf 3359007) (lf 15570108496) (lf 10537246853)) (node (lf 128104447402121) (lf 864786796906020910) (lf 128104447402121) (lf 128104447402121)) (node (lf 13624713357) (lf 8855220867485170778140) (lf 13624713357) (lf 13624713357)) (node (lf 13429788193594314407980) (lf 11140587558) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10182981046451145187346) (lf 3293511) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 8781505959233624260750) (lf 1135023665269669972) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045637) (lf 8855392010868080934952) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880243) (lf 115457848393736) (lf 16577880243) (lf 16577880243))) (node (node (lf 12550627475) (lf 3506545) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136297) (lf 7084369458605781860368) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832853205) (lf 7896134300734210031662) (lf 14832853205) (lf 14832853205)) (node (lf 136905641238713) (lf 101165002326036) (lf 136905641238713) (lf 136905641238713)))))) (node (node (node (node (node (lf 90117) (lf 1153058410315186360) (lf 115458653700116) (lf 90117)) (node (lf 8043618171440365453450) (lf 3309941) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 66524279021593) (lf 9297996761853464100880) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980353243) (lf 7896161322331974303790) (lf 16980353243) (lf 16980353243))) (node (node (lf 1122313) (lf 8658067569) (lf 134151559610406) (lf 1122313)) (node (lf 417827) (lf 837759151089598488) (lf 417827) (lf 417827)) (node (lf 11806492703664705568800) (lf 8855256894083166552088) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 9298122896727891165262) (lf 1892455) (lf 1892455))) (node (node (lf 1140973575) (lf 3178789) (lf 129756465823826) (lf 1140973575)) (node (lf 828755251310133384) (lf 954858784151855150) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14832672909) (lf 9150404801462079504412) (lf 14832672909) (lf 14832672909)) (node (lf 16980484331) (lf 828755796300333098) (lf 16980484331) (lf 16980484331))) (node (node (lf 10268876947) (lf 3293515) (lf 10268876947) (lf 10268876947)) (node (lf 11289920815357227327522) (lf 1135024764781297750) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 121510330785989) (lf 9150548923247225389096) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007157) (lf 8707691939896383438856) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1335431) (lf 16846250203) (lf 6567788577942053109796) (lf 1335431)) (node (lf 121506840682645) (lf 3408255) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711622809) (lf 9150548910053085855760) (lf 16711622809) (lf 16711622809)) (node (lf 17181671584) (lf 7896071254737473241142) (lf 17181671584) (lf 17181671584))) (node (node (lf 11342520455) (lf 3195139) (lf 7453367404769078444074) (lf 11342520455)) (node (lf 11611185285) (lf 783715955829489692) (lf 11611185285) (lf 11611185285)) (node (lf 11953940565910645915652) (lf 9150512885654113337368) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266164902) (lf 8855419057754612645974) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13892968591) (lf 3391789) (lf 9002920936257845018680) (lf 13892968591)) (node (lf 129204361732267) (lf 864793393975787578) (lf 129204361732267) (lf 129204361732267)) (node (lf 113813078204559) (lf 9298113862040845713436) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449927727) (lf 16375513183) (lf 7449927727) (lf 7449927727))) (node (node (lf 5838921751) (lf 3342675) (lf 5838921751) (lf 5838921751)) (node (lf 1466517) (lf 7084234350616960499728) (lf 1466517) (lf 1466517)) (node (lf 7986667543) (lf 7084369473998944649260) (lf 7986667543) (lf 7986667543)) (node (lf 139104933028069) (lf 6567779557548658819084) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 2483200005) (lf 16980599021) (lf 129753378816036) (lf 2483200005)) (node (lf 516111) (lf 878285499884830736) (lf 516111) (lf 516111)) (node (lf 16845856939) (lf 6346436649659320827928) (lf 16845856939) (lf 16845856939)) (node (lf 1925351) (lf 8043735281518988918842) (lf 1925351) (lf 1925351))) (node (node (lf 9597722763) (lf 3178765) (lf 12348686392) (lf 9597722763)) (node (lf 100617059360903) (lf 1135014318951071772) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503777927) (lf 6420223628153316507676) (lf 15503777927) (lf 15503777927)) (node (lf 136905372803241) (lf 765688908842614796) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 87970662170760) (lf 3178809) (lf 87970662170760) (lf 87970662170760)) (node (lf 1351104630041640972) (lf 981890282822516800) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 102158438020455122562727954) (lf 8855220874082240544808) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 70926084186217) (lf 990907373118521426) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1677893641) (lf 3514795) (lf 1677893641) (lf 1677893641)) (node (lf 1499191) (lf 6346436645261274316816) (lf 1499191) (lf 1499191)) (node (lf 189124053745748) (lf 8855392013067104190508) (lf 189124053745748) (lf 189124053745748)) (node (lf 7986798679) (lf 111060070252556) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1543577607) (lf 974959) (lf 9003056033251550101540) (lf 1543577607)) (node (lf 2214797329) (lf 963859940119330832) (lf 2214797329) (lf 2214797329)) (node (lf 1417373) (lf 7895981166252251250712) (lf 1417373) (lf 1417373)) (node (lf 7315693637) (lf 9150548936441364922432) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887652990688889487364) (lf 3293461) (lf 120959567364166) (lf 9887652990688889487364)) (node (lf 57727112224777) (lf 878307491996762156) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175328519691862294538) (lf 7895981168451274506268) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250187) (lf 990873288258060308) (lf 16846250187) (lf 16846250187))) (node (node (lf 14161207443) (lf 3547567) (lf 14161207443) (lf 14161207443)) (node (lf 11142112669538808283150) (lf 1117005970372755534) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51132995625029) (lf 8855301938875533361192) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986913395) (lf 7231862342004387381256) (lf 7986913395) (lf 7986913395))) (node (node (lf 828750302635262088) (lf 3178861) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 135801968320663) (lf 8855211853688846254096) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126020867820241098) (lf 8855274920576303972398) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 66528440393785) (lf 1062926485121794060) (lf 66528440393785) (lf 66528440393785))))) (node (node (node (node (lf 90119) (lf 8389615707) (lf 134150351650836) (lf 90119)) (node (lf 10477894764999764770828) (lf 3449251) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12416639145) (lf 8043645186436697161744) (lf 12416639145) (lf 12416639145)) (node (lf 14832803997) (lf 9298113871936450363438) (lf 14832803997) (lf 14832803997))) (node (node (lf 22541129293829) (lf 8657969217) (lf 107763548586026) (lf 22541129293829)) (node (lf 1466531) (lf 927848735823216664) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 8043618169236979400728) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 9150666037728258162766) (lf 7986798631) (lf 7986798631))) (node (node (lf 5301723147) (lf 3309861) (lf 134155183489116) (lf 5301723147)) (node (lf 1044936279962468488) (lf 1116988373152940067) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 120959836651660) (lf 7896071240443822080028) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175177901) (lf 1062942977796333610) (lf 16175177901) (lf 16175177901))) (node (node (lf 10268876933) (lf 3457359) (lf 10268876933) (lf 10268876933)) (node (lf 12282388627) (lf 1117012567442522202) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 9298140890235679752232) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727597867093) (lf 6051198665889813790732) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 1597579) (lf 2072701) (lf 6789167521225479897124) (lf 1597579)) (node (lf 121506572181645) (lf 3539327) (lf 121506572181645) (lf 121506572181645)) (node (lf 136901614182553) (lf 9298239956233342550032) (lf 136901614182553) (lf 136901614182553)) (node (lf 876645) (lf 9298023804341949300790) (lf 876645) (lf 876645))) (node (node (lf 10268844169) (lf 3285391) (lf 107764085456946) (lf 10268844169)) (node (lf 30239724216359) (lf 878307490923020316) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613957) (lf 9150539907251877609496) (lf 1613957) (lf 1613957)) (node (lf 13282160193960349040680) (lf 9298276023513268551766) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 44531361898509) (lf 3408175) (lf 9003074058645175894072) (lf 44531361898509)) (node (lf 129204361715851) (lf 981886984287633466) (lf 129204361715851) (lf 129204361715851)) (node (lf 130855776862350) (lf 7084324435803647606824) (lf 130855776862350) (lf 130855776862350)) (node (lf 16175194319) (lf 909834883244310596) (lf 16175194319) (lf 16175194319))) (node (node (lf 12282175639) (lf 3211609) (lf 12282175639) (lf 12282175639)) (node (lf 16443138197) (lf 8043465042451602014224) (lf 16443138197) (lf 16443138197)) (node (lf 135804116164807) (lf 8855274919476792344620) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712114389) (lf 6272640659568023879692) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 10000343173) (lf 17249050861) (lf 828752496758816804) (lf 10000343173)) (node (lf 1319063) (lf 774708755769425936) (lf 1319063) (lf 1319063)) (node (lf 16980123835) (lf 7600815246673852039192) (lf 16980123835) (lf 16980123835)) (node (lf 1990891) (lf 7896134310629814681664) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3326221) (lf 129754720993336) (lf 11476787339)) (node (lf 8486285992611741450374) (lf 837761900606865448) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15637995657) (lf 7600815248872875294748) (lf 15637995657) (lf 15637995657)) (node (lf 1925227) (lf 909804096918732812) (lf 1925227) (lf 1925227))) (node (node (lf 1812111379) (lf 3359035) (lf 1812111379) (lf 1812111379)) (node (lf 130303739125925) (lf 1116998268757737507) (lf 130303739125925) (lf 130303739125925)) (node (lf 120410953375891) (lf 7600878305864728363048) (lf 120410953375891) (lf 120410953375891)) (node (lf 13577380161132323242088) (lf 6051162634893771505672) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 84122774184073) (lf 3260771) (lf 84122774184073) (lf 84122774184073)) (node (lf 30239992635415) (lf 7084306408210998558736) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 9298122878036193493036) (lf 1794139) (lf 1794139)) (node (lf 16712130791) (lf 127552744914956) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2617434119) (lf 2105595) (lf 6789167522324991524902) (lf 2617434119)) (node (lf 10805813393) (lf 1116999919636250640) (lf 10805813393) (lf 10805813393)) (node (lf 1135012671697289372) (lf 6862972505321892069400) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 6778560549) (lf 9298140903429819285568) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731940491) (lf 3424537) (lf 13556645962) (lf 9731940491)) (node (lf 10920940896786378440712) (lf 981879287706239020) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13893197963) (lf 9297933718055750565916) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 12819136548) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 3260741) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96218744414351) (lf 981901277938794580) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 7896134297435675148328) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255332403) (lf 93467615510536) (lf 8255332403) (lf 8255332403))) (node (node (lf 3959644179) (lf 3309933) (lf 3959644179) (lf 3959644179)) (node (lf 9076653869361651826838) (lf 7084333429808762830864) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020317460381850) (lf 7822284274044454305838) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8121032761) (lf 7231862348601457147924) (lf 8121032761) (lf 8121032761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8255266875) (lf 7748515297854340235284) (lf 77978150488493595035746308)) (node (lf 10478164980977407000588) (lf 3219847) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 101717107875993) (lf 7822347307946563190800) (lf 101717107875993) (lf 101717107875993)) (node (lf 16980353237) (lf 8855419035764380090414) (lf 16980353237) (lf 16980353237))) (node (node (lf 9740061023700435124228) (lf 17249018097) (lf 120957688315946) (lf 9740061023700435124228)) (node (lf 10773096719422698307588) (lf 981874339165716504) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1614019) (lf 7896071238244798824472) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 9150548947436481200212) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956875) (lf 3309863) (lf 7231952437086679138354) (lf 9731956875)) (node (lf 58827026571307) (lf 837769597188259894) (lf 58827026571307) (lf 58827026571307)) (node (lf 129757137633420) (lf 7822347314543632957468) (lf 129757137633420) (lf 129757137633420)) (node (lf 9298240007368016167084) (lf 13154902084) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7822122132367603810436) (lf 3244369) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 102816619585683) (lf 1135043456478969976) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470204565) (lf 6862972516317008347180) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724918087124272316500) (lf 6567707499954620760076) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 1089541) (lf 114852675792889672658419804) (lf 101166076067876) (lf 1089541)) (node (lf 270351) (lf 92369916026920) (lf 270351) (lf 270351)) (node (lf 67623924949035) (lf 6420169582758764707864) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 8855392018564662329398) (lf 942183) (lf 942183))) (node (node (lf 1138699) (lf 3350935) (lf 115460666966066) (lf 1138699)) (node (lf 88859811084653856798556166) (lf 954870333855924252) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027664488512300269574) (lf 9150548914451132366872) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145191) (lf 630578720997998600) (lf 16175145191) (lf 16175145191))) (node (node (lf 10035389081661512728588) (lf 3162419) (lf 8707908145663846449220) (lf 10035389081661512728588)) (node (lf 8633859947400709554314) (lf 927847081589604387) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 184723389923344) (lf 8043555127638289121320) (lf 184723389923344) (lf 184723389923344)) (node (lf 16040911055) (lf 945864779774967878) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282159239) (lf 3359067) (lf 12282159239) (lf 12282159239)) (node (lf 12416491669) (lf 6198808649475800924176) (lf 12416491669) (lf 12416491669)) (node (lf 118211594469526) (lf 8855301941074556616748) (lf 118211594469526) (lf 118211594469526)) (node (lf 9298276040563618513108) (lf 6789167508031340363788) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 11074117765) (lf 16980484317) (lf 7748515306650433257508) (lf 11074117765)) (node (lf 1269903) (lf 837759150552727568) (lf 1269903) (lf 1269903)) (node (lf 12550774941) (lf 8855193843688383250456) (lf 12550774941) (lf 12550774941)) (node (lf 1990819) (lf 9298086860234290741312) (lf 1990819) (lf 1990819))) (node (node (lf 13624500363) (lf 3457297) (lf 13153992772) (lf 13624500363)) (node (lf 31338833174565) (lf 1080956280485314600) (lf 31338833174565) (lf 31338833174565)) (node (lf 127556637982856) (lf 8855193845887406506012) (lf 127556637982856) (lf 127556637982856)) (node (lf 7449960491) (lf 1062926485121916940) (lf 7449960491) (lf 7449960491))) (node (node (lf 5570224147) (lf 3506491) (lf 5570224147) (lf 5570224147)) (node (lf 11611185293) (lf 1135012670153392192) (lf 11611185293) (lf 11611185293)) (node (lf 8929188018558074372242) (lf 9297978760649094119464) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419347177) (lf 8707493781512778776584) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101715631349909) (lf 3506535) (lf 101715631349909) (lf 101715631349909)) (node (lf 93696104730989123407855638) (lf 8855193839290336739344) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104575551798932480008470554) (lf 9298276000423524368428) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16577880247) (lf 7453313345080875483148) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11208302727) (lf 2056439) (lf 107763280150566) (lf 11208302727)) (node (lf 1319065) (lf 1135014318145765392) (lf 1319065) (lf 1319065)) (node (lf 516143) (lf 8043564126041450856472) (lf 516143) (lf 516143)) (node (lf 15638241445) (lf 7896161339924160348238) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731940485) (lf 3473693) (lf 134153975529546) (lf 9731940485)) (node (lf 128104447402149) (lf 1135001675037114412) (lf 128104447402149) (lf 128104447402149)) (node (lf 8634058124478159274122) (lf 7822203199355556839452) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930605) (lf 1044925280483532836) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46731190542357) (lf 3211591) (lf 46731190542357) (lf 46731190542357)) (node (lf 1071961176664260774) (lf 1080980466318344259) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7852433477) (lf 9298086847040151207976) (lf 7852433477) (lf 7852433477)) (node (lf 16443662547) (lf 108860778528776) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537361547) (lf 3408241) (lf 10537361547) (lf 10537361547)) (node (lf 35737953558553) (lf 8855220860888101011472) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605853) (lf 9150449847353957941294) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905775456441) (lf 91269397528596) (lf 136905775456441) (lf 136905775456441))))) (node (node (node (node (lf 1335429) (lf 16980599003) (lf 8117513229723985657876) (lf 1335429)) (node (lf 10537361549) (lf 3506557) (lf 10537361549) (lf 10537361549)) (node (lf 12953526425) (lf 8043735258429244735504) (lf 12953526425) (lf 12953526425)) (node (lf 778319) (lf 9298239972726016966702) (lf 778319) (lf 778319))) (node (node (lf 92918464454791) (lf 17248952513) (lf 6789203553321033809962) (lf 92918464454791)) (node (lf 10773348923200854310916) (lf 756694358065217564) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 9298023787849274884120) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 9298140914424935563348) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745222795) (lf 3244331) (lf 9002893914660080746552) (lf 11745222795)) (node (lf 90068884532266470469812234) (lf 981884785264377910) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929465358) (lf 7896161312436369653788) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 14764728412) (lf 7584211023) (lf 7584211023))) (node (node (lf 3691192343) (lf 3162451) (lf 3691192343) (lf 3691192343)) (node (lf 12416606373) (lf 6346364587667236257808) (lf 12416606373) (lf 12416606373)) (node (lf 1098999269653250196) (lf 7895990184446622285868) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905641320661) (lf 7748299120674179547148) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 4630585349) (lf 14020088513050675347548) (lf 11006509092) (lf 4630585349)) (node (lf 221199) (lf 105564055560256) (lf 221199) (lf 221199)) (node (lf 12550824107) (lf 7822122132363240767512) (lf 12550824107) (lf 12550824107)) (node (lf 1925349) (lf 9150666024534118629430) (lf 1925349) (lf 1925349))) (node (node (lf 2885902347) (lf 3260681) (lf 134152364916786) (lf 2885902347)) (node (lf 96218610196615) (lf 1080971123422527516) (lf 96218610196615) (lf 96218610196615)) (node (lf 15503843527) (lf 9150666008041444212760) (lf 15503843527) (lf 15503843527)) (node (lf 16175145189) (lf 945830694914506760) (lf 16175145189) (lf 16175145189))) (node (node (lf 720655664502898824) (lf 3326259) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 24741897609229) (lf 954868685058244672) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033618231379) (lf 7600842277067709333544) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974385) (lf 945866978798223434) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 3490139) (lf 1253401) (lf 1253401)) (node (lf 2007205) (lf 7822122127965194256400) (lf 2007205) (lf 2007205)) (node (lf 8120885333) (lf 8043708252224643252268) (lf 8120885333) (lf 8120885333)) (node (lf 8121147479) (lf 97865930522636) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 13221798021) (lf 1056863) (lf 990882084149657636) (lf 13221798021)) (node (lf 1318945) (lf 878307490117713936) (lf 1318945) (lf 1318945)) (node (lf 1581213) (lf 6715389545532692463640) (lf 1581213) (lf 1581213)) (node (lf 7852597349) (lf 9150539929242110165056) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740152582155) (lf 3490067) (lf 129755526299716) (lf 24740152582155)) (node (lf 57728185999399) (lf 783720904101576748) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 6715389547731715719196) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 801722103908155412) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403094675) (lf 3440961) (lf 10403094675) (lf 10403094675)) (node (lf 1062944631225090188) (lf 963883580894396494) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6241820755) (lf 7600923341861002149928) (lf 6241820755) (lf 6241820755)) (node (lf 140753663541484) (lf 666607517010395144) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 720660063086346376) (lf 3228009) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 101717107859607) (lf 6715389541134645952528) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139091) (lf 9150404811357684154414) (lf 138003542139091) (lf 138003542139091)) (node (lf 9150697582724241866934) (lf 8707691942095406694412) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 11208417415) (lf 1958079) (lf 115459861659686) (lf 11208417415)) (node (lf 1335331) (lf 774708756306296856) (lf 1335331) (lf 1335331)) (node (lf 1564847) (lf 7084369463003828371480) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 9298113889528636407886) (lf 16443547845) (lf 16443547845))) (node (node (lf 11610988677) (lf 3408159) (lf 15838576720) (lf 11610988677)) (node (lf 101716168319113) (lf 878307492130979886) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906611403) (lf 9150368772665060474908) (lf 15906611403) (lf 15906611403)) (node (lf 13429788191944845590572) (lf 882796792805621798) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10182981044251920580612) (lf 3342663) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1466419) (lf 1135023667417153620) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 9150539916047970631720) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315731) (lf 120955406614536) (lf 16846315731) (lf 16846315731))) (node (node (lf 14698111123) (lf 3539313) (lf 14698111123) (lf 14698111123)) (node (lf 66524279136281) (lf 9150404794865009737744) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810651) (lf 8043708253324154880046) (lf 1810651) (lf 1810651)) (node (lf 141303956185273) (lf 107762072190996) (lf 141303956185273) (lf 141303956185273)))))) (node (node (node (node (node (lf 155653) (lf 1153058410180968632) (lf 120956211920916) (lf 155653)) (node (lf 1286173) (lf 3342709) (lf 1286173) (lf 1286173)) (node (lf 11511308765289750265880) (lf 7600923328666862616592) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14832853149) (lf 8043735274921919152174) (lf 14832853149) (lf 14832853149))) (node (node (lf 13745036271623) (lf 8658067521) (lf 9002956955159259398182) (lf 13745036271623)) (node (lf 1351843) (lf 864780748853870616) (lf 1351843) (lf 1351843)) (node (lf 1441222253865320480) (lf 9150404799263056248856) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7986815079) (lf 8855419053356566134862) (lf 7986815079) (lf 7986815079))) (node (node (lf 3154255887) (lf 3195173) (lf 134154512400466) (lf 3154255887)) (node (lf 1044936279962468516) (lf 963865988708352046) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15906414733) (lf 7822257242551085383708) (lf 15906414733) (lf 15906414733)) (node (lf 15906726061) (lf 909820589593149482) (lf 15906726061) (lf 15906726061))) (node (node (lf 14295408787) (lf 3342667) (lf 14295408787) (lf 14295408787)) (node (lf 11289920813158002606098) (lf 1135024766928781398) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134705007206611) (lf 9298122875837170237480) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867123) (lf 8117450172732132589576) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 1597575) (lf 16846250171) (lf 6789149506826970382372) (lf 1597575)) (node (lf 10805813389) (lf 3441023) (lf 10805813389) (lf 10805813389)) (node (lf 106115288604825) (lf 9298122862643030704144) (lf 106115288604825) (lf 106115288604825)) (node (lf 17181671584) (lf 8043645207327418089526) (lf 17181671584) (lf 17181671584))) (node (node (lf 9731907717) (lf 3219847) (lf 8117450191423830261802) (lf 9731907717)) (node (lf 15369347237) (lf 819744752848519196) (lf 15369347237) (lf 15369347237)) (node (lf 11953940565910645915652) (lf 9298086838244058185752) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908841) (lf 9150566962934502342742) (lf 1908841) (lf 1908841))) (node (node (lf 7600842263877932630150) (lf 3457325) (lf 9002956965054864048184) (lf 7600842263877932630150)) (node (lf 129204227498123) (lf 878307492936286266) (lf 129204227498123) (lf 129204227498123)) (node (lf 130855776895174) (lf 8043744272225569259548) (lf 130855776895174) (lf 130855776895174)) (node (lf 7449731119) (lf 1044932977064927282) (lf 7449731119) (lf 7449731119))) (node (node (lf 84023517546404981246148614) (lf 3424597) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2007219) (lf 7600743184681767469072) (lf 2007219) (lf 2007219)) (node (lf 65426781003799) (lf 7822239236948668891180) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104933028053) (lf 6789140486433576091660) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 4630683653) (lf 141304224719085) (lf 134151425392676) (lf 4630683653)) (node (lf 778255) (lf 734172510832263184) (lf 778255) (lf 778255)) (node (lf 102816351084699) (lf 6420223625954293252120) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 8855392020763685584954) (lf 1990887) (lf 1990887))) (node (node (lf 10403029131) (lf 3244301) (lf 115461069619256) (lf 10403029131)) (node (lf 127005875364007) (lf 774711505823563816) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466157489704943750) (lf 6715371533333206204444) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145129) (lf 9395757068) (lf 16175145129) (lf 16175145129))) (node (node (lf 87970662154376) (lf 3211577) (lf 87970662154376) (lf 87970662154376)) (node (lf 1351139264859291660) (lf 981891934036115520) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 120410953392339) (lf 9297942731852075089960) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129722695761) (lf 1062964968028889170) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3825410069) (lf 3162467) (lf 3825410069) (lf 3825410069)) (node (lf 31339772796967) (lf 6420223621556246741008) (lf 31339772796967) (lf 31339772796967)) (node (lf 189121772027928) (lf 9150539918246993887276) (lf 189121772027928) (lf 189121772027928)) (node (lf 7986798647) (lf 9395896332) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 2617319431) (lf 974943) (lf 9003074047650059616292) (lf 2617319431)) (node (lf 4362346521) (lf 981874338628845584) (lf 4362346521) (lf 4362346521)) (node (lf 2072749) (lf 8855211858086892765208) (lf 2072749) (lf 2072749)) (node (lf 7315693605) (lf 9298122889031309770816) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887652997285959254020) (lf 3326229) (lf 127556637229126) (lf 9887652997285959254020)) (node (lf 57728185999369) (lf 927836092177694764) (lf 57728185999369) (lf 57728185999369)) (node (lf 99740291233317385788735498) (lf 8043555121041219354652) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250155) (lf 1044916484390510612) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013756563) (lf 3178821) (lf 12013756563) (lf 12013756563)) (node (lf 11142328850567594852390) (lf 1135020366734786638) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51132995624981) (lf 9150449844055423057960) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852679251) (lf 738665111048454152) (lf 7852679251) (lf 7852679251))) (node (node (lf 1269787) (lf 3195245) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 9150359758868735950864) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 990912328639266970) (lf 9150422825756193669166) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 8121131113) (lf 9002956940865608237068) (lf 8121131113) (lf 8121131113))))) (node (node (node (node (lf 155655) (lf 8389615675) (lf 7231952420594004721684) (lf 155655)) (node (lf 85837127537679366701088780) (lf 3506553) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12416639129) (lf 8855301925681393827856) (lf 12416639129) (lf 12416639129)) (node (lf 2072797) (lf 8043744282121173909550) (lf 2072797) (lf 2072797))) (node (node (lf 22541666230281) (lf 17249050873) (lf 108863060230186) (lf 22541666230281)) (node (lf 1351717) (lf 954870333587488792) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 9150422813661565763608) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 9298276019115222040654) (lf 6912794663) (lf 6912794663))) (node (node (lf 3154239495) (lf 3326245) (lf 129757942218856) (lf 3154239495)) (node (lf 1044936279962452104) (lf 1116988376039227438) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 129755929673868) (lf 8855301932278463594524) (lf 129755929673868) (lf 129755929673868)) (node (lf 16980484325) (lf 12348547128) (lf 16980484325) (lf 16980484325))) (node (node (lf 14295441557) (lf 3490127) (lf 14295441557) (lf 14295441557)) (node (lf 16308953267) (lf 1135026963804553306) (lf 16308953267) (lf 16308953267)) (node (lf 134704470319253) (lf 9150666016837537234984) (lf 134704470319253) (lf 134704470319253)) (node (lf 112434676557187077582389332) (lf 6124985642184786214924) (lf 112434676557187077582389332) (lf 112434676557187077582389332)))) (node (node (node (lf 1335443) (lf 68727732084845) (lf 7453250307880231714852) (lf 1335443)) (node (lf 14832345229) (lf 89619861889040) (lf 14832345229) (lf 14832345229)) (node (lf 9150449853405433495704) (lf 9298275985030361579536) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 942181) (lf 7896134305132256542774) (lf 942181) (lf 942181))) (node (node (lf 11342585993) (lf 3293443) (lf 108863597101106) (lf 11342585993)) (node (lf 56628003282983) (lf 927831143905607708) (lf 56628003282983) (lf 56628003282983)) (node (lf 15369674949) (lf 9298113859841822457880) (lf 15369674949) (lf 15369674949)) (node (lf 13282196222757368004648) (lf 9298276025712291807322) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 44531361898505) (lf 3440943) (lf 990899676335702084) (lf 44531361898505)) (node (lf 129205167022219) (lf 1080966176089964602) (lf 129205167022219) (lf 129205167022219)) (node (lf 1071970524325265550) (lf 7600833269868454576168) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175194287) (lf 945863680263340100) (lf 16175194287) (lf 16175194287))) (node (node (lf 14429659287) (lf 3227993) (lf 14429659287) (lf 14429659287)) (node (lf 1515685) (lf 8855121781696298680336) (lf 1515685) (lf 1515685)) (node (lf 118211661586583) (lf 7600923344060025405484) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549861) (lf 91268860657676) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 11074084997) (lf 139104664527069) (lf 8560118002699601379364) (lf 11074084997)) (node (lf 1319055) (lf 878296495001272336) (lf 1319055) (lf 1319055)) (node (lf 1532077) (lf 7822176175558769311768) (lf 1532077) (lf 1532077)) (node (lf 1925315) (lf 8043708263219759530048) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 3375377) (lf 134152767569976) (lf 13624270987)) (node (lf 8486322021408760414342) (lf 864783498371137576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15637979273) (lf 7822176177757792567324) (lf 15637979273) (lf 15637979273)) (node (lf 8255283307) (lf 76972189941772) (lf 8255283307) (lf 8255283307))) (node (node (lf 3422724115) (lf 3391803) (lf 3422724115) (lf 3422724115)) (node (lf 11611234445) (lf 1116998271643877440) (lf 11611234445) (lf 11611234445)) (node (lf 133605092909203) (lf 7822239234749645635624) (lf 133605092909203) (lf 133605092909203)) (node (lf 13577380161132323242064) (lf 76974940848136) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 101715094462613) (lf 3309923) (lf 101715094462613) (lf 101715094462613)) (node (lf 65424633258023) (lf 7822176171160722800656) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 8855419034664868462636) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130775) (lf 129751768203276) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 4765048839) (lf 2105591) (lf 8707628905994274553894) (lf 4765048839)) (node (lf 1319069) (lf 1134986279256350736) (lf 1319069) (lf 1319069)) (node (lf 532543) (lf 7084333434206809341976) (lf 532543) (lf 532543)) (node (lf 15906709733) (lf 9150666030031676768320) (lf 15906709733) (lf 15906709733))) (node (node (lf 10537246859) (lf 3375389) (lf 115462277578826) (lf 10537246859)) (node (lf 10920940896786378424328) (lf 1080958479508570156) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 15772377291) (lf 6862972507520915324956) (lf 15772377291) (lf 15772377291)) (node (lf 68727060930667) (lf 11006631972) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1220629) (lf 3293509) (lf 1220629) (lf 1220629)) (node (lf 131403384971431) (lf 981901280086278228) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241820741) (lf 8043708250025619996712) (lf 6241820741) (lf 6241820741)) (node (lf 7718199347) (lf 97865662087176) (lf 7718199347) (lf 7718199347))) (node (node (lf 3959644171) (lf 3342701) (lf 3959644171) (lf 3959644171)) (node (lf 9076653868811560468630) (lf 7822203192758487072784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 7896071250339426730030) (lf 1810525) (lf 1810525)) (node (lf 113643749955258445950943288) (lf 738671708118220820) (lf 113643749955258445950943288) (lf 113643749955258445950943288))))) (node (node (node (node (lf 1106053) (lf 8255135803) (lf 8117450179329202356244) (lf 1106053)) (node (lf 10478164982626875768844) (lf 3375485) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 136901614297257) (lf 8855364976076177129488) (lf 136901614297257) (lf 136901614297257)) (node (lf 14832803997) (lf 9150566940944269787182) (lf 14832803997) (lf 14832803997))) (node (node (lf 9740061028098481635332) (lf 2105593) (lf 127554758180906) (lf 9740061028098481635332)) (node (lf 10773348923201055662114) (lf 1080971123154092056) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1630403) (lf 8043645190834743672856) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 9298122900026426048596) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731956871) (lf 3326247) (lf 882806687403638840) (lf 9731956871)) (node (lf 32438747488267) (lf 864791194952532022) (lf 32438747488267) (lf 32438747488267)) (node (lf 1695823) (lf 7896134290838605381660) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 13154115652) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 3260753) (lf 1237015) (lf 1237015)) (node (lf 133602945163411) (lf 1135043458626453624) (lf 133602945163411) (lf 133602945163411)) (node (lf 1098999269653364932) (lf 7084333445201925619756) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13724936101522781798484) (lf 6789068428839538032652) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 872488965) (lf 14020102025499227619436) (lf 107763145932836) (lf 872488965)) (node (lf 516129) (lf 94568939282476) (lf 516129) (lf 516129)) (node (lf 11584834533905444192282) (lf 6715317487938654404632) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 942187) (lf 9150539923744552026166) (lf 942187) (lf 942187))) (node (node (lf 1006739467) (lf 3178761) (lf 120958225186866) (lf 1006739467)) (node (lf 88859811120682653817520134) (lf 963877533110681628) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736546106338197510) (lf 9298122867041077215256) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016103) (lf 666607518017028104) (lf 16712016103) (lf 16712016103))) (node (node (lf 10035389081661512728584) (lf 3195187) (lf 9003056050843736145988) (lf 10035389081661512728584)) (node (lf 8633913990596238000266) (lf 927847087293972544) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1513271052884099088) (lf 8855211866882985787432) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16040911023) (lf 990900776048754758) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429642887) (lf 3391835) (lf 14429642887) (lf 14429642887)) (node (lf 16443187365) (lf 6346382602065745772560) (lf 16443187365) (lf 16443187365)) (node (lf 135254360342678) (lf 9150449846254446313516) (lf 135254360342678) (lf 135254360342678)) (node (lf 2023543) (lf 765688907835981836) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221601413) (lf 9445872513900345131228) (lf 8560172045895129923620) (lf 13221601413)) (node (lf 1237135) (lf 864770297587589136) (lf 1237135) (lf 1237135)) (node (lf 16980074669) (lf 9150341748868272947224) (lf 16980074669) (lf 16980074669)) (node (lf 8929278100447367282850) (lf 7896161332227578953792) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7453250302387237781643) (lf 3490065) (lf 115461874925636) (lf 7453250302387237781643)) (node (lf 22542605918217) (lf 1080956277062393896) (lf 22542605918217) (lf 22542605918217)) (node (lf 127556637982856) (lf 9150341751067296202780) (lf 127556637982856) (lf 127556637982856)) (node (lf 7181262891) (lf 747678908379611156) (lf 7181262891) (lf 7181262891))) (node (node (lf 5570453523) (lf 3350935) (lf 5570453523) (lf 5570453523)) (node (lf 15906218149) (lf 1135014321366990912) (lf 15906218149) (lf 15906218149)) (node (lf 8929206032956583854226) (lf 7084387486198430908456) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153054011731837160) (lf 6051198663690790535176) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 101715094446217) (lf 3539303) (lf 101715094446217) (lf 101715094446217)) (node (lf 93696104730989123407757334) (lf 9150341744470226436112) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 7084369475098456277038) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781975) (lf 7748461250260765179916) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13355786375) (lf 2056431) (lf 108862791794726) (lf 13355786375)) (node (lf 12953329809) (lf 734172511369134104) (lf 12953329809) (lf 12953329809)) (node (lf 1581247) (lf 8855220865286147522584) (lf 1581247) (lf 1581247)) (node (lf 16443613413) (lf 8043735292514105196622) (lf 16443613413) (lf 16443613413))) (node (node (lf 10537279629) (lf 3490077) (lf 14093533264) (lf 10537279629)) (node (lf 101716168335497) (lf 819750800632234030) (lf 101716168335497) (lf 101716168335497)) (node (lf 14832722117) (lf 7895990175650529263644) (lf 14832722117) (lf 14832722117)) (node (lf 13429788193594314408036) (lf 1062939679261450276) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10182728842672787832836) (lf 3227975) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1071961176664260750) (lf 1117009263874179107) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5704818709) (lf 7896161319033439420456) (lf 5704818709) (lf 5704818709)) (node (lf 16443662515) (lf 111059801817096) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550643867) (lf 3457393) (lf 12550643867) (lf 12550643867)) (node (lf 66524816023607) (lf 9150368766067990708240) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718556701) (lf 9298023799943902789678) (lf 68725718556701) (lf 68725718556701)) (node (lf 141303956283625) (lf 93468420816916) (lf 141303956283625) (lf 141303956283625))))) (node (node (node (node (lf 1597573) (lf 16980598971) (lf 8707809040083765051412) (lf 1597573)) (node (lf 121506572230797) (lf 3539325) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711688377) (lf 8855391997673941401616) (lf 16711688377) (lf 16711688377)) (node (lf 17248788641) (lf 9298276001523035996206) (lf 17248788641) (lf 17248788641))) (node (node (lf 9731907719) (lf 2105537) (lf 801734197529428010) (lf 9731907719)) (node (lf 11611218085) (lf 878294296783290396) (lf 11611218085) (lf 11611218085)) (node (lf 1459221260487139394) (lf 7822347312344609701912) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16577781959) (lf 9150666041026793046100) (lf 16577781959) (lf 16577781959))) (node (node (lf 13892706443) (lf 3309867) (lf 8560181064089500958776) (lf 13892706443)) (node (lf 90068884532267569981440010) (lf 1080963977066709046) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100949364644900102929432590) (lf 8043735265026314502172) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584210991) (lf 15570108479) (lf 7584210991) (lf 7584210991))) (node (node (lf 5838675991) (lf 3195219) (lf 5838675991) (lf 5838675991)) (node (lf 12416606357) (lf 6420151563962208682000) (lf 12416606357) (lf 12416606357)) (node (lf 1761367) (lf 8043564137036567134252) (lf 1761367) (lf 1761367)) (node (lf 16712114419) (lf 8559955859918876213260) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 1409392645) (lf 139105067245805) (lf 115459727441956) (lf 1409392645)) (node (lf 778267) (lf 119857706909763) (lf 778267) (lf 778267)) (node (lf 12550824091) (lf 8855139800492854706200) (lf 12550824091) (lf 12550824091)) (node (lf 1990885) (lf 7822284280641524072506) (lf 1990885) (lf 1990885))) (node (node (lf 5033385995) (lf 3293449) (lf 107764488110136) (lf 5033385995)) (node (lf 127005338443943) (lf 1116982328255512604) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893165191) (lf 9298239960631389061144) (lf 13893165191) (lf 13893165191)) (node (lf 16712016101) (lf 990866691188293640) (lf 16712016101) (lf 16712016101))) (node (node (lf 720655664502898824) (lf 3359031) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 59926403964965) (lf 954870336271843392) (lf 59926403964965) (lf 59926403964965)) (node (lf 63228026216531) (lf 7822203205952626606120) (lf 63228026216531) (lf 63228026216531)) (node (lf 62129856946281) (lf 990902975072010314) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13745439023113) (lf 3539291) (lf 13745439023113) (lf 13745439023113)) (node (lf 2007189) (lf 8855139796094808195088) (lf 2007189) (lf 2007189)) (node (lf 5839167513) (lf 9150512896649229615148) (lf 5839167513) (lf 5839167513)) (node (lf 8121147447) (lf 101164465455116) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 7231862348606289805445) (lf 1007735) (lf 1062939679261327396) (lf 7231862348606289805445)) (node (lf 2214830105) (lf 927831143100301328) (lf 2214830105) (lf 2214830105)) (node (lf 2072769) (lf 7084324427007554584600) (lf 2072769) (lf 2072769)) (node (lf 7047258181) (lf 9298113881832055013440) (lf 7047258181) (lf 7047258181))) (node (node (lf 15944059559941) (lf 3178773) (lf 134153572876356) (lf 15944059559941)) (node (lf 57727112241161) (lf 819749701120606252) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175328519692063694914) (lf 7084324429206577840156) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15906726059) (lf 828743701672427540) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013707411) (lf 3473729) (lf 12013707411) (lf 12013707411)) (node (lf 1433647) (lf 981897979403911246) (lf 1433647) (lf 1433647)) (node (lf 5704933445) (lf 7822284270745919422504) (lf 5704933445) (lf 5704933445)) (node (lf 140753663541480) (lf 8707529810309797806088) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 828750302635278484) (lf 3260777) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 135802102669479) (lf 7084324422609508073488) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439131) (lf 7084387489496965791790) (lf 121510733439131) (lf 121510733439131)) (node (lf 2039929) (lf 9002839847275296391180) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13355901063) (lf 1153058960071049406) (lf 120957419880486) (lf 13355901063)) (node (lf 303139) (lf 878296495538143256) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 7600878297068635340824) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 8043744299713359953998) (lf 16443547813) (lf 16443547813))) (node (node (lf 11611119757) (lf 3473695) (lf 16375513168) (lf 11611119757)) (node (lf 128105521160357) (lf 927837191689322542) (lf 128105521160357) (lf 128105521160357)) (node (lf 14832722061) (lf 9297942725255005323292) (lf 14832722061) (lf 14832722061)) (node (lf 13429788193594314358828) (lf 1044926379995160614) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10182981046450943836164) (lf 3162443) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 32439284424723) (lf 981902377450422358) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327672045589) (lf 9298113868637915480104) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315699) (lf 127552476479496) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550627467) (lf 3178869) (lf 12550627467) (lf 12550627467)) (node (lf 35737953443865) (lf 9297978747454954586128) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980353243) (lf 8855364992568851546158) (lf 16980353243) (lf 16980353243)) (node (lf 1153058410315284712) (lf 108861583835156) (lf 1153058410315284712) (lf 1153058410315284712)))))) (node (node (node (node (node (lf 286725) (lf 2056315) (lf 127553281785876) (lf 286725)) (node (lf 15944730714125) (lf 3252619) (lf 15944730714125) (lf 15944730714125)) (node (lf 11511308769138242289688) (lf 7822284257551779889168) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1810645) (lf 8855392014166615818286) (lf 1810645) (lf 1810645))) (node (node (lf 22541129293831) (lf 8658034801) (lf 97867943788586) (lf 22541129293831)) (node (lf 1368227) (lf 878307490654584856) (lf 1368227) (lf 1368227)) (node (lf 17248559289) (lf 7084387477402337886232) (lf 17248559289) (lf 17248559289)) (node (lf 7047274567) (lf 9150566958536455831630) (lf 7047274567) (lf 7047274567))) (node (node (lf 5301739535) (lf 3227941) (lf 127558113624156) (lf 5301739535)) (node (lf 1044928033423917192) (lf 981880387217866798) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15906611341) (lf 7600923335263932383260) (lf 15906611341) (lf 15906611341)) (node (lf 16175177957) (lf 93464864358442) (lf 16175177957) (lf 16175177957))) (node (node (lf 86321931657349) (lf 3359055) (lf 86321931657349) (lf 86321931657349)) (node (lf 11289920815357025861650) (lf 1080983768276009050) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510330785941) (lf 8855419032465845207080) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727329415253) (lf 9002893888271801679880) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1204363) (lf 16846119099) (lf 747687703466000420) (lf 1204363)) (node (lf 121506840682637) (lf 3473791) (lf 121506840682637) (lf 121506840682637)) (node (lf 136902151184553) (lf 9298140877041540218896) (lf 136902151184553) (lf 136902151184553)) (node (lf 2097312) (lf 8855301946572114755638) (lf 2097312) (lf 2097312))) (node (node (lf 10268778629) (lf 3227907) (lf 1062942977796210730) (lf 10268778629)) (node (lf 8412490009117514285188) (lf 837759151358033948) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1745093) (lf 8043735262827291246616) (lf 1745093) (lf 1745093)) (node (lf 66528037642281) (lf 9298140915524447191126) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1187857) (lf 3506477) (lf 9003002001051137835064) (lf 1187857)) (node (lf 102816082649227) (lf 927843788759089210) (lf 102816082649227) (lf 102816082649227)) (node (lf 113813011087502) (lf 6420241649148895789096) (lf 113813011087502) (lf 113813011087502)) (node (lf 16175194347) (lf 1062947375842844722) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268893331) (lf 3424599) (lf 10268893331) (lf 10268893331)) (node (lf 12013838485) (lf 7822104113566684741648) (lf 12013838485) (lf 12013838485)) (node (lf 65426780905495) (lf 8855256905078282829868) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980582645) (lf 738667310071709708) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 4630814725) (lf 141304224719069) (lf 7305739405685070168100) (lf 4630814725)) (node (lf 86441664369572614215221262) (lf 878287698908119056) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 9224227823600260169882) (lf 6715371531134182948888) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 9298113878533520130106) (lf 1892547) (lf 1892547))) (node (node (lf 11476770955) (lf 3260685) (lf 120958627840056) (lf 11476770955)) (node (lf 6715398561535624495238) (lf 783718705078321192) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15637995717) (lf 6862945485923151052828) (lf 15637995717) (lf 15637995717)) (node (lf 16712016041) (lf 12818939916) (lf 16712016041) (lf 16712016041))) (node (node (lf 1204243) (lf 3277113) (lf 1204243) (lf 1204243)) (node (lf 11611234469) (lf 1080969474624847936) (lf 11611234469) (lf 11611234469)) (node (lf 118211795902611) (lf 6863008542915004121128) (lf 118211795902611) (lf 118211795902611)) (node (lf 70926084186193) (lf 1062977062656868447) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 3825410057) (lf 3195235) (lf 3825410057) (lf 3825410057)) (node (lf 31339772796951) (lf 6715371526736136437776) (lf 31339772796951) (lf 31339772796951)) (node (lf 1549304248285167640) (lf 9298113870836938735660) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 7986667575) (lf 115458116829196) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4764803079) (lf 909407) (lf 93469628776486) (lf 4764803079)) (node (lf 4362346513) (lf 1080953530431176720) (lf 4362346513) (lf 4362346513)) (node (lf 2072733) (lf 9150359763266782461976) (lf 2072733) (lf 2072733)) (node (lf 7852564549) (lf 8855419045659984740416) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887652997286160605188) (lf 3227927) (lf 129755660517446) (lf 9887652997286160605188)) (node (lf 10920724715757726105608) (lf 954857689941966892) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14698537163) (lf 8855211860285916020764) (lf 14698537163) (lf 14698537163)) (node (lf 15772246187) (lf 1062930883168428052) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161240211) (lf 3195205) (lf 14161240211) (lf 14161240211)) (node (lf 11142328850567594852366) (lf 963886879429279828) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158341) (lf 9298023796645367906344) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679219) (lf 91268592222216) (lf 7852679219) (lf 7852679219))) (node (node (lf 3959660571) (lf 3244397) (lf 3959660571) (lf 3959660571)) (node (lf 9076653869361651925158) (lf 9297933711458680799248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020867820241050) (lf 9297996778346138517550) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 66528306077753) (lf 90169885884436) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 286727) (lf 8255332411) (lf 7748461254658811691028) (lf 286727)) (node (lf 10478164982626875818004) (lf 3539321) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16711622839) (lf 9150449830861283524624) (lf 16711622839) (lf 16711622839)) (node (lf 1810589) (lf 8855401021365870575662) (lf 1810589) (lf 1810589))) (node (node (lf 79790579942186610048679940) (lf 17249050865) (lf 111062083518506) (lf 79790579942186610048679940)) (node (lf 24741763391493) (lf 963859940656201752) (lf 24741763391493) (lf 24741763391493)) (node (lf 614467) (lf 7600923333064909127704) (lf 614467) (lf 614467)) (node (lf 108203214782563847118569510) (lf 8043744303011894837332) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 5301723143) (lf 3162407) (lf 134155988795496) (lf 5301723143)) (node (lf 1400875) (lf 1116988373153112110) (lf 1400875) (lf 1400875)) (node (lf 129757137682572) (lf 9150449837458353291292) (lf 129757137682572) (lf 129757137682572)) (node (lf 15906676909) (lf 12819300408) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295474325) (lf 3539279) (lf 14295474325) (lf 14295474325)) (node (lf 12550824083) (lf 1117024662070427760) (lf 12550824083) (lf 12550824083)) (node (lf 134705007206597) (lf 9298239969427482083368) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724936103172250681444) (lf 6272559594774731063308) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 1597587) (lf 70926889558125) (lf 765702101975515172) (lf 1597587)) (node (lf 8117288054694580748428) (lf 89620398759960) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1531963) (lf 6198808653873847435288) (lf 1531963) (lf 1531963)) (node (lf 827427) (lf 9150512902146787754038) (lf 827427) (lf 827427))) (node (node (lf 11342651529) (lf 3318163) (lf 111062620389426) (lf 11342651529)) (node (lf 56628540153895) (lf 927848736091652124) (lf 56628540153895) (lf 56628540153895)) (node (lf 1630279) (lf 8043744270026546003992) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044840) (lf 9298276037806919712880) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 44531361882121) (lf 3457327) (lf 8707809066472044118084) (lf 44531361882121)) (node (lf 6862972516324592599178) (lf 1116994973108994106) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62127843434513) (lf 7822194198753371848744) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943823) (lf 990899676537126980) (lf 16040943823) (lf 16040943823))) (node (node (lf 12282159251) (lf 3277145) (lf 12282159251) (lf 12282159251)) (node (lf 1515669) (lf 9150269686876188377104) (lf 1515669) (lf 1515669)) (node (lf 135804116164759) (lf 7822284272944942678060) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980549845) (lf 93467883945996) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13221568645) (lf 16980549869) (lf 8707691955289546227748) (lf 13221568645)) (node (lf 1564833) (lf 783715955024183312) (lf 1564833) (lf 1564833)) (node (lf 1532061) (lf 7895963151853741735960) (lf 1532061) (lf 1532061)) (node (lf 1925283) (lf 8855365002464456196160) (lf 1925283) (lf 1925283))) (node (node (lf 11476885643) (lf 3408145) (lf 108864805060676) (lf 11476885643)) (node (lf 8486322024707295297670) (lf 963862690173468712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15570878660) (lf 7895963154052764991516) (lf 15570878660) (lf 15570878660)) (node (lf 7315742795) (lf 945832893937762316) (lf 7315742795) (lf 7315742795))) (node (node (lf 5570207763) (lf 3440955) (lf 5570207763) (lf 5570207763)) (node (lf 15906218155) (lf 1116998268757762112) (lf 15906218155) (lf 15906218155)) (node (lf 8929206034056162730178) (lf 8855256902879259574312) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13577380161132323209296) (lf 6789032397843495747592) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 101715094462601) (lf 3342691) (lf 101715094462601) (lf 101715094462601)) (node (lf 65424633258007) (lf 7895963147455695224848) (lf 65424633258007) (lf 65424633258007)) (node (lf 67626072629275) (lf 9150666019036560490540) (lf 67626072629275) (lf 67626072629275)) (node (lf 16712130743) (lf 134149814779916) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 9597689991) (lf 2105583) (lf 97867675353126) (lf 9597689991)) (node (lf 10805780625) (lf 1134996725959720976) (lf 10805780625) (lf 10805780625)) (node (lf 516155) (lf 7600842268271616311320) (lf 516155) (lf 516155)) (node (lf 16443580645) (lf 9298239982621621616704) (lf 16443580645) (lf 16443580645))) (node (node (lf 11610988683) (lf 3391773) (lf 127556905664586) (lf 11610988683)) (node (lf 101716168335525) (lf 1116987276527599660) (lf 101716168335525) (lf 101716168335525)) (node (lf 14698504331) (lf 7084333436405832597532) (lf 14698504331) (lf 14698504331)) (node (lf 62129722712109) (lf 909817291058266148) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 15944596496403) (lf 3342661) (lf 15944596496403) (lf 15944596496403)) (node (lf 131403384971407) (lf 1080980466318344227) (lf 131403384971407) (lf 131403384971407)) (node (lf 7852499029) (lf 8855364989270316662824) (lf 7852499029) (lf 7852499029)) (node (lf 16577896691) (lf 101164197019656) (lf 16577896691) (lf 16577896691))) (node (node (lf 6107389979) (lf 3285391) (lf 6107389979) (lf 6107389979)) (node (lf 1515577) (lf 7895990169053459496976) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 8043645202929371578414) (lf 68725718605909) (lf 68725718605909)) (node (lf 136905775554793) (lf 7748371182666264117268) (lf 136905775554793) (lf 136905775554793))))) (node (node (node (node (lf 1138821) (lf 16980599027) (lf 8560172037099036901396) (lf 1138821)) (node (lf 86322065875085) (lf 3391869) (lf 86322065875085) (lf 86322065875085)) (node (lf 136901614297241) (lf 9298086833846011674640) (lf 136901614297241) (lf 136901614297241)) (node (lf 778331) (lf 9298140893534214635566) (lf 778331) (lf 778331))) (node (node (lf 9740061028098951421958) (lf 17249018049) (lf 129753781469226) (lf 9740061028098951421958)) (node (lf 88255274378863047984037892) (lf 1116999920173121560) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 8855301930079440338968) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 8855419056655101018196) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745239183) (lf 3424553) (lf 7748515317645549535288) (lf 11745239183)) (node (lf 58827831894059) (lf 878307492667850806) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535523139655) (lf 8043708243428550230044) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211051) (lf 655423) (lf 7584211051) (lf 7584211051))) (node (node (lf 1677910035) (lf 3293521) (lf 1677910035) (lf 1677910035)) (node (lf 8929061901273685835922) (lf 5756068777307456864272) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 990909030104334484) (lf 7600842279266732589100) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13724936103172250566740) (lf 7231790286609372577804) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 1409359877) (lf 14020102025499227619420) (lf 108862657576996) (lf 1409359877)) (node (lf 778273) (lf 95668450910254) (lf 778273) (lf 778273)) (node (lf 11585104751532957909018) (lf 7084252369413516525592) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 106994141370981130044981282) (lf 8043744286519220420662) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 2885787659) (lf 3211529) (lf 127555295051826) (lf 2885787659)) (node (lf 88859811120685952352403462) (lf 981874339434151964) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736550504384708614) (lf 8855419023669752184856) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835915945) (lf 738665112055087112) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 79724190736521) (lf 3277107) (lf 9003074065242245660740) (lf 79724190736521)) (node (lf 8633913991695749628042) (lf 927847081589628992) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 184725470322704) (lf 9150359772062875484200) (lf 184725470322704) (lf 184725470322704)) (node (lf 16040714415) (lf 1044943972181205062) (lf 16040714415) (lf 16040714415))) (node (node (lf 14429905047) (lf 3440987) (lf 14429905047) (lf 14429905047)) (node (lf 16443187349) (lf 6420169578360718196752) (lf 16443187349) (lf 16443187349)) (node (lf 135254360244374) (lf 7822347323339725979692) (lf 135254360244374) (lf 135254360244374)) (node (lf 8121147507) (lf 8707628891700623392780) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 11074183301) (lf 1056891) (lf 8707745998485074772004) (lf 11074183301)) (node (lf 1564823) (lf 864780748316999696) (lf 1564823) (lf 1564823)) (node (lf 16980074653) (lf 9297915701458217795608) (lf 16980074653) (lf 16980074653)) (node (lf 1876069) (lf 8043735284817523802176) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3522833) (lf 120959433146436) (lf 1155085)) (node (lf 57727112241189) (lf 1116985077504344104) (lf 57727112241189) (lf 57727112241189)) (node (lf 15570878600) (lf 9297915703657241051164) (lf 15570878600) (lf 15570878600)) (node (lf 16040960235) (lf 12819005460) (lf 16040960235) (lf 16040960235))) (node (node (lf 82814444134824463330082835) (lf 3375425) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 130303739076749) (lf 954876376337989667) (lf 130303739076749) (lf 130303739076749)) (node (lf 8929206034056095482002) (lf 8855274917277769089064) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153054011731837160) (lf 81372987424776) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 101715631349897) (lf 3178857) (lf 101715631349897) (lf 101715631349897)) (node (lf 93696104730988573316399126) (lf 9297915697060171284496) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357895706) (lf 7822239238048180518958) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781943) (lf 8117396131735627300876) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208351879) (lf 2023663) (lf 111061815083046) (lf 11208351879)) (node (lf 1319057) (lf 878287699444989976) (lf 1319057) (lf 1319057)) (node (lf 1564859) (lf 9150368770466037219352) (lf 1564859) (lf 1564859)) (node (lf 15906676933) (lf 8855392031758801862734) (lf 15906676933) (lf 15906676933))) (node (node (lf 11611021453) (lf 3522845) (lf 14764703824) (lf 11611021453)) (node (lf 128105521160359) (lf 837765199141748782) (lf 128105521160359) (lf 128105521160359)) (node (lf 15906463941) (lf 8043564128240474112028) (lf 15906463941) (lf 15906463941)) (node (lf 13429734148749317144620) (lf 765703202493775910) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 83418980732527781374738436) (lf 3260743) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1071961176664227982) (lf 1117009268907638868) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852433429) (lf 8043735271623384268840) (lf 7852433429) (lf 7852433429)) (node (lf 16577880275) (lf 9127460872) (lf 16577880275) (lf 16577880275))) (node (node (lf 14698127515) (lf 3482023) (lf 14698127515) (lf 14698127515)) (node (lf 31339772715033) (lf 9297942718657935556624) (lf 31339772715033) (lf 31339772715033)) (node (lf 1567320846287716436) (lf 7822347324439237607470) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 141303956283577) (lf 97866467393556) (lf 141303956283577) (lf 141303956283577))))) (node (node (node (node (lf 1138823) (lf 16846315739) (lf 6272640672762163413028) (lf 1138823)) (node (lf 14832345243) (lf 3359103) (lf 14832345243) (lf 14832345243)) (node (lf 12416524441) (lf 9150539902853831098384) (lf 12416524441) (lf 12416524441)) (node (lf 2097372) (lf 7600923349557583544374) (lf 2097372) (lf 2097372))) (node (node (lf 92919001325703) (lf 3162371) (lf 8707691958588081111082) (lf 92919001325703)) (node (lf 11342749829) (lf 774708756574732316) (lf 11342749829) (lf 11342749829)) (node (lf 1459212463387459588) (lf 7896134288639582126104) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16577781927) (lf 9298239993616737894484) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222791) (lf 3326251) (lf 8560199078488010473528) (lf 11745222791)) (node (lf 102816082665643) (lf 1116999922186387510) (lf 102816082665643) (lf 102816082665643)) (node (lf 100949364644899552838074382) (lf 8855392004271011168284) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449960495) (lf 15570108511) (lf 7449960495) (lf 7449960495))) (node (node (lf 3691175943) (lf 3277139) (lf 3691175943) (lf 3691175943)) (node (lf 16443187379) (lf 6715299469142098378768) (lf 16443187379) (lf 16443187379)) (node (lf 5839151175) (lf 9150368781461153497132) (lf 5839151175) (lf 5839151175)) (node (lf 16980549875) (lf 6272631652368769122316) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 2483134469) (lf 16980599029) (lf 120957285662756) (lf 2483134469)) (node (lf 188431) (lf 138549404860483) (lf 188431) (lf 188431)) (node (lf 16845856947) (lf 9150287705672744402968) (lf 16845856947) (lf 16845856947)) (node (lf 1876163) (lf 7896071256936496496698) (lf 1876163) (lf 1876163))) (node (node (lf 5033517067) (lf 3326217) (lf 108863999754296) (lf 5033517067)) (node (lf 100616656707719) (lf 1116999920441557020) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503909063) (lf 9298275989428408090648) (lf 15503909063) (lf 15503909063)) (node (lf 15638241449) (lf 1062924286098661384) (lf 15638241449) (lf 15638241449))) (node (node (lf 79724123619464) (lf 3424567) (lf 79724123619464) (lf 79724123619464)) (node (lf 59926403964941) (lf 963875884313002048) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438020456222141603906) (lf 7895990182247599030312) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129856946257) (lf 1044946171204460618) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 31337759301641) (lf 3277149) (lf 31337759301641) (lf 31337759301641)) (node (lf 16443023509) (lf 9150287701274697891856) (lf 16443023509) (lf 16443023509)) (node (lf 8120885273) (lf 9298086849239174463532) (lf 8120885273) (lf 8120885273)) (node (lf 7986896983) (lf 107761535320076) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 1105927) (lf 1007727) (lf 9002956954059747770404) (lf 1105927)) (node (lf 2214830097) (lf 954852740864573456) (lf 2214830097) (lf 2214830097)) (node (lf 16980123821) (lf 7600833261072361553944) (lf 16980123821) (lf 16980123821)) (node (lf 7047258149) (lf 8043744292016778559552) (lf 7047258149) (lf 7047258149))) (node (node (lf 24740957921293) (lf 3195157) (lf 13288210502) (lf 24740957921293)) (node (lf 31338833158153) (lf 837764099630121004) (lf 31338833158153) (lf 31338833158153)) (node (lf 12175256455500754599946) (lf 7600833263271384809500) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943819) (lf 882786897200971796) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161191059) (lf 3506497) (lf 14161191059) (lf 14161191059)) (node (lf 25841409253391) (lf 1080977171206242382) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852433491) (lf 7896071247040891846696) (lf 7852433491) (lf 7852433491)) (node (lf 140753663525096) (lf 90169080578056) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 828746454143238280) (lf 3309929) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 100617327796375) (lf 7822194185559232315408) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733373595) (lf 7600896323561772761134) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528440393833) (lf 7748515293456293724172) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 13356032135) (lf 2105473) (lf 127554489745446) (lf 13356032135)) (node (lf 319523) (lf 783715955561054232) (lf 319523) (lf 319523)) (node (lf 1441187619047669792) (lf 7822239225953552613400) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15369543845) (lf 8855401038958056620110) (lf 15369543845) (lf 15369543845))) (node (node (lf 6346382602072256233604) (lf 3490079) (lf 120960372670546) (lf 6346382602072256233604)) (node (lf 128104447385737) (lf 954858784151683107) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906463885) (lf 7084369465202851627036) (lf 15906463885) (lf 15906463885)) (node (lf 16175177963) (lf 12819185706) (lf 16175177963) (lf 16175177963))) (node (node (lf 10182981046451145187332) (lf 3195211) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 63225878470707) (lf 981902379597906006) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135043605) (lf 8043744278822639026216) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 129751499767816) (lf 16309182643) (lf 16309182643))) (node (node (lf 14698111115) (lf 3195253) (lf 14698111115) (lf 14698111115)) (node (lf 66524816023593) (lf 7084387473004291375120) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832853149) (lf 9150512897748741242926) (lf 14832853149) (lf 14832853149)) (node (lf 1153058410315284664) (lf 111060607123476) (lf 1153058410315284664) (lf 1153058410315284664)))))))
set_option maxRecDepth 524288 in
private def p41535 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x282c48b527d835a49f40ed493f941624fa954d18107094a9e0468f6ea54b1e4c25192a392da280a950c14d24d54a7e4718a02a53b01dc94b91dca53709cc0f0480580e6201294cc07f0d42131294bc11f023600c2251c48b09454a5600e863f054d0096323802523b94a4e23c87cf03560fa2311c6090c454a462af85770ae6404a2a9c4990aa54a3e0d6927ea51b0a14026925f0c720a9a945c2612513079c1075287841e23de4b188f6a50b07bc40a853b0ba9352639487270ca931ee23c81ab07c928265058a08988f31ec6a48c4907ea311a6a4c40107f6352263dc40307f20ffc63d52838d2e1b22940c073009602c2913c67f244d49ae245804502f648a425145538efe154a714ce2924d549fe3ea84bf0b6d49f68a8925f24f71f542db5105a1ba402c2b49104a4f309cc0ee455382d2154a93bcd7b1956023460f5275892e1b9c32a435780a60d5c153527384e622443115271809a01cc058526f84e6188a936c6d1016e18dc18c89cf123f255448f4e299c520ff41f98d509c5335941fb8e28a4d7321462a83f1193149a60af8554a4cf007401280b0a4cb497492f52638096064c930c0210161497e03982cca4bb1a7c34d887c870b0a0c1c2525b8932057c2a952598932154a92bc68700ce1ab404a925593be22f64e088bca4a743a4879851721f9494614386970591493e08283688ed31a2c3b483cd0c6e0ad445989cea49b1b9c069833486ef11ec1bb524b8cba1ab2924c373248f1cd43988654a48b167c2e3449f8916127a921c8990c4d490661f8baf01be319a7cac1c703863e52244c89d091148fe7b7812f1f7948f67fc81c31edd48ee439886b100548e64418836a46b06b42da5167891e1b548b39234a46f01042525235850202fc18d44a58cc612924b6c9c112d948ce124825103c148c60a780430ad6465c917d19102f5238e4e088e2a45b100c3c9522b891608248cc91cd245325bc472c95511c9489e02d82a6a44b09b443592238c1e1892910c6430c8a20a28a8c6a122a1487e44e8624a43b1c74239810506cd27ce50b8a1913e5486e08b8140a4331c74379874ca42f221424152158916198c25052138cca1b4414080b723420c648ba8902a4231d9c2bb814d02f60e14907c14511b9483640c888d10f9482e13b91e0a3ff22748ff5209838e070c80652078fe61fec43e5205838615dc0bd5203817e0c62499c7670aee05343ca9181070d05165088932827f0514126813ea403070c7fd51ff84f2189a8fed1fd0cd2199489b51fda0ae198482c41e3a06a0b5483941df83be092c0f151fb82d2155a1e9c47107a547e601d84a1012247de45b8966a3eb19cc15351f3807612828f8c49500f2048c262509d85020a0c84e51ef87b245421cac03122b20e541f451ed80a60a9a8f5c9571253288449451e98386479e7f382d51fe523be50c88eea3cb06b40f05179a2f2261a40cc819102e19528f1c27523c3045c0a151dfa07641e416a8f76854f0a1415351dd850e0b2a8a8c28722a1476e23a8488a3b319bc3fc86c8a3af08ec099517f824645fa8eac051230600c28e9c81503de10da8e8c477104a1c9c43e51cf84f212228dac637236a1bea8e6c57f029a05f28e5c65f05314726346806d096d471e16a91c5a282470e04991c1920a22de50988b6a37f1cb43ad480580fe1352400c80510da20028dec9e7120d46ee35284d8a37300d409780e2a36f18dc8dac9e3142227128d9c8310afa1e528d0c27d007e46828d8c745235f1b3c37b51ad840a05f28d5c6d1067e1bda8d4c26903b9469e07f8217044209628d2c4a10df6468e4b489e7940e279a8cec225027203fa48cd19d123122ae4558a010f2946861a0829aa33f1f640db83e892fb25f48ceca1112c90a5e0208281067619ac14b519b83a2072c12c51998cce01142bf84a4a32f19a414d51958fb206dc2da519382fa464648488e193de23828c7c97d1422230a8c6c7ef0fea21f2073c20901cd462e395875aa3130934125837710ee0faa8c3c72d06ed1d7e40d85e68dfb031c07f46f98d2e0bdc1ed807b059918ae37e862b0df11d663ac886f0ebd46160e387e9175d45f631886aa800f001c002917ca307056c0ac8258a30324cc50889fca2ff1cdc294516988f60dd2004c009000645a28bec767070924560d5840d03b122ce4598914a2f7244c4bcc9c112f145e651089f092e328444be48a1914225c28bbc9711422275a816c6d10d9e40b28baca11123145ce4b9897ea2e306b412c50a38da21b3c851499f9156267a8b7c6870969276635688a5914a27628b6c6ad0c661e3249bc8ab126d25ce4528972a2d71f947e751698d9e1382488c911142624d28b3c4e1115e24728b2c97d1422278a8b1c4c721bd4586441874e9307284c488437188f60dc2457c8af1305243e508890ea2bf243c50889429237281c48d515d8d121ab2469c9f711a5456e0d881b5006145660d981af0061455e0d481a7006145560828134a2a71d6c336875ca2a301fc166514f89ce14a28a6c2430476203421c88392297252c5108a14890b11b4242514981be04c28a3cfaf0682425a8a2cfa120860cfc814514386823f3a8a0c27d052d44fe85c8745216d44f603b807b04b1406e2ae856d203544ee2458575093d3d2e7a5913b006a00e47c5513b9e963d5401f8f489e9700dc01e80431e95) (q (ReplayFast.packedGroup 6 0x4cfa9a0c31f22d14cfe97d933da5c61d3299dc9b311d94ce647788faa66f1c2c99ac6c50eb14cce279850ca66323dc50e532f815a04fa996c11902853ed61a08fb4a65707bc40a8438a6530b5409852c784224b1c0995327894e1342992c4a70b29175e0f785d6a647093412a81daa64306ac1f5531f80e6477298ec33d20cd475e8eb8210a6371a5c8ee5319a5ee1212308c26d0c221892915c8d511ea48aa98bc60d0c4948ae9158130a62b07dc2f4531383d217cc988c80b0bad4c3e4aa8a1aa61b041c38d813505c61d3a985c4e70bd14c26332834123421bee8de86faa60f09e4312530589d6035296dc80d22761c7418889f11252252c96d8366a60703d40a0514d901a20e48a68a1512520d9a911c26d24454c0610088270bd14bfe0b9820ea5fb12e429588770b6d4bee13092f99116121297bc8d512bd4bd608b9168a5e7082480352f183d20842977c1070a354bb64f7874ea5d7079c10852e9a5461272973d2a30f2d4b9642b8484a5c725844fd52e184ee1892474c8ef11d14b7e2b990bca5bb0ff423f52db847610e296cc1e910164b5e29d85d4a5ab17ec2a752d38e361d3a968c98711994b3e3969168a59b1cdc8b452cb8e4a0da2882d29122094b267b885731f0148c609a92310e9d4b1e46988f2a58b267c4b552c393a622a2960c80b0ba94afe4f98838a56309540f0529d85ba4102244c47509114a161398626a4fb01bc0388258a4db22b447352658cda1b22927c24713994926099874d2463235c4fd522b8476084290cc01f0161485e33392a4a42719b49415211897216da902c1070269480e81a8667208947e67a68f7f067e3daa8f9c70b237d473e06b813ea39b20dc3308838a34f01448d351cb850249b21cac4790729469624591a4a2db196c8b64375850e0dd28e3c28725610b2e14382caa3670a1c93e476984fe1da28cec47b2491465e143926492670a0c4995189850648428b7c48b23f1459e01c91c6a2ab0a1c94e5149806e481289dc8832431039e01e80e69c5319848d94a2b84be4522514c6172509289e05f9166944b11cc9274a23988e38a2510c46d242d287e13e9230894b122c2524a198682484a50bc48b23e5284e022922a94231b549014a0b849e4622503c899239d2806246916e93ef010c8cb49f584fa472a4e1c0492339270602291cc87030a0c1c0429384fa0a4a1b3c47306cd0c6e140831a863b0a0418e431985020c62272c48f09c926ee13391548963123425844b7891a12da1eac47107a90ad613f82b4856709fc15942b784fe0ada1b4c47306d10d8e239836289c3123c27043d788e20f5a1b2c47306c90a6613e8298852b09f414a429b84fa0a6a1c3c283070d0e0e1418382890711b4241448188da120223fc46d08fd128624584a092c7011489d449d891612722a0c4910a8112ce24684b2896b123425a453f892214fa2e9c6170ba5175e30b85d68a37186c28d45d18c2e174246cc96311b125864b189609283258c4a048d792c6235a123c9c3048d055e4e1815691eb270c47a498d938626324aac9c3137523564e188d480272554009490d92aa2432465c955119522fe4aa88be9277255449d48ad938222b24d8c9c11361265e4e089969193270446449a1938226824f7c9f713e9262e4fb898a925f27dc497492593ee24924e3ca0b138d22c650588b0934b282c4d249a79416269a4eaca19142d26d650c89b4929b28644a649239432248a4e4ca211391230651088c0936728844d949879442261a4a5ca21129524f6510893c93a727bc50049bf93de26fa4d7c9ef135d251e4f789469327281c4c94981940e2602462ca07118926ae50989aa9323284c4c849459426251247eca1111f9227e508889e933728444cd4869944e21a24e8ca2b10d1273e5118868939b28a443449cb944a21a24e4ca1f10d11a3e4ea868e938f274434749c593a61a3a31bc9cb0c6d24064e4863691ff271c31b48fd938a18da47cc9cf0c6d239e4e68636848f23fc12348db91fa091a46cc901048d230647c8246834b239c0d2415791b6055a458c8d902ad030646080c0802722c400948ad915a004a454c8a90025229e45380129147228c009489f913e004a21ac46f086910de2378436887311bc21c45d58c2e17522d4c6190b51147e30d851e8a3b186c28e44df891e137a271c48f09c5137624784dc8a8712442a1501b8aea406a946c2f1251949c61789270891309e4244525f850e497a93ac28924e949a624c9268a3df1a848f7521b84ea486a8fdc77f23f546662459198a34319948d051d388de474a8e4c48d2391461e23d918686e711ec1b9437988f60de2197c289065d0cce144833286630a2419844f3892e13ca1f3c47907cd0fae23c83ea87db11e41f6454f8932153a223c477088d0b3614382cc85930a1c16442cf850e0b3a19ac2890669155e24c85568aa312642a842c7850e0b1a1f2c47907c90fa623c83e8872f0a2c1cb433785120cda262c4950989155624c8554a533125494c5293882e4a4a1abc67906ad4936144924ca33f11e48cf46f9850e1be295ec60724dd4aee50c8a17106d4ae6396875ca56f050c95ac07723b923ae50588eaa5670c448144375858e0b3434d8374a5634544166869709a94abe1b8811f022e02c247dc8fb048d0b2e31c8673100a0b2a956c04509454aae91484a2922f) (ReplayFast.packedGroup 6 0x4e2435554eb8da223f29c5c65f05c24e2aa74c6d509c1539e0a694d7253e4522a6bc65b29ad539625b86330a8125de4cf8976a9c7197c9c5d38b13e953863348298a9bf470404a54dda3824502a6dc65b0fca495aa6cc61b0222091a5cfcb9f07ea2e8aa50c14d2941535e3b394c2a9ab22b448554d38d4201fc16754d180860704a5054cf8d821ff2a66c643003e0b3aa65c9031216241c4b888c913ce1384071852f0ded53063358047298153269cf820ea98f071c04a539da73a0a6a258c687096153164b684a2a9871f942bb8792a983529414d4dd59baa0fec63654bf8ee61ecaa5ec1690efe0e5aa5dc293297352a407154b79cda0fec71354b588ee11eca5154b38382495aa58cdb507e636a2a57d29f02f548b63b3814d295e0e1449c814511c627f4916817aa95f0fdc1fc94ad82f64a7c3c954ab816e0392a54c8c5120d529e14c94a5921625b425054a3818e0cbaa50c17b232227d2a4fc687293b019c25b549b808605ec8c88298a93302bc0f054978eda05542a054958536524e3c9949193a62422a47c7670f2552363b99268a91711e423d948980e60b1aa43c46f101a272249ec93d12ad5216445934584ce4d12a41c96113a15206023849d26b24502a3fc289050e0dca3bec54d0b711de63be8778a8fb203441c53cf80624a5c9e7547b80860a4aa3cc89925c151de8b4837706460af432a547590da16daa39c86f0c4d51c613b9242a8df0934294538f82224e3aa36c1ad03b551ae43688770ead51a606680c30a19519e01c82df0cd2519604a9463a3820a62a30c06500760254a2fd1f7093d517610088270bcd516e44a87fea8b3044c08a8030a89b2254a26545784e64c5e4489316a8ab28ac97bd2f70905514e0f39451901a10da90fc279243d513e3eb83ec8987130c35a84cea89b09b4312544b84ee189aa21c7c703460f5290dc4272885478e188937a8e6b09d408b921b0e6a478aa24c2df2081511e33584a2a88b1074a21c89723b550fe82182e122194d367b790c905c640ca90dc275022e486c063943f06da0a249a684092816476c436844908b20cd432680f328834564018838b07d150fe224845926c14d369a6921b018e045c224845926c20cd4321925f23c54756063828923a940463de83fb0fd93e0e7c181c3202150f61fd819b28771ef41ea54399f960d0482054379f7a0d048195129a86e44a43f49138a86f1f943f5912aa5a71a9c9695435836e16e28a1d04522864442a19c16702c60962a18d349035650be1d181dc8e6b45a41b8886f0e6a476c20c840924bd50b640585ef2471182e136860b0c414e9e090872b274d50ae27685e8a85321ac410882522a61952a13c0af083e47929d9c3330e5e4ecaa12c0f5027d508e39b81230a55508619d8eeaa60b0474982541f8992131c18353f383464fca995c3112655507626484c70619506e21c9419929a25629e0d3c10941505e36e8332924b1c74188834512422494494895d06ce08cc97c5415a3d60d9aa09c8150bad5046188834512422494494895d06ce2164242540f84ce4874445892912ae120aa06c0df1f414f6e40a93daa3af097c46a88f523ad502e08f82c306ed502602480fea80f15142da540580ca0ad29fac73727e9500e3728334a803202c41c53ffa7ba083a9fec19d048d4fee0db85b6a7f306b42db514d862245329fbd29706ed179624c84970bc94fd60918376a7b70c4490e93db08714fce3e383d2a7e345fc92692cca7df13bc0ff85e8a7db181c31053e589ce4f92924c88304be1bcc06f9248a7d723644c753e983461f1c92753e791ea083a968d2d102694f96435886f27c717a49f0c2530a514f1e436886f278d4f7e9988210a7bb23d44a953db929a24aa9ecc89d0c4d4f5e02886fca7ab4cc441b53d380a203fa9e8d33b04214f3e1909168a79b06b490853cb88de252c4608437032a0dec1f453c983d2175247fc8a511fd22be28e851b0d0e22bc27153c785720ddc12a83eaa78b0c7c966c12325994f0e07188cb12dd4f0635693bf914a259a9dec4a320694eee25c852aa773012c93e8030a76f49f405853b584a6050a9d9c6e70a514c2e40d930aa76325540f4880b048e16842ea53af91de08429d6d2512757454426b53a9835607729d3c4bd0a554e960b9820c8ba314ec2e853a3811a04d29d0c48504224e7e47a895ea73b4d64251539b820e49228f9c89923e54dd6362872b26e94e660cc8197070a24dc45441f183e207cc018539783f209629cac8cb13d94e4e4429344a7231f4443e538f8e4a146a3bcc77910f94e363928366a7171ab49c4c8a512094e1e3b388fca70b21bc1bb48af915e239a9c1c89f12060a6a9c0c1050e3a49229bfc88509094df60828132a6f7079c4068438a6f322649115377910a4dca9bac89b0eb94dce242937190724dbe4ea8958a6db061c0c08030a6d70c4421c461191221842212c89d08494da6307826d243d4d9e26d851aa6cb037c9ab536391221834970536186e20ddc3988334a60f18344489306a6bf40ec9aec66b26b7011c24e829926b324344b75357820a0c44099921d26ab24a4466535386461ba29a8d15907d54d3e41385ea884b09c421291daa69b02b48f140f181e203a4018534b84de04ea9a4c1ab07d14d1e4fe8103113d4bbe38d92eea68b121497b8132a68704540a1533f8e3a))) (q (ReplayFast.packedGroup 6 0x485ab2dc145070d59663b3814d070d595eac984a08d571a2435540e582fa00440725655829a580a548c0391521577e24895deab8b0a0cae253c18cba4f02a98c6652a6155ae01f956aa8ab099ca2a53cfa8fe4f3aa3bd24728ed50a643a9428a3970cfc8e543958ca20e52b1ec7d12c7954f632d953caa6f00fca9b478d8cc21e32b29c65d26b554b632c952caca3010425054818cd65202a50c0432941593ea1c910ca8631034a18533f91164cfa165c67f0595465ea459196ac9b15ccb1f562b8d2258aaa9cc03f2a71592e0218298ab1309f4ac455918d125642a97c6592a5d46c632c91b0a9b311cca6c564984ce4df296cc5f125b14b7613192dcac830cfcb2042bf83660afaacac1ab2b291df63e8877cac8f09849bf530b8c064c2ab19c27323c948de245923694230a045084a0788ea281a4fbc27d13ed523602696328b1b1634a465645883211aab21c24904a605020fac1f5088d590605b86d1063158fe33384a2a6c34d84197563d8ca619448ad8031098216dab1dc4eb023a149a9fdc7d927f558e6348869310f958de3de83d2ac6b031c0619168ac670bfc8fa563184da1882b17c87710ea1e046a4562d8dbe13cab15c6d70cda195203cc07904b10afe15f83eaac534d34a24c2e52891589e08887250a3d58968f58a24ac47103c21082c8ac4305348c94a9185aa53740474a8f951e2a4432a561f84c2099c1328b96ac3b1cbc32a53e58bf6139c9f28625049209342f4961b90ea14a2b0cc6f311061d32b0bc1070a5e1c6c28e56158eea1ecab09c0c706695846437887510a9583e44687fcab33225cacc560d84ee0502b05cd2f011a2f7ab04c42303b9581e13092eaac0b041c08788c301c552ce32d87e7245a52cab01c767070958064cd8540abff167ca4b55fd8452031c1a693d2abf710440ee55f98ee6155aabfc6a5099d464e0219193053154de1a0957e8a8717342a19536a55305343b392a929ad57de4bc890aabeb1a9426b54d185c6197ca68800d29f953b6a768298abe708a49e95525829e1584a9255f18ad61e4aaf7c4a70b3157b68b482cea923524414c55eb808605ea952c047254953ce17194f2abd30bd492f55e7818e0ccaaf2c8bf12f5578eab484ceabc3275c35455df82aa1db4aa655dda77e492a3c6c8310f19459e0329166abb725bc46594f8abb305541c355d78a2e571aae4d5c912cd575628b89e312e255daa75d4eb1205574e69080df183d4fae36e83348a374fac28d55c5891e572c0aa95c4aba31b7438955cf8cbe00fc14d55cd85c227d2ae5c5cd2aad572645286a8aa6b127ca9a896e939728244e555c780da1a3425a55c5933e22a2ae1c8a72b832604abb55bf8ece1e52adec663093956ee455896aab7305340bd55b78c96155a8d2c663234956d606986e709e556ce00f80fe821f042c087889eab634dbc41a55af85aa5182ad6c17b253f4a7c3ca55ab87d20fac1c682c185821952ad4c66724d555b64b1956d12dd4e36088938cab4f02bc6bf55a59356259aa0ac1110e4a5052ad1c88b0e36099c29792ed090556864458480a5db4bb44ae559fa6de20daaced4dd01314e6e4b788bf273653faabac15f0aa154d6472817ca3f712648fd539b92ce22944b788bf12ca228434395352aea019c35580930e36098c9cd559b8cce27f4501814512da001c2515373910a202c9b9553f8d9e198ca9f559984e210a48ed55979126200aacac41307d5483e0a6876702f6483c1c35593a77e1aaaac8c65d2b1f1fac16d86acab1b225497054c38cb6530aac5c06d056555c634b9570ab130d044fb45438c6a150aa65c0b90d9e532a463c8e1118d561e21d924cab0b268449c55838fca170aac0c3330c864772abfc6592a5e55f69c49140aaf70d6c2268336aaf302e40715577817255caabac68700ce12d2ab9c6cf09c1549e3439526aae30f64166556f8d0e1ab2ab6c8e502f555ae91791a0a86b1f64a1a5569898a01d426c5567a58a128aab2c5d924d1511e0239446aac719a43b382992ac30e14aafc145120555769bf955b9182255a37dc6fb05314e8613093a0aaaf0554aab55598cd6011c14d539d8cd6011c9ce55578eda150aaaad4d91399554e0e18094aaa319ac02384a0aa9f2584507554d870e552e49d88f8aa93222424155478c76551632587b2a727099c9c955438c660e12a62c385298a24e2aa0c6d10ded54fe25191a30ded519603282d528c9529e02394a698d30fd42008c68aa7b1f9c3c9553b872e1d843c9553986824502a9bc0b90b9a138aa9ac68700ce1aac049852f096954ce4f0890d052954c614a91bda37a1bdaa93c0672a4d54be343952d8e8a1aaaa95c0932a53495435555278a2e12d2a92c1c502f5548e27c84d2aa431a1c355551f8a2e1b54461897109c145ce8b984e0aa3b288c787551ba38251eaa8cc77324b1545e438824f0c4d54560e39466aa2700ec25191f701255296a529140aa2325e4473550f917e025248cc919094123fe3b388feaa1b0fec2008da2a99b0054153433188ee11e423d8331299a0cbaa85c8bd29fd54261f88e34909b19d442687b2aa0f25ac3b3950593a61e4aa81c5d90a9d54062bf92a0a9ff019c04a54fd8086070416f9464a9f71dcc0af858d24b153e605b80e2a9ef11dc23d94f58dce034c19b54f3807227d2a78d4911c5153be47f86aca9db) (q (ReplayFast.packedGroup 6 0x41fabedcf7d05c23d7abecc56b0afe4352bebc2e305ae3d9abeac7650f295f4e7bf8f5f067a3daabe8cf671ebe0b4c7b757cfa1f60cf484857cd85c65a92be5d0d9273a4102548c06515215f2621683992da531f61fa8c7caf8f0db4ba957c590de21dcbce56a580725a92be1d15703c13e262ae85731f115a3650b803b2d195f06022857f242d5efe033806520e95de63bf9778a97702dc19d94baaf7b010c7ac57bb8cca0a62428c85107815ee633191fcaf6f40ec1a08fc4af6b410484a833d22195ece845833d2069423681b833d21191ce63708738a96352c462e57b192964caa976c88b25da4beabd7c92927195eb60f393a0af570a1414f8030af1b0fec70f5679a96259e46334b1f963e5e32497c951125e4e3261ad4330aa12c7e2008c3495032a0458f47af8f5e1652bd4c88b09055cf67e587e71f9d2a0654084012e79558e0a69562af4f222c3a657a58f8e24fc1eb57a382ba064a9d2c25d27495e8601f94e2af3f222c3a5579d8f4e1ffabcdc88b0e965e6697192f8af2f5d943c0579590ba10e2b5ec0eb2d7956ae20597152b550b062059715036e5adcb7e82c0a9530ceca5444d5892a124c26a5793892a124c268579181ee1432b71c80d03ce5b8abc7c80b03d217cc2ea56e3adc620e2bc6cd0307e630fabc5c0f72c195e261328261187d2c7e58f8a96aec3094412a80d522ad21ee43d86e1066e5d840658258af0f0e348cf57858e165d7a007c00f096d5e0e03682b4a5ff17d497f5743ae864deabc0d27f0ca94c562ff9314aeff0a74183577d84ca09745dc577b880231babaec0af2eb95de60b48554aeef05b41e056c9889a5b22b59d6b30c4d529633594a4973f5ddc5cf840107f62fe2bbbcc0f175e0fcc5fd4c8b9016203464557758c0e1422bb9c2490c495376a6e8094aee318042ab8598aedf057c2ca576d80fe135abb5c24b07d55da63689530abb31d9caec4c35986e0fd461a4a81ae7a0fd45404b1f96a20fcc58f576787d20bd41f65761819e5d82bb2c15f03255d8e34c84c4ad17046429354b78cc65a2a8e2c0392389320e64183f5192d38ee71d94b6a38700e48e18292acd7198cb3542bf857e5102bb0c6e1066d5bd6a8696f4ae3b092cb8e575f85120a141ad575d853a107c186575b81ee04fabacc6632ccd5d3e43d887510de5d3ababc0c501860962baac05501fd5d4e3708332aea3033c12c574fa4ba0b3ab99d1572e6600c2ba6c3a1088d5d2e0db970307d95d260138192a76b09249da574785120a2c5a1969116455d16b8a8b14ad9f1a94b67572384965c8aba1d14b28f95d0612583e8ace31064b38573f80a61bf2b9eca8707f62c5ab9dc50509b15ce61c69724ae6f26344af5721815e5c82b9ac5050eb15cce0c181d8ae630a1c1428302adf71034b7d572f83ca111ab96c6450c961ce2b95c24b0c495ca62fd85e6ae4f092c2da572587d20f9c0d991dcae4709540a056e58bea5b92b90c41f2e3f06340ef571d84aa050aaefc2832bbd5c6e253859aae33024c45e8938ae2f1b5c3895715850e0a2c1f35713942a20dab88c61925b2202c4da89ceae1f1a44364561d8e66587280ec86f2d85406680e855d2031486e210879d28b509e613c921aae1b02b4905570788165c1ab85c41909115c1e15c9706ae1301440c95707871a0f9ab82c50109b1543624c84950b6152c6a8694b0ae070a2c24c877f0ca95c0615c8a0aadff1b1c4014a7d94f629f432a4af195de2bc432a56fd871a0fa2b7dc38d26915be643788770f3a103c3ff56f78552510ab7ad15b0b6d5bce1399242ade307dc11756ef901a5bb63c58836add719dc26c56c18b6e5b042d856e981960ccab73c80b03d25b9641b96e3a662083ab70d1e303ce253447d56df85520c1295bd31f256d5b760b98212adb7252c8f148e991d20722b6cc8d512a55b5e13c9242adab0e248cf56d3836e0fb2b68c86f10ee1ff2b67c083060d5b3615c8304ad971124b64c39707814c0e03a852684d709ac98156c78bf6187ab62c2490bcd38ee20083f31c755b0e303861ead8306c42aa56bf8572102c1825637833658da451c093116e228aa31c5fd0bd1023ea31808eace71a1ca71552180ce59cca9056bd81e64562acec0392b3912b63d884acad7720b44e456b9840207e42aa558b93ae243cac556b7836e0faab5ac0470531529602394a4ab171a34ac556b3849616dab58c24b0c4d5abe0c493d2ad5b098451056ab936a2562a54c03f29f252a48a056a983d24f7ca0056a780720194b52d4630125085621d83c08427084c1188214ad4714bc69656a1829a4522b4fc57f27395a7694c91f106e15a6e74e8e5907ea38cab4cc403192d5a5e03d82ccad2b314c6b183f31a9d12b62568680ad070314b41569398a636342df8d80ad230804223568f80fe4772b46d1f701315a2e0329666927b2224132893cad1322d404956878f7a066c927568580e601c41f655b3802a56cab41c21b01fd5a0640589c8acff00ec8d247e38fc62722b3ec5bf239124f6a1e893d090559ee6e284011b5d59e61fa8c5a9ec700dc7b154c58ece0534a6256778c0e487ab3ac6150b3559ce92a8092ace309d48ed566f808259b634493c0acd7019cb335669804e03faacac2b92b29599e01d80932ccb47dc50b5663822e0dc2b30c36d0e71571605c95c4acbf01142bf965d8ece) (ReplayFast.packedGroup 6 0xade30b98a2852f036cc45831b008e55444b7890d12d626fc4e988e5121e020c32b88670c2e08f411b8245052e04c446888cd119e245c49f892911de137c1b38eb10de6529c76c857f304617dc3ca82110c661d9c0be80052c6e003420182b705d53ac6aa8896f121a27dc76c44df867a556214bd5891db1036ec4280830cae219c30d8617046e091442d8ef3008e3bd4c459551063625944b7897111ca24344508f090cda3d1479b82971dce27dc19c874b13f223540988a2b01b60cec4e084df1e163c9cac38f40852f3ac4320863f0c36185c025815f006202cc26f8f410192034406980cd1da63c2c8cd829705a202c279bc61b0c32017c03a84b31e713c26779955112ca22844b7890d11ca25c4041861b0c323c247728f3f00be01d42598f369e7f012caa8896b135e18642b985c5037602c4792c2d1294d3c26433861b0c2e08dc122885b13ee0ce43a589f911aa04c4515833b01b6270478484df1e4a10ec9268f3e9deb159cc534ef39dea3d1c33c8ef2b10b15cc09386573109629e25192c50a7f185c30c87650a7d3bd633686731de9621630d8533310a1272c52c0c90061628630b86190ace1d94c5084a4b14720c42fb58a1a58a14fac4fc99b1351137630d86170d9e1372258c61b0c3212c2c4ec2e12c95626e05c84deb133057c0185781892612a4bc058979132187ac45c61b2aa26214299431b8c36622a05dd17501760c6c0f5889eb12b1db41c258938ac64e72c48c6cf09c5623e23c87cf10f95256a378620a80709cc31053ff90de14aa44dd13d059d047e44d872d023e1d728c3c44328050dce334949483e7079c9ff937a823f1cb444d875b0dfe487c396889b0eb6214c24484750832112408f85fb03e5047e244872d081211642249187066a0dcc8b4811f0599461e00f811b059a461ac46c77b0eee21f2c45d551310a14c2c44c6970599452e8a58438b10f14dcc42c99312d1620e3b8876f10f9620612f80df0421207640e8446a5970444965587f841e23bc4ac847eb0fb1f2c3e48654b0f7217c41a58798d8e108414e830c8e9b1c6c297874ca5ef099c97b587784ce041c445871b0a5e48c2304c6090c3d61d63e687fcb0e712e4908987184aa14aac37c6c12b2d463eabc918f2aed61b6133808d25ef4bdc09a560f8f9e565240dc72b103322643ae48178d6a61b23d2c81b102e21ccb0787a50f465b0425f8818b0db1af440c586b8972508a04cc7cd0b6d025e04c8001012d610644a861eb07b60f4c2082e105b64082c34c6db09e54db634e887ca44304bc7e741f3a44258e20c3c187030211ec94b825903e64db2c33d47f00624a5c0398376b0cb099cc0255f98b3657e42cb586384ce12120ecc1ab03b161860218299232346440ba531984ce4c6409855458cea5514389585f892e124c326863f0e261422c2ec7730a9d616e30796308af715ec86b910b0afe4012c2cc6390c861c4ac2bc52f290960f6864983d2065615686b90ff0ad24012c29c25f01be5aa2c28c6d90e25613e2119320b09b21d4435875ab09709cc99ec8950c4d05fe445933d090105e636188930eb900160bf800502f1612633686430db2481c36454d5a9aa0a4a979d2f31f95611e1b69826b08b0cec84a58438cc65942b30c6e12cc141863359060afbb08acbee57b98dd65ee2bbec2632ef9518e40d9462adfb1f4cb7e57078fa65c1ab1bc3fb2c6d188e1398622ac9b00ecb2655398cca54e2b7dc89528955ade3e996faad1f1f64b5b56058d425a3a3bec1b10ef94ec630b93b0816b02d4b02451b8c36146aaa6c2832a994e660cd9398b08341fc1699040b07f213c1e0583d85ae41c2c1dc3fd07fe32aa9acd0cb217a3ef4819866330764d648d0502b868240aac1dc4a12aa201047d25839a3461272aedc0412bb61282c1bc7e90fd6443a8a3c04d303d45168a2980d228e0cec7e650a785ae420282ed31d21013f8e7d390a71fc60cec82e57dfafbe60d62b98575201560ce6d282ab1b3160c6804910d21724aa4888582f85d660b648b895aae975d2c8ca582b839e0962c14d03b273a434a85ad107221642d49549004b04f01ccbf7582584a2179aa53c66b294d608e33380450afe4b9ab2ec0412cb960867e582d71f59607e33c82a68af715ec80585791ff515ee2be857b21b9607681d90f905ae41e27dacfb51fb5429e7d390a6b0370e641f6581987ea3532c0bc11702751a6e34d82c8b00f601cbd457a7af4e5ea2b30c69b2cc140be7b790c905ba41c27dad02b067e3e927d3cfa7067a3ed27d3cfa7067e40bac0ac65f3027019cb5258119a5634dc1fa8d28b01f34ac62184011a6d427e339970e9fb7413c7ed833b213d60368a2833d228d602e88698099efe0b8c821556b829a55aac03d2e32f3d601697c97a7a5c65e9aa74c0bf29d1600e7d08fe7041240fa973d2e7094149b6036926cb003199c83157ff87fe0fe46d157fd85be3d9abfdc33d210d5fe60a7856924d55fde9ce8f70a38300e404891c105355fd63349110afe7197c89c50618cc6197483057f18cbe19943359132afdf1a6c8ee57eda22215fc80457eb808e5972bf4c2d729c5480e90186690cd64372bf3c5ad0bd55a9e16a96a6afcb1d147bf57e390de512abf0c33d1fe95f7e86e85771ff55f7602885872ec95f5e94e8f7d2fae3d7a94ed7dd253a4082beec2e305aa)))) (q (q (ReplayFast.packedGroup 6 0x3b66b6380da8a7f036c791861b0c323b6476e878b0a7e187c31385fd049a453c741453f9e463b743c580db0c361864448853e9dbb47fc06d80c11e46219c30d823d046e216c30c8edb1ce6392c2fc86092806187cb188e83193e226468a84011cfe120c4af979b11ea129c418820f02da166a76dd3e501b53b6606d886f2d8d3b561d797de9da715dc7724ed189724f3443b85249d9f07ec0184eb389da1952278c54b0a92176432a84f1006201642b78eb29d6f15cc2b7855f1e5e17647964eb58846077a4e2c88d08461ffa291c2530a4617aa4c9c5b30b62095443b852a81b7185c30c8ebf01b63a9c4c98ea5112a3ada4c9c6190c2e3afc06d8ea71d6a3c8c3c58e8f0c0e4c9206dcebf1d6a3c8c4c98559138a3b0425c80da9d834cf43e6972693273b044c94ecba6e2120a4c9ceb50b6a092c99e86210b623afc79186070972264a760c61b0c2e21b443b861f0c4e093476085291d93181c73a4ec19d6a21b4313824b0b66125430f87d50f9a1f4475f80871e46181c30b899316d6208a75ac6170c323ad47608ebf1d4d3b068ff86190c2e3ad472f80c11e46219c11b8eb711323a8c76088312f353b0630c8eb50c2e3c8c75b88951d4a1e2c74786071e353ade8ff86190c2e397c9118d251d6e23bc4ac96469d6f185c30c9285195e08f411b92ff2d863a3a75ad1ff1e46186c30b823d046e3ad425c85ab1c9a3adc73a8ebf13264cf444a984b28b609b430f8ca107de345c2f6817330fd3afe4488ebd8c1a187a75bcf231d6a12e430d86171d6e3a24304c8910c113ade30d8f2301823ad425c861727da09cc650860b1a2e47fc7268867047a08dc30396c3094e225444c859b1d0e3a140b684012a925e6c4af883127cd3ad64e293ed049616dc43696c2938b186c30b89c50496093413985b7013221dc2958e751d0e170465049c5a67a189c436886f112216dcc388992937f186c30b86190496093493f8e7d135b12ec399852a932b012cbb249938c36185c06d8e74904713a432a45b984aa16e240fd4cb234117de100934e8a7f4f9474144df9122137a06dc61b0c2e036a26fc5fd2ee6518a26ec81f10461952259c1190a5512c600d802d03250ade00b9748848b1a4c3e8865481b73a1c3c58e8881833c8c06080db0e8a186c12284dd056e12cc26f84b1132625d226fcf2909ea3cc215bc7450c3614c44ca89bf0ade0ada259c65b09be3cd2122cf230182036c3a2861b0c32091429f85f709661f942b785311d6e170a29fc6191e5a1f942af853f0b8517de12280c10e8a137479185f70abe13d479d45f79e4603043a2861b0bee26b44c9c9930a6112ce7a1855f1d69091679180c101b61d1432d861b0fca137429889951322265c4d789e513be17dc35486b10ade18c434482d10dee0ce412284c9244e12cc75e89c51de112ce791865b01821d1430d8531132227943f2899713be1aa431886f706721ac416880db09ba26544d78689048a489c28184f51dde12cc76542458bee15dc2b785591e563cbc76f8efb048a17640af9151075e5e1c2a840db8cb6036a75cc05301fd14ce059820501fd03060608f230cb6036c78a40c19e42141428084f71e46186c75c856f1da23cf4060897f12e6264425885331e6a04bc2648ebc9d733c8c30d85f7135226b44508971132612c42998ec9018204bc79884c91d713aee30d861930823a0275bc99313593ad67a185f70a7f627c29f4eb38aee3b8a758c6db0ca9271e448861e938b1d1430d853113322434a7944dd8c3613742988941932225fa458c89330e91bbe4d789dc8d1f00840c945f78c32560a26fc68709621f9445095e08967186c3a284b30a61021e25480868967266418dc90d2341091630c87e50b8615642bb855f1dbe5594796415789721342043cf151e46055c0434241867255620abc65701b718642b987e5093a56942e140c18c36185cc4d40879e4618f406d8f1f0cda19cc758896512de0c6c4b8890d010e3afc75b84dd008e628475c8ebb0bb213f44688eb32b123ad2043c967132225944b8861b1e4213742998531025e021c76084fd1ddd021e0608087294d03064b589af0c3203042bf94a7011a1712060c61912ca228430d84b3024e25c426e865700763bd44b7890d117e18f445889c728ce025416882d501821d9c26f8ed52ab20ce42fb8ed90192031c78240c1929e1864450861b0966243413e81450916195c433886510c208f412080c12ab20cf4377843911fa3b4c347894107a9030630c88a10c3612cc486897109ba195c77a848b2ab209f44338865047a0904122833d0dde030447e889f02ae2712458c1271162271e04694a691631864450861b096609f44b884dd0cae00ec77a890d117e122c31e886710ca08f41209467012a0b4416a89c72ab20ce437788fd0ece22c400980b31daa3b642fbcecf0bee3b2a76acee11dba3b6c8f78ed49db308ac9e944df92de243426f4ed38ece0e0a758c657142e3afc75b804724290c6e2b9896b137e3c8415b8f1a81b73c8c06d8f1e852f01d426740db81b618f432b861b0c320c6c02f80750ae612744b2896b114225c44cd89bf0966137429f82b71e663cc479a85f7052d23462c392688637195c18d89650ae6127218dd8850cae0a5c025831b037615cc24e896b135e18642e245f78b0e559218dc6bf01610a5e33982971dd9) (q (ReplayFast.packedGroup 6 0x17ccb54534f86765302992c5d90b194bf60a2827f0ece053447e889f0562580a968c95f131a14bc38d810726ce041c297895f12ba23544f781330e9a035c375850e8eaf223c3848756a4db045c135513991321c2c3ad512f822e583444c94790a0e1d6a850c52f3009406608b978a8eaf1b143ab4fe58eca053ca564397887a0e5a7a3d64509113d1671d8cba9e87012cc4c4f4188e2066c46c4f3f8ae215bc8054f3d8f121bc44194f3b910a07a42f993a09e73041cc2b4f37820e4b44b0b4f358fa60e341f64f33a5f6079ca0d4f3190ba10da797c7bb2d013cb62f6921e9e5761649324f29815a5d6a793c33f21413c8e1978f2181965d4278fc2d305aa3dba78dd7fd20e13c563d388009e171f3c4014f0984be4d9240fc665103d3c160aa98949df70554aaf98949deb197c14a4ef38a1661a42894ef1af62255a73ece7d29613bbe37993729dcf198c32e866722713b9632e98009dc715742b98fe49dc30ffcb4c4ecf99760ff4736481f807e0d0440f4ec99d9216ec2e08cb49d933a542df8cac9d77190c31d86c89d67191c31f86c89d4f192432086c89d4746548a84e89a7f65814b474e8788f62264396887c9d0b1f3c1f44e8387160f92740c0af03bd39fe33291bd2a7139f623e96789c5b40642ba8561225d27163d389c49a330fc468bc2ab20e1328624e92a32a7928a634483c505b61ab44eb890f028a0ad40068384918f015c8fa434b8696607a430c281016e227a42dc8c702f5211e13f926c8ebf4f0c50b45b98cd25244bea417f910a1bccc3d817e8a4717bc514423d8be24f22060c3a5233d021e04385b9018217ec759867b0c42187c12488951d4608de3b985890f65030604385b90cf60304430861b0c2e08f411b885b0c3239f4291858f1cea1e0c306860f1d12345c42389930c4e4cf4650886d0f661dcc91a45b9a3fe0304043878310c2186c30b823d046e216c30c875f1cfa393429185ed0c1a3a244238627267a21b474385b91cea183c68b89932dca3b7c6508d1582da0fbc61cc1ad24f116e62f691ff1c9a1e0c2c29195246a16e476f484784e632841368d1713263b22291c61b0182185c8ff8e4d010e1e0c430823710b6500c30f8ca1112a22644488e871d0a3a2420085228ebf021c3af863f0c8219d433788471872092412582730bf6187c751886d10d617a4716854b0b6e144c26c84c11c49211e4238c398bf61882423c0c10c3617fc30c8d15049209cc61c88471d823a8c68c85f90b82344a423c6190bfe030430d8d150a9617ec043875f0cde133c26c80750cea190431f861f10d617a471285128ebf17fc06080870c3618643af8645108e092c1398e7f24fe345273fd27f1c5b3acc8ff80c1010e1e0c430861b047a08dc42d86191c963a0c64f89931ce617e430f8ebb113210042918e7e8ebf17fc75991ff0182021c430861b047a08dc42d86190ebe1dc43b98ea71c96345471685f92d8a18822ffc5ff2c6138b67418e730f0617d44c98c9f30963a04b5b8edf07ea38b2753c0870ede1dcc3b885b504a25ca23afceb30182021c3c188610c3608f411b885b0c32211c139826d0ebe3a9c5ad8b65155a2a242a2899316b13a9e30c885b046e08f430d8861010e03043af8499108e092475984dd0caa3a9c2fc942a9d6722442fe861e9d4f021c3d98ea5912a5b1a3afc84704da09cc12487830ebe3a8c2fc87b31d8239cc7418c9f13263452751c5e710d6187a3afc5fd0ebd211e3138621267a211c2fc87b29c6f567cb2341ff83fe3b3a712c0493149349613481da96fb3b6c41a4823a7be20da060d3e50181148e75295b12a9103060608e37104622742918ed91a4a26fe30394028a4703044488e370fba148c04387b3010e19bc33d80c1113a208c71b86170c323b6472f8d2507fe569c26c48239c6e186406088990c2e3894751889d1cbe3a9404388230cea3c82411c6190c2e2df45bf80c1112238dc3ee852310de021c3d993ed0c0e26fc41194949d4b021c3c18865046e216c3a28eb29c6f030471286170c3222547524e259db20302657c607190309dc31045b98b7210041fa8c808b7332541fd8e248a47030444e8891112a148c043877510da1e0c4308617046e216c30c85b91d4e397c7528caf280617b476f83ef07ea4d2471b4edf906e4dbcaa44caf8c32185c7528caf0c32185c04385c10f423a3a2dcc0c1010e1dcc437886d097216e2291c0870ee60304437886b09ce148a76dd36f0909148e29285230a5116e62dc852a9da7139c9f14ebda8f6010c0a6922e8183187c3038ebd0182185c30c93e51d1d3af6313824b049a4bf2060cebd0181349630b86191cbe100465740c1a446030469293e5010e03043c188610c2e08f411b885b0c323a9c9428993195d349630b861927ca3492060c0c11d6f09343134eb38906553c3f64eb18c82194c3d949938bea4f5497f453f8cde1eca060c08701824eec29f87730972264a29fc8770ab212e4b6044f1892e208a06dc4970cea3ac2060d14f10ea030412884e72fce149a060c8772421021e06d96c70a7e036c06080871e46186c436886b2a1a3b6c76e8edf280658c43108249049617a42f3927f0b6e15242608eb31d6e13c426384b11da53ace5ac8eb29dbf17ec06d4edd8bf2501c12586209db321bc43698728a7f036c30d86190a7e3b6444a93e51d01) (ReplayFast.packedGroup 6 0x4e82557c1c524d52aae023866b2ace572a54ec66b2d692a1e8c0879294b71f3c1f34983878a260c7824a4d921e14b24c1c935130614b24bec5172ca225f4abb44e5802626142724a4784fa00fc05c938294370bcc166483b8cc6285a2fbd66501291796439886b0ffd178e446979c8a5b1a34bc1441381ae047e375980c804b047c012936316a9047e0128b550056124c00e84970826047c29698b501fd14b6012861116a9104e0128b550c1a628a08fc0250c1a2d52012c025155620ac24984970c1e617c28540259436047c57d84730926125c2968b513162220441d85f7149a27244e78a15129a478c571802504be296c07b97910a161bac2f68838804b17dc2968b511102286c41d811f15f611ccc588a4d139e2534a29837b13a2079c2f28497093223640ca8a47168206740d18a87162e2a745a285fb0bc621cc9a483ed0826009254ec11f15f611cc2968b513162220450d883b149a27442fb81e70bca23645238b41139a17cc9d84a4d8c2e186c5a293e5167117de526825d150e17dcc578b408bef293412d852d16a2220441d811f15f611ccc588499092e2c942fb8b452e224fb459e4a4d9436126424b8b250bee2d140f4852d16a22204c58811f15f611cc41d861713a2179446c8a4716820674b888a87137e2cf2523c1951e8d286e24b8499101a62a241dc11f15f6125424b87150e4a149459c45e5823e2bec24a8497020a044452d968b167114b62968b49315a2d0450d8b3d0bca2d1441d96fb14b5179644a85fb2ee6179250dc607316d20ee2f9880b03d2097cbec92d88a5b047c57d84730926125424b84990a5a612c59c8a870c36044412e96fb14b65e4c2f685fb1076181c5a2850d167a07a406b8173041a23b44d988c125b2066cabf452d892a125cc53411f823e4064523811f14361cd42358a47023e286c39a8b55149a2d24441852d16721c6c30d8aab0c7e19342498497093217dc5a2880b0be6113457187130de6500450a850d01ae5aa411a825d13922a1cc58984b16a1293608f872d225d291e9b1811e943749b408fca1b3176293408f44d581fe451208fc11f08ba291c29692950376116c5578ac31576220cb85926709aa2a729d1c26327454a5622d8a772463106c2444a73910e29ca26ac263011a14bc083813511aa27e438d874f0d4a1352539c1070a5e1c6c353923087bb0f741664a4d9436293422c8a72882309c420881ab30f60fa27a3c495093216ca539c11f040a00ac00e80ff0c7e19343898493092e1432526c45d1435291e08f8459149a183c5234a4d94e600ac00e820501fe293431f864d10561c4c224802b0c9a3d1c19a9295228929ce22e8a72b177286c22d98bab17b124c24c818f0b2d62ee50d802b003a628cc5cc45901fd62de24984990f561652c5ac7110a1162ce45a8094afb3124c24c89bd136623dc50a820f2fb248e2c58c49509321ef43dd957f962e50d45a04a1baafe296c44c9793237e20ee3068b550bf62d144059379155607a43038b3d0bda00bc249801d0dd61c2c2838ae330a6037cc40888111da23d45a889b31436612c2ea883b032615ac2b38f96af274de40158493003a125c284850b0e1603faabfd7932afd62be24a8499315706b42d9579381065e4aabfcb492afe220c75f8b54aaff14b459c8b490e36296c297810709261254c55813511aa27e4abf874eb15b1f34a8658ab84be616c555452d8e6e14b2c54cb25101617dc5a2452d892a125c091852cb14f1cac292585fa6f203f4c2f58a587123a12c51c493092e142ab89c80b25b222043c589b32e2522c636088b0b14345449fa56f184d25bc2c4fd37b28325ab2c4dc5fb280558260d69608b1331ea44005895b11a1552c19c459054d20a6c198d2e8bb7176c414588b8cea1ff2c42c6d70db221f2ba5c4bf0fb25d2ac3fc70f0e0a19529cbc36b272e4faaa18c40d286209c4c3dc86d23b561c692386550dba45a2ac1d8712b0613ec2cb5873911a200ac38c4fb0b3561a63d486809d4745fc75158578aea4e72c27d3f11d4560160b49194b003188430f97fd849a21bc8b457f181de0d6abf3c895244541862ba935ca0af21dc43788028f475fc483090570cb241523ccc7990f461952bd8c18303b95e2e27484c4830f09a40c381dcaf0f151c2cc5771a22e157c88d5593893a1a24ac957518d3a1f34262574980160c62b94c3bf10015c9e309859aada70d3ca0b56c1ab0a0e1ab4cc6672a014676325919cad0301142505679809a0a74058454d892a12fc0d8854cabc30bc4153454d8b6a153432a55a78082563e32e86892cad5626bb8859aab0f41343f29050ab071dcc06d556597960fd45e3555f8692579aaa7c045029a15d40e2956c992347fc648550b90da21dc3ae43518dba0d4438954c7ac0a4544966919f253152c69148004a86309c4a1854ada2a20de2a4cd6fb309602c2a4ac72b2ec5524687e857321a551e60d687cd0b69519e36e83512c2527ce4f9874aa85706acb4b4a298ece28a2955d2ab0009506e3ec96d2a7cf44447e7833f21313c9e8958f271fb94f8e4128446a33b0c8c8ce53df8d12563a9eac1c729fd4f3603293cc9d473a8c94c53cd85b2531a33ec67d054d4f26166925100ee45a29e1d50b12154eee083861b12b6257c47588d5048e07241038130a6e309cc0d5841329314d9e3e7984ea6cb))) (q (ReplayFast.packedGroup 6 0x12144ac89d512be255451b937316721bac2eb844f15ed175e588880b146e1f140f785d72582136c2af850f0c2a2c0251bc00323fe2be45518b1108d62da458385f3123a28dc3759372946f000c56d87c5050a0a248a247c5923a000c8ff8a3714fe1f145b4846a94ff000c00d8029146e4d8c07f4a3788ce03d4527891d1622247c3e24a1d8386528248fc91d00062b6c8ff8af926f24f945848afd0de6009248ed1ff15f20984c2d8aa28f8b2c4458391ff15f2035c0018adb0f8a1bcc58493791e762a8a3e2d1ff15f2221406b9365154608949b985ef27da2c023c4d6f30161000e00184651621000e2268af7000622648ff8af9110a1c2c2318aa32ebe035cbd686d38bda187a249c6eb2ebd0ac62538512816b20349bb400388ca2c448ff8af908c62a8c1308a1d144225744f789571296257c47a895b1412124c584888b067228dc13d8287089a2bdc0f3945326f602d41d782b114fe107c2068423158e3a9c57a8b0d0d4e0df41bf87bd0fda1e2c3c486d300061c641578efd290d000e47388f911c6247c18c8003016e05ec10546d38da61bb43a542b185160a1c1588af52836103c58285bf16190ac68ff8af904c228844ab894b26f6514c40681e712b227544af88f512b624fc4458a3704f60df41bf819b1c6e05c480a82111072473405b9641239624743e288ad05620f5280ad1ff15f2222c2f685f304122c1c9f28afd0c361c6c79c9487149e1ef4ac68b0c9c6f47fc57c82611442257c47a81e725fe2c0494585ed2e3502d68ff8af904c228844ab894b28a6079c4af88f512b623ac445846d146e0a2c142827b050e0f040b6928b041617cc2fa8b0716024f9480a8afd14fe186c38d94870f6a0f9c57a837d03360f340e48247204a00e405a4a1da3fe2be4145828707de38dc53f840107e628745864e3787de47fc57c828b050e31ec57a83f530962c32249c49308c62a8a50eca5b15e9124e2328b110f0647fc57c8493160e287480c4493a3fe2be4584846516221e0c4458b6915ee20342498e36943b2874850c9612c8d124e5b48af7101a47fc57c8261111611b42fa8b0127ca1eac57e8b0d0c361c6c2498af50f7a0fd44e489571441124e8ff8af908da0a2c143941b160a1eec4e489572d5a124c1f78c7b14fd40662f98b38906b220c37988349e633cc41e9501585160a140c683c091d30974474928896d308045b4491191124bda1c1c0650072405448182990c5a18a41c18911280940564878145056a18cc1c150138cd65a9a78fc69705f2497a759c7672b361e4a5cac0450cce48b25c7c56120792e2e344865f05ae1ab25c0c66b0cba41025bfcf3f20092dee16b94a096ef27dc0219190943f43d487e9001143e40ea351c7cb0d451206442959f0901211e346884696db15bc2b6855b22612da61458289104e111a5b1c26104be295a5a4d61f08fd2d1644994ce95c7257423f4ac3869a461a55ac6c706152ace06f8a9786223eba54acf1f1e352a364b894e8951726ec9aa8a24928b25144824a81853a0c0a53bc7cf14d72254b7f4a4388da07a4aae47af8f9e0faa328c10526726202326c03b0bed191e88590ff0ace435a118c231229500ae30d802a8c7f1004311c2652f51165e8bb956e893322443114497a11240cc19e90ca892b4224819833b1f79124e20096ac805f05b4107402b8e4a555200ec02b0932007424a85b3049654344368624803b00740159402804b1c6c850401d8056194431f864d0c8e0094547801d289a62f45c085c116d100760158493093200742ca83bd0b2d00760128ab50c9a191c31f8651151e00ac0178493003a12645b4819302e6406c80a855b20250096015984115c600ac2498499004a125c54b85bb0f5e2a3224bc02b092612643d78ac2804b00ac90f8025092a125c52185bf04ca2b0c5ca8ab3150222145c78a6b090a5b0c968886f0a4a2d8a521c02b243e009424a8497152e29dc2dd888904c22a345598a81152a290c24296c325a221bc2928a8a95c700ac57198bd15862a342dd8a96958716f45614ae38056513255fc6c306112aceb7990189503124c24a84cf09a202b4759402b8056612c5a4402b80562b8c5a280d70bda183c5408abf0bf647fc3068607171600945ca8b7703d209849e892d8950300ac5718b4501ae16ec2fd91ff0c1a181c0128ab316f63cec5b6402b8c1e62b4c578495093250d45bf8a812a1a21dc4368b450056124c00e8507099e13443ad8eb305a20bfc056830101fe0ce45c2d033294a42f25bfcb4500560074c5c84952a1a21dc43698ad168a124c2839671099e1d6c7594ae395c618345a280d70c1e2e1455a85fb1e762dfa892d7710ae6157489253b184a207729c1c5c92b4a127a94ac57321a949b62158e80a4cf068c460512f866645127a3c88b0e9d2d165a28f4724ce2d2489752678b7616fc3038a8ca033124c24a9018a25f2a5c2de860716ed4066a3884d1099e1b149334b45968a181c5b486510c7e19343238f47151e17045c08b49adf62d227a3d6f30926191c24a84970a1a612c26884cf015e499255fc60f157d2d564ab97a896a35324c314b498926125426884cf0d8e499a5a2d50d10da125424c96b10b652d0616a8f6c967b09840f4820e9673202c4428836964b0b4c9ae4b1785be4d7257dd41928a52b8e8ff8024958716fc5bb4abb81be) (q (ReplayFast.packedGroup 6 0x4149a29649110a23345c8892908ae4e341888b2ca6af000c9be935711aa2cc44fc913ab0fb000c52b8b4327b62c8ac3dd15703b561c6336871280f301f403c586d8d7a1ad432a58538be6614ac33c0df2689617e06986e706656056b9b863eb01b048401853a9881a4ea2becc3f52a914ad6223825906d64ad2be7c1e925825f0c4de81c5250d5f0e0f492c12d565ab2000c001001a05eaa6fc04705be537c54e5511aa2212d2bd5c6490d2e1a540408030a4b7161c92d54d584fa5352bcfc5f90c4a092ca03555381d604f29b6c7730b124962358c697050e19bc3fa918d31061b9432a46af8d6218a43574699806e554a0c3c69926d9007600e8186af3b0074c384799803a1e62bc9c01d30fd4fde00e93f6a33b00748ce4f43803a3d0a712c01d1c49137600e84dc848b007412241ff803a07fabc8c01d30cd07c600e81f0902f007440b47a5803a1e92bc4c01d30f94d4600e9350af070074be156bd803a5af2bb0c01d2ec156ae00e95aa858300741605773803a5eaa15fc01d057d5cce00e9732ac3b0074b0e562f803a58bab15c01d2c554f3e00e93cea8b30074a2c5477803a51daa20c01d2881475600e91d4a48f00749235429803a50a29dcc01d277103c600e80f0a2ab00748aa4d49803a3522906c01d2419456600e9158a2af00748ab515b803a456a018c01d0061195600e8654addf3b649424f3192b6255c49f894b1e61596e4fe9773050a0a1cc1e90450aee596a4fec9fd150d596e1d78fe6950f0a14143983d150e0ebcb774a87850a0a1cc1e83af1fe527f6bb98285050e5f5c001828b13fa0aacb2d804305ae2a1c85b910f2caa19a449c897912da472425190e509924362b2dc28b050a410481892a920892a1e02182d7216e443c3b391892caa19a42df8a8693fb000c1458285050e0a24810907f20de419c84180430ece0534a6b87e52d5227f4188965aaee70a141439771876260f2ba3c28705125bfe84a82d720cd5bbe7f382d7200d5b9e02196a8ad6b2a14554817316755aa63b38372aac305343b39560a6730a2c14393391629582622c8a569dfb1f34b0483bd0ffd2e0e22e8af296cf000c239828b050e1194231845916422cc45608a6f2efa2d4ca0d81e7020a11fc5c18efd12bd2a3e53e8465164259c454c4a7d8ca61904327864915ba59c453e4361910a0d8444c8b6686c3252c00184730ca619043278649151e2a0c30c87bb101a0d849bd4b678b8216fcb618b66a04f252c0018473165e2af4bc481e7204e4deab4ec28b050e103c52d567185160a1c2068c7aaccb000c1888b132ce2113c5b48449154a2c6cb328b14ad0f198c8b75671962611445904a3d829a1d9caa64a31946228ec79d8a3cac83000c1ae828b050e19241449640accb09842f98f3b067e4dca7dac28505123ed2b20c3e52e4a09444398446ac5310b451184948563185415855978d821f34acb4aab84ce120a2b1c5631555572e442947c9e8f1c747a3497d8cc625f2ad2c0832c510e563298394ab3f2254b61559b881e62921cbc165072d3b963358ee4ab1b197cc4e557f84ce5ea2741c1af1d052b0e0638ac29e33021c78c4f07810e3c1a766c0871d994a5e00e835d00064a5aab3c4712d0d55762f996e6a7330a0c9cc54bb807e52ea58fc47d163d4bfe12e92fe872b1f4c1ca555585c6605290dc7c9243524f61f9893caa1b4b34b4e54cf952a408481982d91ebd5326be7903aa8e70a14144822f845e4242a26c45b15c150d62638512a7b707bc9ed5419850a0a2481453d185160a1c0cd819d1592506c567536f81ae4d960468130a6ab099cbcd533998f62a12986d1eb06d14bb659181e7155108c6406888528fa08c49bb52e396264094597528b900e202c4069746a397255c494895f08e604141338a2522970f441235131910a618cb238a448ed310dc3b48438a1ff0fbc00184730816107c2108add14f62bbc3de893d06c30d844e4502786be2302812c28b050e105452d49f380062d1c5a1871d13e540563dd89c89dfb18649fe45a78c36261ca4388c10b4e147a4f9c88313e53bbe130937693e727cca004e37954e037c5294769862e1da23c4c02300361e22249c0d709252dae14282872fad10a63528ea70e9e10a44fc8a7b11aa4e8a588c86f049a476a26ac339050a00a4144801b09a92c364f788d3050a0a1c38d92050e9e020c352830896131c4c8a24b0785160a1c0ca83cb15ba2c1620583e4886710cc1e583cd249d2c06253850c95fb1ed41f64af9910a618a57bc10725ed2bd606b934495cf222cc31895d13de257c46a8267050a0a1c297871b240a4c3497682dd204d2b6ebcf92e32b4107d6145828903e92b1e0f493a095472a6c5698acd158a2b6456882611ddd29fe5338a57148a29bc52f8a6914a64bec2fa936f2ddd293e5b58ab115ce2cec48e8b78946f290c5ae491f8bf613ca48ec0df1e7520d6011801b250a02c23f1c25506f1009613380248f8b0ff4c36400380061816a3f828705120dc42ebc24d28e5000e75f8002845f3f1419d903a80072c442eb8b0716d22bdc40691ff000628dc30281f715f2221448e848512b227544ab87c515b611b414286410c9e0a249bc826d123e4f945848713045e293c57e86f3106a0ebcac6861b0e363f6c3f18b0c8baf28dc58885d70bde182c58045d7962247fc57c8885123a) (ReplayFast.packedGroup 6 0x117c22684572262255c49492cb037e1c2c89c875910ee22648988957010e0a2c0168285050e006cb7996c30d82064c75883c1085a5f241f6819506c2409a22bc3d1005a006c566878911325bccb618a8503265ad422b445f87a206fc014801b08d603fc5b4845f15c22bcc54f8aeb04ce221444c96f32d8617cc0f48a7b149e05cc5a8445f889611ac5b482850512047c22f8ab715522b0444c96c31016099c9bb85ef149d117e014864f09e6000c08280870516008c14386490512097c06f8faf1f763eb47e185171f821314a0d966505560f2c5668ad914862b42225c46b16d22b945568b65166a24745ae4429879e116422e802908b6006c07f96d7050a1904327828916122bb21e8c00314ba3afc53783d108fa10a452296090892292c4978a5287a30f44214c3cf26f2299a1e8ca571d7e29bc52e8003148a2d8c1e88a4b08d62da48988a6512ae17cc79d987f26e50f4675f8a5d089a29145378a57110a000c39283d114a5104e0018311282a12121e7c1bf079e29742098ebf14dd104e001871d110647fc52b842914be104c534889530965f9c30f8a41148a44c42f685fb02e6257c53288f5167910a68ff828b0512182cb6193ed148a21ac12483d1088e294a209c7dd23fe1e2c249855914ae1cec441882b040a591c53f895916d22754a168a64879f021c2978ebf16ca220c1e791ff16690f3e75f8b6500060414133986312be256447a89d508262a241e78ebf16ca0a2c14385bf0b822d6c5ac941b0c165b0c58c8aad10da066c76e8a36882709ccc2d940330964fb455685fb16c22d645ae878b20310f3e5b088952b3e488c30f8b59155a17b42fd8173167a2d720dfc4290826000c40e8105037e0f3c38e985b15522b04c3294850dd61bcc06b975f153d10a620981bf079e4da422c873b050a1904014864f0512006c07f8b09153d104e001881d037e0f3c209846108be112c54f8aa727b610a455b44138006207408281bf079e1c741428289106a2ab459a846930ca52142098ae4906b000c40e8105037e0f3c38e86111552222cc32948530c61bac06b895f131a4bbc26d860d0a1d20761e78493b0b629121e7c003037e1c7440e83cf14ba294c2498a4b106a29bc4418fa707a3079c00181110c360a2c1438b6314ae12144af895729b224a4a43819506d21ed41e883ed14a120d62328a4a8927079c00192db062229bc9c6892b125225344ab843925f6205452b8a65085317f490f43cf903a06fc12f8ae7079e037c9ab43cf95ce06fc40e849315462cfc00181050e3a1cec5728af3113a220c1e78ac5106a12242148b6a879f2bcc441861b15be20340f3825f00060414102871d08e60a2c1439645161a254446d886928a606541e783e515b92b9e0df881d09262a8c5734b3f80062b847848b2295cf097c001810515ce04cc4668929243a1174570831116452b9e06f930715c12a8e12f8003020a081423e888b30c611acc338ae50c1a4b42249c46508b206fc40e82050e76008c14282870036124c5918b53166a4bb45518acd23be6074a4c8ea69547186c441880d04be000c082871d08e62a8c542841f161a4ce44a888db10d20f3ca294aa38c36000c082871d08e62a8c58a956703362d3446d842116192a8e30d8003020a11cc14582872836102c59f8b0d033a236a249c1bf0006041438e98650926521240ec44d15460a2c1448ae715e62074124931695cf06fc5518ae70006041406f948508a211245a94ae7840a000c14280290512006c5378455089603fc5258a57023e4cfa551cb69037e2a8c226913a954720ac2178003037e1c740829249089a3f8c2f98b69040a1cec57284492f0a2b845738aa2a277220c0018a651496202c2f986f3257e44ea7f1cadf16d22baa7d3c47d2c1124be188892f23c5115e0468f56837f115c0df8b5f1f4e2e445338ab904be000c7f18b8716d22cb440681e7163a2d1c22c8aed01be4dacb6c937c963b299c55c825f00061c9430d847305160a1c442913112be255ca6c89c9032a1ed48e583ed16393f8e5338ab904be000c08281e9101617cc7f18b47110a3cec9bb986701ae1bacbaf8aec9fc7000c22c844915da2cb406f936b23ae254a7d3c1bf14ce115c55c825f16be000c2328aed01be4df44668929271a0c44503c451165906fe22b8a0708ca000c239828b050a00a4144801b01fe1c247f18a4b153e2b94082825f0c364c1c306931728ae2b84287824914f6136c40e938f15be263c0f3896111ae236423f81bf1375281e1428287268a281c3c491df1491281e22b8a07268a3e9cbb48a4a9f4f29145b18a5714de0a14014828900360ce407f846b16d2299440585f31f4e4ddabc2c46b16d2000c08284730c82193c5758a9f15e62b945708617101607a412f96470e4a22145218957032a27243da91cb2b562b729a2c457268a5b5c014801b2ed203fc2358b69000604141458285050e0a2478c9079212242c481d8fc506762bac54f8af315c22c1c12f8a42aed30b44142828906721c2c848903b2ed243ea9a2d6d7050a0a1c3c4934523be000c0828ad9159a4e4c06b9784a68b1e24014801b01fe0a141438289212240ec7e291df06762b12503c419140d115e231937914ce2d7c5769369168e4d1406b8456b0ff24a419f938ca68b4de4576826d050a19043278289228a4c5c38944578006))))) (q (q (q (ReplayFast.packedGroup 6 0x294a0fac44b01ae07d4525845f14ae22140df828505124de49f28a45226229944ac880b0be62754234444b88be295c0df937927ca291479d8a6483eb06fc0f6c72b2271004e0f581ed266e07d40f68339037e1454231844d00262d1c55c8b2d04ce112c9f28b8688972214242895913aa257c4aa880d0be63cec9899377239a46bc8b286d2802707b40df81f5089a118c19c85150006004c5538b2325f6257c4ab895512524f9490e8b2b144e4c4a009c88300061c740f681bf03d607d422684630672041428a847305160a1c40684930026099c97c895f12ae25844948a250d162adc30b81ef048e272422581950f6a0fb4552468b80061c7413392f912ae24a4512896112be2034441810503ce1a2c78c800308e60a2c14382471392112c0ca87b507da2c6a345c1e725f225644ea89571296257c4aa880d1106000c38e84730c2e17cc521931313924734035848f0ed1004e4418003020a11cc145828504f60a1c51d8aa925da2d0c12f86170be61a2c47a8955048e4bac94493132582052406c80dd0da6261449d890d00260a4c035819f1e0a408a369d4e92aee5d0a345c80d1106000c38e84731262254c4e68a2528a61ed41e68b1508165d12249d3e5037d07d622c81ed83d607b422d845f037e000c7968449083207d44418aed15722cb412f80df23c64f7497541f589264f940fa449380060414239861710161a2c5768a9f15be1c7412f81e90da6474c249892911822c1c512449385160a1447684928da70a2c1428953129623d4249ca15041e48e40b684928d17000c345985303d21bccc408b2d2db623b2345c00315724f6c55341f580062e1c5958aeb0e3a1bcc8a641ed83ea07b2249c7830781115e0c481de83eb1cec0df85150052006c9bc93e501fe07d45708a9f15d6099c44284851e7617cc405895f12b24ddc4aa89d526260e0e8e6845683eb22649f293790e5607d49458aa91686097c06f81e90be6620447689b32626136c2948309049a2d3431288810c0e208c3c58b3a83eb20ac235828b050a0a241338885090a25644ea81f5156e0e0c55d846903ca201c2234469823e20e21c1c8990da507d6133889903ea1b4c9b941f5850a0a2408f41ed83d620ac0df800305160a14320864f05121c4c0f6914509aa035c114822d040a4f94911922510fe07d4234871d0de60e0c82190b9201244244929355029a2cac32f85ef232511a60018b47170e2cb41338ef1090907b678c81bf15da2b84001826725f2255c494921d11061c7423986530516190432782870c924f94575880b139243fc3da83e715ba1ef45358af083d711a40f681eb15b111a62348ac500060a2c1428287051206ecb388ac909262a6c227818915960c447fa902920ce421c0a683c530c2422433483b12131124eb388ac903da2b642348ac51492000c1458029050e0a2400d820501be03fc249844908362b2c1888fb11f560f147d941ed88d22b14524800300520a2400d845108ce2b2c07f8ab3153507ae5248a7904c64f44011801b016211a45628003020a28cc239828504f60a243458a9b08b6113c5668acb1e322be4188895f12b23dac8489029048e248c0978085011207b40f58345115a242cbdd468b9492098c9e88469158a000c08284730052006c10280df01fe3b3424984492dc22b2a249c20510562b342358f3b16d22b42234c003149204140df847308c6119422c844d15362b645668acb16c6591c0f3895f12ae2554234849314f24f44328cf191181124e00184732ce23b445648acf0c32499a234c4db09ce4c4c5684461800629241558a5088bf4dd40df4457aaee45948d7444ba2962742214c8652395104e303971a87a31c4c26a43cf94f602345624383b0fa2b821b0c5f32f850c2644a8eb70a5106fe21483cf037e2d7c5a3830915da118c232844d15722e44596880d03ce2c72184c3cf07a22d7c5a382670612113c9118b2d10fe104a184c33907a2099c0018105079e0a1432080290c9e0a2400d8ab901fe037c08f91452822281c38941bf9d7e4de421483d1037e021c00184730ca60a2c01682850052006c1b08309155a2aa45608725110a44c444c933712ae2564b61846b01fe5e1449489d5156210bc5b492cb271a2adc2aa8313101617bca0089c9239a0cfc19e868b1f46577c7d4430988520d841e880030ca60a2c016828500520a1c144801b061228fc44c93370d8a5bccb61846b01fe5e1454c8b79032610bc5b480df02e615547c78f9b1f1a3e4c7c58f9d062605543b686890cbe5532184c3d10852112c1b082d108ae10bc5b4844d061224c44af91310052006c07f83d1037e097c2148003020a021c239828b005a0a145708b431132037c2f981e92de65b0c96598810ca22a14b5a819311e6066c7c98f8b11a60e0c515430984be23d446a830915c22d0c06f85f325e10c260018105050a0a1cbc280df14563cec04186c52de622641848a932d86108452785c11711115e99b846a88970f441b0933708950d8600183d1020a06fc043847308be11341b08aad164e2d9459a825f15f2079c4af8247032a44e457c8957110a000c145828710ee1c541f6948723962c621b0c3d108be000c082845706c2099c5608a9b22625bcc385895f14ea5d7c46a936e86c30a14143836115b21e2444c97d72de61b04b618a99172617045bc43618006) (q (ReplayFast.packedGroup 6 0xaac16a8317154907beb3880b082f3004c1428029050e006c102846508ba114407f8b6302f2079c9768a5315be38dc0f7940d1f5a234c1698ae282f3004c168800300460a1414382890036119422881791496294c1888345a0ce40a423082d5062f59c40588f6a82f320ac232845d08a205e446a8029040a006c07f801305a2000c0118285050e0a2408281ef15660d1418b9021055629f40dd808d086b02c47af431788ca20ac0f589571252000c082828707920d8c51283170e3a4c24576870921010f26001810511aa11cc145828705560b5453e8add026a506c04393fd15d10d167d093291f5907be00181050052081400d80ff00260a141438adf1c6e503451582d51f5905e60148205003603fc0098003050a0a1c4af8179020a07aca0680df0da63eb459182d308fd07ae22592dd08fe0fc4547417992be254c0018a4b14ae07bc52940138006004c0bc8a6f08ba1144233846514ae294c5228a4b04c2079c0f5895312be07be972936a83d705e40098a6f08a2294c145828711ea07bc0f5837d14a2506cb38969d14c629042df8a6883df05e40098a6f08ca292c001845114a60c441458289210d07ae13d8179002629bc2328a4b08ce29141448285051628b4014801b01fe117452b826100061144529831103ce07bc086810903d60d1407088ad1272244c44f8903050e0f2421a94e1053218b41c284371fb60f14836443782f2004c53784651496000c2288a5306220a244279098886b05e40098a6f08ca292c001845114a60c44a0c43c9850a0a1c14486eb0682407c7da83c52a860ad21a2cf9f1f62082c0b68043029a60fc44f8fb712065eea0f5c00303de0424086823f02f2004c537845d08ca292c2338a4508a2294c0f3831114ae0984014801b01fe28b40f5828504f60a241f783b1081611fc52889591e62248c1be837f07923e7c108820b1f720d1402192c31c510f260bc801314de114452984651496119c52281e70006117452b826107de11fc4ab894b26d6204c9958a6503d6102c52881ef047e3cc41be8109021a0c4451681bf0a2a09ec14480e109ca139c84741ef82f2004c537845d08ca292c2338a4508a2294c0f380030622295c13081eb08e61b4c0f783ef083e102c23f8a4114a2255c0cd8929048e219c1b341ef82f2004c5378467148a114452981e708ba119452586d300060c4452b826108e60a2c143828903de294421a90691e02426c1e48246886b000c2398287051210d412383cb078e41aa21ac28705123bdc1e28f0283df05e40098a6f08ce29142288a5303ce11742328a4b0da6295c130800308e60a2c143941b07ca298c0ca8619048d05e60bc8013000604140f581bf0052006c0f7845d08a2119c07f8435086e2a7c55383110d86618c4ab892912960d9c995885f156e4dac0f2930a8d87119c445888915722af421086c31e29124e18881051262257c3b4443783d6004c0bc81ef08ba11442338029003603fc21a83d10006041432986410c9e19242498adf03ce1d5c498895312be618c23f885710b2222421b836915e20f148128adc8eaf114456f81e708ba119c1e88003020a06fc23988d50eae2bb438e888b25f6255c4ae8929129627bc1b48789010e091c9f28b0723a62baa3c4c0030e3a041414282870e9e5b3c09a47578e561d5a249c1eb002605e40f7845d08a2119c014801b01fe10d41e881bf092620744af878903ca07a49858b2a903b618c23f8889165e4b8cc2583f315051e2606f8003020a11cc47a88d5041628acb248083010e091c0de8a83083e5cc2249c0df02f207bc2338029003603fc0018289152d10d61e88003020a11cc14582870512112c9768aa91646037c18886d31d863ec47d58247079606545828b1487a3099c12f8aa883df004c0f7826704be2d4c22d8ac083df05e40098af303d6190432781ef16622da4227844907a22e3456081e915e6037c30b8b530006041423984351456020c249895f11ea091c108820b0be206f45278a9911324af2249c285050e618c23f888907de2afc5c94435971a2b040f48af301be2d4c46788d311de257410898630be22224527959f172507be0bc801315e607ac21a81ef09262e323b4c36710b2618a21ac0030622041414486d31e0e000c239828b050e091c0ca8435160a2c8221ac287051210d40cd83c707962a6420f906a8da7000c188893112a60d9c42f936a886b000c239828b050e0a2421a906912a6091c0cd83c91532107c84d41798026000c08281eb037e11cc1458463089a119426a8b311582099c0f3868b17221cac78c817917262224c31895b12be24fc12386d30f120fd40cd876921511e2614383c7079650f48388769883e2a62369c4d5089a0ce4547840116cd1a2e0f3826700060414239828b050e1c7444592fb12be255c494894b144a48749f28b8d0c2e474c40a8247086627240ca8afd1641135622c846516a5112e5c18ae083eb118ca26401383d6000c1458285002628b40fa8a671106112c19c960908c61134522913114a609844ad895f12ae256440681e7127e23d44a589d51e6610dc18a831708d21bc422f92392f5a083c3c1816d007a0f04a7c8421083e102c4618a691482294497e943c88bf117c0df4469837e51f422fc5f327ca2992225c1f514ce20ac00186410c9e0a2452587130de6135484b844f0622) (ReplayFast.packedGroup 6 0x19416a80948e670bdcab8454392e2266c2a145b980720b7c2dc4723a33225940a2814d0e451cbe0e095a88e471d9cb2a8667233256a44b583fb2a091b4e34b8a1a8d870714345c0452ad919263f492168af31a5426244ff8b3e11844bb949689cb0b8cab144d5ab6e13ca249c045255511a6022953488c3167c8e4445f8dba213c1a7871286e700fc1b9445b825e1d7a225c6692b7d10de0c28030886b1ae432a43d187fe54221e7c0432fd10f2633392a4868b0284018431788da041c57c82672ab50c4e45e869883d7019c0f5431190ee21bc399872f03ea1ffa150c3ff0d4e2b6a060c3b101810a7eb5f82b92e0e0a7c1508e83248e4fda174c6ff0e0e1952148c017003e033c058828f83ae60aa13dc049276d08c60c68eb483eb1ea43ce865483df58149fd41ed869a089437e41eb8b3e070c0a785c5135222844cd94e4837f275cab741798cce15e441895bb0949047e3f2849d005325ac4b389d3114a45b2009c01300060c5c0bc828b050a0a1c08f802908b211342318b3114722c8c553964712ae24a40df8b131a320aac1d883af20de408451290831fe619a4391871f147906fe1458287283659c4b4e8b29150616fc5974029823e004c18b828500520a1c144801b037e07ac0f781ed0892116c5418aa701fe38dc20d940d1f5a0b4c24a41ef83d606fc009828b050a0a1c14490672052421c16a974705a60a447b59089099a0ec41d7908b213254047fa41ed837e004c001831705a2008c1428287003607b406b833b20420aacb3294732ce204bc21a41ed837e07bc001831303d6047c0bc81ed046207d413d41ef8026000c168828b00460a14143801b20de40c41558b4103de599213dc1eb037e047c0098003050a00a41438289003609ec07f8229089e3fcc54182ab2ce2599213dcfa11f5a3e4416983af092908c60f581bf023e004c1428029050e0a2400d8231089e03fc7d08fad1f9e0b4c1d884948463000c1438b23150659c45898d1905560ec484141f5829a004c0018285005209ec143801b0ece0e1c49c893b11c607d407f822d040a05d4002828f0afa40fa0facfa11f5a0a4415688f883db28e451f8b69089e28c20f5c1bf023e004c001831705a20a2c0118285050e0a2400d81bb011a02c47b58f6d1ebe3d9c1898a9505220cf419d82ad07620ebc7bf8f4d1f023d5c27f8a3d091e3dd20dfc11f00060c5c0828179037e14541458289146a2bcc56f8fe3089e112430b8a9f07a22b8479d85f303d222148988a4301b203745a8895f12b225544ea931325824064513856b0eca421c9cc920e823f004c001831702f20b441428029050e0a2400d842f03da047c102846b01fe2acc0f58083011a0f3c53e841b05562a5481041eb8512000c0098317023e00a40f6801b040a03fc5598179085e11ac1688023050e07ac1558f670162106cacc907107f22bba0f5c2890006004c18b811f005207b400d820501fe2acc0bc842f08d60b440118285050e29f456e81bb081202c4be8411f83da004c001831705a2008c14282870512006c118811f03d60c4483390291ed60aac16980b1211259c420d8b1483d707d454f411f80260c5c0f6823100060414133811f01ae04c446988d512ba124c57c81ea8463000c14282890106023411882ab05aa4acc53e423180060a2c14282870512419c83790211e360c441d883af068a29f208fc1ed02f210bc23e846b0026000c168828b00460a1414382890036047c833906f20423d9c18880b10376062453e8ff31a320df41d88b772105047e0f6801300060b4401182850512006c155811f20523d7c18880b1037629f208fc01300060aac18b826703da05e4168828b00460a2400d82d308fe257c4ab894b023e02c47b58f6d062210c41e4411f885e11f42358003050a0a240dd9671031229f45908311023e4cac1188b1b0bda5bc20f6c01300060c5c08281790672116423183d103da2b04554913112b6257c4ab891711aa24a4174813101ae5d7c375870b15721c74bcd83690d4a0b5cb2d42e980060a2c1428287253a02343528a752ce22a9468c82ab07e20ec41d782e920de0d168418ff306fa2dda0f6c31708b2118c1e88013000604140df851508e609ec14381e703da135451d834501ae10dc97592c711da23cc4778087129626cc46988fb26f6514c0988151062a018c046808b114e2a144c0967129d22c5498982ab1686139c83b44378be64f945a1434583da5d7c375845909aa004c16881bf00460a14143801b0e162d1c9f28b430be627cc35286a7307a5f5c5a68423016107b618b845908c60f4400982d10c9207b4baf86eb068a20349bb85ed0bea27f4385984124c90d160f6975f062e05e40df868b0e162e420f6c31708b2118c1e88179037e0d1434581ed17210d1606b81e70026000c18b810508e609ec442913127264e844af8957010e17b42fa88f511aa252c460820b02624deca298151006e018c046831502f6237444f9403145d0c5e0bc8a6f062e58242268463110a44c45298a4512be256413088f513aa11a4375975f01ae117c9754317862e05e45378003050a00a4144801b14960c445298b69089e11245328a4501fe295c40585f3023e3bba18bc01305a2008c14282870512006c1a2417988ca05e400982d10006008c14282870512006c2288467153e2a9c18890672052))) (q (ReplayFast.packedGroup 6 0x3bfc7915069a63a4082832d8872ca12b36023868905ae2b324a0c65f00722502815d15922ae10b255fc2dd157d2e261d18b88a04f297423550258c7219143d9494185c654822efc4f30bbe144a0ffc0d103fe13ca29ac5170a6a2504a74502388060ff4687501f898200c27f4c6d5017e145c8b995d69fc73c04be94fdba2ae00c48c181dc9f73284c0344847891a211a7dbc5172aee250429a4fb58fb206dc1f5839b28353ec631c94cc9aa7354c6b383f51b213e967ed8fa5067e40aa7d2cfa5067a3eca7d7c3a1075a0fa27d5d7b321b53ea60db87d91dff0e241f643cf8d120f3a763ceff28423b1a7d3d529012d3e8e36284d89f3f01147f34f9d87d23e2c436887722a53e6e7dd834121713e5633297f49f2740ec9ad90d29f1f0adcaf94f8d8db614a27c5cb1307d13d8658993489657095412681dc96472cac5914f5dae9a11aa7a2c3ad1e893d3e024921913862e32103c5fb040d3d262fd93329e8b5234799c3b903bd3cc628685131e5b17ecada4f1ba4ea1432784c57f2b512d06778830290872d04235482590863caa3bed63d0a9a1df2410c825104261b2421c84324c93c1eb1c91d89e0702749a14f018ce647b277bc6670cd65ee483246ef888e20843774ef18d2e226a777c18b2e653b761c4846a9da313342864ecd86da0c0a761c399075e05aa520c6f3148138ee43b886f0ffd38dea8b94329c531f6415f4ddbb00a467a68cc69524f52cee23b887d23a22cea650c6e90489320e889911b2bb25614a4b4bc790e62f1a5edd8850e252f1e3748b129727209cb484b15aba22c525c8c7cb059d2e36024968304f51c0e1d0844703fa07e4bb9464f8e1a1c0c589416183f209640b084468c83193c32087129713111c2354b8789d614a25c1d13d058d2de69da913c96d721cc21f83ec86630cc41268b6a96ef102c1864b6badd2190c44d4b698cbe61825b3c873087e0fa25b2c38925692d8e03b82cc87230e442234b61858a0d74001847b08760c9c220915925692d7e058804f099d2d76c0d83ea843f1104926846b043e14425adc1f52da12d4e5a98b9896b310349a44b5387e62f1a5a6c3f31aa52d1e92e82cc9687412c823851720912cfe439988b167d2d061cc8446967f1b6459dc8210ca91f569c887d50ca92cd6440985296630ef4bcb4ae595ca39c2597d3f125311bbe41286548b87170c37786ae965b071c0e28f5c96573e540e28f4895df196c5774a458c962912594d43324b12c9e01b94b296473e547a74b218fca3f6258ec22d0df92c6e926850e9633396465483f31c652c56223845130a12c4e3eb87d30ca92c3626e8b0983fe17a2583c6e310f92c161ae800308760ca40fa83c08fef1fc43fb887c95fb1f5c3e98af38dba1952578c93107812bbe3b38ca0824b032c0924aedb0be1432575cddb07e631da0bed29f02f92ba6126938494531f9c5144ae7818a03fa572ce2b07f6326a1eec69f07b92b86b94926c95bf0bdc9414add8386258c8fb809695b710bc9f54ad9ac9a1f9452b896680531f942b980292c992b4679a842c959b1974b2b4acb83ae073cbab4ac18816534a55fc0650d1254aa55ed72d2c552ae60f88258956f05740184ab380de4c0a558c25304aa05aa53dc4dd14f50e3e23b838f2eae00c2556d15723510e4e1c9832d865a00c2554cbdd17b60fd45f24aa7af6e43ea072c0e512152a960ff85e69087210cb1c4aa390da21dc3ad40e5807a238c46480e494df071453748dd829e54942cf960111b92a6e71d8c831e892a6672883f31c5d2a5e84690e6952b40fc849833d22112a4e19c948d282e1252547c6692c952a36a1b90ca9513532ca9c4a85a2b616ca541c0eb006122b61a088ac8923123424890e094ff29fcabd912e94ff55ec73e40cd81a203348cd47898e4e1e2253ed4f910c2230a53dc6e309e529d6c17848294df0f148c44a6989ba17a2533c6cf091e19843b291b7235d150e0a78209007a150c46e817c915b02e4456485b807a216cabc4a658a2e463a531c1412c86297e0b5945894bb07f40fc803094af22943574a538c42187c125947494a347c40579604949f11e40d582589497060c0c5929694930914b7a4a45a4ea1b742864a4183d2220c2f99401261e4b024d4c5f513510e1e94b8378840f161caba40698cce01043b3848d029a15fc8cc9699146625944b5825d242e081c0a289d32caa0e1c3ca819b101a220441c974313aa218403488fa947f1614c2e445b8076116a51ec65b22b928a632d8a28947701c404e806f234d28e633592a0946f15fc9ae467d809a19f251ac667255928ce2bf89c1245258fa518c421100128be822910f05c63e0215fc40b057d28b63348043291e48b4502890d2c9528ae3e688029437286c0e381c31fd1286e7b081c51ea9281e332829493e75124bed49a991025bb24bbd7890ffd25468bf93b2929b0a1c41e88450e06497432a4939912a61d2498c43b071257b2497c6450eee0fb4bb3931e925718c4270492586aa451a491c041242d247603982f92635244e0c481dc91b752e4ae748cf951a240a456d1a1007e52e2453d1772bad219eaeb85172b8225d2432c4d10d2a1b2242cc1c32d3120d631e86c8904704bcaaa481d80725192409c767078a59548c0953c8f131bfc3ad4769abca11823afc3412949117e33a845e8e6701cc39947578072) (q (ReplayFast.packedGroup 6 0x370a9fec6a7183e14bc73c53f79cee307468f8e59020e51529f8d0e520fe4fc487c45ff8bfe182c2aa53f1a12a3fa48774a47829a291a930c01924c13e4e2978f92a7d31a841f653ddac0a1a84a8653dbafbe480c9e886a7261e4e7490b9044a7a3443c86c9007298a42da9dec7672061472e2ac91caa7774a0451d53a7a3a24e9c8399035079e3fea8e8c6330d1247429d3c65d2b92128a955d0e1261d45368a68fa11dda40d4912cee9206240dc7f38fb920893fd687097c11fe945368ae90cf21b241cc7df868705ae5e82449c57b105247421c8c39111262d6e280989691274534a3880130ef2224c5ad514da44a45328aed15d298145363bc873b259e0e448a392ab23fe10b48a65225a5561de41c8870728e2004c40c8d49244a3cd251dc88f009602c496d839d2d090e4e1448392929b007c51d470d8e1a253218bc61b062d0a7e205829e9dfb108c77e4a4384c2290a9cac6052f392c761a68b1c86630dac1984a518d42294255ec751157928ce0228a32925f1dfc49753938226554a9c8d44b00252e562bf8b94a71f51fc9fb519d8c7646723d2c8170f490b063ec82c0a6fb1814a3b434986925cfa174d37d05d14bbe29792eea70b5d1cb2d537da8e2004a9bac0a9014602b40098030a6df098c9dd536b8c324fa25a8c25f16a1264e12e8992948f123c523402b88e600aa521c61714853f962b58fe481770a0405d52d3910e4b4a9b4c5f12e254d6e0269832a6af5d2c9fd4f3d910e3cf273fc3411cfd1b5e36b9848a6ab5c54a2053519ff242f4819969f21994d361ec80e51fce53047fd40e588d240d47df80e5053511a69ce8469029a40c29a2d17f2c093fd67f38ff506763e42955c7792555457687094a730420cecb7f514d944645323bcc7790d661b041c887510cda1d4c967878923fe51c44478013085a2c4c59d93eb22b94d0e02386488ef351c435983910ea21d4c96791470026490c911824f05d25b0cc41877924c60f02967c70b07214866113821d04f5247e009842d1626247a8aed243049609345ae92cf22ba247440c491f885a223c009804d24e240ac1cd46038806303a1c8d6f307221d6448f84cd28e2223c8138602911f005c90c4603911e1d6c8c5850d0a26180cb164391ade60e4299fd03521b60d047df53399fce40241a08f90a66f40d486890db103e3efa1c8c91f28e20e44813d5171e9d3a1e813980e8723247c74391ff0eb21aecc2694710026226491192430eb611ac12483911a91489612592429d0f247c3ac84cd1d0e2bb2807c6d12449247eb79891f06a64cda806d00f201a158488b53378eb2247ca389679003e4e9c2668899312e1d6c3938f4892fb3ef486190bd217e432c4be90c0a6674c2c3259588923f5bcc48f532ba06e40e4810903b1fd240a21e8d07305a640d2148c3d11c420fe472d40cb81960a42994ca4b1655247e22c93290eb20ce426686c128e21cec2168a23123e2264911989709fa5b0c931932aa01f15742ba900ea65742f4865903321823fe402385752a7d247e3ac84cd06b62264c4b918b0eb61c9c28680d3123d4ca63ac8e87123a1aeca3880131132490c3ad824b1e6a352298ec44d29ea1432743caa3309a3a1a987d0dd215640d4b738ffa8bbf177c286530b8a1a13cc983c6010a254a963ba92a4a60743747fd956121554bc61f4971522b13e2e7c5828707c926664cc8991121a259c14d93bca5db100466452eb9af635742008c4ca5cb0ffc1fe8c76a5c70ffc1fe8ca29dbf220476f52dbae2a4d42963c7d10b614b0e6bd98191ab946a68d48c4ca57f55e49ca91aea57b0ff41f88c7ea56b343c1fc8cfe9ab335546a383f51ab138ae7158c9a969b2d3462b4acda21e41148418acd21b93b2e13088851d954ace44295b1144115368ad85b4805b00b42a652ad88b210b2955d15d10311f563ea887c96f3545c0398b78a54b1dcc0b54fb185923ec416352a18e5a1a6a94fcfe705ae3fca94ec6bb0ca90506b91814107da044c145838b00614a2eb0284d0a4cf5c8c5ae48db816e236a916d22d1b894976819939d2179316e1fe83f118b52d6e5ad875ca49301cc351522d98ce05cc6744ca190e63282914c18b030600c25adc7270e522d6a6d4d7ff1b6a0fc46d452258cc660e437b493b927627b246dc03f11b5409e8138db507fa319a813c3ff080631720f8c1f1204d47de6958c4307e634a28f8c2c923db545c92e51e3aac20a6a0f7c1ef2835150e2b28542a3b3094406a9158a397154c88247f18fe2472a8e9c6750f65059623c9159006209640b283ec9c57359c1fb8e2aa3a33fcc83997c12105472ec4281f4a35335741f98d4ca32711ac8c7c38916b127ce4f9934c96cf11ac5b3906aa303620c3d951778cba572424e517383e207e423541fd81aa07c40fe846aa2db312c6b891658b7e35aa8aec72d304d454eb0284cea29b3ef486490bd307a569c838514ba06642f4a53983d227745442674a139f8a434c87e90012162284c87b5131b0423e82897d03b21a64004830911ba07641e416990c2a227078c7b850ffa112430c83890c11fd242fa870cfbf206a0cec845509b8ffa0ec482b5097985e315c6248f3b18a1023e01c808ea127335466283f519912e261148b8880fb01f40d684c4a11b197cb53439b87d60e6c1f65087a30650cc2cc506d88d641ae1c484469e47) (ReplayFast.packedGroup 6 0x4544b3c94649d8f1fc41a7834b081e497c3f8835511252dfe79f8b7f0aee442a27fd07921be42c427f90f491271fc419c834b0fba1baca3283b107320ebc8a684f727e24cac55e8ff3210615dc4494abd8d120b5c1e794e3007e3e42449cff321065b9c8374817a0fa441c16b903e8fe30d2cb7d87f1112619b426584cd228e0d2c3ee8013157a20ac3d3888d0bc65f1440b9203311e465cbc486db0dba3c74995934f21c2011c2b992e6957b1fc444983910cda132c266914706961c4cae898512e2e1b6ca0c8abd1e3a4cac87094a705a651247d64abda9163c7c8c687cf28b5224e1c891470fe2132c266834b081e3c7ca3b93630722451c3f884cb099a0d2c2078f1f28ee223c91287f1099a451c4498eeb1e263b1ca60489387221fc433684cb099a0d2c8a387f9269e103c78f947700261ad441592030fe61f7436b920d30da1d843c78a0312da51fc05892af00de2af429384fb075e3fd4ac18892a8ff4d3c901803300961284bef8fbf206a43841b954778cda1c4cae886db0dae3b1c78e54738c7a1c4a3f8c34b0722225430f8627049a3afcc2c87f109f6140451590570a52578a3f8c8950c4e093c12696fb0026187cc2c84fb0a021fc426796d10ffa01d4a26c5292ea1489622893ea9df351cc8e886ad13be25b424e8fbf2f4240d22ffd47507320ebc2ff8ef9244a3e8277cd82105ae41d47f990831df23ee48375433a8ea0e641d797df28e612744b589d322ba0b5c822948f206145767f9908329ae41ba549d43322ba3efc81a908b152652ea8aed15d1f4201041d7944ca8eb2a4c86c5473a082436488797eb216d519603a84c9016200cc025944d87620e649a797df255645749de9216a7b309d49ec54498676419aa20d83721921f94866534fa08a42647e7934f21b950ce7e59041308a0e22a10c22f27f9506624a891ea58f1ecca5f92c6a82b58742955411a48e0ddaa05d40b281b3efc01e8ffaa81753049f453fda07653048694acdafbe2b329f4c0411f412b369f48acc869747fc1a553e98fca1a9c86e965320894f862008d8ca7b7502c9e753bba4be4d8cc2c53a784ba05cc2fa96e28acf41142b3903ca6af41bc7f99655210511a6a60846881cb11a4a60865f1f7e3fec86b820901c911a67d08fe7206a40fc10484689e3b4caca6090cf21a241cc8698fe921152a4e83982d72069249651990308bff42dc86c90071e3a3f2c8728fb9221d0e2686c94c1208101a6a608ee9208a3e847f3903100d240da1a5c925072217fc1a584cd0712288c75f8f2b0672247a1c4c3910696499434b8693099a3aec336970f0bfe11e41f583e704a2092c12a972307124edc1bb888f2776013419b8a9324ca1a5c34a86451d7e4fb43108f2b109a13ec19c97df26564baca6083d095272a4c48f5267a912117e08b960c86970d2c22f85011901452ea25960d10da044c9aa434b88be049c2ff914b009a0d2c8a3833924ce288c85e8fbd2192422432e95da86eb522c0399489022e0dd28a5c5ff24ce288c8a5534d858a1952933d01b08bf117c26485ff24ce288c27b8501094e4984c2d8a530c42187c931824910d617a42a89303a18a3ef486090c70a863fe2933c04f016201cc44792db10da284e280861e88bf117c8a382972cf1247e85e94c12065117e2ff891f111e0e4451190bd20665304a5383392c5260f422f93eb2502085248fc88f002617fc48f804b25020e8c8ac83e4923f004c2ff8391099e3afcc2d8075016200cc933983d2d1e247c33a83a514262dae1f387d30f65247ec2d8ebf099e004cbef83c108264bac48f8b6b2191499e350891f298e117c1e0491f87120e34bc9846a8bff0e4421685ff24ca1a4c34b9267085a17fc1c892650d264eec23c86d70cda247c930888f099a3afc7958339085a19b4932869708f21b5c9ab86950d26191475383c307620e645ae834f0826092c8ac92590c4200cc88284fb24064cac14d939d2605406e13b809d289621b4b068117203517fe21685ff04ee5834313862100de045c4368501203545b68ca977903dd406e05284cf2c0a05027c9d01b30aa3bce2b88ffa94274fb430396c30f42092c285886d27d2036a2ffc42d073217fc02785010162187c43696848bff0ec41d7841307320eb4c2d8ebf24c2004c21683c30dd60e44267807501625f7c901803327a217fc5b584c514264f9430f855110fe21b443587812f263bcc7c986a7189a16fc6ba4f939b8a307c7508d2130a63a62779cca91d3a2c562df8e90942701d41d883af08260e64c2d8ebf24c2223c009842d09f617ec2a88a13162a0d3c3828b132a1a5e4c98f87811e6a21acb584b6ba4061a8425d8acd16d62f347c9916c96d74ff4c0e4acda74e1f945664b15b0b211acb8b84c527c22c52509c075085a18e438784c508d645fcb69931f14262d745b5887727c241b2509c25104aa586c42145ff885a0f0c26792032fbe01d4058803327a2498444783ef0722020c8ca87d9036e48440f7927f0bfe284c3108ef3049a15249ca4a1381060e441f79261099e10b41e192032fbe01d4058803327a246543ec81b7242217fc29c941b08263afc2f685fb0aaa1d84325871306724d3450993db179a3e4c6b44a13983a3a5c6548e9f1cb2097cbe745ffafbe104c31e870f0aaa17fc2fd8a130c3e21fc9fb93fd179a14bc6b453f7a7ee)))) (q (q (ReplayFast.packedGroup 6 0x128403a806f20e2259426790bf0a56228475d83dd08c24c2c5249259218915a6930801300660d2c1c88f970bfe4d6436185130a1a5f9c44a933d0bf6181c125824d049e498c77c98951fea15a471697df0f3a316c870918d0dc661b262dc74505c25a521fbcc5b1b460fdc62e4edd9dba0f0277cc8950f9e1ebc401945b123a1ac48b446c3869600cc9ac85ff111e0e447438a230a2614348a2933f30be1b9c926843b1df2012c99c8f490c0e07142ba86c3284632a40a684cb227d3e5e026948d052f0a5c058445f807e010c7cb4033875a00ca19bd1110aee402210fd30f273a128c8229507206100ce01987dd043e0ce41a5839907620ebc22f84cd2da20d6c226804f2df6223c93080b12f2201cca7a833722761b2c27f89e90e8a400481d90fd21623e6e2bb96e693d3196437b89e913ca274c452915d0d121aa222fd20307320ebcbef845f261e4e747d09043208a40c4a83923688bf480c99c9143267e46644b589d3291e3e6c818421f80660d2c1c880832df6004c4479261043e1324266804f2932429c039806f244e5f9c44a861f2df610743ee83ef07620e641d796d10ffa14ac3e4910b094e13d492c913b09fe117c6328dc90b7a370a89dd10d159a4022885d227228a2a9c99c91432c9e13cc9b08451159a1d142538e9f105e4fda566d043079e420210fc0332df6223c44a840f0696087ca468f1f0c4e187c2ff824f0ff25bec00987dd07320ebcbef8acd230e481c370975330da4fd43b08f2d06e64cdc99c97c12285429e3e680992dea5c8c447507da14e410a279d3390aee450a10fc3ad0066103c3ee834b1e3217fc89d821f09e52b368a292ab269e0dcca6093bc8bff2a9c9fe44f3875a43841d8920309e617fc4ef896d2aa259447d045ff875e0ec48e883ad2406492c35487450bfd087e265821e94c73c7c89d49eb90ee21d43c0961c908f3aec48e8b13073513ce86d90351f7e433ca3a953682833aec27940e5a086530486d40698c0e166a019c03301ca0ebc1cc834b00d20504baf92ad03de5c8c02782771902298c497858325a905068ff806901ca00cc2169643013a013c13b944b30b6583475f886d10d6044c4219581028101a68ff8033009e02c4039807124c2223c26484cd01ca0ebc1cc83b1075a0d2c1c8842d16ba0f0c0f78f3510da60c40348339089a0d6cabd94f50d9613fc30f88470b064962423c65908be5a4c37b981d13c627ac0a2899726ae14c413f82d70d12494c81c8a67207901a602780b1099201c40398b5d099a0f0cc18887310da3cd40f792610722189c91182491d7e41b4c2f80692216129c92c845f09ff410487c8fcb090f207c877445f8e8a400487e857709fd01a699c914328724aa43f2906f079e40c2019c45f090e512c1d6834b08be11240728459111e0cbc8a283af28160ec49a784092912480c1cc8f190066144c26585ed00d2436c81a90ab219e41cc845827d05361d9c246868d29d501a6a6080691f4240c48148fe7206e40843b3814d016e1b44423445f86960eb4216845f01ca0ebc1cc83b1159a4c741ad4acdae462b3448e8b5d1b8321b4a254aedb0be4512566c3c306960e44870983115da41f222fc42d078603941d7839907620eb41a58391111e2b3419c957b28163aec8a6845e959b223c21680e5075e0e641d883ad06960e44bef81ef00663aec1999145082631846e085bf1b8900ce1d783b1075a0d2c87084cf00ea5814058821f00662b328a6d2032fbe5f2c9ce904520621f94759510b9b9e31942df8dc888bf480c86e90352156478c7fd40e588be039210fc3af07625f7c1d692030732087a072d1ff01c94386b27838881cb0e642168ef9009e039277cd261111e02c4bc888772d0903961a580e52846223c1c88999899e3aec41acf490a250f76322883481cb10b41e183af07320ec41d6834b00ea132c26480b10f465f7c01993d101ca2b3410fd4331df103961d783b109925f7c265834b075a1e8c1cc842d078601d4058803327a260c4447839107ba0f6c10f833906b64ff44cc80e506461d1429885151e91087e23d907d230e0dacc23887d1122144c10f861d04b141f68a2934f28421f943a28dce9a97312c6a583f31ab53fd68d492bd1c420fdc6484b31a19a3fe42bf90bc9527523c3c9876521651fc6bd18b308ad340d481e85691fcd11a61e0877f22090d2e1a587f108d22a4c33b84c9099a013c82b88010f3a1c14b7d80130162492432a49239f7a433485e88db12452a4e1a596fb15253cfe48e8f1c952711a41a5801315261e7479f8895099e189c3f7986d049e621279fc89500ea132c82b88030c3e5d4427d83089527004c23487f10696200435a945b0f925e4a46dd2df21991a8e7de90cd217a5974854446987621fc41aa834b081e1fc43ee86a30996133478f84688d470ebc54984c906961a8c20787f10fba049c19c834f06ea13dc9f8932b157a3eb446d906695271fc41a586a3024e103c3ee84cf22a20d3c54946a38fe20d5435184cb099a1fc41a587f9081e3c7c3ee84689d8f15cc2b790d686e70dcc7d09045124640d21b9d4c11f7e0dcc86e446986720e641d7834f2fbe3c7495584fb08d11a8e3f8834f0d452d7e5c78fe691273fcc2b0907a8d473b1c1a587cb1e7e2d7c351889310de0ed43fe4b5f9e7e01cc5af4f3f8696103c3f887dd00ea) (q (ReplayFast.packedGroup 6 0x140c6404375a3fe03941ba803309f214142818641259e0ce40198049016201cc03884c9069a0d4c9f8932b307a197c14a8a530c3e240cb49886d11422d747a48a230e8a430a320d02700650dd6019837501c90f6e43b8bc686eb10b423c8049016201cc03880131e9e2d741a6835909f221dc2548bc6852f520481940e5852e25441ba845901c90dd642a8033052e02741ed83752912254409b813928e21f5c23a845d23aa460c1dc983d13fa190432749fd93fa00ca3ebca230fad0dd609b813908f647541ba47d782da00cc09b81391e1e42f48ea8a79050a2a1c3eb864e94f300cc09c81371e1e460c4fe485592a22154b8a886d272121560198297027204dc42a83da93fb01245414951875e0f6a42ac09d009211e48c18a828c9f2b1456b8a7915920fec24b43dba3fe0f6a072c033067251c41ac835301c90f6e14b803301ee0f6c14b8033024e193c5118ff9219242f486180450fae432c3a2988724291f5ea3883572066529c9dd983c8c9f0f6c14b809d203600cc02480eb26aa193c74180312c824d8c235464f8fae1f6443b8873052e00cc07581370272012498f92f516c2493432747358e8a432a1edc297013a0f6a327c9512bc50f6e2168479006604dc09c8049075a0ec41cc83db283603ac327868113fa40ac0b280310e6a0964436887322e613f442a49fd959e51d44fe93852cb65fb419e94c08e6b10b423c902b02ca00c412c873510e621dc58981f929461ba2327c42d0a0e15ec32789fd159d193e23c902b02ca00c412c864f22e50f6e23c828707b609649b181f0a03703d40194acf95ae29e42df8ace9f2f43a484190991fd243ca7a4d0fb21ce4204aeb90f09e7f11e4a8e4f0b8092085c11093b687134d7481940e5923e4ff41c480e50e8a0cda77cd35f21a50a5e0198049052d21c643c887110053b8644a8f0a9d9f19d4c42883d0e250dd61ba96629c5710ec8a24d19a1a652449ce42c5858a5e4a62dd0bd172b15d47fc4b078dbe2c1a576c33915d917662ec8550969b503402280411f212c462938b110a492af65c5865f2af92916869903b21fa5a7c8004a1385ae420a4f4d88f168d2666b54906e90f7149c2929423049a095443d497d912a284a491cebf1e551a463488ffa843f480cbef821e9197480c10f4893885a5b22423c87710de426a39ac73515a2504222fc04708bd1b9e85e903311b64e72371d5f723911b0eaac845f05251a462b090d48ad36284a11446988d243648879007172a42da290cb4d1c5513fe191934c89871f3c9aa43f787ee47da1cdc04727d10d2e6d98c6507fa34d2052c6430c762912037c7d7263d00ce019848900de5bec0528033099a01bc40087ab06960eec02780b100e601c43d784c9099a20049308013214e4db43ee983d09863fd444a97e70c3e498c27a913b16be13fc449406f873601ba19bc33718a64f846b143379dc23b3a037c06f024e029426484cd00660d2c19b8a2321963ef486190c9217e1d147db90c109ea3202037c0a5009e02c4038806f24e200cc2908a2307420f92290c34b006602940379271244e133486590c321921d14253985b24c6432419c834707760e8484494410da227a2037c06f014a1324266803306960cdc9338a23307a130a19bc09d014a013c019914a80df029402784c9099a00cc1a5888f24c202c4038807300de60f42618a2327f64b6c1f296fd0952129cc2d8ebf10da4964975852110ee5854931861f066e2d7c449835b0a56510479684ff957a13fa290ca23074a0e8c76e44c3a1963ef486190c9217e54dc819446985b6118683790731fe62e548414391a67e15d499c40a580661224052886f289602942308033072211a484f83bb1c7511a623084cb002602943488033069611a471d81f50dc21b7c39891451e7d11a61a584610996223c05283911d761b0cabd8737133111862309723014a00cc82b88770696027423484c30cfa1b8c7d78a2288d31184052803320ae0d2c9ac901b14451186052803320ae0d2c44784cf00ea02c402686c306b6144c28686e10a423d22052c0a5073700cc24440e787762002052c4692df611a4b91809d024e00cc1a583910ad2029419c82a509863aec1ee86c909964a0c3498d1909660e6c51190cb1f7a42f485f897d20e2010433184a1077225944b78ff91142232c073846101c6431c86280b32616540a261c2a5050a133c2618a230a1a3ebc3eb87d92f162c4a261c3bb0dc502962b48469013a0294019834b23ea19f426186e3a882432c85e90c32192236c49187450c6645da351d0cb218617fe3a290c88ad311a404e80a500660d2c9ac84c3a296288a234c0330696004c44792610ad217fc2618469009a59e4938807500e201bc85387af0a561a8c1dc8ff507765f7a351c7ab07724cca234c5ff0ad20ce4930888f002600cc1a5835b089a1434a7b86e729ea5e440258469313248ecbc4889510f911a63ee86b530da07d43b0846906e5130e3ee833900263c3c48f82a52cf201d403784c3099e25f42958a7b231a236c1d086a28bff15a4930888f00260e443718a230bfe013415296792f22456403a8847099d17fe1a585690dc614342898339072217fc1ad80e5089a53d4796942330d6132c87087eb0e8a3b3cb4946e386724984447801300660d2c1c890cb1f7a42f448f80410cc60134152967924e2) (ReplayFast.packedGroup 6 0x45cc24b4a0b843a122478084971446282c5438f238a061882505c489043a3c0424b8a230912134434a8a870c4e282c43683a3298e0f9a543c249049609b475f8b66843b122479f8289018e087426c84d7244e01544f98e891446456454382772896482c43696051e452a1e0638a869d131d6486490cb21861d146c68c532882170491e85931af10876063821d00aa478c543cb1d2c6203fa194d23d1659087678080c709123cfc268869523c657cc5438a2314160934194821c94173c0492186270c421b24448822d0cde3b72194c0c72be63c041448489049609b4505836d1d7e11ac194843b1f3a463210ec0c730be3a249d9821d09892a1e85e90332aa225bc4b588bf135e2a1a8f1d47104ee050c9058ebb2dd12a1e85e8f6f1ff248f462d8a390eae171485490710b3a10ec54351a9a352474644888530c3d46a633b8b5b2ba1469e2df8d1aa32f141cc4b518d8d2a1b243378edd042a52b28c1d705280545e613b86210a0613628bbc22107fe4bac2dd8c4ea2e71fac0e38c54a2bb0ef4400514d80b25e0a446c1ad27f649ec16647ff8cda1b74ae89789111a1ffc76796390f313d1ebcc8f46a297149c263850ca27b40eca5290d284af093c12b81e09a33346481d513b8512014406394b522ae469a885c24d25614386ab28bd4a14f1304040509f9e9a0b7c7d04f6985a63da284dc861120541a6bfb8f5ea0a714ac813c1212635161e81d8f7705be430a288c5870a21406e4528fef8e8a1aba769c2891da53f7e3389282965f2c4c1f54b23829a0e0230ac5e5311d089e5cc8bd508022f2a10ed5b30a12089c10e8078831f18540c7859a95074d747af4a1b96462a0c1a08a1a88c32cbc9f38eff07421fa42308c549f0748fc8614f4f87762cbe91e8b2e9e931a5c9e44389871242f23edcc55038e3a8a0c3c87d030e1f6a787cb1307cd3c2e86e8ffb241e42aa77fc1c7038a3d5a345c00d0d153b4e3fa879d1da64634b1c86e103e93b4e14486e530d911868fc82d908c13aa6b9292509d473dfc7af83411e9937068a1933f0ae60e6c90b876720620b7c7b64bc7807602425b0c66f0fde1fd43d38bda965f0e84596cff9217a4334b4c90a8964319bc3644ad78de632fa567d86d0dc21b948c64735a7f61cd2564d4c709a12b1691384d894e702341318a72950f2cbcb024a83965a3e0a3cbc2b70326008426182cc8f231e5c316879094f34d1494c4a498e9a45e4b0b484b9096499251dc6f31106614a4a6c6011da5236e4b7800d2a1d10de0c8843691272c847ee484b8d2a13423bcd13d26351cd68a89697013119068ca91510b6216cc34f969685933a241639605059206d493d45dd822e5ba22e9d61d0a491666325947289e3181c2894475ad863afc29f445f98322e9c2df8c1e872f197c16b868929d9088e2af85771fdd0866025822304324eda13dc5bd1d510886110827b0b7616fc648427b993216f472d42219cc6324c2e08e548407170462741f78fca0f3a09cc13920b105962af8fde8273157c82940eb88be0a6a074c3790e6e5d8a072c1e90ba5027625d84f080e31cd48644033aa2e00cc075807101ee004a038c03301d603dc0198049016201cc04e80e500e2132c3f787f50d6a03ac26681f5160e0d4c19c80e8813b01c404e803301d60d4c0728033009202c403984cb01d60ce426691ff04f60ec4511891e813b03943bc83dd0cde4fb40b24071806603ac1a980e5099a03ac19c8033009202740388139099602c4039984109fa03a61a68f1c80e300cc07580f70066039407580e909961334024926101624edc03980711e16498c1a98339089a0d341018f1d0c0211d2038c22101ca02740198049016201c403993b701d613341a997df0fba0ce40fb8397288a0e347fa8399123d0e5e1cb83990f5d088607284cb013a00cc02480b100e202649db87dd01d60ce426685590b3616642ee91fb06a607de98788cb273a3e7a04ec033013a04e4320822103ed190604e8033009204e4058807324c203943bc83dd01d6132c2668353067247fc13d88928bc321bc30f427b849607b45ae8f1d10da13f430f409d806603ac13d85e12306027478581f783ee498a2f0c03301d60d4c2f040e981d2223a2f0c03301d603dc01980e50c4e21b431091ff0ef20f740758049111e498405893b7243201c403985fb04063bfc44941f7806603ac9f6813903ee0d4c0198049016201cc075833901ca13348ff96c310da28ec511842d123d07de07284cd00d1027604e80f081d700cc0fb933d01d511d62f08594866b41a484040eb806603ac0fbc139204d03ae072877907ba07dc075866f02cb4c5c3d940eb8066012407287791d4e1904075847504f6027419a8ebb1e0213344a695e702ca20948ff88da82cb37040b248259d7619b4412884b0e252536019847504f6190419a97e306ed0cd601980e50ef211d413d8ea71d7601240398f1f123a02c4b5e80eb04b200c40fc83352fc64bd246dc42d1446236c24b925c84f7094c09b827a83ef32bc07280330ef23a9c75d8049111e498405894090c2a07dc23ac47508f210b479f41f789961334024894d24fa166c0fb866f149257e24a8c7452211039607296fb12a127f63a2900892a300cc02480b100ea133c07288558a06610210dc225043609623ebc40f0f5d0dd6751960481cb039401983750c9f))) (q (ReplayFast.packedGroup 6 0x11d69718e51080611d2414c8290ded17ae26e85ea8deb18d437a45f7807601942fb4b7d96fa424a148c29125852e26185807896fb4ad41ff83f11a052d8686590bd20661d7c7de41d984e607625a9cb1326412d1e1818078963f3c4ca538eea95fb0064b3440f981f203b48ab4acdaeae4f4a12bc25709b12b266848e570be639722c9d4951031095e36282570e1601e2113c593044d095e99a8256958b38d41f98e5a950f0fec2008e2094cb22145be4a1b96a62f2a3d3c6d10f4d1c8e80090b10e4643f2505cf91025e40024a2d4a71f4123c686994a72075231e06f8871963e33fc61b83fb1a1d214e64191169053468c250482584aa4762410cbdd17ca10045cd47ff8e0611aa3edd67b18c10ac607e82b08f5f4454a53904a84af095c3ac434b91325b0a194c2a50d01095e360889928e2004c24483290ce2490cb79825704961d6c51196fd1a91095e19484c71132187c39d8256865301e48f983290912490cb79824b1546288c94583ea852f0a5c85e43298d76226430f860700f244e455196f30f12462c9bc9471002635242688329056e20d402897090efa00842bc432980f244e426891f3251651c40098d491132187c303862704962a8cb79878923160ce419485b50af2007c41a900d0e761e5ca67955f06950ca63b9877f06511e9e33291bd05351e5e6ba8c4d0b7e35ea373d2eb307632442018e5a8c0762342a745938b260ff4301459397460ffc5d74475a5c6323a1a5d0cb217a403c844421d8e5a4f6a103c3bd03bd063607d805c80f301e4103897d0319081e26c818d112a4a1410e818d80f20634b798923230506360c684891d0e081c1a5847522f204fa23ad22713e601e40c68bc32186141491f434b80f2081c5ad8922840f136403c8923113206342448e872d86081a03cc475112a4a140c680790696489c4f98475112a28ac6988801188606a42de85931a5d11d61a584750c9e04fa23ac0790696489c4f9818d1a6e12246958bc308ea48cc8858273149e34a4a01850307ea3e0a23ac0790696489c4f9818d09123a1c7444407a23e1f9489143f79b5260421a5c4d900f301e4203933d049a092c8ff86c12df6612cc2097e7098e489c0c684a70956140c27a914b08ea0d2c1fb8e852f4606a46218c5f173614bc2c34475a1963dbc86190bf20663ef4860923f00722992203c18d00f2489c26384071fbe533c69b86710d92129c75f90251a5e34e43c585c122223e04841904508c3199440e4407a3fe063439d96f3312e3a1c12bd0cb218642fc28184f51f7a48fc7db90c080f301e444a928500f20876244818d2b3e4cf4c2084d1049617ec10383f71d0a1ebcacd9779309e5812103c18d040e06a462d8c60840f231c48f407989a21a54103923303be442c12b82732de64a6c94280791d4e01f4437852909d63bba103c4d10d2a12240c68e87043a081c3648673123d081e0c6873b040e3c04373421d89123a1c34a8ebf0cde1b2444c9243237e5b0c23a824b2c0a52fc79a90bd218a41c42ae8828831b063410e897d09b20634c25818d2df6004c360821d0cda4cf4268824d049e101cc0f8b61002a516c71d97511f1a5e22203d6fb00261b0499e824f0ffe092c12498412fce101c244866d112a12544298bdb30a211ac5b396c30f9a1fbc2238ff50746472a203c50730810e462038945053108760c68895250a08740c68801112a2b144f990571032122491d88711dc21f741c88855151a593cb4a87a7077a148499c86f3159a3dfc8218b470cbe017ca7e439189b208760c68895250a0874244818d2df6004cbf38ebf08d64cf441082490496566c230922707223d72230c489031a5f9c75f846b267a092cacd847730822254b61821d0d6a2a348a28ff50722131c2558ed30132516c8a182150f92157c92d879722063de483d903d0cca071c40e43918a1a3cc42b4985e843b3c0406b8489031a5bec00988952fce3afcb6195b308d64cf4c208f8f08ee208412585fb2b362d1ca67909703533bfc91e418d843a06348c1821d031a06a424484d92352489cb148b5b30b619dc2808ebf0c4211acc28824920d508760c6821d04ae5bcc412421d831a19b40d484891e7e209439d947111321d4435992430026488cc4b824910a611aca148b3b043a288c10392272352125210ecafd20d9081e7de90bd218648fc832866b0cce40cc1dd90cc83535cec8cb8922831b122410e81bb2c6648cc0ef910b04e605b41dc81e1149e06541c8934b151a06340c483bd22861fa40d489f32c9e424c6c18d511af62f543e3856f0abe037c1098f4d1f4223c401c89a729b616a20d4ca8d22861fa40ef8489221648cc1398a4f031206349a581e1035258ccc4494cf212635ec5ea856f0abe037c7e482071f8d0e4610e827303c206a4885923303be095c24491d528064a14306886b1711087610e8391228a489c1dc83bb07422b242304391843a0e44505922713e62a34b2787eb0fb5282e26c8391843a122409f8391244e131c5468a2327f6616c2538a0b04420ff420081c717aa335406f8f4c9417489c09f985b094e45dc62a9241213d0e4610e848909a2282c75f985b09e23cc423584b908760e4446383bb1dfe5f7c5434391a67e0e441de91430fd215cc6e092ea87230e4450d8a87a2ee32aa505ca8d118e3d3a10ec21d14162b144f997b52fa6) (q (ReplayFast.packedGroup 6 0x48847c0482387621c2c22c8822a3db47b416752df8f9e47d296dc16b0492077215ec6b9057a0c1296ac033144640cc83890c91ede3e0c84652cfa59e1e74c3652cfa04a4992961c03309b14af692483050d42133a560c2f515820bdc26b4833910220ca95ad025297e17aa958c50728054abe7db912306e504961b58124956315e426847e383861d5a1c3c89510050b1638787050fc60e34162437986f22ac41c344bb89765052426c58f10994ab645e800d01294aae32f95330d594a563638800a4f73274654852f174d486673c8c1f0a5e3a7254cd219153107ae2b081ea8987103c26150558c0a504214fc605053d1b6603b90548bb71b642ed4a2b912a28aa198c25306614676302919c99ff02b4bad436f8dc20dba5b8c40b19fd2ade1458ab696cb004ca388b7095a7004ca388ad283fb007c0fe45a788de169a219c46f086511e623c8b648efb18f43be5267891a544292ec027272d328643b8ca0967f21ac59f438f85160e3a46ec56111b92abe2ba8aaea4b711c49b54eb38cce3aca925c50110c949263368434a48345ec5c351a9962646a291fc825165d48f66db8bdf0a5e370a3f1c38d16260fac92387e2a44b37146908e5b1d323a74750888b30a54866200978ca42b2e7c54d852f1532328a575caeb1be545ee25e917aa25b21bca37505ba25a529c82d520d962647d2900c1690efe47528fbcde92ef637fa391d0c30e46434a8fac82507d1047e32d8573023d0dbe1b796e8a3c719143e99724a3ab4a5c8ded24722d146a641295aaa3474a5c9ca4345814e0d1243cc86d10f145ae01989f2a16b27cc94194ce90cb219426c505f9a0234841fa8d089fe32c4cad54f9790da5caa586c3ff07f22fe2523d27903be029cbb042038406360c2de8c54840716ec10142238446417c2b08ff0904703ac280984109cb139407587958a02500a272c01301d619dc27b85050e0a1e542168b13069e13945ae84ab104913963ca8033075e03ac1aa8399085a118c27b81211fbe14147a583c30e22140433b83390dd6129c2558b0d148e47548de88230afa3a2497982091e9a3e842728fba961b004c350807f216a2c345bf8e891ef217cc6a84121a2fe581409045438a8643d25afd61d0a511e5614e8b5f01d6129c16885010a0a13dc1d780130cee0ce4375941f069e45ac18086b91e965e4c99591a316fe3e5c33491411212274c3b083ef08c60e643ca8a5300260884698861f0c4221b4435886f04921e042928a69235145aea0f84a703ee2dfc7cb916b0fca476674e8c1f0a5e39e4871c5e10a49208e7e49107207e3dec41190e2948f3ddc86f8067148d4756887904521d23e044118fce948f43e480090fd21d63f1481d90b10cb6291a8decf571f22401c7fe88231fcd2d7e17a82f709ae0bdc17a80eb0a020d3c30f86212ffa2d7a8d4cf79234f14e41b051a3a00243f47bb903b20f219a48cbc1c3103946360e18f4c83ef400487e903b21f207dc83c50b38eca1d9c859516ba1de41fc84a8fe921c9426e13981daa10b45ac7e5505586d60b1a774c2bb279d3b967bb903b21be43dc85890eb1f8a43d401c80672b892ba67c0922121f9232e0af8a84843f187c574862081d70ec41d688cb043e0c0468192130066075426583390dd60d641a783991dd25f7c9019085169a3efc81a90cf21163fec85580eb091a01b40a6909a9aeb35d477290590cb64152465c8cb099d340e2108d02a2f704742955179a1b2520482051779fce529c7fd437186420dc283dc2b72eca15325c3c031023a2e1a465c3b120f6232a8b9d0dd273a411283dc21f015e07540dd840d22a20d5483d5159a1b2401c8879699216d41eebef8339210a41ec9ce90451fce5a648a5c3992061232e1d88359119541ee86c90dd206a07dc7fd48cb843e00cc17d8339075e0d3c1cc97df169a4d3c7dc88cb0fca41ea891c55f2529445e86c94a5208102b60569115815600ca7dccfe7273a3fea5afcac12efd2916757852f1d191a462c294be843f0ec410f445b96be5294348421f8672116c3ee835506b2087a22dc35909b20ce41a7884b05fa0b441d797df240629147dc8f89016e116a84fd2011ee1424e822908305aa3e02122c24527f134c66988c3a84f7170413d4f078b762ea243dd4f510f5087e1d783991e96087a422ca4b264520f641e88451e0d4196bb7859a88b7419422d9034a0cb520483294a888b7116c7af4371a52e0dc2842d021273a41ca7dcd08b290240a2776c54f22093ba61d783991f6e53047d08ee91dda40c47f38fb9206d41ee820969f21b141aea60900ea0cb04bc7b84f55807601147aa500fa06a43641718f709f6f4114a6090dc95832b04b0241218a4e149409097ee9f3b52948674f8da08a529486e4f899f4252047df4f799cea306c72b80251d2d3d3e81d90f905c63dda79fd29722d13cd681f910705c63dea467c8cf22813cc638e89cc823b0474c064f138e3a1c6c69d4eef90f216d2420cf890aba15cc84282d520bd176e420877b0bb53bae42584d89da72f546b8852f1b193a2668f8d09177600946894dc1a2b20fb26bacee50cd2197c89a4d519cba3a7c73d802518412db62978e528c8f2db432347d590da1f52347c0150d1d1f5643988770fa934c68d38d208a5b45ec2964d03884600ca43cc87310ee21e43ea4cff881a00ca641c3ff187d) (ReplayFast.packedGroup 6 0x2f1e368974897274da46e64b4196820c325c0cef723f92cee143807f00612cd67738b35226a19848994b358cb2196c89b4b1f8076517c5e34a8387ca0fa434f92b6949350fc865497d90e621ac76749458e7a5aea492d0db26ba410a467c25502d60472425c91d251506cebf781b2904701b43b392668dbb54c489942bda60e56d458041f7876207dc36e830105f61fec06d82f501060b4405a86eb07de10642108399075e5f7c2c982bd0eee1f942e18dc51cb6307c74e888b28aa00940828e7927ea38222e1c3af00d1036e1d880da82af055c86940db8dba07dc168830105f6036c39d8ed50b851fee5c090350cbe43623cad0e5239241fa2e1c59d0eee164c3f285c28a9b009c2a3854c8eef41049ae90d88b2743749ae904481b707dc21091d1016a07dc36e82f50ff6164c8ff80db05f6028c18080af01060b4437583ef30b25514c2d84c51aea0ebc9f293f507325f7c22f82bd244a08843ca888928aa041463885bf1c05164e36e87fb03ee028c180859281b7036c427877701b51fee0fb86dd0602133a06dc1f70dba028c18080b50026133c2c9859930b25b0c9f684c50ff621bc12680db0a511fee1d784128fe74d74995479785724fd23cacf8d0fca45e236ed1d10db91dde1d797268ea725147df46dd87621d4c05a8599075a07dc210841905a21bac1f7801307320ebc20984d930b64924b1596450dba1b6c9f18b930492094cbef88f10c4214a42f68e891ef2354491e880b1d961dda3bdc5150a611dde72d8e5d180e395c59a8d088ea73e8c0fb46ff8dfe435a3a8ca831ee10af615e90351ff6588485542bda6ba0af482246ffa6ba40fa0fbc1f70dfe1fcc3fd8ebf0d8219b405a870faa2e2f6a385cd0309b11bfe0fb8423258507de1d881f710de1c3c942803283ef1c3c01994570dfe02d4387803308360754bef8b71228e0fbc37598591e56166492f81f70e1614e43a8985b28064a142fd887f0a9e3b6491e8d511ef23a241b09853180d1d46387803303aa104a385c6ff016a1c3c019841b1e56616405380a1039e004c0f88ec324821c2c388c86d25091c3e37f8eea8e1700cc91a95e2836721dca0d83ed03665252384cf71025e3efa37fc7090dfe1c16b7980328e03075401946ffade613643a887530d6619b405a80130e02102437f8b131676616c2354701a3fe10b2162c2c521b90d565ef8be50b822e6a162cffb2156558c81a42bda6ba24947f340b58e2202d2075c015004245ea05ac0eb12fa02d2075c2c5016a1b1c1a7835500261c2c382870f01d65e2418680a90e020af49669057099e578c0168f3e8e030b141aa80b50d8e1c2c075830d0152028c1828359069e004c380884b1002133c322877329a646541ca956901a24c12380c2c506aa02d4363870b01d60c34054830506b20d3c009884b1002133c3ba92df29a51396b0f8c3682af15d480040b5858a13940ab80b5077a3a0205ac355058a139405a941d0e1613dc0ab867506b20d3c0098459077a0e943828501094e12aca5f920d08b64c0c54d8b9f21c614bc90a8a990a8731f4647445b9f8a43ac800854321ed02d60ab84e5058a0b441ac835506721bac009844d08c60ef45c2884b0f421dcc22d8f891f7207146488cad191230ecb0f82090169055e0ab879506aa0b142728157283a13dc1688359069e0ce43bb8fcf24a64264879904529d200fc38089848eef0ce41aa834f06b20b14168870b02ae13dc272941d0eee116433b80130ef61fa43828501095646a487192148ef73ef484490bf20664304334803f0a2e233a3bbd03b1f8a43f486190df0cd200fc3f491411216241445e88a527aa3ddc266956f21f1055e27282c506aa004c0ab80af03be48cc885830309a201fc1ac834f0306062c01880d509f6500a0abc4e50e160d5416282d1067244f45c28f8d0fd22c7c231845906b2004c382870f10464f944258761255e1e5c1b9877b0eee5f7c3f895750152055a425c705257a5e4a411c7e9002648541608ff1049609549f68621243217ec61a912289cb1c2c27247d3a466442c06a44e588b20ec42724701921a0a4a290c1e72dc90b1638882c510460d641a783550e02133426587d30d6a1f7419c80130e0a5e4c29081f50ec23c747db837309f63b1a3e9c2c50e02132c01984cd069e0d5419c96f32806484c27d8f1c8e030b14336882300261c0436087052b3e5e24967945a8f2f156425383728a4307d471d85208e03208c162866d069e0d5400987010e164994425924b0d2a129ca018a530407080c3cb47018cda42d4a6787010d661d4432a85218a421f4c7a445218a423d248b482552df91486b9c9250858b0b142908a47b09600ca50dd0f920760b8486142c58a4200cc05380a10e16208c1ac834f06aa0ce40099403250a21bc27d8501148e0b1450d8183077a60f45c394411da50b162678a632c0a0b14a634a1ba25e60a41de9490908f21dc8b44521a306118c411835513e61c2c1ac834f0dd6119422c844d25aa1e0c1d284d709b212bca6384f7179248fc4238a5b2d2a148450d888314920c246a5523f8dd60d644118783179213dc33a834f0026288c38284ab247d2f267c18bb317ae2f245e58261101a4aca96ac4590e16208c1ac834f06aa004c40084d709b219dc382924b0c42187c125824d10de45a4b028b2f25a94b8e2978ccaa443)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10a6431842888f711ec92e51d5851648028bdc01522f5181630291d4959b545c5664ae188562b8227fc28909fd14b629695c6972322544018ee1172121a623888810f7a21a24e5c9cb0fd94b0e55193f8886b1afc21a52bd84ba097c1308ba2a57319b4b7552b3815a482a957c5071fc14a2e7b894a721ba1e3448588bd038e025a932c2d1006549567be812f21f1492e6db86f31cf53d6e01c80431eb5492633a80b50e2548fe1e08215297948f65b883c0a44b1d1428b91b11322279290ac0b9006a04bc25a9688a41b4f7c92a93cca3fb0b943f581c724ad26464c88530a3a3071c16f8ee2a2fb481c03c492b8cbe1d148be8e7e896b25c445080670a2e24ac25a51cb84aa0fa45b143e7a5320f9a65cd0bd0a66433251aca35197146de0768030a3074a0c75d8f0ea2f34bb466a516b8a0644228a6c0ef00260284914514787b64d2289ec30100653ab65ad875a9c7314140fb4a359d5a0fec71c49c199fe02d2299d48d1ede00ec33986670936122c1dc8ff90afe28d44b2896f12d623944e9913d228e0b44179907104fe0194a8981271f06014c1d090a9029a2704299889ea28f1b241d087dd291e42a289ed48d04ad44de44c92b8a0c715d42b69004a03f02ac00980f8a03b02ac00993b92f050dbe292836f0a4d3ade17e830c87931d9c3f28573079133ae36891b72a8133a682687452095321e64383fd08063902643cc8d07fe321a1c6c38d23c5339e3b295f099cb222c23683f50f7a520cabf49e9a476415c4f44b5b8d8a51c406d9471016a1c16382807881b72d6c06d47d58faa16c2671c82507b60faa670c2f50065337e16f90608f1b19a401c82df05311bd63a2865910621bd43c64cdd96e257a266dc2d32c95336632f82e300ce3b8a0c0c0ab03022bf2660c40f1d0930c646491b8963f0a1415282a306420e5427f468b8d162c7a414c66310512b2e565888e976b0bec17e454d8a9a407a5a2c26702612cfe03282d51dc52aae14e8a2295430c140194a9f807e00e47a648b185a245aa3e2c23b025608423d2d5870fd61fa48314755859a4fd238ac30d00f119f68a38714870f0e1cc4c97888c1b07a496b45e18cfa01e2044c0891862178489e808918621d5439d87c530961e943068ce9015e33041ff90c28eab1f143aa8ce08fef0f5415493f48f8b02244df8c308f4b02246188ce10c1a58cc67185bb309633a2306cce1011230c420f83ef19ce02246188cc1250a022461880ab176a225444e8ce919ba1a9cad1860c8eab0224618984b19d202ac5da852f0c1b337cb7785bb19c5176e08b912e884f06ec019417d8ece05340be424fa52a06fe01980788113022467185bd0b7e3384acf8ce8811347fc1278ce7153e18346748427112a1f34044847b10fa1e9467588832df62ed438a8cdf0a5e041c66e87c5198210845354089849e339c3068ce92df62ed4213871519be14bc38d81070c36098c3e68aa119b211cc8ff8cdd11161f146608a6b07de1054555940f15ee568cbd38cdb12be021404486590da2066c4c682472c2e02ec0df424f8c1a33a454f84270f9a2254c3786c1248622c4c4b87551d82092c12787f70bb649fc59f460d8c1a339c1a585c119c11c5625c8ed91d6e14aa306d1ff19ba10043118265110e170467096c3195e181c76c8bb525a2337a2f0d6f319cd109e2cb886f2396178467384271862460c66f8715020e14bc8bc8ce3226a47fc2578cdd302a14722f0c86f0bc25b0c67045e18bc217ec672860d186217842f6842719d61e2c4058b452dae33725a2cceb28e22ed413184011dbd109e43b8a9f19d2109c393872903ea2d12213cce919ce47f4213459790de4a12213cce910de21dc8e88c31084e338c80e914c884f16746748c312df62ed48c18cdf020e339c297826310ee0e1c1f78715241a44dc660842719ba222cabf97a725ee257c32c898d0a3a165ca4f5137820e14bc1f793a311a625743119136a41b460c66f8877070e0fbcb7d8bb519ce568c89e51fdb09647f466f9183a28e460a8fecc310d8e3304b7d8bb5011a1a94c3b913ca3a3108c40151cba8962ed28c1cce322f321bc9428c312d8645362de8ce0a28f12e489a513da3fe337289bc41d19b944d643788772d6544ce29c9194813702ac04d80329fc302ac9978fe0a25f02ac019814295632ac426c4fe1806604fa7dbc3110a551b5e36b98709f4738ecb874f89abfe4b14a234afb95f6591a7bcc88510713da60ef827322993c2e18087009def0bd43804eeb8bf21514bcf862510e65b12773c03f22813b8e01c94dc9d8f3b1c7be4ed5a16e3db41719030919f094c4674ed39fce401c1718f56927b2ff46088c2d127a2ec2767cfa11e9a0b8c7e541659dc605947f04ecbafda436a763c1c3200d2b7604992552add0bf61d782fc95831b9419942fd88324cbc9b18ac101ea33fc235842f07320bf416882770c42140cbef81270ea245dc01b97df22ee2b740e18f0a9d1309dc9964d518d5e14de4ef89970a6d2b0690583ad15820c1a6a5c03724ad228e2468067114532263308659221d217634482b484df069cbd841e190ba1fb20edd1cb078101be1f2806f269102ae05581db04de07820edc3af04de5c740ed41e1ae3a07820b2cee302c931f6892813910820b7c7b441398ace04e25f2d41b289e131239cc6b50e72481a5e4c0b93121) (q (ReplayFast.packedGroup 6 0xcbe1798f00822b024c1dd832f01260a140299459067204dc08c80ab075a3a0c29b82a705a20e4c55a8115098e13e42ee852d0c1a41dc7ba8c85215d14b68749253210614b485d460d8d56183433086428d573ddc8588c8520f118363068643a1ce42e484085170a5b0f14296460d8d9e18347b98f6d1ece145c34682831045183630690750a2e071c3f48ca28c1b183464290ac8c1b145caeb897b12ea22fc4c0800927a917767b790c3219642a483890cd217e4304bdf82830ece1a343308f64822b0ce40498053026e0eb429b82a707261ae465c83390126014c09b83ad050a51647418537054e0e4c35c8ab5022a13422bcc579150e31fc1fa8c908af32b14655411581260eb4142805328b2045409b8119015613142bc978703525f7c63f8c9107ea32aa2bcc3b9012514de33f8ed687272ed4185432f8742024ea3885370672024c2ee8117026e04640898ac10c1a4ba4a3885370672024c2ee8331022e046409b81131582183417b8393022a467c2bc864305a2049c1978f6f219642fc3329812865f51c408b8119026e0ce404985dd02262b0429b860d05ee0954198839307d221b408a919f0af23a14197864305a2192c8de8137024e1144a53853f25c2140c9454393822e0ce404985dd02260cc419781150725190ea388117023204dc19c80930bba044c56085370c1a617c197830f022a09541268101015640ec81c864305520cc417b843b2066035c74283e9233e21b42bc834323b640dc490851712520d8c8fb4643826e51c408b8119067217740898ac125d21836a8b863b0c861b2439c8078872703cc1c94537812604dc06b85372076410c82087450226045c08a83390ef20c3c08c9471152e0d0c18389211a865ebc6b745378d16044c08b8137022a0ce40498779024e18347bf8f7d1eee1d1454b8f670a6e1aaa345c6650cbe4432306c339012617743218137049a1d24496868b00ca1834840468b8d161d22496c339026e049c4968a972d4e41e2496c039024e1d1455f89410226045c08a83390ef20cbc187811904aa0404055947108762a5c183907517ca314c6a18d4f06c624b449f943d2df6363254bc5dd0c860934306c60d16ee0cc23a4c113022e04dc08a833901261de42ee8643065e0464126843b0e92019c03290e520fe131430683310816467a3bcc2d12b025f5a3a4c1272d491a2e09397cc812704dc08b812701ae5324be98ddb0d165ed43bc9605152e019c569803905c6197c4a080930e921d1445a939b1142549c878955109f23eaa569c1371bb6045c3bc9605152e532434597b5024e410c81487450a6a548c81c4779826e5f4ca64868b2f6a376ca3881272fae0cd413f868900ca1de482190292eb21d1432c952d0da23eac56a8ad3157e275c02a88fd28b200dc7f383a302be40c43b6903c8ef3049c846468baa2e376c09b97d32992045c1268253024e1de419a80650d16131c54b84f9265600e416a8093116a2284aeb908f067a43c2345c1372fa6376c7d58eb72a2e045c12682530ef2049c34583af20b91a2e0e185750d1541767f390131fe53ade19c80789bb704dc6ed830d07623ada6edc0f3026e5f4c08a8119022e044c1268253024e376c7d584f90ce24174974c30305fb0ec417e505daa2e045c089824d04a60a1c77883db057d376ea8b82d125d2019c0328a970af2417481082f71de22cee6ed8b3aa0bb0b44335968d038e125c17b905ca5d35d64b33866b20854b9eac6890913a61f9c2be88310f214b16334925c9533123c05c95c28a872a642a18ca2a57b16eca504eab8b7a3aaa272d2bd2efa1392950c035258932163f481c7078a32120bac14d02e93aa634b8ea8a3c70a1c6a4872d23c64a8296fc7e705ca55ba08ec11d0a4d4b5e7e6812f21f5190632093dca5ab51c40558c52a59f0f0c95452c58e8a04bc95f52b784c25522956d5ff0b3e26744d585c4816302b405852678cba564a90ad10f0ece42da56ec06715b9400e88a8aca9fdb0bec0194f658a2e1b3c9334f5b90ca3b5e33984d8971700dca904a51ac0a4c6c26949df9eb63fb401b8f6490af1c741b441e190ae07824d8d32906ed1bd632296b705991a0603392148b8f12a47fd86570ae64ba42548ffb0ae6195c2e387e52559171e3f284a91ff615cc3c186a51fce1a04a238967114a2e2c7f992b90dea3f9c023849b0f065f7ca23896f121a57347fc82f50b8d1bd624d865b0f061f94bef92ad0cb64ba22e3c49b00661a943c180ab1fce011ca23896f121a57347fc81f72012090480380330376402c33080730b8e3fec2648ffd20021a1c44687450fca1aa44ef89dd13b626c44e989e7248a1bd480190050b06154ca478ff68b8f3f9ca23896f121a171c8d08f908b8f511c4b589af006606ec805804712de2434ae68ff90fca171c2ce849b01563b5c0248acb2d065024147822d079229442cd8ff71ffa154c9229002a55b523c1d08ff6a4bb010c547949b255a242a900c2df2935023ea4d800d011d47d60a687672b5945ee2af97d48ca7192c329460d8bb64ada2f8c03b279911de2f8860c82c311dc0b04023804645ea570c6c715c144ee055913aa37b02b499345e1876a1782092c077024942d6056939288670b3432282870c7246f416341fd802e07f2218c431086541ee16890b48efb5c548fa44b1896241ea329c6530ef9) (ReplayFast.packedGroup 6 0x17761d6902e8b53545c33687f50fde1adcc42879917b516962ae935c8b43534c8ca92988a6b2704795436fa846617c1b745198e56508c829440392564e24a9c43e58cc6246450842e7867a55020d2c2f3250505567f080b482a7591c4ac89d512be255447a8957110a0984236861726e6202c59e93132f1e40648e6803d091e02e48d78765029e4afc4f18971133655dc2a08107148616940d089c9113e1c9457f40ebade647fc0a9806b3096515cc2d89bf01d6348468f8d091a46220429782671a26500c942986b27ca17b44368d1b1a3a1eec0aa848307fe417caca8ccc82ab348c4058d0908da021c4ab89c90e7e4dda075c15300d6515c4df80eb1cba3a7c445852f1cf6500c9f2917f02461cdc2f68e9b09b607a455d8dc702aa257c4aa94132682391a0aad2fb1cb903ae4df80eb02aa591c72c415581d6054c4df852f2c8e39244df815301d6591c0aa85f3101607a4035827322fe136c98989bd136623dc50a986b1caa220c12f87c5041e20e40b6873f275206920aac0eb02a626fc1f2852f08064f94b238e5681d7054c12f806b0156004cc258273137e021c4ad895f12ae269c49f88f505ce0f94297840328464f948bf8737095e395c74c84eb280661ac075846d0bda3a3c3e287bb24524ea471883f503460f4c46085a90eda555c0aa81e72d81100e4df989b1ce90f964df989b1d2d0b9e4ac89d512be255447a8957309602ac04381e9101617cc988978f3102136c8bf921911020b9c5b78e591cee11b480c8519280227243dc8a6685cf14e42f9825f0a5e2d5c7249285167a21b479d93730f8a00f40a7923514862a640d08e7282a7515cc2d89bf015606ec5dd8c21183a626c60d91ff180e03940558c21177602ac1f240e58be6202c0f4826112be256447a895513aa2cf410893110baa3de40a786f310b501aea2b985b137e02ac0728bbb184230745308bed08061c7408891ff2806301c2f685fb04c2591c60d895f12ae290c79d937311ea24a43798b3d06ce0da401e814900d629f2072d84b28ae616c4df808723fe500c94285ed0bf621fc29680e51a42347c6848cf31a46347429782670e3a202c6898ce50cfa340468d93710f7633344e483ff16a90396296928510fe612c04381531cba3a7c7058ea11d3614bc97d8e7b0cfa3a543dd81e915761c74082825f12be255c4aa82471252272490e8815144e1684072415384be14b4942886b10da21fcc25808702a63a5c72b8e051d3214bcb2381050e3a39d44ad89570cfa24fc4948e8f243a1eec18794871c86463c71883f503460f4c460837b2e5d054e12f852d250a21fc13981e91016054c5b78e071cb2041479d964726e62aec5a88a43025e256c4af895902da065448b895513aa426c0ee93110baa406405783ef103e299c6bc82e70d120bb2296c46d08e637aa0a9c52f1016097c942887f3096021c0a98e091bee37ac33e964726e6380c4ab873f2029054e08281e904be054c73c8b751cb619f497d8f3b26e62d445218e9312be03740a481a112aa2a6498841538e3a041440581e904be09cc0dd815311da255c107964702da392433e93a91caa069692d8e2082a71c74082880b125226cc46089c9243a289498885d50f761ef4a74806b02a626040d24403a8ae26fc0558c1318424f9460d880b080619f460c4403937e02ac60e8bed0e3a11cca2b8c213096307c440985b1776021c3dd89c912ae47fc1f2d647180d0e4e02c80510a250e2e66980df1a690a466908d09015630ec666840328e2347c35385bf1a360994a2593631db2348c689871b300e1bcc67f8088826f0a446bd8e351a2e382208cc4731e6104561d681150a0609343104115891209541d08353022a3c0417983e5022604dc17982d10156049c08c8ab51cf904668388f6f219652dc85e4115826e1362089c127022e046409b833901260a140299459022a14b4089838b253238a4b02438b824e045c09b833901260a140299459022a14b41d68255049a0e2c54183b905a209540938117026e0ce4049828500a6516408a852d075a0cbc1c58e8507860eec1c985370a6a3df43438f728a6f43e434390de8a6b049c29a910f200e439485b80372caa019cb8c4535815651c434390e7217e43a47fe874503821f9c65d4393865e0eb41c986cb0a6e0a0c31790ad216e42c429a8f6c8a6f183429b8f7f1eee3dcc7c08f6d191254bc24688fe8a6f177487d90df218643f48008c890a6d1836886910f242a401c87290b719125954246954a8bbb1774644865b2221177629a90e7217e3ff43a281c11f4d14d629a90cb2222402429bc1c10fce352a29ac7452a5a54844eb8037028a402c0038ff68727579c0a383928a5b545c1dd832f075a051c12682531f620cc444d94d305a21a0c1dc83a107270e4c7bf8f7d1eee3dcc7c08f6d1ed63224368848d2a5e0a0c47f4393872643e487d90df218642c487e909d21223224368848d11fe4b7a1c9c393166a14b429b85351ff64024b358ffc8a6f4444874966b21b914d601b85350afe216439790a88a6b42f486787e715b914b68879007216e216486c439389f2140c1c990ef200e439484a80bf006e0a04451439387261d1489f89512196444480490e70afa2c9a1c9c52d0726422485f8535218114b6888900921ce196c5c54393991254b47d389d7038222847ff95271ff9))) (q (ReplayFast.packedGroup 6 0x1aca018113218614e41d683af0762287a148ce0723fe09ac20f82908bb717ec70242919bd6024c5f6957f12be23d46798e81280617ec0b685ed167a3812135d1ff1bd6382409ec40107fe0fd46388d3d26e2375a08bc0cd1e85044e30793e519e63814b2396ab2f1d02de35280b6812733fc2ed82910c36000c0498116822302b4a1240f58226050a049c0ad08fa09dc09f96fb216a03d4088826125f6257c47a8277027e03cc06b8c8100f217b4283902b075a084404981e504b1045e0569471052211f4703811704ee04f406b936304d6205c3d6c5fb1901152e018854b1549178e3e785e28bb7186c6cc82770bb51e7e9ae90bc8c375c3430d46238f5a1e7c9be461b9e52366414894711c0e02ac638826504ee4d8c70586f30c4210c62f685fb26e63812148d3d9256637aa088d6fb015a09dc0888e891a25044608891e119e50446a388d1f0e3602ac61d8d0904ca3484444840108da0444311895b12be255c49f892925960d9c2188d010b7e0a42218c30f0222186c0cd87bd2c6e53644e4837b0862079440384471a090a464c082d10521260668d82a92d1e102c66646fb8cca1bea463ce7d118e2e7a4bec08904c2097c5ee497b884261ca4bad4f300724f0a4b4cd691af2357479c8bcc9283545c801428faa2e0a3a496d51720390336a8b80cc9257545c79046d7aa2e1b5a3ead5170fa92486a8b89e89233545c5a0483daa2e20f2301d5170c05061ea8b81868433545c10c4915aa2e421a489d51712f923fea8b8b288437545c10d48dfaa2e2c1a451d5172301226ea8b8ef090fb545c5c64871aa2e2e0a42dd517310920e6a8b98949047545c61a47fbaa2e5d5a3ccd51731051dc6a8b889a8edf545c8b8476daa2e466a39cd51724f91516a8b9206889f545c43e4259aa2e09621aac0ad25010d46a03854530490cce19983bb06190cce1a6876d06a21b1caa380c72c260ccc227920b2ea90d463b686c72a2e19bc3b686c506a214fc3b78771297e551c1688739018e035c1a683bd0776584c1998ecd089e1124b83887d10fe5c343cc85ed09fa17ec8bf83551cfa21c454d85791c5a1bcc51a8ac715c90d5680687af102e208c3fd924b0a5e0d52411d11926ba413a40bce971d3e396479d8d1e8ff7492c379852f18411e6629f9547069a584c3b680c7066611241dd866f297e1ce4b8383bd05a21de47c985788ef340341c4476d869a01e23a4c79d0e911ac6a8b836d0d611ce61a687388e93545c1448ace8e7302ac06396af0156031c39c940903bd1ce639c9547089e584a39cc2890e7209a407c89128e7302ac06393d728123ad2397c7df12891c36a8b870c8e4b566494983a30f9e06ac7d783a5082e5f9c4e28edc8da322c41a289f28d57545c8be462fa3fe4a14b7d84e48677005c013833a86e3005c1b845c788025522249c95b12ae24fc4a5979507a91116a8b8f211fb50e3ea8b826915710dc6013837086773ba49c7401d8356007216dc273122904de05a93348197032c05b833b026e4104bda85c705b6615ca3a42db816e0b6c16884c921ca032c09b909520fe00ccc0e8fe921de0d3e27a94028677032c05b909520fe04dc16d833b21b21324872981d1fd213dc877433b826e60f416882db006602ac24d81f6816f02dc16882db006602ac09b983d0376171c065834f22620e3ca3a87fb03ee00f4251896913ce25ac4d78445228a41f4aa086a70b9102de2498137069e44c42e3862f102e082416d84c90196111405b803d303a13dc995833b05ae52ac83a951f20ed18be2808493826e0d3c065835b20fa45141c7981d0eb21d142538dc2871f171c09b834f226200f4065844505b615d42b89475102e132428084f5303a451483e87450f4e4caa1a7c5c7026e0d3c2ba8571071e51d2222d06705ae40a21a7d51705a20b6c01980ab026e60f456585c703760d3ca3a87fb24d6124c0a6820528120ce49ce914a869f0b4416d8033026e60f40eb8f228197545c2e3813705a20b6c019983d015606ec065862f0d5615dc368834f0fca0d34a048205000a237c4d585c8871f140c40b434faa2e171c09b9041008618bc355866905b61b4402482d1006660f42bb80ab0196073c0eb81bb069e44341cc8b1d216e205c41891f4869f545c0249467069e111493e838e8da3545c09b82d105b600ccc1e85c70c5e1aac2bb80ab019606ec898803d0da21c941cc834fa16e0d3c56d920e8e4b04dc368904122620b4416d80330b8e18bc35585770376443439c87248da3171c09b9131007a0b4416d80330c5e1aac2bb81bb0fca196c397907d0e721b44818948f029a52ba39cc137073260f2397d5170c5e1aac2e38137226200f416882db006606ecc1e85770156032c1cc834f27d610bc907903105ae41ba392d56b216d1b4616b834113311aae09b90451426443a321c7e51fc918be09b97708b8f0b6c1688137307a1c0494f9006826f0eb409b44698b8e401a09bc13705a20b6c019928510de26c209bc3ad077651041d682d105b600cc23483b9244e0d1c1a9804d0156004c09b84f52ec249e209bc3ad05a20b6c0198469074231ec33f83bb10020ee49ad84a716fe04da234c3b9075a0eec1d084688c1b05ac2f4985c8bbb02745af446985a20b6c01981bb08d22cb22e3c5c720150b6ebeb82db0bba0b9416c907e85b75f5c7b38f7d05b6) (q (ReplayFast.packedGroup 6 0x153c23584472f46116c5bf81a924f50a5e24a82968b434a642d585a081b707dc280921f016a19dc06d95d130a2210c12486208c9f14bc73d42bfa1c22c3456940818c9e129c28194030ce20154263801315e20d641a6846309f203bc581850301021b1c35c86c508b2119457580d70d4a1884c00861f049221b4435886f14d20afc37484350fe213941108b7f00d6205c22f85791e8e568c90c8c9d0b7e39ca040c5033082140ca01867100aa131c0098af106b20d3423184f9094e03bc5818a85099a0d4c22c850301021884c4b861f150e0924125824d07ba21b443585e92f562dfc2a78b5d1fea3b0c4e74b0399425bd2542c671098e133434b850330822a1a040c013075e0e8c0408a850d1e451c57fcf490d361cb47d14a85b1120f6c3cc40818026533c040818302be2a14c208202810300c40c991572216020210ed88926364f6c10e86052df25c3a578caf1045a58c2578c4f900aa5a0c57584cd0ce21bf4baa85050a06129c8ff8aff16062bc436280d706060ee47a28b0696071bf436286b915fa56ccb41801301ae0bdc5818e81160f2dfc0d48ca9193a2e9c79c8c9096070e8c0c986ef228e11ac16796112c692bfe8ff850300aa1bf4b4184cd00f22bc675f861f10d6210a575c4c709f2175e29285d70a4d21eea11887a95cb103cc444add921e0514aa1940495ab226456a4adb8066095a56acb5b237d254e0f3824712a610e2493d58924b10d0e06f83432456249a569cbd5181e0fc45fd4acf95e211aa189d49b121600341894acb9cf632942e08e8c958f5c0c7c5475d96b61d72562cead0eb9218e0c48d2485570aac512886307a91fbe3f788df0c312b0609786651dce4714485800b18612afe6de8c5f080236b234ec26704c631722bfc57f21b10f9e8cf84c50d3a0f9a55ccaeb18d2375247dd3af11f5248605786c715c20c3244bc24927611546a468078882357548d843ed8aa247ec3018021035e5fbc1f6411b823601cc1388ab503ba3c7c92f81a70c8a117422c928d2d96409444b8920823707540e580730746046c03782c6823701cc055801324520e8c0e5807304e224ac08d841108652ad613881ab2bf5196e32d82e324b9248e3f28043151e538c484863313a6530a1abc127016a1f7439d82d112460d5a552c4a72a890d5e35382d1024e00cc7be92551f960d5c71c95a4952f35a46b885bb1ad52a1ec4b86c909ad2a0e21980ca91ff156447f910494fb45a498d4a61a0c63bca51bc65112ad28d60e18ebc867b444419e90989157242431a88aa944f00e4bde4a1fa17a40cc8668a371ff1284ea589236942309cc52749e99df6281a4c1d0ab21aa41cc4c190ce93b3031ca0449d189d2174a4e7cf6f218a3fe40f590be80070d74001924681f303e40ee49cd860a0c3403991ec93970e7c18241199e320462434cf1910d1272678c89ca928b3c644a249c59e32493a4d8cf191e8126ae78c9486934f3c649e548fb9e3223ea123cf19048d236678c88d893333c644e849859e32273a4c0cf191399212678c89c8907f212441f844e918323047cf90349183011c0218ffa8f332adc97847418eda00ca397c111002646da355c0790d8e1c5230dc21b08d5186633787990ca9185e00086988b6709cc136976486a33bac43683508b6316c47cb85b286a321ac1a8460f8cba128a18dd5770636261210cc21924c5176e333963f242e259c31989d88bab261c4d9851d10be175229ec8310ade112a296ca8d1f06432c7b7903316c2199426391c500ce42fa148c0b9096909aeabf97372c2d054e02191910535021e0558013252e0c848ab825880d701ac0a98c71010e09ac6f583f31bae1f3c1fe8d3d07de29aa135c08707de1222043c08701262fb40a98c7104c611fc4af895500d614b4679826b30823b042fd85391d7e3814bc78e0a84d701ac0498bed02a631c4131847f12b227544af88f512ae11b4701826b052217b4c20429182a631c40ce852d19e601ac4aa88f50fba2bfc581809317da0a4406c80dd1d7e382cc2088850bf6381459e978f10164064521816f0a7a47349a387928a5b5f9c035429180d6024c5f691d72fce33ca135c15318e2380c0ce861900d6024c5f682632fce610467985ed0f8a23040f485da82ff135cb0280ca82a7612c035413d8d8e1aaa09bd1f1019504c628081f682270b44213406b80d6021e8ff8dea80d709ac035873b1c12024c5f6826711125bcc44c8c71010e34f4241808d12be23542df8e030cfa37dcc4b9223020e17b4679813128aa3afc2fd8e0b02a63812043c09300d604dc6cc8bed26f23afc6798e0b01be3cec70285fb312d01ae70491ff1bd604f40438e091c0e044c638809317da47fc6f5829100d63664abf895913aa3afc70587e502fd021e0898c7101262fb470391ff1bd60a44abf89570a5a382444380870a5e1d046fb8ebf0cfa4f947058e031e5e3812089c06b1b3247fc6f581131c0d10c605784d68227024c5f6826704e64c5ca018e0b0de610c2035c46319e609ac03581131d7e382a089ce0723fe37ac0498bed2afe25644ea895704ce14b470488870522183c96881128c1f024c5f68267110e17ec2188e050c2e1cbc80c42919c0e47fc6f5809317da3824ad181138b7e37dc33e8e0280d7381c8ff8deb01262fb413583391c1231c41488d3d0d4e568c6fb94571c16) (ReplayFast.packedGroup 6 0x29f221fc07b04aa0bcc53e443d95aa4c6a1e4c43d05f20b4437c83c9043a3fe421f903306a306a40218350887f10f416886f9079208741aa443d8df2081c0df43c985e615421bac2f900650d568198c5b0f3d0d467b784c7217e53fc45b89052f760cae01690ca85330b443bc421d8df201ec103815905320cac1aa821d00f20ce402b891e843b0a1c0ac807b00621be4103829906aa4c6c03c8321043a19b433997f0843b4c6c1aa8079050e0872195c35526360a1c338805900f20876018832104390a6617c82f3040e01ec37c82870d7e0b440ac824b04a20a640db891906a20164263803106ea1f54325832b0c090dd602c85af0b16616c258435186a216b42684299a0660a641a890bd29f64d742b990cc8533092c01686210a0614b2103c6f90d2e06eca1582d105e60be41038f6f2066433401c86690532242c45e896d2c9a42f426394ff217d081e37c869728560be41034351a06643142d290bc81e303c4c0b434385a202d429642e9899a01e2167c66f0d621e6c14bc00322d109b674e8e5907fe5a6c2008d7926e232a212dce9703d22aea129c0471ea9085602280431ec507f62fc835083f3154cb4794bc83ef041c32841879112221475741659ebe3e04b548f6c82c3010ca8d809480db01b43b4869881b753c454740d5868240e203ec951220d01d61a08ac0805b616c01681f700ea187c44880da80eb07dc098802d80ea625c27d8161052e200403a924304da07dc05a88192882625c283824d0496092412d85ed0e521c9c43a8877226e206c44c96f300261c1c1a582e90a02136426795e3010600cc777802d015224bc2d99375139a5f7c06a828d1a42307c6e2830f068501d675f985b02c20a5c40081f7016a1224009859900fa19dc95c8679099e01d412985070c0e17ec27d8165030e00cc55088b1015211ac0f881fd10e621ac43a843f0c4e1df4126916929a5061e400801304e602bc053976103ba5104468837503f105960fb82530bf602d403e92b902c219dc267807530b2616c14b88010026059413980af014e51040c381f9819633546c68d8917aa34dc51d8d90830f50acb02836b088905960fb825309f617ec30380b530b6141c0b0807d0cee133c33c92b90b320a5c400848900662a8445880a908d6110c21d842f042a234415b81932f8e505c0ac847b2e0245fc30e818702ca16740fc425383ee02d403e92b902c219dc26780750cf26164c2d82971002122400994030c3e18840198aa1116221b4435886f0492092c126846b159e24c4bb3844729a6276419384371e86191c0b285930eee42f481983c9215101f60fb985b02c202d424495d130a201f403c871509ae2e2403f87fe80fb07dc05a87130db657442cc801302c201f412985010a0e17ec26782cf04e602bc053976103ba234432042cf83ee094c2fd8607016a616c283850100fa01ccc2895d102c20a5c4008489002600cc16880a903e207f2129c07d00e607dc05a98512ba26164c2d84890c426004124906d059d01f60fb80b530a25744c2d8161052e200424480cb00fa132428084a714a6500c1018aa101461ffa03ec1f7016a5744244816101966144c2d82971002133c03a82530a0e181c03e84950c4d094e0b084cf00ea07dc05a87130db66144ae884892806188428580331542092c12687030c3501f64368161099e0a5c400985b03ee02d424495d101961c4c36d971730a2616428386070bf6187403e84c50a5211ac1298255088e50bc0fe407d83ee17ec30380b530b6141c0b084cf30a25744c2c82971002122425c843d04a201f40fe443d83ee17ec30380b530b6141cc2895d10b32058414b8801091216d4468855503ba059c0fe4297b0b619d40fb80b50026058414b8ebf171210f4a858819312e490c44c881b0f12200c39485010d22092c77795e2887b3afc0fb80b50b3210f414b816107762a8221ed84b137e474a14bcebf0cea07dc05a848902c2116c38a807308d60a5c1d289132ba2166421e8447112a09249f691d288b707dc05a81610bc20bc426b84d900fe0a5c2809841154910f60fb92490db602d433a971702c2187c313870f2d8614041269545289a133a14bc67503ee004c0b0950b1032490c44c913710b63524ba7824b0eea3e2a0b2c8c702ca15e20fcc7af224a48643d294a710a505860b081f7a55e32020b0c45b0a0207dc2fd86070a0e19b45ad8ebf016a6144ae8985b23fe07e4795816105a2094c0fe80af221507f605a954503ee3d74235906d088e0e8cbbc91050af20a5a0fcc45b0a0207dc05a86c7309606fa0b0cebf0cda2d6c05a97172ba245a48ff87130db614a422d850103ee181c28398510b32004cc2d8f2b2a8a0b4424a862710da058412885ab08d607f421e81f92d724dd42da8ab10d1e23fc0d4927b0e4516ae057923282c307dc05a80d51eba11ac836816126ea246224ac0b52a8a07dc12482731eba11ac83684470ea60e8c4638a1e88b73afcc2d91ff2806187cc20862110fe21b4124824b049a036c05a866d16b65744b8b87130db614a479584e50dd645a422d84cd05f2132c28590ff07d6035c5cf8a9b0a862ae4297938088b702d43368b5b2ba25c5c38986db0a526164795985108b656cc7ae846b060624c4223445b96b602d4c2c80130cda1c4c36d8a6930a21664ae8850b098e129c2558aa50b6e)))) (q (q (ReplayFast.packedGroup 6 0x10ca117c13120020eb4861857706363ddc117804521a6133487c881302a90e7628190f6845f0eb48618131045e400218dc13120020eb48618037045f29bc0aac3a1216104c61dc831b026208bc0aa903b21f2197c1de90fd0fca0e8c858948f140a27fc48688a529e655bc7bb84c921bd0c6e0aa90d3207604c49ae822f85a23d3c3808a1a82ab0554a488131076e0f8a0aac15521ee15bc1de90fc82ab0ebc861815521ea08bc87e850121f613d487586cf0262286c87c87eb20763c5c2818fc5154e39fc98492ab063622b43a1873d105a1a1c3429617131a2602117c5fb0b19055609890f9075e430c3f58a1b2076156c2af90f721fa140428183ab21f63f1455390b1007e27a4b398abd0786437c83c941d22a104c681d813121ea05542ae855b0abe434c87b90fd0a02140c26384cd21f62a9c86f8f770cca019c8e883b72185055609890f520760ebc861815521fa1d9433487e908b61e4c7bb8a03099a25b421f4155a0760ebc861813121ea0eac858815521a63e2486f8b1709963dda0aac15521ee0ebc861903b0a02140c26384cd21f62a9c86f8f770cca08ba0aac39d076e40ec0aa90d3218611ec58b8f7688f702b4025815521a604c487a903b312611ec55395fd299111ee1ce8b5b08f6125636d8339109e61c223dc39d0cde0554869813121ea40ec875856326ba42c4168911b02ba1dd434b91a310950e7681d815521a604c487a90fd0eca0ebc9a190c282ab17b409890f5207605541ce90fd099a1d947bb845b075e430a22dc6690fd2524c3c6439d8262141426684f7098e0eac7724155826243d40aa90fd099a131c86f839d2bfe0eac858439da0763ddc01c89a3117e0edc861858727a9055681d90fb0cca04c487a883102aa280c8bd4155826243d481d90fb106213347bb85b92186268426390df2bfe0e748584131a07604c487b815521f60ebc86183bd21fa15bc3f488310f22280c502896d121a1e347bb845b099a434a22dc047094908be03391d082ab0ebc5ad903b218608bc2c58505099a131c0aa8f7700f21aac86f830300ce545487e87730e1a5512117cb5b0cda04c487b903b21a615b4117869726ba0b442c3803314c6484c425804b03964a4c563872506464752117d03b22364d72098c3bd08b611ec09890fd2076430c009850121a6011ca48866d26ba192468c850722361d84117869715e511ee05580ad2fba04fa22dc3af077a43f481d90c308f6434c2668f77098e116ca8a447b877a43f481d815f0ae64d749ce82d10b0e446c19c8aa7299200cc025869722aa44ea22dc06721bd113e3f39672888b0ea40bd814d2161110e2818fc4887f511c869443d875a430a1f1ca1b11e10f7e4b788bf0be10f263f385da859f0b3c30743559eee434c1aa82f519c247bc0dd969921610d5686980450d4a41e406586890fca4f021a8c9f51212274ca478343873242c2167c7e52bb90b0e858814d02da0b447bb81c1058640ec16790d30cd6055ca4d42cf87de0b0c81d8f77006e0b441a182cf2c950d0e858825520f20a1c7bb82c307de0c340b686c5207600dc0a682d10cca19a487d90fd0686242c14983390b5260fc5524343a076070447195eb0ae2140487b42cf921622f49ea941d21bd0b0e12a907905e642c487c8f7729ce0a661dd90fc84ab42c40a682d1078a09547bb80370382019456e98b284ab42c415483ef05a20954182903b099a0f140a6816d21a62a74481890b121e051447183850c660ad40ab81c50001095617f90f90d4a0fbc1548305061642c41e282d104aa07143f584051286252448788e30002217212ac2f120f20bec86190b105fe43e416883c502da055c0e287eb0992101486f8a4d128509460569270843b15642bd92690c8d081e9ef93bf0c1d06e63a2892483630b0c58f41af809a578209dc5d513e103c65d38ca91922568c64e407ba1524334b2f90bc80bb095437c807b040e017407881af05e60b441ba85890cde0f2419c821d1ff2092c128869703621dc41e183df027506c63d0937c835f4c6c1678ad51fbd03c602e84cd079201ec12a824b04a203c41ef87753112226cc3c86230a7d03c602e84cd07920ce437c821d1ff201ec12582510d2e03c43b891dd078606dc0d782d105e64db409dcf6f215240cc86280371df60a4a078c05d099a087437c80f105e640cc16883511ff103c602e84cd0df208747fc820700f61a5c16681b7035e131c9b68ad503525c74a1190c3218a158493d405d87921be410e807b04960944143805d036e06c4c4486d31e3e226c078834301de06348ad405d8df201ec02e9889040e06e40b182d10da608743bc405d8cde01ec37c82510d2e0a1c0d783df00ba04ec14c82f32636478c001879d03490a6637c807b0cde087434b8287053207d439891dd05a20d5214cc3df043a1be414c91e3250504ee3b995190b0a155c32a86df14d101760d7866f04a21a5c143805d0ee654642c285570caa13b4534405d87c610f402e8697043a01ec37c825522d20a648ee405d835e0f241a6820706ea0f2410e807b0df20954125869700ba04ec9e7834323b910f633787f500f60bcc21e81a487c70f8c2278697050e186437288df035e0f2403d843f006203bc412443f87c6113c34b82870c321b941e4821d087e110c17c818c88870a1c34b83e3089e1864372807b04aa) (q (ReplayFast.packedGroup 6 0xbbc5ea852f1ae219f49f28d831b1206742f987c514850bbe13b82ef0bda1882177cd652c8e02b44af88f518aa32bc6bd82d7a39e5b72161c71d15150a663ce87a926f9085eb23939f25fd081e3c188830d4a081c4a240f581ea04fa103c7b50ff90646063975483031cac3ae918a81db03f40768aad04d2085c0c0892c830f197410340a584ce098c64b4057890a4be40c3401b8d8e136200bc191002d006637086e50a89005e4e0805100ae0d6c02c8019002e33fc28980a5106a143433e85d900ba014402b83390096016400d8017002a48a41d783bd08b255ec48f873727ea0a642b482c3112a1852161c2270dce1c24a60856685330ce448f82d130f20ae47c691230af10a2e15c8a8084fb21cc1d183e884b312a426742558d664a7210dc7650abe167c2a0411dad16004c08e40cd819a48a20fdc3392981058eacf97791d810576133814a81a351a4068825882af5a3c59d96f48137007c00a89c301365a0c39c4155a18253a484441539112221c6d9414b910a3b6c59c4149ac0a1a6c29541318a4a04740ae89ea824b09349ff411394ae279206cc3db0ef9023e2e985270ee61dd4467406d87be593202ec08f21fa0eec02e808f074a43f202ed03b00da017487c808f21fa044c33d813120023c5c858814d01b241e414381491eee3d3c09281c329e62da42b8856112ea240c48590f721ea437c8ba8145117a140c3b986a12c0a454434c80971f8a19541ae83c30016018c030825f01be1b2c18c8381070a203c4a94149a076036483c8131200201b404790fd022613240398033111a05242b8856121ee43d42fd8a3e829301b481d90b1006606ec098900100ba43e4a508a1b011e0ec487e4125a076017487c813120023ddc7a78a1c81b342c4098900100ba43e402182d713ea242c45e80d90fc63dda06cc1312002017487c83cf00860b5c4fa8903114201b408984c90066437c0dd92bd239101b602e90f9022604c480082d100da41e406c903b060e010c26490df024a42c44fa83cf120622848e485bf2579049604790fd00ba01b44e580d980da41e404790fd026240041d690c307520952036c08f21fa04c4800806d05de0bc486183a9058501b681d806d0262400402182d100ba43e408984c905ea14dc86187eb29c501b602e808f21fa0ec4186405d822601742668f7680bb01b4098900100ba430c04790fd01060e94161406d811e43f41dd81312002044c2668f77006e017403c8339218640ec2c3947b121622f49ea916280bb044c04790fd026240041f783b50ff2133481d8f7713be09f40e1806d098e437c246806702923f7c02e839f28e22d6c28c90b121f6053433281250536054c8e089031216227c47180d92bd63f142b8839c824b044c19c94c9154e049402a821b0df9052608984cd1eee023c87e806d098e437c03381312002070c1da903b20f2477c230816121f60ce45ad883d0dad01b60989001022613347bb81c3011e43f41da903b0ff20b4417b86c520f201940b0875708c20ce445a90fb11421254489941f21be4724036859d21ea1dcc2c4936d109a154c2a781fb02c61832089c13120020524089814b0376071401983012185052e0a5903b011e43f4098900121a601140ab815511c205ec0a683a5216105564b594468297023c14c411382624004869804502ae023c87e90f90c1e25bc4728113075a430c0e2844482270524098815721a6400481d814b216228e4089935c82970f8c047839f21f9052604790fd0292052c1d490b08297052421e90d30262553c8004149826240047bb81c302ae434c04790fd207628e4858839f162e430a047c1312002023c869814902963ddc0e196990685052e0a4808f02624004041814b21f20d54267414b82960b4401981bb0292023c8698155207619a409890010aee1e0ca2396992ff249ac4b290b121ea051c45087330efe41e426590df23921674493414b811e04c480081550aee3be20a4c08f02aa04c480085771df204c480090c302aa40ec2bb87e9145a42c4145808f21a62c5c7bb83e30f060b4488d803300e63c7c48e8ab5003a511c4b7896b121a274c4fb8791067220ac76e408f82aa0c6c0478149099a286a0a4c1312002055481d80430636430c0e286690fd23f9487a878307820dec2bb8f17151e0e44a4d890312162424008814b029245d447189d3128e00143c88793080a2bec13096470c6a1d8c1e1895b12be48fc49f824721220f5c1af831c811f04c4800831b218607143f48155207619a402185770f063c5c7bb8587045e023c3c69201072243e4485890902960524133808111c6274c7e280050f2204a451b9646863704c4800815520760c6c1688a8f1216238c1a88f77229205341a1435182aa40ec334813120020c6c16880430aee133487c87e506a10c6e1a18155207619a409890010aee1e0c0a6831b11c2238c4848a03151e27dca4794d70fba43e426680810ce2477c5538b5b25050c6e098900102aa40ec2bb91492bd6109c7bb422f838615dc32d4155845e0554869422f8262400418d8f77006e08bc83c83ad218607143c1867f074242c416194e7231201e487c83c3068e2bfa0aac13120020eb486181c502a90c6e0989001075a430c0e2831b21a60556b4c8154863708bc83c82f100e604c41d6825116564004266922721f20e841a390b1259e) (ReplayFast.packedGroup 6 0x2045c0834d067240d486d908b21a2001c85187a7017e0a6c481917512e20c64a74835d0a5e145c86784cb2c0a3dc48b39072878b1a5c78f807319ba4d541f0923c800f0d4c04088c1008e0d4c1ac808117020ce41d783a30aaa0b4414a8903028a155c17c90ab21ba42f483983c5000d155e01c804701023dc22aac0810072011c7b880ad229a00ca2a8c2b12f1e17349b943d9918235d41e18a2f0196403c1ec84a31daa25940a296551da5150e2979204858f1cfc4168998829309cca3640778ad20b1c03b8148845308a47c74535a0c6298486b4005874a2394002816d306911861d68078856b0f1415a915f08090c4e33281c306265eea1c5cc37190630ba10bc38b0aa2314c2a18d7908c21164231844d1ac6334c6ab81e7042d11868ff8069071611845e9855118a6150c6bc8d6315f2257c47a853519a65f9c2e082d68a6b17d406f96dc871711845e9855118a6098c2a18d791b1e119c66981730aaa358c22884651aae0e2c0f3820b11de25641e7847f0a6a0b5a2aac45d1b1d15462a8985b19a515462a18d790aa23604c2585bb05ad1546c2582d708c22f4c12f91ff1ac6515c6c785431af217d43c585513136361a2a8c8851016557468a8ede8a8718242a185511b01150e6c785430bda07f46c396310be6334a2a8c5430bda500c629959f0b7e0b5a2a6d6ab15f1150e303921f2b3e500c19b8559218e129c1d686fe8a8305c48e692be88c3320423086071af11186b7d846105ad14de0f482168a6b0fbc0dd845d0bc65a52299d7e51ef906e629280ad0a520fbc37381b900ba0fae299873b24f614bc90c84011c9106e605180a905a20fac17882f900ba14d401681b88a6b02b400984c9095258ec9aa839513a22c4a0dcc1b90eed0fae05480ad00263a0c920887710de5ac41f54533983e2e9c2008c068a570fbc79945298af21496075805c8a331f243c0450b8e224fe2283cef52ab251ec80b450592825022280cb5b0a6912665cf8a9b0a5e150a0eec0a7014202ac00991571e860772037c06f29111206068850c88f31d1402e441da252200416b44158cca5fca1efc4ab07be5e020f0c80d090101a675f8dd100d2373cbf391ff308202246d985fb082a3732034c0691b9207842df8c64882b22140f08c6504ba12144ac89d512be255447a80691b9207a42f990190b7a5e3c10787831b8614e40b695ee83c3515c6e8984b1b9e616c04489bf1b8601a46e494030bf62e4a0d6c5dd282901a620e8c6500d206b46e14069894e107463280ab17c6616c044825f03c2370c24c81fd1ba237340f485f3082a36cc442814b16a21e0c0b68068882b14040f0c41d18ca06b60d6921f0bda22740558be330b6022412f827308ba106c2248dd1187236ac77e816d101a4a246e79331135106b620e8c65035a612c6e741ad9b661414c2d846b035a0fbc1fa8414835b107463282731b66054c282985b01123744b23895913aa11ac0558be304be17d43c5814b1b9a08043b78837104e256c50481ad03c21a949478507015e34d4065847916c5141e0d6909b075e58ca282c41d28ae319220ed85b0112097475f8dd1083a36ccb23895f11ea14146e185c11b9e17d40448173167a3a946e645058a0a591c4af89551e7617cc9b9931301ae1bac26d8b008a0b07f46e6441d891210746e785c10a0359dc6e14415adaa369a1eac41514ed0b7617282dd07a913ee6588cb50de6318a262ccbb15ae319a25dd23322162842258d261111e013c0398030828311640a0846509610ac6b2396ab2625050629780b505621cec2538559002603ac9f696c30c12567c2789775049a21b443782d701ae03bc07d84bb098a05042a690970b7e36146678f3b1abd05062958141099d13166288d6d0cfa16fc6bf44bbab3e0b5c2ac80eb0a5e4f940fe9165189512c605a82b10ab22ecc5e58bd70962136c075959f17320b5c1e7895f12aa4c4c5e881fd0b7e2f3a258cbcb016a0ac45d984a71602142406b86130c022f5c79d8bd0892b1d943308a67235e1c844f1884913361f0c2a04269a21e15fc80341d3a46a62ac263946a839b02ac0e981cd159903e6055818904d2004c07c447b85a22a0a230c5c125a9116e268808109ad111601388ca887f032ca2082d686a313ac2864225829a0f1456e40ed844a03b41a88078887b43647fd90dd20e6204c8554427ae6a1b1478043e98076011c7af433d867a41121f1c8950c5d0b9e33282e6836b06d485343558c720d521efc7d10ca50f6e0238a2687af0eb42a841a58ce606921e7c2650b8d008e0108022876f0ee41dd900a873b0eb429942c591820b121c8c28119d50e06753918286bf3ac495a41b1875a06c2037c1ab00dd0d5632284ba86a3445443e4343820e39da18ec7770fce164a18dc2870c8a0b3432587751ec10c1e37a87b285df33a482742d7a3fe0bbcc2d8ebf05ad0bbe9bc889905de5b1c6c442ef85de3afc6c842ef99aa5bcc62a82ef2dae3592177d64712be255413081e90be64dcc9898f3b042e1bac26d80d7160235ea16bcd8d1b22359466a8261110a0b5c5ea82ef2c8e09cc4af895911ea25544ea940327da0c1c2f68d7b1b125e3c59e856b20310b5e6c88d6519aa591c4af88f5015631540568d9119aa32bc6bd85f505ad0bbe6c682ef00b90c1e2fd93e525a235c2177cd652c8e257c47a8c5504c2))) (q (ReplayFast.packedGroup 6 0xdec3888b58832f38cc206810d1d3a049c74f888130b6347c0498c1d1cb2591c4af88f502a2065c9d08213047605b498c808303b1065e0938e9f02a2616c68f8e59016a085c0868e9d07fe22040498c1d04be037c6e1826d2c8e25644ea89571296257c47a880d15f607849bd928928fa4734b2a893b235505462f69402824f515c05a8217012632a40ca845d1cb1043644a9285016a085c0498ca901c306540cb40b5b0b6347c0498c1d016a01a406f80e1112a108408686c71e2a5b1c40b410d84f203860938ca930b6347c05a806901c220ac74e8093183a037c5b2970b1cb2205c57c895f11ea05447228827033e020c0cc85bf04263a442f693ef28ba4c0452985ad0a9213b41ef810c833f024c60e8e5915f2257c46a882b30b6347c06f833a8333049c0e18ca882a3024c60e8e5915f2257c46a88f530b6347c06f882b102e097c0f3820b06764f940de83171ced049e09384251cb1049e05a80e11056616c68f8093183a01a406f825f08fa2be440b895f11aa03ac9f283430265038674e80b500d23a7c093845d1cb222240709272824f3a7c22e81271cb10386c2d8d1f012630742f685fd04b502d614c80e1016a06841f7847d30b6347c0498c1d16320d643e7844d1c8a079c156836881c302d411981a0816b11f40498c1d016a3a441408e9d0f7606644ad893f02a20414070806a82a30a0474e819912be02d4748815108da024c60e985b1a3e097c9b88e330346067c123428182a208ce215892082a308cc74e842108ca616c1198e9d016a3a4468f809316ca3a7cb56895b127e1b1c770838702a238ccb7b919c846732a458a80b588da024c60e985b1a3e097c13a8ca905023a74444819912b6257c4ab8a0911ea252c1b4882b033e0a74119831505820aec0b6820f041617b406b80b5286a294a160c6a51d3a1e0caa3866f20220b0471942bbb0b6347c1e0844d057508ce0498c1d30b6347c12f819f081638cc0cd8233048d0a061b4985b1a3e5ab44ac89d5112a1b1c49c878320325b1c74b427584e6509a11fc7fb12560d6a0ccd85b256e347a0cbd1ff1cb105be22c8dc2824f3a746548401024e3a5c6548093183a099c74e954912b227544ab888908da11f45b785bf1d2219f473b81071d7e616c74f88171a3e202c06f9019056217cc1b08a4326ee065c24a4127812632a40ca82171d3a2d942df8e910bf65b1c3108a5310d6092426093ef0bd2179c2a584ed0a9212ac054810d886a1362070c093183a08fc08383591cee38cc29487f6812709d404980e11d3d024e0498e59015632a4794821707fa39640498127015632a419c87ad1d2e2214132848312be23d44aa895913aa0a04405888504ca07a42f982b11e7615442a0820e81c31194049c7ad02224d8c74b8d1f03d239640348093015632a4132847316de3a7c40b937f056217cc070895f12ae4dcc47a8929067e083c9c6816f15320664086824684eb09d401680ad01ea33fc6e142bb86f6514c7224195b0b6347c15d80d707fa307413380df070a370c44296ad12be25644aa89d51382065473b93e51d2e0ac42f9880b070615420cac3fd2d5a0234236936f032a066c0ce8e331d221f641be42bb87fa307413382bb11a62b8a15dcc1d04ce0aec035808d168a041c73b942302020b445b2867d06aa12f474885bf1d3a61042f6933d04960f147229607273e4b721e2d59b0ea90e1675f8e9e86fb2d942da853906c23a5c2fd85490a1e144c27697808677396440b8b4527ca0d0a15dc10526c908ce119829988b23962119c23304763074082806b020e39dc9e28e4527ea0aa4966830f053a0aec39b833b02020f0c5b2847d06fa0fbc0d08b19053248a41e0923f08ca0deca3c8e9f28a23a44bd2894e86fb124c510836988ca3a7a18ac95f183a099c236829d033e0c547198359048e067474896d50fb20ab47224359820a041c03587971ced0c564ad893f2dbe50f20cfc1e704d9054660e806b020a11cc14e82d106722dcc22c84651cb23a7c1338151089a2214722848306d20d644af89571c6632a446a894b08c6347c57d81e726f60f141be8247062a03740cf94d520650d6613384651d3e2214241895708da0da4719819b06b219421b4c80d04ce221424189570f9e269c1acc1e70503118c68f4151983a01ac082847d04ce0fbc23181a11a3e119474f81512c8e2c644ab87cf089a391440681e7134d054660e806b020a0fbc0d081511c660a04136c44d1c89054660e83c32c1e4d9c1ac815100d5068623e826c82a33a7cb2389571252257c46a81050672099c2368b6f16e60aa41b1836910be1c7c2268e4515f6079c18a89a7048e1f640a88e9103420f1406e88611152278c49b83852c0618b437b8a64878b03acb2443598f9e25ea156c267101a2be44d389568503591c4ab826108da2bec0f383c70ca102eeb058c60800f001c015d4030065001e27e80f7002603bc07d835306b202045c0846308b20d3419c805d000e00ac05d835d050200cc039922907890a061f494c1208640a41f290388177017448e960507d253047af9029207240dc25080bf096a2592015c02b09963c72015c48b00ba2e041f494c11ebe410c81490452072408450b902d050202fc1f291a500ca2594414882f105a02ec44f897129d214bcb4396672efa065c156802b0ec623f2003c35306b2) (q (ReplayFast.packedGroup 6 0x2ac57e46d781562b3204ec01301390afe05582be8da702ac41046b380261bba34dc01316a517ae00985ea8d2302ac55441ff802607fa2e9c0130ba51a1605595b283b302ac0ec42278156089a33fc013194107c600981f08cf3004c53d467781562c721a4c0ab069119d60098aac8cdb02ac57341f5802607d2188c013062119a6009986c8cb7004cc3d41ed815607b232ac0ab1691194e0098f428c93004c71244dd80261372323c0132f0519160558b9e8c83004cb7a463980265cca319c0ab2d0518c6009962e8c5f02aca04462381564f4a30ec0ab24ed186e05591848c33004c8ab40ff815603fa30bc0ab174d18560558bac8c2702ac5f4460d81562962304c0ab14a918160558a708c0302ac5364031802600c22fec0ab178517c60558bce8bc702ac5e245dd81562eca2ecc0ab179517560558bde8b9b02ac5f345c781562e6a2dcc0ab17b916be0558c008b5b02ac5ff45a98156300a2d2c0ab1741168600986548b3302ac5f8459581562eda2c6c0ab17b1161e0558bf68aff02ac5f5457b8156305a2bcc0ab1829159e0558ba48ac702ac602455781562ec22aac0ab179915460558c208a9f02ac60f45498156301a2a0c0ab181914b60558be089ef02ac5f744d581562e7225ec0ab17e912d60558ba8896702ac5d7449581562f5a249c0ab17f9120e0558c2c88fb02ac5fc445f81562ee222ec0ab177910fe0558b96887b02ac5df4435815630a2218c0ab185510ae0558bf2884f02ac5d143c98156302217ec0ab181d0a260558bc0850f02ac6124277815630420a8c0ab184d04560558bd0822302ac5d540f78156302a009c0130157044405540f59c6e4db2079c02d20860f2486d40ada756032a055d36323fe32047f0828701565bec05682fd085a0ebc1cc811504ee00b4b8e8e89241603d478186070bf603dc07984fd0a0611ac5288fa917ca2b4478e854f0512054220ac26100ad08360f4931326760832204d0bd206a0b7c7b843f1a23e1d1489043e59d4e3aec9418b2e850f04541f283f1015a09dc8f094d31fc20a1cb8e8e890ff64a642d080f302ad0fc6a25886f096621b464082771fc20f94056971d16f216dc2818ab087d30b343ec935487cb33fc0568b46848f3b2465f8eab1d41084e237824683b3117c0ec8213174d0f26a23896f11ca4d74168802d073242e40a695eb037600cc09fc1c31efd01eea20813f00f63fe209fd7df087a0f24022813f20150f2606583c9200e41fc8878a6f216d0f260c383c9210503860708ea887c3129c04543d386c2085a1e3c8311d4106ce016875b237e06ca1e2c3fd254d0e463189530828744348878831220d04fe7f9900714523fda08ac0ad027e00b408a80ad04ee050a1c5d01b12cd0e160cd87c110921dac1e9426984d25f2a1c1c7452b1d033e28485130192166c8328595072600c425e84d4816707047844011802202cc8d680fe818b0314067835a834306841fc83ff1c3d0df6b79837c86ff00b499a437d805a4cd401943698716408c8bc402980521bcc56c4361805a1d621acc1c30aee1fa43c88a0311c622f430b4355901a26a206ec0dd0de2495a1a1c5730b910cfe3348414848f079c123433b8f7a2602196d8351f0e15dc7ac43178f1650b20c7c7ab031d0c5652d838085bb410c888910d12464022160d3f52af5054e44581531b690aee2dd8db0855b01ccbb642ab861a0b5a14cc8a12cf90a16c2098971fbd0a06332829a835f071c202405b80b60a7426683ad077606bc01980a107722cac1198433035649e20d7c34700b70eec02d8427015a0ee427c805d244e0eb426684a70992140c94a944116fe476202dc4a7099a0eb41dd94411002016c14080ad00ba13d427b875924320ee45bf405b850202b402e9227099a129c264843123fe00b43ac985b1d7e0eec913867f00b6028c0d783ad099a0a1494a944124320ee41d0846b053212647418f0f065a338a14ccff90aee4332140c2810992175a140c4c909ea049630f81250c4109b683d852c84b7187c310886d2e8108e6c1a8feb0aee4162119c801087d08561ed829a84273c1c5d741e1993e16ec65141d98b7a170461141bd8c3e1884436976a8347070c7fc41a19c5e0fc4728419fafc23f9a0ccd33903863a8a0cbc0c91d7106561338261177905be10a8fea82a344bcb8e93b514bd04a6b0a8b6a824f00fc544410d898e294a070c7cf24a102d690e806a812704a4105408b816a085cc2d8d1f012630740868e9d024e3a7c440816f0f7a0fe40708e91034647fc72c81952c8e32a44ad895f02a224fc50488f527e6065c06f819f2f5a084c04582dd241e1fb20cbc16f01c23a440868e9d016a085c1fc81271d3e47fcc2d8d1f1cb2591c4ad893f0126255ca2182af27e625644ea894b032a32a40a8888116e6370c2268e45101a4decae5837f239a0e42070c0e11952043474e80b5042e05bc1fc83c3024e3a7c440985b1a3e024c60e827323fe39640a8964712b6257c4ab893f11aa24a4075819716a205b48d9946d01062bdc4dd8e7727ea01aa0cbc3f9047608e40f2891105561dbc041884500d5038605a8217012603820b7c0b5042e024c719816f1952065472c8409091105be7198093183a616c68f819702de037c0cc889d0bda49ba0ccd85b1a3e112472281e7024e3a7c0498c1d04be0844476894b28a2) (ReplayFast.packedGroup 6 0x10b41a58899312e47cc2fd916d22720e241f6820a822f045c1bf8ada822f2264360837f0936129c2638ebf022e625c27a818114462b541c68150830301740c081b306fe00ac10181d9011a04bc7e88fd30a2e078464e42fb8d760ec41bf8ac510ee1cb4105916d07d90b9e01f80431f310b1e33d88a2854316ec2aa42578fca0b5a122c69f263d04d65ca802a8207040c09a41b386fa47fcb79825706fe0d843608399048a13442168389036603bc07d870723e658120d9c25706fe0d843608399048a134421693790d0a22640d9424586c2091412bc2570a06625a104c7e50d5d05f6104883102f909ee06f8132824f12ac25484f50e7103b616882fb222d00ae85e80099ede016c7b7832b00ba002407684f90055034e3f082c6805703b401584c9014613d4253903305a213340938fd91fa23f5c3a2952f01a6276a093c2d10806173a076c4cd00560b4413d82a10cf61e0c3ee802d0a1e17b42c784c9015e47fc1be985b0bf63afc27292c7048e088409380ed0de6022c0a585c1196d049e824911f08063f4a076c0ed024e4134208904685431e9415084070682049a13dc503009e13340168621099207b424b831d218100ae13d8503005509ee17390332182207c7de400986563dbc004827b21820b9e1a7803284f73dbc1958009099a0b4481982e7223e100c7e980af06c2133401683f110aa132465d8503094e022c529827a85cf3dbc19584f905cd138627a984085cf138481982d1099a13d405184a70b9e3fbc20189db1fae034e4f382e71f66034c2ef83610115177e2b8855b1ff2194c7ea45cf899a4322270c4cd0bfd0026266802d0d9e0024177904d0cb2132426d8b43208e1a1c4c886a912fe275c27088a100162802076cfd9244a3f42004c00901da1324266831da192489485f40ed85a2013c0168339063a125c0768726863b00b45464009805a00245468009099a0c748648fef13c224341de89f500863fe218ec339099a200425382d7099a432405782291ff2248c8664009899a044c332802d001201c48d741278cca049a004c665099a278c4f68971121a450400484c90a2e4472089c745022646c210dc8310639003e3b286870b3e086c4ce899f12e6003c31b431d8afa0c721e9c30d13e60f4a135c5432b46336413545a980c60194a1d457b9efe410c3ab908089271adc3e58802890721b491a444f895e3cda223c015003e1a3c1398646888b3df47f191f8884b14ec99d823c834f069c96d440b948a120a0a9c73b02a50fd60c4867487b7073411443cf87623dba11bc67b046d07360c481cc867718ec19d4389805a2a8a18dc63d06350a2e205828a870b52249d6434585c2113a0abc7d902ad0cee3258732864b1fd4391431d8cca468445593088593407c43142b388e20cea157c8870e950a86b9e889285130c741c442878f9a1902129c253200d0636255818c848b0ec404041dd80060a5c7a487cf2395074e0778030836b11cc08288d8822f00b408b8257098e226489a875a822f1b1401986bb0d8a565c016828915aa0b2414381172216095c0da8059098e074c9fc8245088a162c11b886d10ee00c441c808109da0c943e941178142132c0e898ab27f209140ee8117064a19fa143c02d050e077a144c6c5005a01e4143c4cb2585095676e8e7c81630124058418191320602105c3990c61072600b93cf004e1e620a8c78904a9034628680d10bbd02a68ff83f50aae120c2e0855101520d2c21840a987ea155c24186010c0a124c1a283db04ee1be41e7895b131e283c2df82870b8215440fe81510cfa15ec49f963706f623ac4ab895f0336099444489fb0f7a11c438d8999070a201c40a88110b5202a43f682891266082c0e482d1055e0a84041842d1d6e46d2144c277111219843a5420b850e07f40a888150cfa15ec38d802d084a23d430286011266072403282b30d1a147c11d860b0512129c10580d709e1109626d83fb894e5dd2159c81111ce23e44bc88b323920acca6c85cf2c4d02a601686a50d4e12549f684a7049213642788447015207b21fac3db141e124c1a2848304e6490c21883f50d4e125420f9721015e15448f285bb050d0fd613b849330b60a2413097d912be23d413988890f7a1fb431085ed27da15442bb8b3d0bf605421edc493068a120c4b091ff04ee5524130985b05110d1624183f504ee0fec2ab83f9084a1252129c9fd00b905be1b5937c819f094c1ed816e8027004c1a240ab8026033a008c0ab0021065605581948e73004c8d441978156065a114c0ab04510fae05583ea817702ac05d444580261112282c0ab0a091266055849887bf004c1ef40ed802603b20a0c0ab028112c605580130961036600980d882af004c0ab40cd80260332098c0130261023e009808e84ab004c12a4733802627420c8c0ab03211cc6009897681e302ac078472b815649ea394c0ab2ba5045e00981168e4f02ac4ec472380261fba390c0ab1f1d1c7e05595fc8e2702ac4b4421981560862388c0ab12f9152e009854a871f004c1c7401d80260072368c0130da106b600981ac89cb02ac272470f80262972386c01324511c1e0098dc08e07004c7db438780260e1a37ec0131ed11be6055893c8def004c58446ef80263c3a373c0131fe11b960559218848b004c12246e180262e1a36fc01310f110de00984368db7))))) (q (q (q (ReplayFast.packedGroup 6 0x34608b850300ba2dfc3a283e0808f045c14e8336806b39f47418192804304740af81308037006c7bf804721b6008426490e68043006c7bf804721b6133488680d1222200d48218021021a140c7e6803f068a03ca086c11700363dfc02390db099a443425780d122221f9401091090ade0434881858b0242017409286e48243340c400410d895e14e42d8804721b6129c2cf80d1222244242b7801b1efe011c86d84cd221a1f94c208e92808f011c88880d1877a0082023c0352086011c00d8f7f004215cc0689081021a432c3808f0b05a2443434482ce821b03448408573006a2c9482140d18ae6008400d8f7f1dee432c3f48117006a410c010801b1efe3bdc039849b00964d749ce97eb05a2292419c90b90066132c78f8725156e06240e581d128d258ec75d86d701a21db200dc01b006b0ee4010401b8106006c01a830d2196410c345803930164434010920d0fd647f438a908105ae439c03f91512c0a415c078c7cf039100d61d7802080370084079803521b6006c2ac80f1162e410a078c03521b600ec00d8559093e25ac4e9802101e20efc88840f18042199c3f4948f074e42e200dc05d006a436c01d801b0cae19cc33784a1208644444b78573121a1e3486580f102424b5c075810c8243410c090802081e3410c86d80210242144a00dc05d006a436c01d80210036442428985090ada0ee424f904312de2434a0180f1038e432c090c24107b503c608b849f12d626bc26d8c912706171439587dd0b3a139cc2d89c71a62329c1588cac8037045c01a808309a21a5486d802102424b5c1dc80f1208606ecaa8896f117e15ec00d8f2510c9006e268807f09fa014400d915114f21c9420b80ef07d1048608b803521b6008408681bb0772410c335901322de5a34840805f05a20b7c9419889082e432a086c03521b60084078850d0416185c0e380f3875e432a078c021077208ac82181fb0e4100d60418021098e439c02e80f10a0613d47e692d721e200d4340829101720b4446180e306720ebc03c40f1822e017426390e70042016435291092806616c90f810d30820494253976504420764881855b0b3e022c1f595a31ce500860338021076240241d68ecb01e5039e03390db01ce410c03b9809294d039e1d6802080cf00841d680f100ee410c073980b221a40247bf803713ea242c47188bd0d32025c033800081e301dc09f900881cf402403b8f7f0386045c0739109201200841d891111f2a19c435283ef00ee3dfc01b881d210215dc17b8adf0fba612c7f2910309ea160c09080f081cf402401083b122223e5403b8f7f0bda15f4962881d05a20a148404021a196402403b8f7f006e039c84082d9279a22dc482802120862d1c19c8292804301dc7bf90092196039c84082d900ca0704010910d06161fac344841d056a0c72010c0771efe4024865803701ce42049e688bf12de0bec01084c721cd039e08b807720123dfc86580e721b6058466f9043034a1f7480480771efe070486d8575006e4e0a0b0c07709b1039e01090e700ee3dfc86584c7221a0b943f584a701ce0c348a88ee105ad039e865910d0fd601dc7bf81df2012070407380771efe402465584b300cf15c48b592d68043402403b8f7f2196070401b80670042410ca7e82df29be18b431486570d163e540b0869921b6237419c88b522062d1c45085890ee61a5ca4e85a10b3a4db4c2e816709da518c355835e8043045c257807720123dfc86581c1030e443401090db05f615d40f0954f12d60b4416c90b9135e420434b81a50fba1cd492291030efe05a41d489268043045c0c3910d095e01dc0ef90091efe432c0e0802105a20b6484081a503ba08942b382850a064b5a112d423204e1c0a0eec05d0a2e43c427a82848043045c0c3910d00ee3dfc03384af03be402486581c10d3222d44508021293a4724341908105e6069439a8c4e804301dc7bf806720121a6445d89af116a061c88690cb038216742cf9103004244442bb87e90b91008608b8673219601dc7bf90090ee616249b68553004242e4112908105e61a5c98d81a50d6207720c3c4af2bea01de804807700660bfc88681870992439c343829921960bc402d90428533402403b803305fe44340c384c921ce0b447f68ce12086420402182dd053227d4b3985bb0dc50b7603b900900660bfc1688fed073e0b7214cd00900ee3fb4821804319c2420401982ff221a061c26490e705a242e44fa967316f60a644814187a01201dc86d8575030d0bfe16882ff099a410c83090da80ef01dc86d9009065715d42924077822e133488681bb201202bc264805d00b6439c821868700861a2c17890cb30960cac88882dd0aee1f940658fe516e2440c03b86e50b06500a195d009221a410c873868705e20ec486542f180861fac9c54187a012011401982d10656432c830904305e20bfc840818722190cae01982d109363fb4492431d875242e217dc96321b5082e2b9855d22224c9488141e1a1b600ec0f091110cce12844b788bf00ce19340e193d50ae6402486583b312490786033803b0762432c0e393d50c9a22fc335896f2086258c1df9008822f0d84b798116836713742f384f50bd50606aba92690fa24fe208bc34b022e0dfc382837f0d82625c2fd889923fe0bec2164151876206fa08bc4590d821aec1bf81170762) (q (ReplayFast.packedGroup 6 0x3547e1427980ba09e41a08fc11f5a229ca97427980ba3e8481b8867204102e600d805d094e02e41748a8d228a12a475f8339037e50741ed80a3099a2a84b2787eb04f2071420ec3bd267109e60df838d04f2225424997e7172211ac1de8b0487b72a3400d8ebf06723a8c35581c7258e0e3420a85bb07b50ba6546801b1d7e0ce40049143099a0ba43638ea3038e105e3f4838c81733afc19c828d00b6489c1dd83b901721b1c0d4838d082a105c2ab81610a5e091c33e8aca882f1bcc3c5922105b9105665686f30115102e0408112880f5fec8184213a8a64a241bd9776813f15440458e5d2b4639ea00ac015003e027c32341038b52040a049c8f503ce024c10944038a5e329209fc13f01150fc60ac8b6d04ed0fb61d090a887d73d34016801b1f02207c10d84f51ee9086e7ab8f7b1ebe086c7a643e99f023d5c8cc8f7086e30fbc0ef818b00f25c7c9198457221609cc223863906e221c21f2c45908c614acc258b7d07de077c226816d2e3e1164a678465042e612c6a98529057e0b5c6ac8883101a1e2c12f852086e30dc41908432822f045c1f243e1822e105218ac1170629065608b819487bb045c56f408b822e022a10bc117042d0f6e08b84fa876b045c24c438d822e1312034c11700d1015e08b8056814b045c0524389822e1caa1c0c11716410dfe08b871284db045c13641a5822e06921bec1171eb50d8608b838086bf045c7d14359822e41ea1a7c11710c90d2e08b840a866f045c19b4345822e0f7218ec11715350bfe08b8eba85f7045cb3042f1822e5c3a172c11725050b7e08b86c885bb045c30a42d9822e16ba167c1171be10ad608b8c748557045c7274299822e37f2148c1170af10a1608b8cba84b3045c7074241822e1502115c11708b9089608b8d0c8417045c71341fb822e39b20f6c117187907ae08b8e6683c3045c70c41dd822e10c20e4c1170855061e08b8de28303045c67c417b822e37620b4c117192d059e08b8e6082c3045c65e4159822e39ba0a7c1171c35050e08b8e1282631beca5286cf21a1025e7ce9036806f3f2c016801b0cb2002c7e790850aee00dc02d8fa100860e647dd814d291e280c50288e3121a05ec54781bb19c2032a01bcfcf210a3efcb2f83991f75002e8c680371f9615d42bb85711f7e3f3c7e4800b088604c41dd83d280173f2c2ba8fbf005a006c32c85711f9213d47e185771f9e3d3476283ad073e3e847678fbb029a53ccc308903121625c445e8699012e002c030806304be62440f488fa806f3f2c7a6918d006e3e84767822f29a252847e78fbd073e3eea01bc11702863f1c7a68fcb029e00dc2c4808b02623f1201bcf4d231a3efc01b83ad1f7900de01b860f12d626bc3f585c8829f3f2c01b8fcf210a0eb47de800905ca176c7df4143829e05640a1815f875a00220a7c14f1f9646347d08ecf0cbe526a0accfbf1f9605b45a6860f12d6274c0ac8fcf029e19741da8aaf1f7905663b294c28287050c7e4856502be3d340ac8fcb098e07ac7e04159822e050c7e4856502b1057e08b84cd1f96056602e813107c1050e08b858f0cf605b4016801b0ac2022c27a84430e8a3f2c26683b1231a077c39584ab011e045c2638fcb02621584045413f8c9e1542089c009075e045c28184a7027e017400483ef16fe044c045813123fe3afc72e8e7b2b46154209fc50309f21884896861e822700b400d80d1028500260078801027e020c004804f005a02e414684c900ba09642819403154212c408b850309f247fc87186210c3e126412581ed10d621bc37486e680430b84491400f822e003c0b68021165602e4a208801027e020c00484c91d02028402e8259094e0b5c06582e10dea443c0d685770dc900860079441100202e409f802d1f2a006c0418009051a22c4b25890500ba129c4528fef221e15dc0e28caa801f5104400813f005a006c05c84c900ba129c007802105ae02bc089900708063e42089c11700ba020c004804f024a47fcc2d84992f46096a010c00f01720a34a0188b0801f045c253813f0992096402e94411002020c004804f005a02e414684f500421b942fd8113001e22c41708181221e157c880400f822e04fc02e8801288202e4146802d009e020c00484c904b213d4010985b23fe129c7ca801b05ae02bcbd1899503261264248814702b20f0c37386cb02be0d04b2791431f82003c7e3415f803654c4098913f13d24402089c01b051a401c99c8fff05c2044a010d4230ba62acc19d80212c762c442938395165629fa09fc0b9051a2004a20810c826300b408ec745003502e608e805b00ba02e4016801b0e8a2004a2083b9022e077c0d48cba823b045c02e80b9005a006c3a283d3009e40cc82287e71912200426490370d0e1aa44ee89d3023a40fc2b783e0823b045c81b904500ba04c42c8808b0abe40f427a815f2072047428b8e8a8263045c8228fe719ce15dc81e8583011504364f982aa81e73e044188f7a817341041dc805b01720b447be94411002443c0ef90070aee129c30e40b980b63df4864910f005a02e428183b902860d6480340b9822e00b400d8c8900b63df486481c7288220048878fcb01e643bc05c805d24aa186c21a8097094e115c0ef88b5117622e41d3854f087a25c44e988c5216e157c5e491b90ece29043c740f39efa13d492a94030c35) (ReplayFast.packedGroup 6 0x40d47fd86650762419486e801f073242aa022c1cf3096011411b83a502d501ee19c802903ae073c002804901361fec018814701fe08b410292b1003600740dd800b0936198c46084a312de25ac47289d302ee3f9c1d89005201614f41cc8ff680a3002c0cf4029803a077c1d88005081601440058339000a4ac400e801b03be4c8c16486852fa60cf47d597df00525ed40dd807b013e518419a869705ee0b3204fc01d0376002c1688433066a479cad78859229501ee00e82da8053002c352802907b211ea028c00505920ce40c891bb0376007400281df05920ce40c8805100a61a149918eb5081a107c17f91c72bce165c1bb406d81161bcc04f405387324562028c01d0762077a022c4cd022500760058339000a073438f818900a219b431180c30eda00b424b97d3037600741de840a803b006c0058fab0cc6285c4b589af077a0cf43f4834280170ee400540118cc205f2005c3bb00da007419c83ad1e1a3fe48668b31217a199c2458045233225944b7896b028a25c447289d30016035c0298011074242a414196990ece053451996592b7e4e64102825d03ce065c1a490c12112055436a84e3021e17cc47d406d8816001200fc08b0de647d200ec02d07de00141dd840b0742006c19c97df003a3afc0df82d1003e0cbca4681a9049e0e34026800d00d901363f490dc801b198c935800d029a19347b6401f803a3afc1f780050776102c1d0801b067260dc400807b071a09440d4401d87de00141dd840b07420ce40ef8b2b1e8a02bc03d928d00de03e49a48349108d001600e802d01aa612c026801d003603548a1866102364cfc2b9839b000a09c408f84a312d6274c0af948f003e38aca18826f2a75057e002801d0836035208fc01d01aa0014026914300361fa420d9436800b007408d933f073601348a1857301aa06ec00d8ebf067200143f4943730b611ac1d78399085e4ce4907801e800b007408d933f073601348a185730036198406a81bb1d7e0ce4251896f12d6274ca47801f1c560e8c2359339040a001208dc01d01aa48c400e80d5250a013400e9143228a035400d8ebf067221b4c2d846b2326110408d84cd2872003c3f2841f051e0b5c19880ca8237007400d8e2b003e4514220842f01aa06ec02691430672046c1d7933909e63d2c907411b84e61bf403c8327123101361d883bd003a07b40ef8339005a45141d2804d08924934768801d03da566499c801b003e05340ef8a8d2872047c3f5865905ae032c08d84a7155e4cfa026d85b003a0e9419c802d228a013422888511635013619c802d08d600740f688971656077c5469145003609cc1378a4f009a50e43f5811f0412057c0654209b0960b5a0afd489064e004a08fc01d015e07b2026d33903da1334195933e803b0ee4005c339003a52341d681df001500761d6801d1e66002a00ec00b03760ce4026805b075a02bc01680a10bc208cc153880128822cd494686f505960f0c00e83b908d20e848cf9159023e4aa40a690dd155e433208fd7df21563eec9358729028e5622020ca0312da56f2005c20903da0ce4016800b00665234128805b1fda0b44a2080411f7a42f4864966f20e1010602090dd21b241cc1d08a292155010600d80411f963f3c7d6811f0ae61bcc933404180363224020984302be443cb36908282bf259c452896b13a6006c2b9948f01720e8485b40b98d5e1bcc08f400b805a07b419c815f075a0f5c179800b041207b405c83b900db402c7ab8ffb1ff201b47f9415f841207b419c815f08c20b4401681ed0172082400d83b920163d5c80380291ff508261dd81ec817302e40f6c02d01a902e60168209077602e40b68ebf00360b5406f81ed00163afcbef9675082908261dd80b9007a05b40e281c3075a0ce40df81a900560b44a46825128824324b36907083db310437981ec817300b406a83ad017200b406a83ad1f7a071400d8ebf067208247e787e9049e0e32104c02d00363efc06a83ad1f7a198c1d48fbb0333053455740d58016006c75f933f01aa2a340cc8fa1041209e499c81c51426037c16ac5570de60b7213cc1991f42002c99f801b041248dc4b589d301aa2a3433183bd22861fa4a4783a3206108260058209267d066606a800b267e0664104c5730aea10748a14199867206fc168935d267d03561d8800b267e450c2b980d500360664751964d12d6274c1cc82090682112c7dd4209873240c4005933f0036450c06a81991d4659344b589d30ae6198cadf4199a28600cc89e82d1023e593a06ac00b267e0e6c00d86f30762450c2b984a512ce229406a8033227a0b44104964e81ab002c99f801b0762450c75183af267221641cc801fa0620d047dd400b867202e41d680d5228a006c13c801f00ba593c3a28ea303320b4416a812f00160ebc99c42d585ba129c04585c11aa1066602e801b067202e41d6914501aa09e400f964f0e8a3a8c10b8ecf025e0b741d78198803f19c417b84c707ba0dbc17d8545230e007c57242798036035402e80b9075a3a8c17483b12286198413c83411f5a0b541d7933909e6066492e42e98036131ca0f964f01961d1410b4279a0423e8402e801b206e219c81c8aed09ea087a06ac0b9075a006c01984cd09923384168964f00ba09e406a8aed06ba0f6c1a0903705d240821edcfc11f5a0ba6ac5952e81ab))) (q (ReplayFast.packedGroup 6 0x5ab41f782270c8a5c049e38624823f25644ea895705ba220c087843f06aa26ac30b87bb03fa12d208dc957129617ec087843f089a16949bd830f3001043e00284630b8d03fe22c85c681d300142e340df8fbe2122042c1070e36222c133846d12be255c4ae88d5131a27bc2a1851d0e9a021434386f10dda53bc356880913ae212445087bf096d036e182805b0615035604f8f6e81a703bc1a840d1ac8e2584445846d0be64dcc069815c818f04bc0e396dd273e1952061c08b1c9214bc2a440bf8186390417e81fb27ca17ec728852f0e36031c73880d1017e07940f385e91a1e136c977898713e258642318db4817f0bf4c4d8c9904c6030c72080c703f64f94728871b020e14bc23780bf25de146c4c4819d11de398c0fe8e5b30b6035473840bf81a20bf4c4d8c99018e39c49f28e510bf6030c72085cb169e2d2c0fd84db262a17a46878249017e4fb472d40bf820e14bc38d8263101a220c2fa8173274e5b9497f81f30dda1bc43c388ed11e602fc4c389ef115e1d3a06ad2ff1a1d034643596c6818f11943088d0f05fa097c0fd93e51ca2041c2978db501be04cc466898725de136c26f40c385fa07ec413820127ca17ec72885e90a5e041c26d92ef131e235c061861108aa343c6da825f04f5030e0fd93e51ca20bf410088270bf617a426d92ef130e27c438d852f1ce258642268db48043027c02d8005306e0024bef80c3273a437486c80211ff5030e4608fe7208a40d40e2963f12d626bc2e4409f810600ac04f80c3000a4e7205cc0b90066020c015809f05a24d74061c05b206502e605c809f00b603ac82540b9805a016c041802b013e02840e581d10e1a4e743fd892b1f49027e041802b0936016c0168559026a15cc2b6809f225644948289127017202840e881cb010600ac386892b0ff63c9ca6040b9810600ac10c97dd05a21d7c7ee409f81060ef409a409b899e298c074405b8776016a03dc6630331016e03d83ad291a510402d83b90825016e02d809b07725f7a04dc07b075a523440080051b8901ee1dc805b2fbe0a74036c5250065014e077848080a30174002802700d101160dc808a8083001408e80688063009c02e4029800a01a2013c11d21b1007610b8a970a5e089a00cc8310086036c31a86fa801b01a4296852f1b75002e03485d50a5e36da002c02d003a0ce4002800d0ab208a400c800b07625f7a00cc01900170ce400285030016616c0c8400b803a0ce4002800d0ab208a400d800b00a215c454a4019803a0ce40df82d1000a00342ac82291d7e002c29a97df045a45dc2ba8fab0e4e0cca006c00500360074005800d0032009c281920300520e8c38f97dd067a125c7d587e92b7a4a8c5494029867200140138503001a002c00e801900363afc12781bf05a2287c8bb8593038a105a013c00d0016001400c801b004e1c7c19e8497152a102c3f488311f5601043c84027801a0014205800d0016007400c801b004e22c437f8a1f11821ddc14485930bb640d49738ffa804f0034005801d0032006c75f802700660b44363859b0dfe164c50f87e9078d009e00d800d0032007475f859b0352105200cc005001a006c75f801909f2044c281805d098e129c04586f321c604fa00cc019004e0ebc00e90d9227a427c02240198032002c013800d09360ebc16887770d8e007489e801b1d7e017426880290de6104c04540298826014c09f401980360ebc0068ebf0032085c37984131af9006600e8033004e0ce41d7800d00363afc00c8051088a070c0184019803a0034013849b006600a400283af001623040638ac3003201ec03684d080f7002c19c87dd027a19a4be38761242e424a036c00d004e00741d783ef00363afc20991ff011601b437980538972091a00cc01905fd01161d7800d0036007475f803188261052014c3af1d8e014a013c005075e003400d801d00161a94068802700520b440658033100a0f648e34029801623042528967114a164c3f280b8804f007400590351ff643741178f7100660b44491400d8036007475f8027077a0ec40d48415094e007419c83bd004e0ec40d48151074a0b4400587511182006c8bb800d062640d2013c339003a00141de80490066009c1688375099a132c01485090192616c3174029800a002c27e86770fe63eaa013c01d004e0ec401982d100ba002c4608029000a0ce4c2d87268053006c00597b5092e3eac30787eb0715009e0028049003a0ce402e801b1d7e132427c867b094e08a4045808f0de604fa00fc4790115007600e800b06720014958801b0052012404d801f004e00c40638051008a133428197b5152a15c402e8745094e022a022c01d06720014958801b0052012404d801f004e00c406380510016125c0dd88c11f5615d433184a312de2394adc8045105601ec19e83a5080d01ee3f49822808b0ce400292b10036002c01480490136007c0138031018e3eac331801d118201442ba84a312ce22944b7890d092e19245958633008a01ec057801b0cc60ce404d800b08660cd466d95912082132c995407b956a06ac5b34045800a00a402483390136007c3978027804e0fd436d401f800a0ce401480490c66026c00e81cf03ae1fec07f803108ce08b40228535003a002c002802906720124319809b039e075c3fd803101fe119c02288c1045a4ac400d81bb00f6) (q (ReplayFast.packedGroup 6 0x904088860b2b3e129c4df84e5044a00b40b483370be613c4bba808d01ae136c106803302da0f3c20940ab804617ecc20940303f605a4055808b03fa04ca055c5fb280661040118169005f17040fd4023817219f49f280ab005e612c0118e690b76397a011c02f3096616c05580b90cfa008c68585bb1a1d008e08d880b017219f49f280ab005e612c942886f0162008ca0182731106097c0f480bf1cc611dc4de89b312aa285406180fb1be5030e2ac812322fe208c27a84eb0e1a4a44a1640bf8236202c44180ab022202e433e802f30964a14058886d280617b4353878b0b7602fc50a8355106638fc8c78e2300ba11c41fc87bd0e7e272205fc25f110626ccbc785612ab902c61e485bb05f900be05580b90cfa00bc1e485bd01c900be08d80b90cfa4f9405580b1110602fc0618c951932202c2f788952fce61041f18c3703d211dc4de89b312aa23dc50a80f70216156439b917f0c0613d40179104821731b407dc1b50b46046207bc7832859030e05f85bd015502fe08880b90cfa02ac0588e63192600b4c20933d011a093407b803300ba4b2429984f5098e149a058c5590fba0882055c0b90cfa02ac1e485492b3e26fc06140ab8a4a02e49f2867d016202fc72d96c3094e4fb4303886f005a09340558512817f044405880bf011a02e49f2867d02363afc44a97e72b3e4cf46848ac91caa395c1268a3b033a03dc0198daf005a03ec35e84a9065103ee6d78d09035a11343258e3d0e620fbc1d6839911d205c40b240f78f3a1ea40d640bf9922567c64c40b181724f9433e81110fba0d5c05f8c912d86129c9f6860709e221bc12680ab824a02ac01189ad01620e0426c40bf82220d5c3ee80b927ca19f42df8e550066129c303834f09a21ec405540b98172017405f8e4b01ee3924075959f191e16fc72840f781ee16ec72840f7b09616f464740bf80ba02e4c2d811b0a5e117c1e480fb0bea042c05f82fd01ee612c40581e908ee139407289bd02e64a1a085c5bb079103ee2a480eb2b3e030e07285bf05f902e605c80c305fa047c72840c3817202fcc2d811b02226104acf984b267a1f3476081630bda139412585b70a7212bc07d805d0186042c2978d07191e07a4bc789bd11ee33049d28e1f025626c2085c45f01ca07a4bc789bd11ee4bfa07dc0f71c9a3254297808d1e6d02fe75280be817302e409d81fd017204ecb63886b0bf6500c016810b27f606dc260813509de13b42a583df0726144c07d805d02a25f7c061413b81ee047c7264135805a17ecb63850910d612ac37b410b8172042c08f854908fa046c3c581110d4e220c1fc87bd0b821fb4506898d026a500c28585fb095e585c07b4135823e0392085ce4d1c9217ec2e09403191d02e62ce802d30b6046c405810b1a0e17cc09a80b926265e3c26d853907f639242e08c8f09064a1205cce1f0f7a1f7408881a1166e2ccc2b186a70236220c4db89b312aa282450a82b30fda3cf438b87190f061e2c3c2863711ce39244d7896d094e181c4df84130b8a127421680b9011a3e1209ac10b0236158cc2d8d07147636b401693fb232a130409a84a709e2151c07d81d2826b17cc0f491950a724b044d98a15062e3922085c71b0236202c2e581110d4e00b4c2d88831d7e047c306845f0c1217cc0f48135055e1bcc37886ed0b7204ec4db89b9137a26cc4aa89b5134a262c47b8a15056611f49fd9195095e12fc260813d0f6e1ee431b88e7120224dc4b6891b027e055426d95b50a3e589c085831902ae1564303849d2149055e18b854882ab117c0f485f30a1a5dd406b80fb01de15249d28157081a039209fc5390be6172c3ee849b094e08dc2a497790f160d542c08b23217504f638d89850232090c11a846f0afe147c2d684db063e04f425584a9094e1c3cbbc86b2827b143406b82108277616c22f811b1016044435387dd005a220c989978f09b614e48ca847d057e11c43de89c90abe0fec2a44135901627e44f7895510d25e3c899847c82373afc08882770236616ca019285309634442f685fb10da39c473581e9026a399433e923527f2394c1f88539095e041c09d92d2826b3afc088811b137e3974c2585bb1ce1046e75f82771936098c046811b1ce2567c99e8e5d049604d42de8e64826b3afc13b867d0132394c1f8844e82373afc64d811b0cfa056413b8a731ca504ce2df81668237326c2df8e6482230174088811b0c0e357410b85d90a5e356c33e85bb1abd046e08d8111042e500c624805d028217046ae411f8a5e017208dc0051a55044608897e705ad04460888d551d7e359c406820918920b5c2ec82171992079c02e852f2b3e356c6ae867d27ca4bfc6af84251ac1044616b8ea50222332400284531a5504466b08ebf1ace085c2ec8a3b089a34aa05ac0b50115043e1d083bb217503fe2f286e90e6103a675f8cbe81cb039475f855701fe109c087811f01d2044421f81e9258242844de40e58236185c07280e9022214e429d8ec10969046eacf80e581fe046c16e8427021e03a4088843f02660394b234133821e109c07481110966139408f878b0295047e0748111021e10fc2f9811b9d7e155a07fc00501fd03a60748459026611942ab810f087e046c213964705ba135438e811f1d4a12ca099c44d0b49046e08d84650aad046e087843f0bf6487cc2084270236) (ReplayFast.packedGroup 6 0x12a400480cb055a0c1a05ad4030bf626fc02e80eb1d7e02e41a2884b0a7e5f7c468805306fa31f2048d40300ba03ac054809101720ec4bef8f0b076602d205cd153019502464e0801b0122140c1d684f51f96121c8204071815200cc03883ad016a02440bf40b589b202a41d8884b2226424c2b985c300d501c601180a925ca00cc4e0805d000a01c402a80b506a6247a05acf8309e2039425e80ab8b8201aa054c0a930b6330a054c0a90156008a054c05d1d7e3514b23895f12aa178c10b80a90a5e34ec33e93e5028234fc6a092d900d502ae22c80a9800a349a04cc14100b9023638d916080ff01fc3638a4680ff1b1c03f81a903be023422c846309ca1134011846501320c4435a86bd112a0c2419284e90e61026602e80e500aa02a4c2088952b3e5b1c44285ed0712322c24297df12b21e0c95d408d8d8e01e203fc3b90d8e01e4002802d00aa0ef42f28e3b0156118c04c845906b6247c04680d70cd21ba427684e909fa087403f837e8157156436383bd1c7601e400b80050d6a1af401687dd00aa1a9422c818f0462061448f9069004613940e383a301563cfc07094cf042e31140a08f46815700142ac9173069a0dcc3b090b324ea144204cc0550d8e001403c83bd123e00b423185e50d6a1af41a68f1b011b005c3e487f12d6e0dc41f2407f8d8e01541dc84d1299e4544425807f01e1014e4e081d10142072c029870c80b3326461f8cbf15f6323202ac09908b200743638091013200b42638671099a0a7402c83bd03be0154a11828b011a09b4047c3b500b9023604c8055069a140cc0040558122133402c83bd03be0e9404c8465003a1b1c11b829d005a131c338805d011a0d6c02a84f90a06023c4e7825b0769023602c83bd012213340ef805d0132007454082a908ca113414e86c7005a131c338830f069a21ec13682fb076a4fec25382c710fe06a4072808d0442618c040d1eb017101660488099099a007414e86c7005a131c338808104da0a74016835b15021134232846300b2129c0554059853a3a04919818304e612ec02c8087123102ae01684e510f60c3c154805d076a0ae49fd94f50442015c4af895711ea24a44a580b90a1e17b40468401069637941098cfa811b039415a852f18dd00760488099005a131c33884cd011a02d416f82e500ba031c23280ab03be129c812811101020d6c0618aab1f6a0072063c459013102d6048808d013200b43389841112a13d4281835b07760d7c07f40ab813200b41de83b901020d6a046c091013200b42638671099a0c3c1a3834d01f602ac35a984b0bca017400d84a70956113422c846508c621ec01184e508da04641d1868f056e5d940c98287098614640ad98890cd249d40d994cf233a143c08582171e2617b43a392f928b6255c3da89291092048c04685f10b7a1552046c05d016a031c046412381ca322c054411980ba06a409580e507122ba42bb8a0a815702641a68347012200b433884cd05fe0b9413680ab0d360f92055c671099a024404c834706b20b5c1a6802d04da131c08c836127f610ec43d805d094e02aa08cc459188d03ee04c834d068e02440168671099a1d2417882df05ca09b41d28693062a20fc81284592e3e288a079c6df0b6d0246048805c8153100c0b0408d811a4b8c10b40918ce203ec1ee83b1005a131c26683af075a0204048801b15d21984054810b09ea086a054c12f14163e848cb8fac81231334263802d01320ec433880fb07ba0ebc1d6808107320d6c226830f08ca118c22c8f4b07de0ce408d801b01521bb437880f32f7e04640dd841f2382024416f90372042411481888b50d06123413f938681e7042c27a80f282330394bdf811923d2470c7d040a98152506c16d84a7048d046e11582d903ba627c12040fb805a006c1d686b50fba0ec404c8339098e13341d78eb501020e6407d835b0266046cb1181228267131ca11802d00360eb435a87dd0762026419c8671099a3ad4040835b0642046c091836d0a8a19e4095812f01ca070c7f388ad1ffd04ae1f58f5e8247610479681190215046e7d08f911f9e3e6c7dd4119825e03948f481c300ea3f9a085cf4d1ee63d9c4338f7481f70d6c226887a813347fc75f84c7000a02642e685b9094e616c2ea80890e22029429696c70bf62254529940303b10296b23895f12aa23d42fa880b02962cf42b5823c8133616c07d805d000a01a429784c70232046cc20933d3096092c04c810b18be36e425385bd0149042e263810a823704446de4119800a0224034852f1d7e04446df84a7014a17d43c585c102ba317cc4d8dba82230494085c4f50bad03ee02e800500d214bc8ff80231b5a1b1c253867d1b6a0aec6d740f7838e068a061cf6f1ff2070c7c180e4817f1c340ef40b986c64e341b281050e3a0a42058cebf137e35f2055c2d7042e2a5c29782a10be1007619b8227003a14bc23a40a580160172017c80b2f1e48e429c87832bdd008e75f8023015607ac058808b005e616c942984b10da07ec05c80a502cd02e6112936902b10296c2d822501163afc0ac81eb101648d429c978f136628544d4402f804602c40458ebf02b202ac0f58241014a05a401797e7267a089412581e90b7a059c33e8ec102c60aac29c81072f1e26f44d88cc1041500be0118169016200bc04540b1804602ac0f58ebf02b2)))) (q (q (ReplayFast.packedGroup 6 0x2146b4867d040502164ae89ef042e222c297871b011a4b4404285fb1aed024616b806b1d7e17046be408592b227544ab846d1016037c80c40718132085a035c0e51d7e315c03591ff112a008c13380712d8630bc62696c7014a3142038c46300e101ae0358071800a310a035c2d7042e3afc62b888301ca47fc011986312b2275402e852f0282312c62693e5062e3142014c35300b60eec00784d2802b0034231801523fe0b5c0118217005201ac02e852f016235cc2dd867d1b0901ae02e8267042e14bc03580d1199619f407585bb199d01aea0180eb0bf616ec6b6867d1afd00a616b8023042e12542ee83e104e6500c4ac93ed0bf627542aa831702290056232800d9d7e616c8ff806b083e14940068005015e09cc9b896330b5624646e58ae10b76374a006c02523fe0014014808900d6149420f80af0e3a11cc441807104e63a049b89633250a500c00a826f0316368c6d8886f00ba1b842fd87c72e220032038d1ff000a0224012802900d614942fa841f0e2202bcb23895f12ae23d44948e8102da083c11d885705520ee45a3406b800a34e403589bf1a5d01ae011800500d6616c044406b8bfa099c052989b1a6500968ff8025010a01ac0488ded03fa37bc3038ebf1bea035c167857f00e202a414e846319de17cc253867d20b614bc6f44091810a01ac30380252b3e500c6f985bf18d9021601280851bda16ec2de8df3309631b2042c02500e202a40428c6d0b8237cc36384211455021603882750151009604280b5018e00942318c32804b021405a80e501223afc63c964712b227544af895511ea0094055860704ce222c01780fe816b009407880aa804b021405a8c7730b60092055c06b00e202a405585bb0186616c20f8273015e479467a8261014a626c70640c38156030c04280e08187021407282670122222c6199647014a0372055cebf010a31e413980710152107c05791e50b763842042c0b5010a3afc70e80ab010a3afc0488587016a387431f826511165b0c9f6860710da4b441258e01242216fc708408584ca0214085880b018617cc158811926ed030e05a8005025603ec048863f010a099430381330b7e04d4c2d80c2826b182c67a41338122222c968410b810a024407d8265026a04cc31f810b000a36742318cf6826b021404880fb04ca02d44459647026a385430380fe826b099407d9647010a17e409a810b8b7e042a09ac091016a222c9f292d11bfd021604880fb04ca02d4038806b026a591c2e080a512ba2c2c5878e1513de4f946ff852f010904d603585c1026702d4002812b9b3e118c67d41238a9a148a07dc0b5097a03ec055411989b61bac1fd40fb816a12f420080050b1a024423185952d5a257c4ac88f512aa27542df802f01f503fe96880fe8217181c048888b27ca07f49688df881bb31cc9f285fb25a231ba012cebf016a024403884bd19f6387413380251bfe4f9408c8e14804b222cc31895d13de257c4c688d504ce14bc0128f392c2e481406e808c81f713dc0fe8598816b01c405486c70122222c002959f00d63afc05a85870b1a048c231844d14620ef42ca80fb24da079c406899301c902d6bf38ebf016a099cacf806b000a042c04488952d8e02946ce410bab3e01ac75f80b50122222cc31895913aa01c405486c7024650b444a96c7021633da091c7831461042ec2085ed112a4a14b638ebf016a0244445986312be23d4133959f00d6029463981732512113407d40b58122222cc31895f11ea567c03580051b4222542318cfd30825b1c94285ed1c2e31e4049c17316790216042808c805f17cc59e816d005d02460148091005202d4049810b056a048c0bd83f32d5a255c0cd81c904ce11b403880a9084207842e0806b025616fc12c412b839207f433e8143053207a40fb409382160ad4091817b07e65ab44af819b0392099c01480d50392070c049844d030d048e03880a902460f540f0412382160ad42e0806b080216fc12c81fd036e1f642da91a70285042ec258071015202bc0f09721083e01acb1985bb04b103fe303940301fe37ec63781fd0b7e37e207fc60728064f94639867d0b7e383207dc0fb30b633b207dc10b18d603fc07d410b8c263afc6f3810b1bba097c08c989b1bc1046605289bf00d503fe30981871d7e379c0858ddd2c8e097c07f8de5110e170403586072d864fb425389c125a21424437824d1bbe136c8a782b11bc1042e22c80fa81ff3afc8ff8de701fe5f9c67640ff8c26377444a82672d8e5b0c6f080a500d503ee0028d9281e301c4b9080a881c3118c06340d7800a3652063c00518b101c61688070818719f467840b98a06133a038d1ff00e100be2f9802e816b118c0c0409188ca053a038c0231d7e01c40e4814f04ce024444a97e72b3e5b1c0c0806b014a050a048c0710392008c02e81e10152024412c985b030202d401982b5078a10b41cc81ee816b07241338ebf029e03aca0180a50bf6050a048c5bf0b7603ac15a407180ba3afc011800500e216346d082670a5e365c9f28d9d0122367cc2d80d101110246002807100ba16342978d970cfa366cc25959f18b216f40354071815201c4c2588952b3e00cc313806b012205fc02a83b110965f7c96483b3002e16cc42081e28123225403f8ee1247604da038c05d1382047475f80a900e226fc04880b5003a) (q (ReplayFast.packedGroup 6 0x133c0188295063a242c1f389970ef5013e03f804f1722036a015c9c1094e10dc07780d3057a0d6a013c3bd2529002e0038083004e0fbc5b8800b083e106c10b8005004600acc2d85fd0e225ea44af88d50a86010e6968569001900ae00394a7004e002c20f81bb1a06005405080a705ae085c0e78b71005a00ac129856900621324254804328064a1427a886f07624f3c19f8147293616ec2bb92531ad5010e446919d01e5002e0158027000e00bc002804300d200b4129947b1206228417a8d03294e014426484a730b6044402e922d001601042dd87948087001c017802700ae340c01584a9094e010c077850326ea044c75f86210f66092412592a48087015c2538007004e00b4002802b051a0d6c1d8844d067e0a542648007005e0bd40168077008613d410f94f48087017448288a5120e279c4858997005a0cfc00280370a62022c31591af24a643bc83b878b147900de02e802d067e0014129811d008600dca6590ee80af001ca53802f004e00b40158031000e529c00282f5051a2304076839720e5009e003802700ae132403e80af001a085ca11800501030174b5185fc80fb015c2648027005a020c06a802b000a01a412981c5094e31842b8805d01ca0014034807d0a5e13d42eb8c5e809f133c016986914d6486c027975080af001ca538027005a00ac028404f813a45fa013c02b0042009c33d804f1d7e001c253805704e630e474080a1112e2cac942984b002a09bc18380f510de5854043837880af009c2648111094e00ac010867b009e116475f808301aa001c146802f01462a8403892c7011e19ec2538ebf00e258543d9954705521164c2d84e5005e5b341ca825b004a03bc093830f0442020402b4071805a0e1c270905724764d4c5c840278056001c013827318723a0405380a1112e2cac13793a930960054043809a804f001c19c802b0a0e2414452890b132e0a3404180d500422a8422c8339005a529c01384cf00ba00c418e85310a2a030494c40278fba529c01684cf00ba1a8401381f50d5e1b2c36e402b800e020c146802b005e0c04002807101260f0406a80451d7e1224c2d8254808b0c0404180d505f2015422c844d082607e488280448127001c015802f005a19bc038800505f20c04041828d0912017426580d5011a0ed473e85d7024a58ec19d809189fa0b02046cebf00e706f4303812880e3001c015802f060201fa015c0af003b015402e84cb003a0d1475f827328064fb4075850b0bf614fc776401d884601fa003c07105a2001400e9265000e020c146802b00e600b406a82e1011a3c7c34b807f0996143402e93fb070203340ed80ea811b530486c402b80e200aa042c3ef08ca118c08d4071803a49940ea83b100ba5f7c075402b80560014a60402b803a020c14683d1005500768ff82d1003a499403880cb048a0e142068b59074a0022038c2d1003a01c4065403fa342242c4718903028a00fcb2c817503ce10e49bd86cd261101c6146800724ca00b4027805d05a21324a1182a900e20284002801d0376020c1ad832106d60c8c30c8013071e021406a81d703aa0a3c71b81ff07620cfc04680e70122489440f8fc081230b9c87990ed0c863ffa046c2d100460bacc168088810b0fbc139826e80e302841688023000a020c034804111163afcc2d9499250a11ac388886d231e36a453a4007800e020c06a82d100e2616c282407185a200cc003808301aa021406581cf00e249fc66e407185a2001c04280cb0122020c06a802d0d1625040198013028e06ec380808d02262dfc038408d812200b434589410066004c0a381bb0e02023429a8070812302e427e8a78811b0284c2584a9094e1194183408988fe56840ca408585a2001c04180d5128200cc00981470e0201541d897df00aa00b414683b1170206ec038c28d1182001414d922f1f71001e1688033000e0b8400294c121b201262819402800f0b4c1f7804905a20154016807f000a00cc03880ef0c32021408b866f000d0216002805514c65304839407187de03e4024862f0cda51a413991ff149e36a2035c0cb005f47fc0428071012200bc03580231d7e0224049821704ca4be44ae89ef12be25544ab889508da6104b6196c70bda3334668880b02ba4dcc103808d0a5e332c8bf867d09b61744667408d842e0234665867d0b7a333a049c06b1d7e008c0178091011201c444a96c32d8e017410b852f012635b429b8d68812745fc33e84db056202946bb408999ae085c13292f912be23d444a98412d86024a038c091005e2254035802304ca001475f821725f2257c47a8089013234e4038984101275b1c6be85ed0126362a04cc089004a085c011826525f22254b6196c7267a0174125852f013235dc6b6867d014b16f46bf4099842e1c744ab8929144a0aa4445846d0a6e202c0f4884908521f5c6a64089912a008c00282170112335c03896c700ba3334668852f199619f4667844d0246331a048c02f112a01ac01182651d7e02142ee80050bfa125401180712d8e15540528114810b5f9c017c005005e17f403582d700e217042aa402fb0b60b5c0358005005e022403885c1199900be16b806b0046085c31f895913aa257c4aa88f504ca222c0028ebf010a181c0388d392d864b44435886f005e34b44a68d32810b0b5c0358023042e18fc13280910b82) (ReplayFast.packedGroup 6 0x47d0403580024082018c001206d0066000903880230ae4012400f800240f2006c03b02f220c431a967e80171084211802e800f15f40084001805a002c003828d000227cc02a803080030004005800700f2006c332800f001a03bc000802f000a001c14694a5170a3dc48e8805f017d00360078001005e06ec0058007001a006c3328005051a2a7c8a0890b121222f44a383bd16c2529402684051ee24f341e1806722a241ca007c00b00a200360058001001a0a3401a83c080170ebc00d8665000a0034003828d001601541d880188017002c0028007051a41ac03e8036801700dc002800b00d200041f7802f0bfa06ec20684230836008cc2d82672afe1a144af88d504d634b4007988927ea0052007c3b10002002c01b802f00920fbc00280690bfa106c011957f12be23544ad893f0036281c485896d04ce108c16b840d1a5206ec3328007051a003c1f4804102063b8a01bc3b1003600dc02a8005001a001c14697df273a3ee48558fbf213e55aa01bc005000e0a347a5801b00720a04485896d006e003c17183e8806f00e4006800700160a3476a8a2f000a3d2c00d82811212274c034853d1e6a13d401b4039800a002c034800107de00bc2fe81bb081a106cc2d80230e2255fc4af88d504d6010a005c3af00021164011844d08c60ec41f78005001a001c1468f950112255c4a5800b0816006610a890b11c625b41f497df273a3ee48b996a12155002e00d8005001a001c146835b061e002cbef939d1f7245cc84f90ab007e3efa007c00504d1002e0028f950016001c1468f4b053624244e9835b061e006c0068055145e3b54767853d1e6a13d402e803707d604bc042400b800200bc146800f001603f41d783b108b211342068423170200141468007019e4504485896d0031002e0078001005e06ec10b83ef000a001c1468463075e0ec422c844d081a108c3618b810046242c4b6800a803300040118001005e06ec10b83ef000a001c005d5a107d2256c4ab893f0015003e03e8055000200bc1f78007051a0d6c23183af076211642268f4b067e008c007832104e6063432d400f861e0094a7a80052282242c464890312e2000410b871d005e06ec003940f0112255c494836706ca4e3403b810915220162005cb3f08da000416b8ee32b3a01840318267287619446a381e719890006005828d000e0c3402a800105a2529c7b84001805a006c005848900720d74002800f0002006438f808680330b440078019051a002c003830300720ae41868005294e01fc35f826d00ba1c243484039801e00041de828d0016001c18182d1294e00e4bdd8909128e242c45e800500ea019a00cc01901020d741a68339001e021e16894a700725eec48191750cca002c1468b8521162f1c8e84081803200041de8339001e0b44a53828d0016001c18180392f7624244a3845b00eb534c1e18b85009a06ba033cb8527aa025a00cc00f05a2529c03a8fbe8003006c00c8665001e002c07b803905a20a3400683c1000a0a4c48588e3117a0254000855912da5a04033866f0a6a1584428807f297e4352033c28d0016001c186401985a20014a528ffb001f002c146800700aa0c32005c067075e001c168828d001e033cbdd890b12da5544007800b00320b441468007001e033cbdd890b12da199450b4019810e022c1d882f701020b441468007001e033cbdd890713ce240c20f841900ba00141468007019e199400690ab21ba3c44162801920e60f2c1e6822d09fa459c27290d1026204b424786cf235e20b441792fd0e7e02f44e2408b800e003c26c4019800a0062043c08701160b441468007001e033cbdd890b12da1994b40408b85a21d7c7c84087800e003c7b8808705a201d603a805c810f003c7df4081801e3fea033c02d0035003e1d7802d00ce003c040800700aa3df2040c2d1000a281c48489d3001e0ec400680071eae3db4a6b8f8080fb0ec4205400f805a019c02a82d10762003c002800d200e42dc03e910e801f0014168803905262414452800f00b901f62bb8a34801f0b443a283912a59003603e8081001a102c03e800f01030eac1cf8034801f003402a8399001d00d6003803480fb003402a828d000e0e641864077820a042407140599ea655cc7a8405787fa0ffc02c403583be00d2027c607037900361d183a5001900d6003828d005e533c4f9866f00fe0b92006c399051a00b45c08005000e0854485896d001a4e74196883b1d950036002800703be0a340068035005e4a540278c67000a01349a8404f800a0dec226845908ca118c9a8804d00b100d69048f6f038a3d62018c0052982003200cd0dd0032435a006c007051a1022005cf71000f001c018800b3096001405784c9006a085c00a94230101002e005803103a2060c0e58189000e0a3401a86d7001a00b4009835d003624ac3a994a71432422a01ac00b006207440c181cb051a00b411f80128063001c017800b009e00c42648111075e0014034970b0106035401386d3023e2afa018c007005e5c2c027800500d2002c025802d30b6015ca53803109e20dd489e86c7006a42f202bd85b005a1c8431780c907f5013e00583af0016013c028c055077a0022027c08301aa002c0258007005e2704231828d014600acbd1976523fe529c19c804f00a20dd4265898280a3529c02e828d0f46))) (q (q (ReplayFast.packedGroup 6 0x9e0008710804b000438a402180021b5a00fc00107ed00660008078802f00047434015800241b2009c00103e100460008f44801f00046d24007800e0eb4168800f00aa0ec417b830100b200e401a803f2c9a01944b788bf0d320ebc028400f8002001c1d6802d000a01a4031800b823a0172003c00700aa0b44005803b217a016c1798f6f20e21ae4016801b0cc6003c86683bf035217da007c001007601541ce90bc8017000400280690016054c00386d31cfa1a7435f802d0036003c009801518ba023402e82a90022121439f9624802b071c01f83bf1dfd004e35f8ebf05f201ca007c001000e002c002805505a2003c63387e9009a3e34087954f076d003e00080070016001473e83c300aa071c007805b1ee23e0477f92c90fd20e9c7598f6c801f00040028e7d00aa016401c803f0ae60be402787da801701fc003c001000a01a401686a30002036c154800500d2002c3698e7d01021c74512892912ae003ca2087eb000d003e00080050da601a40a998631b69002e5188001005a017402080078776018a000c45900020ef400740018016000402e800f0cde001c04f84cb00b601fc02a89c1002602bc17c808d076a049419d80d30122175a009c00b00020074019400f8016003c0258007013e000402d807f00aa004c1ba80330146118c01589950326022c74185288027000402a8052801f002c02d80070782000403f80450016016c0008055013601b2005c00b0772002c1de800b0002001c02a89c1170200ec01f805900721fa4b26857312d6274ca4783a30085002e003800100aa2704005829d001e0e94021803b0036016403d8050801f000402a800b053a033c1688007007600fc02c803900a2070405988db2331002e000800700fe002c1dd866f03be0d64017400b8002001c03f82ff00aa002c15281a507421bbc0ef8aab01aa3fe485490bd10b24332005c02308ca11342318001000e01fc1e0837b001600bc02b803a8017077c003c001000e44f41d8805500b6075404c4007875e00041d88055075a0e6402c803900a2010c42c803e80074c8c1398149122a5622000c459000e000c00780010e1620041df88b1004e00ba000c00700160064000829d068e0e84a6380288003000c0058007001e270400088b1005e61e409083a500a2010caa78058801f000c00783af22b9002e001800b1a06103c21080ac801f000c0078007003220041dd88b1005e61e40518070801f340c1d683b107320272003d84b0007001c001801507de00641548021053a001c031801f0fd6000c00a83ef00320aa4010830d0106270400d82d1002e118c01297652f46003c02180130786467c78281d9044224d445286af1fde0b0a009c9c10026006a012c007003e018c2ac84a700b20ef41d1803915de010a00ac01f0006001c1f7975d015200544f980cb074601ba00fc0070006007c1f78019055200844e0829d061a020c1f780190552006c03180510fd6071464c828509661c743a28a8a804300bc011985b06d20cdc11383fd07fe03a438e8105261a591a00fc003000e0fbcbae80150152032cbae89f300de0e940104003800e000c1f780191382006c0128063116200bc040801388f20c72001c003000e0fbc4e0975d010a060c05480630fd604343a080c50025000e00383ef000600644e080251162014400f802f061a0204010852900fa11942ba823700b100961f783531556011c15282a3011e0a74226846300ce00bc0118369044e139423283a107fa0ffc23a8c8711164bec0f3919f01b232fc38d810712ae32cc26d85a6803f270400d800707de000c00c806311620144256802f061a02040108645063a1e843a18745038a1fac03a80251932040457a835a8007000c003975d1382006c1f781df01520284010806300a21fac32c82d701960c6c23283a50f66010c33d814d155e0162001c0072eba616c1f789c12e3e02a459580a7004212b43d080970006021c1a68061011201dc1d28b7d034e1614049401981b601aa003c007007603540528095053a00641df90cd0012510485e85730c3900660558007875e0eb40288007014a270400d805900c615d400f40078762270400d83ad00c6196419c8113007200dc1cc83af00a2010c01e8007009213d400c805d08224a8401884c9007d0296052803b077202ae01d80d51ff20eec01d90cd001242f442c83ec814b0ebc4e0801b075a018c04a8051014a00cc67082d1006a129c02c88c107060172052c9c100360eb40318659075a00fc2ac81c3094e0164935814d0732010a04ac0a5012a02a602d8f32814b0eb404a409d80c60144021803929ce00fa04ac9c1012a000604f800107a50256139809528060ec41d785030133026c2924095881a5d744e0835b07320ec41d780630072025405b8256812b06ec04a91510db2018426b80131c6e02640218031255a003a00ac35d002900960b7802480030004177409b800208e204cc0010445025e14b802480df0d74037409586ba0e12049c0013005000e0018024811f06c4012408b800204e2044c4ff0049021e82a8024810b292c0124081853e009203ec001171d01debc8802480eb4df40124067a59a0092031c00120810186190802480bf00041764059800240d2028c0011fcd0126000903e80870004818403f80023d7a01dc001206500e60009044806f) (ReplayFast.packedGroup 3 0x1a94017805f001a00043038048802300241d6800700160ec401c805500b200146818423007e15ccacf80008013002c00380291d7e002c02a8007000a00ec004985b003e140400b81ab04e649e494d802101420334286400b800a00ac00883ad00c600b400540119d7e001c0028031003209ccc2d805b04de018c01d87eb0012007c16b80a701421b440d593a91256004c13e80148013001cc258030800f001c20f800900aa00cc0ef971f09760094008803b00b214a42b983bd00710096003841f00fe0026003841f006600940ef83bf00121362019c0af000d000600080ba806300040df402b800201a2014c00107ad)) (q (ReplayFast.packedGroup 2 0x241d7800b00aa001c00483ad00b20ec401c8573002200040dd800d007e59344b589af0b8a1034002802b00460fbcc2d80272f52256c49f834500a2000c42c93f3001d003600080070012002c785801c8003002c02a800700120eb402c83b1007215cc002802b00460fbcc2d80272f52256c48b802d0036) (ReplayFast.packedGroup 0 0x23fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41535 : (runProg 6 (evenMask 217) (s41535,get4 s41535 0) p41535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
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
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6237 := (m.poolC false [18, 23] [30] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h88 h90 h94 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s41535 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3121 u108 108),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u1 Z3 1)⟩,⟨(R u79 Z660 79),Z3847,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1413,Z4846,Z1413,Z1413⟩,⟨(R u102 Z2379 102),Z5487,(R u102 Z2379 102),(R u102 Z2379 102)⟩⟩,⟨⟨Z139,(R u63 Z3265 63),(R (R Z7318 u24 24) u88 88),Z139⟩,⟨(R u49 (R u1 Z830 1) 49),Z4072,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1628 u24 24) u30 30),Z4986,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2593,Z5826,Z2593,Z2593⟩⟩,⟨⟨Z300,Z3467,(R (R Z7554 u24 24) u88 88),Z300⟩,⟨Z1016,Z4342,Z1016,Z1016⟩,⟨(R u102 Z1967 102),Z5120,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2783,Z6299,Z2783,Z2783⟩⟩,⟨⟨Z486,Z3665,Z486,Z486⟩,⟨(R Z1256 u26 26),Z4688,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2161,Z5300,Z2161,Z2161⟩,⟨Z2961,(R (R Z6805 u24 24) u88 88),Z2961,Z2961⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u127 Z3163 127),(R (R Z7174 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z708,Z3881,Z708,Z708⟩,⟨(R u90 Z1435 90),Z4888,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),Z5601,(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112)⟩⟩,⟨⟨(R u100 Z176 100),Z3318,Z7433,(R u100 Z176 100)⟩,⟨(R u90 Z905 90),Z4127,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5031,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2636 113),Z5852,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3527,Z7665,(R u79 Z344 79)⟩,⟨Z1052,Z4466,Z1052,Z1052⟩,⟨Z2015,Z5176,Z2015,Z2015⟩,⟨(R u63 Z2823 63),(R (R Z6395 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u15 Z530 15),Z3704,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z4739,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u44 Z2193 44),Z5326,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u90 Z3001 90),(R (R Z6903 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3211,(R (R Z7212 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u15 Z737 15),Z3974,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u94 Z1481 94),Z4920,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2529 113),Z5661,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z218,Z3365,(R (R Z7504 u24 24) u88 88),Z218⟩,⟨Z952,Z4186,Z952,Z952⟩,⟨(R u100 Z1800 100),Z5057,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2690 100),Z6035,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3579,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1095,Z4532,Z1095,Z1095⟩,⟨Z2107,Z5217,Z2107,Z2107⟩,⟨Z2865,Z6623,Z2865,Z2865⟩⟩,⟨⟨Z579,Z3756,Z579,Z579⟩,⟨(R u90 Z1338 90),Z4767,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u44 Z2258 44),Z5397,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3031 63),(R (R Z6950 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u63 Z3239 63),Z7290,(R u1 Z89 1)⟩,⟨(R u15 Z761 15),Z4023,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u94 Z1542 94),Z4945,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2546 49),Z5740,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z264,Z3417,(R (R Z7533 u24 24) u88 88),Z264⟩,⟨Z985,Z4270,Z985,Z985⟩,⟨(R Z1894 u38 38),Z5081,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2739 113),Z6135,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3619,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1142,Z4642,Z1142,Z1142⟩,⟨(R u44 Z2140 44),Z5263,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2912,Z6752,Z2912,Z2912⟩⟩,⟨⟨(R Z616 u108 108),Z3800,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1382,Z4794,Z1382,Z1382⟩,⟨Z2339,Z5449,Z2339,Z2339⟩,⟨(R u44 Z3074 44),Z7000,(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3125 63),(R (R Z7093 u24 24) u88 88),(R u1 Z7 1)⟩,⟨Z689,Z3860,Z689,Z689⟩,⟨(R u90 Z1421 90),Z4853,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u112 Z2386 112),Z5492,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z152,(R u63 Z3271 63),(R (R Z7399 u24 24) u88 88),Z152⟩,⟨(R u113 (R u65 Z856 65) 113),Z4090,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1657 u88 88),Z4995,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2598 49),Z5831,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3493,(R (R Z7562 u24 24) u88 88),(R u15 Z314 15)⟩,⟨Z1020,Z4358,Z1020,Z1020⟩,⟨(R (R u102 Z1971 102) u104 104),Z5141,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u102 Z2793 102),Z6339,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u90 Z497 90),Z3682,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1262 90),Z4702,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2170,Z5305,Z2170,Z2170⟩,⟨Z2976,Z6873,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3175,(R (R Z7188 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R u94 Z714 94),Z3885,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1439,Z4901,Z1439,Z1439⟩,⟨(R u49 Z2509 49),Z5606,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3323,(R (R Z7489 u24 24) u88 88),(R u100 Z183 100)⟩,⟨Z917,Z4146,Z917,Z917⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5039,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R Z2668 u36 36),Z5860,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z354,Z3536,Z7685,Z354⟩,⟨Z1064,Z4490,Z1064,Z1064⟩,⟨(R (R Z2027 u104 104) u111 111),Z5195,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u127 Z2837 127),Z6535,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z543 79),Z3725,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1323 90),Z4745,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2215,Z5350,Z2215,Z2215⟩,⟨(R u90 Z3006 90),Z6911,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u94 Z3216 94),Z7230,(R u65 Z62 65)⟩,⟨(R u79 Z742 79),Z3982,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z4926,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2533 113),Z5725,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3378,(R (R Z7509 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z965,Z4202,Z965,Z965⟩,⟨(R u100 Z1848 100),Z5062,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2695,(R (R Z6047 u24 24) u88 88),Z2695,Z2695⟩⟩,⟨⟨(R u1 Z408 1),Z3586,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1108,Z4544,Z1108,Z1108⟩,⟨Z2121,Z5236,Z2121,Z2121⟩,⟨Z2876,Z6713,Z2876,Z2876⟩⟩,⟨⟨Z586,Z3769,Z586,Z586⟩,⟨Z1349,Z4772,Z1349,Z1349⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),Z5405,(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,⟨(R u127 Z3045 127),(R (R Z6955 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u63 Z3247 63),Z7294,(R u1 Z101 1)⟩,⟨(R u79 Z785 79),Z4042,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u94 Z1546 94),Z4953,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u49 Z2550 49),Z5745,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z276,Z3433,(R (R Z7538 u24 24) u88 88),Z276⟩,⟨(R Z992 u24 24),Z4290,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u102 Z1900 102),Z5086,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2750,(R (R Z6177 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z452 65),Z3635,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1154 u24 24),Z4652,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2145,Z5285,Z2145,Z2145⟩,⟨(R u49 Z2927 49),Z6769,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z622 15),Z3814,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1390,Z4801,Z1390,Z1390⟩,⟨(R Z2345 u111 111),Z5456,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u44 Z3087 44),Z7041,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3138 63),Z7116,(R u1 Z12 1)⟩,⟨(R Z695 u30 30),Z3866,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1426,Z4858,Z1426,Z1426⟩,⟨(R u112 Z2390 112),Z5498,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨(R Z163 u36 36),(R u127 (R u112 Z3293 112) 127),(R (R (R Z7404 u24 24) u88 88) u104 104),(R Z163 u36 36)⟩,⟨Z877,Z4100,Z877,Z877⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5005,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),Z5840,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3500,(R (R Z7566 u24 24) u88 88),(R u15 Z320 15)⟩,⟨Z1025,Z4366,Z1025,Z1025⟩,⟨(R u102 Z1975 102),Z5147,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2799 102),(R (R Z6361 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u90 Z505 90),Z3690,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1268 90),Z4726,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2180,Z5312,Z2180,Z2180⟩,⟨(R Z2988 u26 26),(R (R Z6887 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3194,(R (R Z7202 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z726 15),Z3903,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1464,Z4905,Z1464,Z1464⟩,⟨(R u49 Z2514 49),Z5633,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z188,Z3327,(R (R (R Z7494 u24 24) u88 88) u104 104),Z188⟩,⟨Z937,Z4162,Z937,Z937⟩,⟨(R Z1786 u36 36),Z5044,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2673 u36 36),Z5947,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R Z374 u24 24),Z3542,Z7758,(R Z374 u24 24)⟩,⟨Z1071,Z4510,Z1071,Z1071⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),Z5202,(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨(R u127 Z2847 127),Z6571,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z551 79),Z3730,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z4750,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R (R Z2236 u108 108) u111 111),Z5367,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u90 Z3011 90),Z6933,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u94 Z3222 94),Z7237,(R u65 Z66 65)⟩,⟨(R u79 Z747 79),Z3998,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z4932,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2537 113),Z5730,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3394,(R (R Z7523 u24 24) u88 88),(R u65 Z238 65)⟩,⟨Z970,Z4234,Z970,Z970⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5068,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u49 Z2707 49),Z6087,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3594,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1112,Z4548,Z1112,Z1112⟩,⟨Z2131,Z5245,Z2131,Z2131⟩,⟨Z2886,Z6723,Z2886,Z2886⟩⟩,⟨⟨Z602,Z3787,Z602,Z602⟩,⟨Z1361,Z4779,Z1361,Z1361⟩,⟨Z2316,Z5416,Z2316,Z2316⟩,⟨(R u127 Z3056 127),Z6973,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z3252 127),(R (R Z7308 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u79 Z790 79),Z4047,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4959,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2570 113),Z5752,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z285,Z3454,(R (R Z7544 u24 24) u88 88),Z285⟩,⟨Z999,Z4308,Z999,Z999⟩,⟨Z1917,Z5094,Z1917,Z1917⟩,⟨Z2764,Z6219,Z2764,Z2764⟩⟩,⟨⟨Z470,Z3642,Z470,Z470⟩,⟨(R Z1176 u88 88),Z4662,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2149 44),Z5290,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u113 Z2943 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z645 79),Z3826,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1399,Z4808,Z1399,Z1399⟩,⟨Z2355,Z5461,Z2355,Z2355⟩,⟨Z3101,Z7052,Z3101,Z3101⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3152 127),Z7135,(R u65 Z21 65)⟩,⟨Z704,Z3875,Z704,Z704⟩,⟨(R u90 Z1431 90),Z4883,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5506,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R Z167 u36 36),(R u127 (R u112 Z3298 112) 127),(R (R Z7410 u24 24) u88 88),(R Z167 u36 36)⟩,⟨(R Z888 u26 26),Z4118,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5010,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z5845,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3517,Z7650,(R u79 Z335 79)⟩,⟨Z1046,Z4438,Z1046,Z1046⟩,⟨Z1980,Z5170,Z1980,Z1980⟩,⟨(R u63 Z2811 63),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z517 15),Z3696,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z4734,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R Z2186 u108 108),Z5320,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2992,Z6893,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3201 u30 30),(R (R Z7207 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R u15 Z731 15),Z3927,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1471 u30 30),Z4913,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2525 113),Z5646,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3353,(R (R Z7499 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z948,Z4178,Z948,Z948⟩,⟨(R u100 Z1796 100),Z5050,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2683 100),Z5999,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨Z390,Z3560,Z7852,Z390⟩,⟨Z1076,Z4524,Z1076,Z1076⟩,⟨Z2083,Z5207,Z2083,Z2083⟩,⟨Z2855,Z6595,Z2855,Z2855⟩⟩,⟨⟨Z562,Z3738,Z562,Z562⟩,⟨(R u94 (R u90 Z1331 90) 94),Z4757,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R Z2241 u111 111),Z5391,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3023 63),Z6945,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 Z3234 63),Z7256,(R u65 Z70 65)⟩,⟨(R (R u79 Z757 79) u111 111),Z4007,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u94 (R u90 Z1537 90) 94),Z4937,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u49 Z2542 49),Z5735,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z249,Z3405,(R (R Z7528 u24 24) u88 88),Z249⟩,⟨Z978,Z4250,Z978,Z978⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z5073,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u113 Z2731 113),(R (R Z6115 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3615,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1122 94),Z4622,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2136,Z5256,Z2136,Z2136⟩,⟨(R (R Z2908 u88 88) u104 104),Z6738,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z612,Z3794,Z612,Z612⟩,⟨Z1369,Z4784,Z1369,Z1369⟩,⟨Z2326,Z5440,Z2326,Z2326⟩,⟨(R u127 Z3063 127),Z6979,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 Z3259 127),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u65 Z127 65)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4054,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z4965,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2574 113),Z5821,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3460,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u102 Z291 102)⟩,⟨Z1006,Z4326,Z1006,Z1006⟩,⟨(R u102 Z1957 102),Z5099,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2777 u38 38),(R (R Z6237 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z482 u26 26),Z3649,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1181,Z4670,Z1181,Z1181⟩,⟨Z2153,Z5295,Z2153,Z2153⟩,⟨(R u113 Z2953 113),(R (R Z6800 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z656 79),Z3831,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1403,Z4827,Z1403,Z1403⟩,⟨(R u112 Z2375 112),Z5482,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3112,(R (R Z7083 u24 24) u88 88),Z3112,Z3112⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3122 u108 108),(R (R Z7089 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z669,Z3848,Z669,Z669⟩,⟨Z1414,Z4848,Z1414,Z1414⟩,⟨(R u102 Z2382 102),Z5488,(R u102 Z2382 102),(R u102 Z2382 102)⟩⟩,⟨⟨Z141,(R u63 Z3266 63),(R (R Z7319 u24 24) u88 88),Z141⟩,⟨(R u49 (R u1 Z831 1) 49),Z4074,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1629 u30 30),Z4988,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2594,Z5827,Z2594,Z2594⟩⟩,⟨⟨(R u15 Z305 15),Z3488,(R (R Z7555 u24 24) u88 88),(R u15 Z305 15)⟩,⟨(R Z1017 u88 88),Z4343,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u102 Z1968 102),Z5125,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 Z2787 102),Z6303,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u90 Z488 90),Z3668,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1257 u26 26),Z4690,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2167,Z5301,Z2167,Z2167⟩,⟨Z2965,Z6827,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u127 Z3164 127),Z7175,(R u65 Z26 65)⟩,⟨Z710,Z3882,Z710,Z710⟩,⟨(R u90 Z1436 90),Z4892,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z5602,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩⟩,⟨⟨(R u100 Z177 100),Z3319,Z7445,(R u100 Z177 100)⟩,⟨(R u90 Z907 90),Z4130,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1736 u36 36),Z5034,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2645,Z5854,Z2645,Z2645⟩⟩,⟨⟨(R u79 Z346 79),Z3528,Z7666,(R u79 Z346 79)⟩,⟨Z1053,Z4470,Z1053,Z1053⟩,⟨Z2016,Z5177,Z2016,Z2016⟩,⟨(R u63 Z2824 63),(R (R Z6399 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z531 15),Z3706,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z4740,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u44 Z2199 44),Z5341,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3002,Z6904,Z3002,Z3002⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u94 Z3212 94),(R (R Z7213 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R u15 Z738 15),Z3976,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u94 Z1482 94),Z4921,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2530 113),Z5688,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3372,(R (R (R Z7505 u24 24) u88 88) u104 104),(R u65 Z221 65)⟩,⟨Z960,Z4188,Z960,Z960⟩,⟨(R u100 Z1801 100),Z5058,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2691,Z6043,Z2691,Z2691⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3581,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R (R Z1097 u24 24) u30 30),Z4534,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2108,Z5219,Z2108,Z2108⟩,⟨Z2870,Z6659,Z2870,Z2870⟩⟩,⟨⟨(R u44 Z580 44),Z3763,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1341,Z4768,Z1341,Z1341⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),Z5400,(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨(R u63 Z3035 63),(R (R Z6951 u24 24) u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u63 Z3241 63),Z7291,(R u1 Z90 1)⟩,⟨(R u15 Z763 15),Z4026,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u94 (R u90 Z1543 90) 94),Z4946,(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u49 Z2547 49),Z5741,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3418,(R (R Z7535 u24 24) u88 88),(R Z270 u38 38)⟩,⟨Z986,Z4272,Z986,Z986⟩,⟨(R Z1896 u38 38),Z5082,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2743 113),Z6155,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3620,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1150 u24 24),Z4644,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2141,Z5265,Z2141,Z2141⟩,⟨(R u49 Z2914 49),Z6754,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z617 u108 108),Z3810,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1387,Z4796,Z1387,Z1387⟩,⟨(R Z2342 u111 111),Z5451,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3075,(R Z7020 u104 104),Z3075,Z3075⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3127 63),(R (R Z7094 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R Z692 u30 30),Z3861,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u90 Z1422 90),Z4854,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u112 Z2387 112),Z5493,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z153,(R u63 Z3273 63),(R (R Z7401 u24 24) u88 88),Z153⟩,⟨(R u113 (R u65 Z857 65) 113),Z4092,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4997,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2609 49),Z5835,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3495,(R (R Z7563 u24 24) u88 88),(R u15 Z315 15)⟩,⟨(R Z1021 u88 88),Z4361,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5142,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u102 Z2795 102),Z6343,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u90 Z499 90),Z3684,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1264 90),Z4704,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2171,Z5306,Z2171,Z2171⟩,⟨Z2977,Z6884,Z2977,Z2977⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3177,Z7190,(R u65 Z30 65)⟩,⟨Z715,Z3886,Z715,Z715⟩,⟨Z1440,Z4902,Z1440,Z1440⟩,⟨(R u49 Z2510 49),Z5607,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3324,(R (R Z7491 u24 24) u88 88),(R u100 Z185 100)⟩,⟨Z922,Z4148,Z922,Z922⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5040,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R Z2670 u36 36),Z5862,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z357,Z3538,Z7687,Z357⟩,⟨Z1065,Z4494,Z1065,Z1065⟩,⟨(R (R Z2028 u104 104) u111 111),Z5197,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u127 Z2840 127),Z6539,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z544 79),Z3726,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1324 90),Z4746,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2229,Z5360,Z2229,Z2229⟩,⟨(R u90 Z3007 90),Z6917,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u94 Z3218 94),(R Z7231 u104 104),(R u65 Z63 65)⟩,⟨(R u79 Z743 79),Z3986,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u94 Z1530 94),Z4929,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2534 113),Z5726,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3380,(R (R Z7510 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z966,Z4206,Z966,Z966⟩,⟨(R u100 Z1854 100),Z5065,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2700,Z6071,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z411 1),Z3589,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1109,Z4545,Z1109,Z1109⟩,⟨Z2122,Z5239,Z2122,Z2122⟩,⟨(R Z2881 u24 24),Z6714,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z593,Z3771,Z593,Z593⟩,⟨Z1355,Z4773,Z1355,Z1355⟩,⟨Z2295,Z5407,Z2295,Z2295⟩,⟨(R u127 Z3049 127),(R (R Z6956 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u127 Z3248 127),Z7295,(R u1 Z102 1)⟩,⟨(R u79 Z786 79),Z4044,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u94 Z1550 94),Z4954,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u49 Z2551 49),Z5746,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3434,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u102 Z277 102)⟩,⟨(R Z995 u24 24),Z4294,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u102 Z1901 102),Z5087,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2753,(R (R Z6178 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨Z455,Z3637,Z455,Z455⟩,⟨Z1167,Z4654,Z1167,Z1167⟩,⟨Z2146,Z5286,Z2146,Z2146⟩,⟨(R u49 Z2930 49),(R (R Z6779 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z630 15),Z3816,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1392,Z4802,Z1392,Z1392⟩,⟨(R Z2347 u111 111),Z5457,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u44 Z3091 44),Z7043,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3139 63),Z7131,(R u1 Z18 1)⟩,⟨(R Z696 u30 30),Z3868,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1428,Z4876,Z1428,Z1428⟩,⟨(R u102 Z2391 102),Z5500,(R u102 Z2391 102),(R u102 Z2391 102)⟩⟩,⟨⟨(R Z164 u36 36),(R u127 Z3295 127),(R (R Z7407 u24 24) u88 88),(R Z164 u36 36)⟩,⟨(R Z885 u26 26),Z4102,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5006,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),Z5841,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3505,Z7568,(R u79 Z328 79)⟩,⟨Z1027,Z4422,Z1027,Z1027⟩,⟨(R (R u102 Z1976 102) u104 104),Z5165,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2801,(R (R Z6362 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨Z507,Z3691,Z507,Z507⟩,⟨Z1273,Z4730,Z1273,Z1273⟩,⟨Z2182,Z5315,Z2182,Z2182⟩,⟨(R Z2989 u26 26),Z6888,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩⟩,⟨⟨⟨Z35,Z3198,(R (R Z7203 u24 24) u88 88),Z35⟩,⟨(R u15 Z728 15),Z3907,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1465,Z4906,Z1465,Z1465⟩,⟨(R u49 Z2515 49),Z5635,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z194,Z3328,(R (R Z7495 u24 24) u88 88),Z194⟩,⟨Z940,Z4164,Z940,Z940⟩,⟨(R Z1787 u36 36),Z5045,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2679 100),Z5955,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R Z377 u24 24),Z3553,Z7766,(R Z377 u24 24)⟩,⟨Z1072,Z4521,Z1072,Z1072⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),Z5203,(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨(R u127 Z2849 127),Z6579,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z555 79),Z3733,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1328 90),Z4751,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R Z2237 u108 108) u111 111),Z5370,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3012,Z6934,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u94 Z3223 94),Z7251,(R u65 Z67 65)⟩,⟨(R u79 Z748 79),Z4002,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u94 Z1534 94),Z4934,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u113 Z2538 113),Z5731,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3395,(R (R (R Z7524 u24 24) u88 88) u104 104),(R u65 Z239 65)⟩,⟨Z972,Z4242,Z972,Z972⟩,⟨(R (R u100 Z1867 100) u104 104),Z5070,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u49 Z2713 49),Z6095,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3595,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u94 Z1119 94),Z4550,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2133,Z5246,Z2133,Z2133⟩,⟨Z2896,Z6729,Z2896,Z2896⟩⟩,⟨⟨Z603,Z3791,Z603,Z603⟩,⟨Z1364,Z4781,Z1364,Z1364⟩,⟨Z2317,Z5417,Z2317,Z2317⟩,⟨(R u127 Z3057 127),Z6974,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 Z3253 127),(R (R Z7310 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R u112 (R u79 Z791 79) 112),Z4048,(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4961,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2571 113),Z5817,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3455,(R (R Z7545 u24 24) u88 88),(R u102 Z286 102)⟩,⟨Z1000,Z4310,Z1000,Z1000⟩,⟨Z1923,Z5095,Z1923,Z1923⟩,⟨Z2768,Z6223,Z2768,Z2768⟩⟩,⟨⟨Z472,Z3644,Z472,Z472⟩,⟨(R Z1177 u88 88),Z4663,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2150 44),Z5291,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2946 113),(R (R Z6797 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z646 79),Z3827,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1400,Z4810,Z1400,Z1400⟩,⟨Z2358,Z5462,Z2358,Z2358⟩,⟨Z3106,(R (R Z7054 u24 24) u88 88),Z3106,Z3106⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3153 127),Z7159,(R u65 Z22 65)⟩,⟨(R u94 Z705 94),Z3878,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u90 Z1432 90),Z4884,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5507,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨Z173,(R u127 Z3299 127),Z7411,Z173⟩,⟨(R Z889 u26 26),Z4122,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1712,Z5011,Z1712,Z1712⟩,⟨(R u113 Z2633 113),Z5846,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3521,Z7651,(R u79 Z340 79)⟩,⟨Z1048,Z4450,Z1048,Z1048⟩,⟨Z2001,Z5172,Z2001,Z2001⟩,⟨(R u63 Z2814 63),(R (R Z6387 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z518 15),Z3697,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1316 90),Z4735,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2188 u108 108),Z5321,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2994,Z6895,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3202 u30 30),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u1 Z39 1)⟩,⟨(R u15 Z732 15),Z3931,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u94 Z1478 94),Z4914,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2526 113),Z5650,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3355,(R (R Z7500 u24 24) u88 88),(R u1 Z211 1)⟩,⟨Z949,Z4180,Z949,Z949⟩,⟨(R u100 Z1797 100),Z5054,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2685 100),Z6007,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R Z400 u88 88),Z3561,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1082,Z4526,Z1082,Z1082⟩,⟨Z2084,Z5214,Z2084,Z2084⟩,⟨Z2859,Z6607,Z2859,Z2859⟩⟩,⟨⟨Z565,Z3739,Z565,Z565⟩,⟨(R u94 (R u90 Z1332 90) 94),Z4761,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u44 Z2245 44),Z5392,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3024 63),(R (R Z6946 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u63 Z3235 63),(R Z7274 u104 104),(R u65 Z71 65)⟩,⟨Z758,Z4008,Z758,Z758⟩,⟨(R u94 (R u90 Z1538 90) 94),Z4939,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u49 Z2543 49),Z5736,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z250,Z3408,(R (R Z7529 u24 24) u88 88),Z250⟩,⟨Z979,Z4254,Z979,Z979⟩,⟨Z1871,Z5075,Z1871,Z1871⟩,⟨(R u113 Z2732 113),Z6119,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3616,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1125 u88 88),Z4626,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u44 Z2137 44),Z5260,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6741 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z613 u108 108),Z3795,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1375,Z4786,Z1375,Z1375⟩,⟨Z2327,Z5441,Z2327,Z2327⟩,⟨Z3068,Z6980,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 Z3261 127),(R (R Z7314 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z811,Z4058,Z811,Z811⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4980,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),Z5822,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3462,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u102 Z292 102)⟩,⟨Z1010,Z4328,Z1010,Z1010⟩,⟨(R u102 Z1958 102),Z5100,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2778 u38 38),Z6255,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z483 u26 26),Z3651,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1235,Z4672,Z1235,Z1235⟩,⟨Z2154,Z5296,Z2154,Z2154⟩,⟨(R u113 Z2955 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z657 79),Z3832,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1404,Z4836,Z1404,Z1404⟩,⟨(R u112 (R u102 Z2376 102) 112),Z5483,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨Z3115,(R (R Z7085 u24 24) u88 88),Z3115,Z3115⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3123 u108 108),(R (R Z7091 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z671,Z3849,Z671,Z671⟩,⟨(R Z1418 u26 26),Z4851,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u102 Z2383 102),Z5489,(R u102 Z2383 102),(R u102 Z2383 102)⟩⟩,⟨⟨Z146,(R u63 Z3268 63),Z7387,Z146⟩,⟨(R u113 (R u65 Z847 65) 113),Z4078,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1630 u24 24) u30 30),Z4989,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2596 49),Z5829,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3489,(R (R Z7556 u24 24) u88 88),(R u15 Z308 15)⟩,⟨(R Z1018 u88 88),Z4346,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u102 Z1969 102),Z5131,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2789 102),Z6319,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u90 Z495 90),Z3670,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1259 u26 26),Z4692,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2168,Z5302,Z2168,Z2168⟩,⟨Z2966,Z6844,Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z3165 127),Z7176,(R u65 Z27 65)⟩,⟨(R u94 Z711 94),Z3883,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1437,Z4893,Z1437,Z1437⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z5603,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩⟩,⟨⟨(R u100 Z180 100),Z3320,Z7449,(R u100 Z180 100)⟩,⟨(R u90 Z908 90),Z4138,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1737 u38 38),Z5035,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2647,Z5855,Z2647,Z2647⟩⟩,⟨⟨Z349,Z3531,Z7677,Z349⟩,⟨Z1059,Z4472,Z1059,Z1059⟩,⟨(R (R Z2024 u104 104) u111 111),Z5178,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u63 Z2826 63),Z6439,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z536,Z3710,Z536,Z536⟩,⟨(R u94 (R u90 Z1321 90) 94),Z4743,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2205,Z5345,Z2205,Z2205⟩,⟨Z3003,Z6905,Z3003,Z3003⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3214,(R (R Z7214 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u15 Z739 15),Z3978,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1490,Z4922,Z1490,Z1490⟩,⟨(R u113 Z2531 113),Z5690,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3375,(R (R Z7506 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z961,Z4190,Z961,Z961⟩,⟨Z1817,Z5060,Z1817,Z1817⟩,⟨(R u100 Z2692 100),(R (R Z6045 u24 24) u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3582,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4536,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2110,Z5221,Z2110,Z2110⟩,⟨Z2871,Z6667,Z2871,Z2871⟩⟩,⟨⟨(R u44 Z581 44),Z3765,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1343,Z4769,Z1343,Z1343⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),Z5401,(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨(R u63 Z3036 63),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u63 Z3242 63),Z7292,(R u1 Z91 1)⟩,⟨(R u15 Z764 15),Z4030,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u94 (R u90 Z1544 90) 94),Z4949,(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u49 Z2548 49),Z5742,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3420,(R (R Z7536 u24 24) u88 88),(R Z272 u38 38)⟩,⟨Z990,Z4282,Z990,Z990⟩,⟨Z1897,Z5083,Z1897,Z1897⟩,⟨(R u113 Z2744 113),Z6159,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3632,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1151 u24 24),Z4646,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2143,Z5266,Z2143,Z2143⟩,⟨(R u49 Z2920 49),(R Z6757 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z618,Z3811,Z618,Z618⟩,⟨Z1388,Z4797,Z1388,Z1388⟩,⟨(R Z2343 u111 111),Z5452,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u44 Z3085 44),Z7026,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3128 63),Z7108,(R u1 Z9 1)⟩,⟨Z693,Z3863,Z693,Z693⟩,⟨(R u90 Z1423 90),Z4856,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u112 (R u102 Z2388 102) 112),Z5494,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩⟩,⟨⟨Z158,(R u127 Z3291 127),(R (R Z7402 u24 24) u88 88),Z158⟩,⟨Z864,Z4096,Z864,Z864⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5000,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),Z5837,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3496,(R (R Z7564 u24 24) u88 88),(R u15 Z317 15)⟩,⟨(R Z1022 u88 88),Z4362,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5145,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u102 Z2796 102),(R (R Z6353 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u90 Z501 90),Z3686,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1265 90),Z4706,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2172,Z5310,Z2172,Z2172⟩,⟨Z2986,Z6885,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3182,Z7194,(R u65 Z31 65)⟩,⟨(R u94 Z717 94),Z3895,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1445,Z4903,Z1445,Z1445⟩,⟨(R u49 Z2511 49),Z5626,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3325,(R (R Z7492 u24 24) u88 88),(R u100 Z186 100)⟩,⟨Z924,Z4158,Z924,Z924⟩,⟨(R u102 Z1755 102),Z5041,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2671 u36 36),Z5868,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z360,Z3539,(R Z7750 u104 104),Z360⟩,⟨Z1069,Z4502,Z1069,Z1069⟩,⟨(R Z2029 u111 111),Z5200,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z2841 127),Z6547,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z545 79),Z3727,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z4748,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2230,Z5365,Z2230,Z2230⟩,⟨(R u90 Z3009 90),(R (R Z6918 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3220,Z7235,(R u65 Z64 65)⟩,⟨(R u79 Z744 79),Z3988,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u94 (R u90 Z1531 90) 94),Z4930,(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u113 Z2535 113),Z5727,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3392,(R (R Z7511 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z967,Z4210,Z967,Z967⟩,⟨(R u100 Z1860 100),Z5066,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2705 49),(R Z6075 u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3591,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1110 94),Z4546,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2125,Z5240,Z2125,Z2125⟩,⟨(R Z2883 u24 24),(R (R Z6717 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z594,Z3773,Z594,Z594⟩,⟨Z1356,Z4777,Z1356,Z1356⟩,⟨Z2300,Z5409,Z2300,Z2300⟩,⟨(R u127 Z3050 127),(R (R Z6957 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z3249 127),Z7305,(R u1 Z104 1)⟩,⟨(R u112 (R u79 Z788 79) 112),Z4045,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4955,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2568 113),Z5750,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3451,(R (R Z7540 u24 24) u88 88),(R u102 Z282 102)⟩,⟨(R Z996 u24 24),Z4302,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u102 Z1905 102),Z5090,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2755,(R (R Z6179 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨Z459,Z3639,Z459,Z459⟩,⟨Z1168,Z4656,Z1168,Z1168⟩,⟨(R u44 Z2147 44),Z5287,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u49 Z2932 49),(R (R Z6793 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z632 15),Z3817,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1393,Z4806,Z1393,Z1393⟩,⟨Z2348,Z5458,Z2348,Z2348⟩,⟨Z3093,(R Z7046 u104 104),Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3140 63),Z7133,(R u65 Z19 65)⟩,⟨(R Z697 u30 30),Z3873,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1429,Z4880,Z1429,Z1429⟩,⟨(R u102 Z2392 102),Z5501,(R u102 Z2392 102),(R u102 Z2392 102)⟩⟩,⟨⟨(R Z165 u36 36),(R u127 (R u112 Z3296 112) 127),(R (R Z7408 u24 24) u88 88),(R Z165 u36 36)⟩,⟨(R Z886 u26 26),Z4112,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5007,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),Z5842,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3506,(R Z7645 u104 104),(R u79 Z331 79)⟩,⟨Z1037,Z4426,Z1037,Z1037⟩,⟨Z1977,Z5166,Z1977,Z1977⟩,⟨Z2806,(R (R Z6363 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨Z512,Z3692,Z512,Z512⟩,⟨Z1277,Z4732,Z1277,Z1277⟩,⟨(R Z2183 u108 108),Z5316,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2990 u26 26),Z6889,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3199 u30 30),(R (R Z7205 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R u15 Z729 15),Z3911,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1468 u30 30),Z4908,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2518 49),Z5636,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3351,(R (R Z7497 u24 24) u88 88),(R u1 Z195 1)⟩,⟨Z941,Z4168,Z941,Z941⟩,⟨(R Z1788 u36 36),Z5046,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2681 100),Z5959,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R Z378 u24 24),Z3555,Z7767,(R Z378 u24 24)⟩,⟨Z1074,Z4522,Z1074,Z1074⟩,⟨(R (R Z2053 u36 36) u38 38),Z5205,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2850 127),Z6587,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z556 79),Z3735,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1329 90),Z4752,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R (R Z2238 u108 108) u111 111),Z5371,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3018,(R Z6939 u104 104),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3224,Z7254,(R u65 Z68 65)⟩,⟨(R u79 Z751 79),Z4005,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u94 Z1535 94),Z4935,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2540 113),Z5732,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z244,Z3397,(R (R Z7525 u24 24) u88 88),Z244⟩,⟨Z973,Z4243,Z973,Z973⟩,⟨(R (R u100 Z1868 100) u108 108),Z5071,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u49 Z2719 49),Z6107,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3613,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1120 94),Z4552,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z2134,Z5247,Z2134,Z2134⟩,⟨(R Z2906 u104 104),Z6731,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z605,Z3792,Z605,Z605⟩,⟨Z1366,Z4782,Z1366,Z1366⟩,⟨Z2318,Z5432,Z2318,Z2318⟩,⟨(R u127 Z3061 127),Z6976,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 Z3254 127),(R (R Z7311 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R u79 Z792 79),Z4050,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4963,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2572 113),Z5818,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3456,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u102 Z288 102)⟩,⟨Z1004,Z4318,Z1004,Z1004⟩,⟨(R u102 Z1955 102),Z5096,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2774 u38 38),Z6227,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z480 u26 26),Z3645,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1179 u88 88),Z4665,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2151 44),Z5292,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2947 113),(R (R Z6798 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z647 79),Z3829,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1401,Z4811,Z1401,Z1401⟩,⟨Z2367,Z5463,Z2367,Z2367⟩,⟨Z3108,(R (R Z7068 u24 24) u88 88),Z3108,Z3108⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3154 127),Z7161,(R u65 Z23 65)⟩,⟨Z706,Z3879,Z706,Z706⟩,⟨(R u90 Z1433 90),Z4886,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u112 Z2496 112),Z5508,(R u112 Z2496 112),(R u112 Z2496 112)⟩⟩,⟨⟨(R u100 Z174 100),(R u127 (R u112 Z3300 112) 127),(R Z7416 u104 104),(R u100 Z174 100)⟩,⟨(R u90 Z901 90),Z4124,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5029,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2634 113),Z5850,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3524,Z7657,(R u79 Z341 79)⟩,⟨Z1049,Z4458,Z1049,Z1049⟩,⟨Z2002,Z5173,Z2002,Z2002⟩,⟨(R u63 Z2815 63),(R (R Z6389 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z519 15),Z3699,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1317 90),Z4736,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2189,Z5322,Z2189,Z2189⟩,⟨(R u90 Z2995 90),Z6898,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3208,(R (R Z7209 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u15 Z734 15),Z3955,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u94 Z1479 94),Z4918,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2527 113),Z5656,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3357,(R (R Z7502 u24 24) u88 88),(R u1 Z212 1)⟩,⟨Z950,Z4182,Z950,Z950⟩,⟨(R u100 Z1798 100),Z5055,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2687 100),Z6015,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R Z401 u104 104),Z3572,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1083,Z4528,Z1083,Z1083⟩,⟨Z2095,Z5215,Z2095,Z2095⟩,⟨Z2860,Z6615,Z2860,Z2860⟩⟩,⟨⟨Z567,Z3741,Z567,Z567⟩,⟨(R u94 (R u90 Z1333 90) 94),Z4765,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u44 Z2246 44),Z5395,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3025 63),(R (R Z6947 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨Z87,(R u63 Z3237 63),(R Z7276 u104 104),Z87⟩,⟨(R u15 Z759 15),Z4018,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z4941,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2544 49),Z5737,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z258,Z3412,(R (R Z7530 u24 24) u88 88),Z258⟩,⟨Z980,Z4262,Z980,Z980⟩,⟨(R Z1892 u38 38),Z5077,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2733 113),Z6123,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3617,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1129,Z4630,Z1129,Z1129⟩,⟨(R u44 Z2138 44),Z5261,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6746,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R Z614 u108 108),Z3797,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1376,Z4788,Z1376,Z1376⟩,⟨Z2328,Z5443,Z2328,Z2328⟩,⟨Z3071,Z6981,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u127 (R Z3263 u111 111) 127),(R (R Z7316 u24 24) u88 88),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4060,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1606,Z4983,Z1606,Z1606⟩,⟨(R u113 Z2576 113),Z5823,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3464,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u102 Z293 102)⟩,⟨Z1011,Z4338,Z1011,Z1011⟩,⟨(R u102 Z1959 102),Z5101,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2779 u38 38),Z6283,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z484 u26 26),Z3661,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1247,Z4674,Z1247,Z1247⟩,⟨Z2155,Z5297,Z2155,Z2155⟩,⟨(R u113 Z2956 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z658 79),Z3842,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1411,Z4837,Z1411,Z1411⟩,⟨(R u112 Z2377 112),Z5485,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3118 u108 108),(R (R Z7086 u24 24) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3124,(R (R Z7092 u24 24) u88 88),(R u1 Z6 1)⟩,⟨Z676,Z3854,Z676,Z676⟩,⟨(R Z1420 u26 26),Z4852,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u112 (R u102 Z2385 102) 112),Z5491,(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩⟩,⟨⟨Z147,(R u63 Z3269 63),(R (R Z7398 u24 24) u88 88),Z147⟩,⟨(R u113 (R u65 Z853 65) 113),Z4080,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u94 Z1645 94),Z4991,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2597 49),Z5830,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3491,(R (R Z7561 u24 24) u88 88),(R u15 Z309 15)⟩,⟨(R Z1019 u88 88),Z4350,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u102 Z1970 102),Z5140,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2791 102),(R Z6323 u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z496,Z3680,Z496,Z496⟩,⟨(R Z1260 u26 26),Z4698,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2169,Z5304,Z2169,Z2169⟩,⟨Z2971,Z6847,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3166 127),(R Z7181 u104 104),(R u65 Z28 65)⟩,⟨Z712,Z3884,Z712,Z712⟩,⟨Z1438,Z4897,Z1438,Z1438⟩,⟨(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),Z5605,(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112)⟩⟩,⟨⟨(R u100 Z182 100),Z3321,(R Z7472 u104 104),(R u100 Z182 100)⟩,⟨Z913,Z4142,Z913,Z913⟩,⟨(R u102 (R u100 Z1749 100) 102),Z5037,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨Z2665,Z5856,Z2665,Z2665⟩⟩,⟨⟨Z353,Z3533,Z7684,Z353⟩,⟨Z1063,Z4482,Z1063,Z1063⟩,⟨(R (R Z2025 u104 104) u111 111),Z5193,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u127 Z2834 127),Z6443,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z539 79),Z3719,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1322 90),Z4744,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2209,Z5349,Z2209,Z2209⟩,⟨(R u90 Z3004 90),(R Z6910 u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3215,Z7229,(R u1 Z45 1)⟩,⟨(R u15 Z741 15),Z3980,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1499,Z4924,Z1499,Z1499⟩,⟨(R u113 Z2532 113),Z5692,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3376,(R (R Z7508 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z964,Z4194,Z964,Z964⟩,⟨(R u100 Z1847 100),Z5061,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2693 100),(R (R Z6046 u24 24) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨Z406,Z3585,Z406,Z406⟩,⟨(R u94 Z1107 94),Z4542,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2113,Z5235,Z2113,Z2113⟩,⟨Z2873,Z6703,Z2873,Z2873⟩⟩,⟨⟨(R u44 Z585 44),Z3767,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1344,Z4771,Z1344,Z1344⟩,⟨(R u44 (R Z2266 u36 36) 44),Z5402,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u63 Z3037 63),(R (R Z6953 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u63 Z3244 63),(R (R Z7293 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R u15 Z766 15),Z4038,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z4950,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 Z2549 49),Z5744,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3425,(R (R Z7537 u24 24) u88 88),(R Z273 u38 38)⟩,⟨(R Z991 u24 24),Z4286,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u102 Z1899 102),Z5085,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2745 113),Z6163,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3633,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1153 u24 24),Z4650,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2144,Z5267,Z2144,Z2144⟩,⟨(R u49 Z2921 49),(R (R Z6765 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z621 15),Z3813,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1389,Z4798,Z1389,Z1389⟩,⟨(R Z2344 u111 111),Z5453,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3086,(R (R Z7039 u24 24) u88 88),Z3086,Z3086⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u63 Z3137 63),Z7112,(R u1 Z10 1)⟩,⟨(R Z694 u30 30),Z3864,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u90 Z1424 90),Z4857,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u112 (R u102 Z2389 102) 112),Z5496,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩⟩,⟨⟨Z162,(R u127 Z3292 127),(R (R Z7403 u24 24) u88 88),Z162⟩,⟨Z876,Z4098,Z876,Z876⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5004,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2619,Z5838,Z2619,Z2619⟩⟩,⟨⟨(R u15 Z318 15),Z3498,(R (R Z7565 u24 24) u88 88),(R u15 Z318 15)⟩,⟨Z1023,Z4363,Z1023,Z1023⟩,⟨(R (R u102 Z1974 102) u104 104),Z5146,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u102 Z2798 102),(R (R Z6354 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u90 Z504 90),Z3688,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1267 90),Z4724,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2179,Z5311,Z2179,Z2179⟩,⟨(R Z2987 u26 26),Z6886,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3188,(R Z7195 u104 104),(R u65 Z32 65)⟩,⟨Z719,Z3899,Z719,Z719⟩,⟨Z1447,Z4904,Z1447,Z1447⟩,⟨(R u49 Z2513 49),Z5630,(R u49 Z2513 49),(R u49 Z2513 49)⟩⟩,⟨⟨(R u100 Z187 100),Z3326,(R (R Z7493 u24 24) u88 88),(R u100 Z187 100)⟩,⟨Z926,Z4160,Z926,Z926⟩,⟨Z1765,Z5042,Z1765,Z1765⟩,⟨(R Z2672 u36 36),Z5872,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z366,Z3540,Z7757,Z366⟩,⟨Z1070,Z4506,Z1070,Z1070⟩,⟨Z2040,Z5201,Z2040,Z2040⟩,⟨(R u127 Z2846 127),Z6555,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z550 79),Z3729,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z4749,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2231,Z5366,Z2231,Z2231⟩,⟨(R u90 Z3010 90),(R (R Z6932 u24 24) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u94 Z3221 94),Z7236,(R u65 Z65 65)⟩,⟨(R u79 Z745 79),Z3990,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z4931,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2536 113),Z5729,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3393,(R (R Z7522 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z969,Z4230,Z969,Z969⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z5067,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u49 Z2706 49),Z6079,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3593,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1111 94),Z4547,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2130,Z5244,Z2130,Z2130⟩,⟨(R Z2884 u24 24),Z6719,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z599,Z3774,Z599,Z599⟩,⟨Z1357,Z4778,Z1357,Z1357⟩,⟨Z2315,Z5415,Z2315,Z2315⟩,⟨(R u127 Z3051 127),(R (R Z6958 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 Z3250 127),(R (R Z7307 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R u79 Z789 79),Z4046,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4958,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2569 113),Z5751,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3452,(R (R Z7543 u24 24) u88 88),(R u102 Z283 102)⟩,⟨Z998,Z4306,Z998,Z998⟩,⟨(R u102 Z1906 102),Z5091,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2757,Z6203,Z2757,Z2757⟩⟩,⟨⟨Z460,Z3641,Z460,Z460⟩,⟨Z1171,Z4661,Z1171,Z1171⟩,⟨(R u44 Z2148 44),Z5289,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u113 Z2940 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z634 15),Z3823,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1394,Z4807,Z1394,Z1394⟩,⟨Z2354,Z5459,Z2354,Z2354⟩,⟨Z3099,Z7047,Z3099,Z3099⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3151 127),Z7134,(R u65 Z20 65)⟩,⟨Z702,Z3874,Z702,Z702⟩,⟨Z1430,Z4882,Z1430,Z1430⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5502,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R Z166 u36 36),(R u127 Z3297 127),(R (R Z7409 u24 24) u88 88),(R Z166 u36 36)⟩,⟨Z887,Z4116,Z887,Z887⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5009,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),Z5844,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3510,Z7646,(R u79 Z334 79)⟩,⟨Z1038,Z4428,Z1038,Z1038⟩,⟨Z1978,Z5167,Z1978,Z1978⟩,⟨(R u63 Z2808 63),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z513 15),Z3694,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1287,Z4733,Z1287,Z1287⟩,⟨(R Z2184 u108 108),Z5319,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2991 u26 26),Z6891,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3200 u30 30),(R (R Z7206 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u15 Z730 15),Z3915,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1470 u30 30),Z4910,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2524 49),Z5638,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3352,(R (R Z7498 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z943,Z4170,Z943,Z943⟩,⟨(R Z1789 u36 36),Z5048,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2682,Z5963,Z2682,Z2682⟩⟩,⟨⟨Z380,Z3559,Z7768,Z380⟩,⟨Z1075,Z4523,Z1075,Z1075⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),Z5206,(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨(R u127 Z2852 127),Z6591,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z557 79),Z3737,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1330 90),Z4753,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R Z2240 u108 108) u111 111),Z5390,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u63 Z3019 63),Z6944,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 Z3232 63),Z7255,(R u65 Z69 65)⟩,⟨(R u79 Z752 79),Z4006,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u94 Z1536 94),Z4936,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2541,Z5733,Z2541,Z2541⟩⟩,⟨⟨Z247,Z3399,(R (R Z7527 u24 24) u88 88),Z247⟩,⟨Z974,Z4246,Z974,Z974⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5072,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u113 Z2727 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z429,Z3614,Z429,Z429⟩,⟨Z1121,Z4621,Z1121,Z1121⟩,⟨Z2135,Z5255,Z2135,Z2135⟩,⟨(R Z2907 u88 88),(R (R Z6734 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z608,Z3793,Z608,Z608⟩,⟨Z1367,Z4783,Z1367,Z1367⟩,⟨Z2319,Z5436,Z2319,Z2319⟩,⟨(R u127 Z3062 127),Z6978,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 Z3257 127),(R (R Z7312 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R u112 (R u79 Z793 79) 112),Z4052,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4964,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2573 113),Z5820,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3458,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u102 Z289 102)⟩,⟨Z1005,Z4322,Z1005,Z1005⟩,⟨(R u102 Z1956 102),Z5097,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2776 u38 38),Z6235,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z481,Z3647,Z481,Z481⟩,⟨(R Z1180 u88 88),Z4668,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2152 44),Z5293,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2952 113),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z648 79),Z3830,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1402,Z4812,Z1402,Z1402⟩,⟨(R (R Z2369 u38 38) u48 48),Z5481,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3110,(R (R Z7082 u24 24) u88 88),Z3110,Z3110⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3162 127),Z7173,(R u65 Z24 65)⟩,⟨(R u94 Z707 94),Z3880,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u90 Z1434 90),Z4887,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),Z5600,(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112)⟩⟩,⟨⟨Z175,Z3317,Z7432,Z175⟩,⟨(R u90 Z904 90),Z4126,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5030,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2635 113),Z5851,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3525,Z7664,(R u79 Z343 79)⟩,⟨Z1051,Z4464,Z1051,Z1051⟩,⟨Z2003,Z5175,Z2003,Z2003⟩,⟨(R u63 Z2821 63),(R (R Z6391 u24 24) u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z529 15),Z3703,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u90 Z1318 90),Z4738,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u44 Z2191 44),Z5325,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u90 Z2998 90),Z6902,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u94 Z3210 94),(R (R Z7211 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u15 Z735 15),Z3971,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u94 Z1480 94),Z4919,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2528 113),Z5657,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3359,(R (R Z7503 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z951,Z4184,Z951,Z951⟩,⟨(R u100 Z1799 100),Z5056,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2689 100),Z6023,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3575,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1086,Z4530,Z1086,Z1086⟩,⟨Z2104,Z5216,Z2104,Z2104⟩,⟨Z2862,Z6619,Z2862,Z2862⟩⟩,⟨⟨Z573,Z3746,Z573,Z573⟩,⟨(R u90 Z1334 90),Z4766,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u44 Z2252 44),Z5396,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3030 63),(R (R Z6949 u24 24) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩⟩,⟨⟨⟨Z88,(R u63 Z3238 63),Z7282,Z88⟩,⟨(R u15 Z760 15),Z4022,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u94 Z1541 94),Z4944,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u49 Z2545 49),Z5738,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z261,Z3413,(R (R (R Z7532 u24 24) u88 88) u104 104),Z261⟩,⟨Z984,Z4266,Z984,Z984⟩,⟨(R Z1893 u38 38),Z5080,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2738 113),Z6131,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3618,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1141,Z4638,Z1141,Z1141⟩,⟨(R u44 Z2139 44),Z5262,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z6750 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R Z615 u108 108),Z3799,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1381,Z4792,Z1381,Z1381⟩,⟨Z2330,Z5446,Z2330,Z2330⟩,⟨Z3073,Z6995,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3264,(R (R Z7317 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4062,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1627 u24 24) u30 30),Z4984,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2577 113),Z5825,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z294,Z3465,(R (R Z7553 u24 24) u88 88),Z294⟩,⟨Z1012,Z4341,Z1012,Z1012⟩,⟨(R u102 Z1960 102),Z5116,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2782 102),(R (R Z6294 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R Z485 u26 26),Z3663,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1248,Z4676,Z1248,Z1248⟩,⟨Z2156,Z5298,Z2156,Z2156⟩,⟨(R u113 Z2958 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z659 79),Z3843,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1412,Z4838,Z1412,Z1412⟩,⟨(R u112 Z2378 112),Z5486,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3120 u108 108),(R (R Z7087 u24 24) u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41535 ok41535)
