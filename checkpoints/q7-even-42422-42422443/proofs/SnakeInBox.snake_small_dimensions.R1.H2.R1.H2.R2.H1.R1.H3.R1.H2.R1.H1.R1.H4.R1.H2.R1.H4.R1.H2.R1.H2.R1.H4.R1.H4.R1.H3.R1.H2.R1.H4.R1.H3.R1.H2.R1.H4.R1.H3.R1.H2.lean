import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s27163 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963877534318641198) (lf 57349) (lf 57349)) (node (lf 63225878470707) (lf 117660227125306) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133398278219) (lf 1099000916973879352) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 9002956954059747770404) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 9664831626) (lf 15033720928) (lf 9664831626) (lf 9664831626)) (node (lf 94905178124558541550665754) (lf 131956428636256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 120959097602136) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 8117459203021131530290) (lf 3227907) (lf 3227907))) (node (node (lf 10478164998020239958042) (lf 117653515960348) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1459221259681833026) (lf 860280996711710732) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 68727060930667) (lf 7231952413996934955016) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375425) (lf 9002920943954426413126) (lf 3375425) (lf 3375425))) (node (node (lf 466981) (lf 837769590141796404) (lf 466981) (lf 466981)) (node (lf 12322920488879339913230) (lf 1099000915631702052) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936103172250566708) (lf 990868890010189836) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3309933))) (node (node (node (lf 2483101701) (lf 138546787147828) (lf 2483101701) (lf 2483101701)) (node (lf 64325524299827) (lf 113262583201856) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956933029675162) (lf 891820484734795844) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345000124) (lf 7453313359374526644262) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 9346855575561) (lf 1117010366271782998) (lf 9346855575561) (lf 9346855575561)) (node (lf 35738222026805) (lf 9150666047623862812768) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852564517) (lf 6789032397843495747592) (lf 7852564517) (lf 7852564517)) (node (lf 3522833) (lf 7748515317645549535288) (lf 3522833) (lf 3522833))) (node (node (lf 1564823) (lf 900825483422728220) (lf 1564823) (lf 1564823)) (node (lf 127007486189767) (lf 1004413776973873164) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211023) (lf 7305793433487435923464) (lf 7584211023) (lf 7584211023)) (lf 3293511)) (node (node (lf 102816082649227) (lf 1080969471201902644) (lf 102816082649227) (lf 102816082649227)) (node (lf 131955221397648) (lf 1098983323579875366) (lf 131955221397648) (lf 131955221397648)) (node (lf 16712130775) (lf 7231889378995314442276) (lf 16712130775) (lf 16712130775)) (lf 3187075))) (node (node (node (lf 13355835527) (lf 1135014320695902262) (lf 13355835527) (lf 13355835527)) (node (lf 101717107957927) (lf 117661166649416) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 1099000917779185732) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 9002812842170206535722) (lf 2056383) (lf 2056383))) (node (node (lf 5570453523) (lf 9663905808) (lf 5570453523) (lf 5570453523)) (node (lf 532543) (lf 1004393985495842824) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 7305649318299359805448) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 8707854095871248138296) (lf 3309861) (lf 3309861))) (node (node (lf 303139) (lf 15033171996) (lf 303139) (lf 303139)) (node (lf 5973286983) (lf 1004393987374891044) (lf 5973286983) (lf 5973286983)) (node (lf 7584211053) (lf 6125057699778824273932) (lf 7584211053) (lf 7584211053)) (lf 3424599)) (node (node (lf 1941645) (lf 1135024762163740724) (lf 1941645) (lf 1941645)) (node (lf 1728709) (lf 1062972119015325738) (lf 1728709) (lf 1728709)) (node (lf 113643749955258445950812216) (lf 7231952429390097743908) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 107212047810576))) (node (node (node (lf 5033517067) (lf 1116998271643877440) (lf 5033517067) (lf 5033517067)) (node (lf 66524279136309) (lf 9298276015816687157320) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101304993) (lf 122609103208522) (lf 15101304993) (lf 15101304993)) (node (lf 8657969217) (lf 7305739413381651562546) (lf 8657969217) (lf 8657969217))) (node (node (lf 1515657) (lf 113259361976336) (lf 1515657) (lf 1515657)) (node (lf 12953559225) (lf 945830694914506760) (lf 12953559225) (lf 12953559225)) (node (lf 7315742795) (lf 9002758780282980319240) (lf 7315742795) (lf 7315742795)) (node (lf 3227955) (lf 990895278289256508) (lf 3227955) (lf 3227955))) (node (node (lf 100617059360903) (lf 1008901980485484590) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328513094792527882) (lf 909832139095752740) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7718199347) (lf 8117369110137863028748) (lf 7718199347) (lf 7718199347)) (lf 3440993)) (node (node (lf 8781505959233624260750) (lf 123157516910646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116164807) (lf 1099000916571226162) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599019) (lf 7305793448880598712356) (lf 16980599019) (lf 16980599019)) (lf 107214866432028)))) (node (node (node (node (lf 548869) (lf 105564055535668) (lf 548869) (lf 548869)) (node (lf 92487031319406406334308386) (lf 8855401027962940342330) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 50033349713947) (lf 891816085010505788) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067180253) (lf 8707854084876131860516) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5301739535) (lf 16644333688) (lf 5301739535) (lf 5301739535)) (node (lf 103916399583387) (lf 138554572243056) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925283) (lf 129749620613208) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 1098976173398622258) (lf 3326211) (lf 3326211))) (node (node (lf 188431) (lf 138546787024924) (lf 188431) (lf 188431)) (node (lf 1459221259480481796) (lf 1004400582834143244) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1639378441600868458) (lf 828737104132898824) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3506497) (lf 990902974870650954) (lf 3506497) (lf 3506497))) (node (node (lf 1400875) (lf 864793387331960884) (lf 1400875) (lf 1400875)) (node (lf 13893165199) (lf 860288695038050342) (lf 13893165199) (lf 13893165199)) (node (lf 139104933028069) (lf 6789149506826970382372) (lf 139104933028069) (lf 139104933028069)) (lf 3482023))) (node (node (node (lf 4630814725) (lf 864791194952532022) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864357) (lf 131954281152576) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725987057755) (lf 945863679390810175) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056879) (lf 8707691956389057855526) (lf 1056879) (lf 1056879))) (node (node (lf 1224996691971784712) (lf 1008926176385433690) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 68723570860085) (lf 122607492390962) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906676901) (lf 7453115184498247565320) (lf 15906676901) (lf 15906676901)) (node (lf 3440925) (lf 9002893914660080746552) (lf 3440925) (lf 3440925))) (node (node (lf 2214830097) (lf 1116998268757737500) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 76972190007308) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449731119) (lf 9002893888271801679880) (lf 7449731119) (lf 7449731119)) (lf 3293515)) (node (node (lf 1400973) (lf 1008916274136809524) (lf 1400973) (lf 1400973)) (node (lf 1728595) (lf 860290894329774122) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 765702102512386084) (lf 16577781975) (lf 16577781975)) (lf 3416479))) (node (node (node (lf 7305658333200028598407) (lf 963877535123947578) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 135802102669479) (lf 136352864600136) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843423) (lf 108858027212870) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 7453313361573549899818) (lf 1958111) (lf 1958111))) (node (node (lf 5838921751) (lf 783705503489703952) (lf 5838921751) (lf 5838921751)) (node (lf 1581247) (lf 1004400582565707784) (lf 1581247) (lf 1581247)) (node (lf 16577781927) (lf 8117306057544056471560) (lf 16577781927) (lf 16577781927)) (node (lf 3162411) (lf 7748515319844572790844) (lf 3162411) (lf 3162411))) (node (node (lf 1351843) (lf 1117005965339246620) (lf 1351843) (lf 1351843)) (node (lf 48933166948361) (lf 1004400584444756004) (lf 48933166948361) (lf 48933166948361)) (node (lf 1974511) (lf 7305649320498383061004) (lf 1974511) (lf 1974511)) (lf 3277145)) (node (node (lf 1433647) (lf 7084387493895012302902) (lf 1433647) (lf 1433647)) (node (lf 2007237) (lf 1004403883919212594) (lf 2007237) (lf 2007237)) (node (lf 1153058410315284664) (lf 828752497295687716) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 10939924496))) (node (node (node (lf 13624254603) (lf 963880282359513160) (lf 13624254603) (lf 13624254603)) (node (lf 66524816023605) (lf 131955220676686) (lf 66524816023605) (lf 66524816023605)) (node (lf 942183) (lf 1062972121162809418) (lf 942183) (lf 942183)) (node (lf 17249050849) (lf 8707691962986127622194) (lf 17249050849) (lf 17249050849))) (node (node (lf 1946378259) (lf 136349106503696) (lf 1946378259) (lf 1946378259)) (node (lf 17248559289) (lf 990866691188293640) (lf 17248559289) (lf 17248559289)) (node (lf 7181262891) (lf 7453250292487068925960) (lf 7181262891) (lf 7181262891)) (node (lf 3424565) (lf 9003002003250161090620) (lf 3424565) (lf 3424565))) (node (node (lf 819750800901554310) (lf 9297996778346138517550) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410416439435) (lf 1004418176631062564) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880275) (lf 7748461250260765179916) (lf 16577880275) (lf 16577880275)) (lf 3539297)) (node (node (lf 12953444497) (lf 9150548930943806783542) (lf 12953444497) (lf 12953444497)) (node (lf 1108007568553853078) (lf 882806688410271800) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250203) (lf 8707745998485074772004) (lf 16846250203) (lf 16846250203)) (lf 117660831105052)))) (node (node (node (node (lf 77978150488493595035746308) (lf 548916) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102266796662946) (lf 9298276008120105762874) (lf 102266796662946) (lf 102266796662946)) (node (lf 138003542139083) (lf 1004413780195098684) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224653533) (lf 6789167522324991524902) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 9731956871) (lf 1080977171206242382) (lf 9731956871) (lf 9731956871)) (node (lf 138001260109979) (lf 8265123247394833252438) (lf 138001260109979) (lf 138001260109979)) (node (lf 893029) (lf 134155384815704) (lf 893029) (lf 893029)) (node (lf 3178765) (lf 7305757431078695960632) (lf 3178765) (lf 3178765))) (node (node (lf 1319055) (lf 864793387331960860) (lf 1319055) (lf 1319055)) (node (lf 47834058006599) (lf 1004406080392364044) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175177963) (lf 7231970428395444469768) (lf 16175177963) (lf 16175177963)) (node (lf 3195205) (lf 1098999263142838360) (lf 3195205) (lf 3195205))) (node (node (lf 10994736881380318601250) (lf 1080966172666970164) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 13893181585) (lf 882796792805621798) (lf 13893181585) (lf 13893181585)) (node (lf 1135043461982863588) (lf 7453232293481722200100) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3228021))) (node (node (node (lf 4764803079) (lf 963877534855512118) (lf 4764803079) (lf 4764803079)) (node (lf 11363716799950966136882) (lf 9150548936441364922432) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1567320846489067610) (lf 122608700555332) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2105595) (lf 846767995316830246) (lf 2105595) (lf 2105595))) (node (node (lf 9731940489) (lf 1117015863829921888) (lf 9731940489) (lf 9731940489)) (node (lf 68723839311901) (lf 134155384815679) (lf 68723839311901) (lf 68723839311901)) (node (lf 1099008066820014244) (lf 8707493781512778776584) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3359007) (lf 7748542339243313807416) (lf 3359007) (lf 3359007))) (node (node (lf 6509830161) (lf 981894675969933340) (lf 6509830161) (lf 6509830161)) (node (lf 7896134315035445444742) (lf 1062954524816015372) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194287) (lf 8707773004689676255240) (lf 16175194287) (lf 16175194287)) (lf 3457359)) (node (node (lf 12684976269) (lf 14362001460) (lf 12684976269) (lf 12684976269)) (node (lf 12470512453668770955282) (lf 1004410480452206634) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2039929) (lf 6936777502612443775012) (lf 2039929) (lf 2039929)) (lf 3383707))) (node (node (node (lf 9731907719) (lf 1135014320964337722) (lf 9731907719) (lf 9731907719)) (node (lf 7010591510958326464662) (lf 9150548940839411433544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 1062958370959122502) (lf 1843297) (lf 1843297)) (node (lf 8658067577) (lf 8707691958588081111082) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282159239) (lf 963849490866274320) (lf 12282159239) (lf 12282159239)) (node (lf 1581121) (lf 882810539452432392) (lf 1581121) (lf 1581121)) (node (lf 925799) (lf 6567788562548890320904) (lf 925799) (lf 925799)) (node (lf 3326251) (lf 9002893916859104002108) (lf 3326251) (lf 3326251))) (node (node (lf 1351717) (lf 1135030259721961500) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 860290893927120932) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990771) (lf 8117306059743079727116) (lf 1990771) (lf 1990771)) (lf 3178845)) (node (node (lf 11142112669538808283150) (lf 7379562420672666271798) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 65426915254355) (lf 1004410480989077554) (lf 65426915254355) (lf 65426915254355)) (node (lf 140754200461496) (lf 7231970443788607258660) (lf 140754200461496) (lf 140754200461496)) (lf 1008895936393117712))) (node (node (node (lf 13624369291) (lf 1080973872671359048) (lf 13624369291) (lf 13624369291)) (node (lf 136902151184567) (lf 123159664394326) (lf 136902151184567) (lf 136902151184567)) (node (lf 942115) (lf 115455096979538) (lf 942115) (lf 942115)) (node (lf 17249018049) (lf 8117414167024857743410) (lf 17249018049) (lf 17249018049))) (node (node (lf 12550627467) (lf 95661001654300) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 1062972116733624328) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 6936777487219280986120) (lf 15906726059) (lf 15906726059)) (node (lf 3473719) (lf 891820484265033796) (lf 3473719) (lf 3473719))) (node (node (lf 8486322024707295297670) (lf 113261375242286) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981897982089117834) (lf 990896932388569124) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16309182643) (lf 7748479264659274694668) (lf 16309182643) (lf 16309182643)) (lf 3260771)) (node (node (lf 1974417) (lf 105565599039546) (lf 1974417) (lf 1974417)) (node (lf 66526426882121) (lf 1004418177973239864) (lf 66526426882121) (lf 66526426882121)) (node (lf 2072701) (lf 891802892078989348) (lf 2072701) (lf 2072701)) (lf 123158389325852)))) (node (node (node (node (lf 1335435) (lf 119859854393396) (lf 1335435) (lf 1335435)) (node (lf 33538930286643) (lf 8265042170506912530496) (lf 33538930286643) (lf 33538930286643)) (node (lf 138003407855771) (lf 1004423675799896124) (lf 138003407855771) (lf 138003407855771)) (node (lf 139104664395965) (lf 7231925408891845099558) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 13892706439) (lf 1008923975214694486) (lf 13892706439) (lf 13892706439)) (node (lf 9224227824150620029082) (lf 9150666042126304673878) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852630117) (lf 1099008059235991647) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 8707709980683172020280) (lf 3375377) (lf 3375377))) (node (node (lf 1269903) (lf 1008908577555300380) (lf 1269903) (lf 1269903)) (node (lf 98531217785703672605851654) (lf 891789698409218060) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16980517101) (lf 846751502642413576) (lf 16980517101) (lf 16980517101)) (lf 3342661)) (node (node (lf 15772016811) (lf 927847081589604404) (lf 15772016811) (lf 15772016811)) (node (lf 15101141137) (lf 1004418176765280294) (lf 15101141137) (lf 15101141137)) (node (lf 7986798647) (lf 8707610890496253411364) (lf 7986798647) (lf 7986798647)) (lf 3252619))) (node (node (node (lf 10134560903) (lf 1080963977066709046) (lf 10134560903) (lf 10134560903)) (node (lf 31339772796967) (lf 9298167925027583557696) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353243) (lf 1062957271447494724) (lf 16980353243) (lf 16980353243)) (node (lf 2105535) (lf 9002893904764476096550) (lf 2105535) (lf 2105535))) (node (node (lf 3422740499) (lf 1135043453861691459) (lf 3422740499) (lf 3422740499)) (node (lf 16980091067) (lf 860277697908342792) (lf 16980091067) (lf 16980091067)) (node (lf 843847) (lf 6567779555349635563528) (lf 843847) (lf 843847)) (node (lf 3522847) (lf 8707809059874974351416) (lf 3522847) (lf 3522847))) (node (node (lf 1843361) (lf 1135017065582231580) (lf 1843361) (lf 1843361)) (node (lf 1646665) (lf 1098955282677751820) (lf 1646665) (lf 1646665)) (node (lf 16040911023) (lf 1062924286098604040) (lf 16040911023) (lf 16040911023)) (lf 3195219)) (node (node (lf 1351821) (lf 16643981364) (lf 1351821) (lf 1351821)) (node (lf 1089990970954113218) (lf 1004418177033715754) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121131097) (lf 801730899531415588) (lf 8121131097) (lf 8121131097)) (lf 13086654499))) (node (node (node (lf 1138699) (lf 963875884313002048) (lf 1138699) (lf 1138699)) (node (lf 9076653868811560468630) (lf 8855446071655795523656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106390194929471084095537184) (lf 945866978798223434) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034801) (lf 9002956957358282653738) (lf 8658034801) (lf 8658034801))) (node (node (lf 1515671) (lf 105562780467216) (lf 1515671) (lf 1515671)) (node (lf 11806492703664705601592) (lf 1004411577682149384) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 991305) (lf 7453232278088559411208) (lf 991305) (lf 991305)) (node (lf 3457327) (lf 7748542341442337062972) (lf 3457327) (lf 3457327))) (node (node (lf 15302172834) (lf 837765192095268910) (lf 15302172834) (lf 15302172834)) (node (lf 1663051) (lf 882795693293994020) (lf 1663051) (lf 1663051)) (node (lf 7986896979) (lf 6936723446222775697420) (lf 7986896979) (lf 7986896979)) (lf 3342685)) (node (node (lf 11745452199) (lf 109963377180726) (lf 11745452199) (lf 11745452199)) (node (lf 65426915254295) (lf 1004418177570586674) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389615675) (lf 846766895805202468) (lf 8389615675) (lf 8389615675)) (lf 13086654492))) (node (node (node (lf 15944059559947) (lf 13826023502) (lf 15944059559947) (lf 15944059559947)) (node (lf 1531963) (lf 123159932829786) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 1062964968028889170) (lf 1990885) (lf 1990885)) (node (lf 9482761497348356702400) (lf 882803389405626418) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 33537051025421) (lf 102258474123292) (lf 33537051025421) (lf 33537051025421)) (node (lf 1630403) (lf 860277698176778252) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 801715506368626696) (lf 16846250155) (lf 16846250155)) (node (lf 3391803) (lf 990899676335767620) (lf 3391803) (lf 3391803))) (node (node (lf 3825524745) (lf 138550143057966) (lf 3825524745) (lf 3825524745)) (node (lf 1695823) (lf 1062939679261450276) (lf 1695823) (lf 1695823)) (node (lf 68727597867061) (lf 882782498684698636) (lf 68727597867061) (lf 68727597867061)) (lf 3211625)) (node (node (lf 63225610018867) (lf 9298023806540972556346) (lf 63225610018867) (lf 63225610018867)) (node (lf 1549304248956297302) (lf 1062954527768805432) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 68727329366077) (lf 909817290588504100) (lf 68727329366077) (lf 68727329366077)) (lf 138551552344092))))) (node (node (node (node (node (lf 90117) (lf 1116999921649516590) (lf 90117) (lf 90117)) (node (lf 63225610002451) (lf 123157785346106) (lf 63225610002451) (lf 63225610002451)) (node (lf 67626206978123) (lf 882810542942093372) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792886373586534460) (lf 990882084149723172) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1171471) (lf 15033983072) (lf 1171471) (lf 1171471)) (node (lf 103916399648939) (lf 136354475212896) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892547) (lf 120952655151192) (lf 1892547) (lf 1892547)) (node (lf 3252619) (lf 9002902918560800620594) (lf 3252619) (lf 3252619))) (node (node (lf 270351) (lf 119852807651356) (lf 270351) (lf 270351)) (node (lf 1459205866317692932) (lf 765688908842614796) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 68727060930661) (lf 7305739390291907379208) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408193) (lf 9002956972751445442630) (lf 3408193) (lf 3408193))) (node (node (lf 303113) (lf 12214255668) (lf 303113) (lf 303113)) (node (lf 13893198023) (lf 1004396186532397094) (lf 13893198023) (lf 13893198023)) (node (lf 139104933028083) (lf 9003001976861882023948) (lf 139104933028083) (lf 139104933028083)) (lf 3342701))) (node (node (node (lf 4630585349) (lf 138551552344116) (lf 4630585349) (lf 4630585349)) (node (lf 64324987412517) (lf 117660629778496) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029609626) (lf 1004411581708681284) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513899808129212) (lf 7748461264554416341030) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 18143082815497) (lf 1117010368419266646) (lf 18143082815497) (lf 18143082815497)) (node (lf 35738222026781) (lf 9298240000213807661152) (lf 35738222026781) (lf 35738222026781)) (node (lf 6778560549) (lf 6936606350433440595976) (lf 6778560549) (lf 6778560549)) (node (lf 3391763) (lf 882806687940509752) (lf 3391763) (lf 3391763))) (node (node (lf 1826967) (lf 12885426204) (lf 1826967) (lf 1826967)) (node (lf 113812943986823) (lf 945832893937762316) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584210991) (lf 7453367386077380771848) (lf 7584210991) (lf 7584210991)) (lf 3162443)) (node (node (lf 8633913991695749628042) (lf 1135012667535654964) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131956429406352) (lf 1099000915765919782) (lf 131956429406352) (lf 131956429406352)) (node (lf 16712130743) (lf 7305676355290286866468) (lf 16712130743) (lf 16712130743)) (lf 3219847))) (node (node (node (lf 11208417415) (lf 864793393975787578) (lf 11208417415) (lf 11208417415)) (node (lf 101717107957911) (lf 119860189937736) (lf 101717107957911) (lf 101717107957911)) (node (lf 778331) (lf 1004413780866187334) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 6936804527508742930474) (lf 2023663) (lf 2023663))) (node (node (lf 10109185075051814371347) (lf 1008885487810871312) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 516155) (lf 860280996443275272) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 7453223270889304653832) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 9003002001051137835064) (lf 3326245) (lf 3326245))) (node (node (lf 319523) (lf 16107044892) (lf 319523) (lf 319523)) (node (lf 48933166964745) (lf 860280998322323492) (lf 48933166964745) (lf 48933166964745)) (node (lf 8657969261) (lf 6789140486433576091660) (lf 8657969261) (lf 8657969261)) (lf 3178841)) (node (node (lf 12684927117) (lf 1008926169741606964) (lf 12684927117) (lf 12684927117)) (node (lf 2007251) (lf 1098983323848310826) (lf 2007251) (lf 2007251)) (node (lf 136905775554745) (lf 7305739405685070168100) (lf 136905775554745) (lf 136905775554745)) (lf 819744752043212816))) (node (node (node (lf 9597722763) (lf 1135012670153392192) (lf 9597722763) (lf 9597722763)) (node (lf 4362543159) (lf 117661569302606) (lf 4362543159) (lf 4362543159)) (node (lf 1153045214564941984) (lf 990902975072010314) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657838145) (lf 7748461271151486107698) (lf 8657838145) (lf 8657838145))) (node (node (lf 12416458889) (lf 119856431841296) (lf 12416458889) (lf 12416458889)) (node (lf 12953559201) (lf 1004418174752014344) (lf 12953559201) (lf 12953559201)) (node (lf 7315742763) (lf 6789167505832317108232) (lf 7315742763) (lf 7315742763)) (node (lf 3277107) (lf 1062952873400926268) (lf 3277107) (lf 3277107))) (node (node (lf 127005875364007) (lf 6863008546213539004462) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328519691862294538) (lf 1004413778584485924) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577896691) (lf 9002812825677532119052) (lf 16577896691) (lf 16577896691)) (lf 3473761)) (node (node (lf 1581231) (lf 131953610063926) (lf 1581231) (lf 1581231)) (node (lf 1108007568553951430) (lf 846777891391242296) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599003) (lf 7748515306650433257508) (lf 16980599003) (lf 16980599003)) (lf 105564055535644)))) (node (node (node (node (lf 90119) (lf 109964249595956) (lf 90119) (lf 90119)) (node (lf 92487031319405306755432466) (lf 9150566947541339553850) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104575551798932480008470554) (lf 891817742196850748) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067049149) (lf 9003001990056021557284) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 3154239495) (lf 16644595832) (lf 3154239495) (lf 3154239495)) (node (lf 138001394393243) (lf 138555109113976) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990851) (lf 129757338239064) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 9003001997752602951730) (lf 3178761) (lf 3178761))) (node (node (lf 86441664369572614215221262) (lf 900819985864507420) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15369576645) (lf 1004403881369075724) (lf 15369576645) (lf 15369576645)) (node (lf 1639378441399517284) (lf 8117396129536604045320) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3522881) (lf 1098989367538155594) (lf 3522881) (lf 3522881))) (node (node (lf 32438747488267) (lf 900822184887795764) (lf 32438747488267) (lf 32438747488267)) (node (lf 8781650092016033906830) (lf 1004403883113906214) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980582645) (lf 6936723459416915230756) (lf 16980582645) (lf 16980582645)) (lf 3506545))) (node (node (node (lf 1105927) (lf 12215148598) (lf 1105927) (lf 1105927)) (node (lf 64325524299813) (lf 136352327729216) (lf 64325524299813) (lf 64325524299813)) (node (lf 53332555816989) (lf 945863680263340100) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007679) (lf 9002839861568947552294) (lf 1007679) (lf 1007679))) (node (node (lf 1224996691971768328) (lf 1117012567442522202) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 68723570860061) (lf 122608163479612) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547845) (lf 7748263089678137262088) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 7453376419664914595896) (lf 3473693) (lf 3473693))) (node (node (lf 4362346525) (lf 1135012667535654940) (lf 4362346525) (lf 4362346525)) (node (lf 127007486173319) (lf 122604942458892) (lf 127007486173319) (lf 127007486173319)) (node (lf 16175194347) (lf 7453376393276635529224) (lf 16175194347) (lf 16175194347)) (lf 3342667)) (node (node (lf 1941675) (lf 1080973869248479284) (lf 1941675) (lf 1941675)) (node (lf 50033618214931) (lf 846770194809847850) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781943) (lf 8117333094534983532580) (lf 16577781943) (lf 16577781943)) (lf 3506557))) (node (node (node (lf 1122313) (lf 1008908582051905594) (lf 1122313) (lf 1122313)) (node (lf 135802102669463) (lf 138551887888456) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827035) (lf 122608834773062) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 7748461266753439596586) (lf 1958079) (lf 1958079))) (node (node (lf 1237127) (lf 95667175669776) (lf 1237127) (lf 1237127)) (node (lf 1564859) (lf 846751500964691976) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 8707601867903835865096) (lf 15503777959) (lf 15503777959)) (node (lf 3244331) (lf 882808886963765308) (lf 3244331) (lf 3244331))) (node (node (lf 1368227) (lf 1135020364117164060) (lf 1368227) (lf 1368227)) (node (lf 4899512329) (lf 860288694903832612) (lf 4899512329) (lf 4899512329)) (node (lf 17248952557) (lf 7453223273088327909388) (lf 17248952557) (lf 17248952557)) (lf 3359067)) (node (node (lf 25841409253391) (lf 102266795671606) (lf 25841409253391) (lf 25841409253391)) (node (lf 134155184259268) (lf 1004406082942500914) (lf 134155184259268) (lf 134155184259268)) (node (lf 1153058410315284664) (lf 8117396144929766834212) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 13087408144))) (node (node (node (lf 11476787339) (lf 963880284506996808) (lf 11476787339) (lf 11476787339)) (node (lf 8120639541) (lf 136353267253326) (lf 8120639541) (lf 8120639541)) (node (lf 942187) (lf 1098989367538212938) (lf 942187) (lf 942187)) (node (lf 17249050817) (lf 9002839868166017318962) (lf 17249050817) (lf 17249050817))) (node (node (lf 3959660571) (lf 138548129792016) (lf 3959660571) (lf 3959660571)) (node (lf 9445602264933595545760) (lf 1004423672310235144) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040960235) (lf 765686709349597192) (lf 16040960235) (lf 16040960235)) (node (lf 3359031) (lf 9003074060844199149628) (lf 3359031) (lf 3359031))) (node (node (lf 1035927981531652258) (lf 105564793733166) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129206509461643) (lf 105014367027236) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577880243) (lf 828739303156154380) (lf 16577880243) (lf 16577880243)) (lf 3162467)) (node (node (lf 16174817455) (lf 9150566945342316298294) (lf 16174817455) (lf 16174817455)) (node (lf 9076798001593970114710) (lf 1004410481391730744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 9002893903664964468772) (lf 16846250171) (lf 16846250171)) (lf 119857706909724)))) (node (node (node (node (lf 1138823) (lf 1597492) (lf 1138823) (lf 1138823)) (node (lf 1089973376620322978) (lf 109964048269376) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510733373595) (lf 1004418178241675324) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224522429) (lf 6936741474914936373286) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11745222795) (lf 1117005968225271886) (lf 11745222795) (lf 11745222795)) (node (lf 138001260044443) (lf 9150566962934502342742) (lf 138001260044443) (lf 138001260044443)) (node (lf 958565) (lf 1062970465587028060) (lf 958565) (lf 958565)) (node (lf 3244301) (lf 7748479288848530505784) (lf 3244301) (lf 3244301))) (node (node (lf 1564833) (lf 900822184887795740) (lf 1564833) (lf 1564833)) (node (lf 47834057990151) (lf 882810539720867852) (lf 47834057990151) (lf 47834057990151)) (node (lf 16980484331) (lf 7305757404690416893960) (lf 16980484331) (lf 16980484331)) (node (lf 3227973) (lf 1099008059235991640) (lf 3227973) (lf 3227973))) (node (node (lf 10994736874783047434250) (lf 1135009369000722484) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16175079631) (lf 1004410480183771174) (lf 16175079631) (lf 16175079631)) (node (lf 2023543) (lf 7748380198661611896868) (lf 2023543) (lf 2023543)) (lf 3277173))) (node (node (node (lf 4764917767) (lf 981884785264377910) (lf 4764917767) (lf 4764917767)) (node (lf 11363716799950764785700) (lf 9150566950839874437184) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12839492374438441861148) (lf 990899676537126980) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105591) (lf 8707709970787567370278) (lf 2105591) (lf 2105591))) (node (node (lf 1187981) (lf 1117015865977405536) (lf 1187981) (lf 1187981)) (node (lf 68723570810909) (lf 860264503768612872) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892455) (lf 9002641686692668473352) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 909828285704781880) (lf 3408159) (lf 3408159))) (node (node (lf 6510092321) (lf 1008916274136809500) (lf 6510092321) (lf 6510092321)) (node (lf 8486430125394151096454) (lf 1062926485121916940) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943823) (lf 9002920909869565952008) (lf 16040943823) (lf 16040943823)) (lf 3490127)) (node (node (lf 15906349227) (lf 14630469684) (lf 15906349227) (lf 15906349227)) (node (lf 14698602707) (lf 891817740988891178) (lf 14698602707) (lf 14698602707)) (node (lf 8121147509) (lf 7231925407792333471780) (lf 8121147509) (lf 8121147509)) (lf 3473791))) (node (node (node (lf 13490004103) (lf 12886237248) (lf 13490004103) (lf 13490004103)) (node (lf 9076653869361651925158) (lf 8265123239698251857992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 70925010313305) (lf 1062972120894373958) (lf 70925010313305) (lf 70925010313305)) (node (lf 8658067569) (lf 7453331375972059414570) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429642887) (lf 1008885487811067920) (lf 14429642887) (lf 14429642887)) (node (lf 35738222010401) (lf 882780300131205128) (lf 35738222010401) (lf 35738222010401)) (node (lf 8121098313) (lf 6789149491433807593480) (lf 8121098313) (lf 8121098313)) (node (lf 3359023) (lf 7453376421863937851452) (lf 3359023) (lf 3359023))) (node (node (lf 3557072901) (lf 1117024657037197340) (lf 3557072901) (lf 3557072901)) (node (lf 13490512009) (lf 846766896274964516) (lf 13490512009) (lf 13490512009)) (node (lf 8255348851) (lf 8707601870102859120652) (lf 8255348851) (lf 8255348851)) (lf 3244381)) (node (node (lf 11142328850567594852366) (lf 105565330604086) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106587159) (lf 891817741525762098) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056315) (lf 7305757420083579682852) (lf 2056315) (lf 2056315)) (lf 1116982327450206224))) (node (node (node (lf 13624500363) (lf 1117002669690388552) (lf 13624500363) (lf 13624500363)) (node (lf 16711622839) (lf 131955757547606) (lf 16711622839) (lf 16711622839)) (node (lf 106994141370981130044981282) (lf 122609640079442) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952545) (lf 9002857882564526833714) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698111115) (lf 900815587817930780) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 1098983321566609416) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 7231925392399170682888) (lf 16040943819) (lf 16040943819)) (node (lf 3506487) (lf 9002902928456405270596) (lf 3506487) (lf 3506487))) (node (node (lf 3825524773) (lf 123156980039726) (lf 3825524773) (lf 3825524773)) (node (lf 1053955576127045770) (lf 990882084351082532) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224480056519836713138) (lf 9002857861673805905932) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3309923)) (node (node (lf 131954281660560) (lf 8043645209526441345082) (lf 131954281660560) (lf 131954281660560)) (node (lf 66526963769417) (lf 105015709204536) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727732084845) (lf 8117459195324550135844) (lf 68727732084845) (lf 68727732084845)) (lf 131952334995484)))) (node (node (node (node (lf 1597579) (lf 123156241842228) (lf 1597579) (lf 1597579)) (node (lf 31339638579237) (lf 8855337980866691924032) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003407790235) (lf 1062972120223285308) (lf 138003407790235) (lf 138003407790235)) (node (lf 139104127525053) (lf 6936804525309719674918) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 13892968591) (lf 1008923977362178134) (lf 13892968591) (lf 13892968591)) (node (lf 9224227824150619963546) (lf 9298239994716249522262) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315693637) (lf 1099008066416705644) (lf 7315693637) (lf 7315693637)) (node (lf 3408145) (lf 9002857885863061717048) (lf 3408145) (lf 3408145))) (node (node (lf 1564827) (lf 1080966172666970140) (lf 1564827) (lf 1564827)) (node (lf 98531217821732469624815622) (lf 1004411577950584844) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484325) (lf 8117414143935113560072) (lf 16980484325) (lf 16980484325)) (lf 3162439)) (node (node (lf 12550758539) (lf 963875879145439284) (lf 12550758539) (lf 12550758539)) (node (lf 16175079569) (lf 122606687289382) (lf 16175079569) (lf 16175079569)) (node (lf 7986667575) (lf 9002758795676143108132) (lf 7986667575) (lf 7986667575)) (lf 3424633))) (node (node (node (lf 11208302727) (lf 1116992774085738550) (lf 11208302727) (lf 11208302727)) (node (lf 65424633258007) (lf 9150666030031676768320) (lf 65424633258007) (lf 65424633258007)) (node (lf 16980386013) (lf 1062972120760156228) (lf 16980386013) (lf 16980386013)) (node (lf 2056439) (lf 1062940778773020710) (lf 2056439) (lf 2056439))) (node (node (lf 5570224147) (lf 1135043458626453624) (lf 5570224147) (lf 5570224147)) (node (lf 16980123837) (lf 738665112055087112) (lf 16980123837) (lf 16980123837)) (node (lf 843815) (lf 6789140484234552836104) (lf 843815) (lf 843815)) (node (lf 3178789) (lf 990893079266000952) (lf 3178789) (lf 3178789))) (node (node (lf 15100813457) (lf 13825064988) (lf 15100813457) (lf 15100813457)) (node (lf 48933166964805) (lf 1099000914021089292) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040714415) (lf 1098953083654438920) (lf 16040714415) (lf 16040714415)) (lf 3227987)) (node (node (lf 1941669) (lf 16912449588) (lf 1941669) (lf 1941669)) (node (lf 14832787653) (lf 105014769680426) (lf 14832787653) (lf 14832787653)) (node (lf 8121131065) (lf 8117369123332002562084) (lf 8121131065) (lf 8121131065)) (lf 1335363))) (node (node (node (lf 1006739467) (lf 981890282822516800) (lf 1006739467) (lf 1006739467)) (node (lf 1515577) (lf 9150593976835685220424) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450695200) (lf 1004418179181199434) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034785) (lf 1098971775352111146) (lf 8658034785) (lf 8658034785))) (node (node (lf 12416376969) (lf 8265006115321614434320) (lf 12416376969) (lf 12416376969)) (node (lf 96718788228421268288241696) (lf 909832137216704520) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605658701896) (lf 747672310840082440) (lf 13282196226605658701896) (lf 13282196226605658701896)) (node (lf 3506479) (lf 909830484728037436) (lf 3506479) (lf 3506479))) (node (node (lf 1368103) (lf 864786790262145070) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1004410480049553444) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986896947) (lf 6789203536828359393292) (lf 7986896947) (lf 7986896947)) (lf 3318163)) (node (node (lf 11745419407) (lf 8265042165009354391606) (lf 11745419407) (lf 11745419407)) (node (lf 65426781003847) (lf 105015306551346) (lf 65426781003847) (lf 65426781003847)) (node (lf 8255332411) (lf 8117414159328276348964) (lf 8255332411) (lf 8255332411)) (lf 100066497314844))) (node (node (node (lf 15944059559941) (lf 14362632278) (lf 15944059559941) (lf 15944059559941)) (node (lf 33539064487979) (lf 131956025983066) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876163) (lf 1062972121699680338) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 8707746006181656166450) (lf 3162371) (lf 3162371))) (node (node (lf 33537319477261) (lf 105557411659804) (lf 33537319477261) (lf 33537319477261)) (node (lf 1663171) (lf 738667311078342668) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 8117369107938839773192) (lf 15772246187) (lf 15772246187)) (node (lf 3440955) (lf 1062957271447437380) (lf 3440955) (lf 3440955))) (node (node (lf 466983) (lf 8265069182209072152622) (lf 466983) (lf 466983)) (node (lf 61028197556295) (lf 1062972118612672548) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172250681444) (lf 8117450174931155845132) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3178861)) (node (node (lf 32439150206995) (lf 8265042167208377647162) (lf 32439150206995) (lf 32439150206995)) (node (lf 1549304248486510664) (lf 1062972119954849848) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 68727329235005) (lf 9002920925262728740900) (lf 68727329235005) (lf 68727329235005)) (lf 107214061076526))))) (node (node (node (node (node (lf 155653) (lf 100066497314868) (lf 155653) (lf 155653)) (node (lf 63225878437907) (lf 131953878499386) (lf 63225878437907) (lf 63225878437907)) (node (lf 51133398212635) (lf 882808887433527356) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067245805) (lf 1062939679261392932) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1140973575) (lf 16107462768) (lf 1140973575) (lf 1140973575)) (node (lf 103916399648923) (lf 138553498501216) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892515) (lf 122610311200856) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 9002956961756329164850) (lf 3285391) (lf 3285391))) (node (node (lf 221207) (lf 123151745187868) (lf 221207) (lf 221207)) (node (lf 11953940559313576148996) (lf 1004396184787566604) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13429788193594314408036) (lf 7453313342881852227592) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440961) (lf 9003002008747719229510) (lf 3440961) (lf 3440961))) (node (node (lf 466953) (lf 1008906378532012084) (lf 466953) (lf 466953)) (node (lf 13893197967) (lf 860285396503117862) (lf 13893197967) (lf 13893197967)) (node (lf 16712114419) (lf 6272640672762163413028) (lf 16712114419) (lf 16712114419)) (lf 3285391))) (node (node (node (lf 2483134469) (lf 837769597188259894) (lf 2483134469) (lf 2483134469)) (node (lf 33538930286629) (lf 119859653066816) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956382669815962) (lf 909834883244310596) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9335178535360133824700) (lf 828753596807315494) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1224988445433233416) (lf 1135024766928781398) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 68723839311931) (lf 9298276037806919712880) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443613413) (lf 7231754255613330292744) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 8117450199120411656248) (lf 3375389) (lf 3375389))) (node (node (lf 8191210140627507527822) (lf 1008911876090232860) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023060679) (lf 1004418175020449804) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960527) (lf 882780299661443080) (lf 7449960527) (lf 7449960527)) (lf 3244363)) (node (node (lf 1400997) (lf 13422362676) (lf 1400997) (lf 1400997)) (node (lf 1080987069697294480) (lf 1004400584847409194) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16577880279) (lf 7453250307880231714852) (lf 16577880279) (lf 16577880279)) (lf 3375485))) (node (node (node (lf 13355901063) (lf 12483584058) (lf 13355901063) (lf 13355901063)) (node (lf 135802102669491) (lf 123158724870216) (lf 135802102669491) (lf 135802102669491)) (node (lf 778327) (lf 945864779774967878) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 7231952432688632627242) (lf 2023647) (lf 2023647))) (node (node (lf 1237015) (lf 1080943082922541072) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 1004396184519131144) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 7748371176069194350600) (lf 16040911015) (lf 16040911015)) (node (lf 3424553) (lf 9003074058645175894072) (lf 3424553) (lf 3424553))) (node (node (lf 352291) (lf 16643981340) (lf 352291) (lf 352291)) (node (lf 4899528713) (lf 1004396186398179364) (lf 4899528713) (lf 4899528713)) (node (lf 1657395039200723052) (lf 6936714439023520940044) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3211609)) (node (node (lf 15906349221) (lf 1080987063388209204) (lf 15906349221) (lf 15906349221)) (node (lf 1810629) (lf 1098971775352168490) (lf 1810629) (lf 1810629)) (node (lf 141303956283577) (lf 7453313358275015016484) (lf 141303956283577) (lf 141303956283577)) (lf 837759150552727568))) (node (node (node (lf 10403029131) (lf 13423108168) (lf 10403029131) (lf 10403029131)) (node (lf 8120639543) (lf 119860592590926) (lf 8120639543) (lf 8120639543)) (node (lf 876645) (lf 1004423676739420234) (lf 876645) (lf 876645)) (node (lf 17249050873) (lf 828760193877082162) (lf 17249050873) (lf 17249050873))) (node (node (lf 101165808402568) (lf 123154966773776) (lf 101165808402568) (lf 101165808402568)) (node (lf 17248559293) (lf 74773166751752) (lf 17248559293) (lf 17248559293)) (node (lf 7449960523) (lf 6936741458422261956616) (lf 7449960523) (lf 7449960523)) (node (lf 3375413) (lf 1098981670956761148) (lf 3375413) (lf 3375413))) (node (node (lf 127005338427527) (lf 7084387489496965791790) (lf 127005338427527) (lf 127005338427527)) (node (lf 99740291233317385788735498) (lf 945860936114782244) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846332147) (lf 7231952416195958210572) (lf 16846332147) (lf 16846332147)) (lf 3490145)) (node (node (lf 1433745) (lf 136351656640566) (lf 1433745) (lf 1433745)) (node (lf 999917328870719638) (lf 1004406083345154104) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980598971) (lf 882795692824231972) (lf 16980598971) (lf 16980598971)) (lf 1335324)))) (node (node (node (node (lf 155655) (lf 426019) (lf 155655) (lf 155655)) (node (lf 92487031319406406267060242) (lf 9298140900131284402234) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 104576584825608357357961242) (lf 1004411581171810364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719085) (lf 9003074047650059616292) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5301985295) (lf 16912769148) (lf 5301985295) (lf 5301985295)) (node (lf 102816351084699) (lf 9150548944137946316878) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 134153237332056) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227913) (lf 9003074055346641010738) (lf 3227913) (lf 3227913))) (node (node (lf 1319067) (lf 12214255644) (lf 1319067) (lf 1319067)) (node (lf 125357748953282) (lf 860290892316508172) (lf 125357748953282) (lf 125357748953282)) (node (lf 1639378441600868452) (lf 8707691939896383438856) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3547567) (lf 990907372917162066) (lf 3547567) (lf 3547567))) (node (node (lf 58827831894059) (lf 12482723892) (lf 58827831894059) (lf 58827831894059)) (node (lf 15101190345) (lf 860290894061338662) (lf 15101190345) (lf 15101190345)) (node (lf 16712114405) (lf 7231871364596804927524) (lf 16712114405) (lf 16712114405)) (lf 3539313))) (node (node (node (lf 1006706695) (lf 13087719478) (lf 1006706695) (lf 1006706695)) (node (lf 11363464596172608782372) (lf 138551351017536) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 68725718605853) (lf 1004418178778546244) (lf 68725718605853) (lf 68725718605853)) (node (lf 909375) (lf 7231970444888118886438) (lf 909375) (lf 909375))) (node (node (lf 9731956873) (lf 1135026965952036954) (lf 9731956873) (lf 9731956873)) (node (lf 35738221977629) (lf 122608700391487) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443547813) (lf 630578720528236552) (lf 16443547813) (lf 16443547813)) (node (lf 3490077) (lf 891813887195267128) (lf 3490077) (lf 3490077))) (node (node (lf 6509830173) (lf 13422362652) (lf 6509830173) (lf 6509830173)) (node (lf 127008023044231) (lf 990868890211549196) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175194343) (lf 891787498916200456) (lf 16175194343) (lf 16175194343)) (lf 3359055)) (node (node (lf 12684976293) (lf 1135017065582231604) (lf 12684976293) (lf 12684976293)) (node (lf 12470512453668972421186) (lf 882810541734133802) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577650871) (lf 8707628904894762926116) (lf 16577650871) (lf 16577650871)) (lf 3539325))) (node (node (node (lf 4899086345) (lf 1080966176089964602) (lf 4899086345) (lf 4899086345)) (node (lf 100617327796375) (lf 9150512912042392404040) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827031) (lf 990900776048754758) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 828755795830571050) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1499287) (lf 864770297587728400) (lf 1499287) (lf 1499287)) (node (lf 1564855) (lf 860290892048072712) (lf 1564855) (lf 1564855)) (node (lf 1108016365720617126) (lf 9002749773083725561864) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3260715) (lf 8117450201319434911804) (lf 3260715) (lf 3260715))) (node (node (lf 1400995) (lf 1117010363385823260) (lf 1400995) (lf 1400995)) (node (lf 5973286921) (lf 828752497765449764) (lf 5973286921) (lf 5973286921)) (node (lf 1974509) (lf 7748371178268217606156) (lf 1974509) (lf 1974509)) (lf 3391835)) (node (node (lf 61026049810471) (lf 8855274924974350483510) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761367) (lf 882810542271004722) (lf 1761367) (lf 1761367)) (node (lf 136905708437688) (lf 8707691955289546227748) (lf 136905708437688) (lf 136905708437688)) (lf 963859940119330832))) (node (node (node (lf 13624270987) (lf 1008916278633300040) (lf 13624270987) (lf 13624270987)) (node (lf 8120705081) (lf 138552290541646) (lf 8120705081) (lf 8120705081)) (node (lf 876579) (lf 1099000918181838922) (lf 876579) (lf 876579)) (node (lf 17249018097) (lf 7231970451485188653106) (lf 17249018097) (lf 17249018097))) (node (node (lf 6107144219) (lf 9150548910053085855760) (lf 6107144219) (lf 6107144219)) (node (lf 1597507) (lf 1062954524547579912) (lf 1597507) (lf 1597507)) (node (lf 16846266603) (lf 8707628889501600137224) (lf 16846266603) (lf 16846266603)) (node (lf 3408183) (lf 7453376426261984362564) (lf 3408183) (lf 3408183))) (node (node (lf 1035923583015338118) (lf 109962840309806) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314768011) (lf 90166329540644) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846315731) (lf 8707691942095406694412) (lf 16846315731) (lf 16846315731)) (lf 3195235)) (node (node (lf 1581201) (lf 9150666024534118629430) (lf 1581201) (lf 1581201)) (node (lf 53332287348809) (lf 1004411580903374904) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846119099) (lf 7453376408669798318116) (lf 16846119099) (lf 16846119099)) (lf 119859854393372)))) (node (node (node (node (lf 1335431) (lf 113262784528436) (lf 1335431) (lf 1335431)) (node (lf 133053122240674) (lf 7896107289032050409536) (lf 133053122240674) (lf 133053122240674)) (node (lf 138003542139035) (lf 105015977639996) (lf 138003542139035) (lf 138003542139035)) (node (lf 139104664527069) (lf 6789203551122010554406) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 13892706443) (lf 981902377450422358) (lf 13892706443) (lf 13892706443)) (node (lf 7010609527555859234970) (lf 8855446079352376918102) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 827461) (lf 1062972122370768988) (lf 827461) (lf 827461)) (node (lf 3293453) (lf 846777890921480248) (lf 3293453) (lf 3293453))) (node (node (lf 1826977) (lf 12482723868) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768226848834) (lf 882782499154460684) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139104396091621) (lf 7453331357280361742344) (lf 139104396091621) (lf 139104396091621)) (lf 3260741)) (node (node (lf 10994736881380117200906) (lf 900825483422728244) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15101190289) (lf 1004411579695415334) (lf 15101190289) (lf 15101190289)) (node (lf 8121147479) (lf 747687704002871332) (lf 8121147479) (lf 8121147479)) (lf 3309941))) (node (node (node (lf 4765048839) (lf 981891933365026870) (lf 4765048839) (lf 4765048839)) (node (lf 11363716799950966136868) (lf 8855446067257749012544) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 15101305051) (lf 1004423676336767044) (lf 15101305051) (lf 15101305051)) (node (lf 2105583) (lf 9002857875967457067046) (lf 2105583) (lf 2105583))) (node (node (lf 1187977) (lf 1117024659922944112) (lf 1187977) (lf 1187977)) (node (lf 12953559227) (lf 630578720997998600) (lf 12953559227) (lf 12953559227)) (node (lf 909415) (lf 6125057697579801018376) (lf 909415) (lf 909415)) (node (lf 3473695) (lf 8707773031077955321912) (lf 3473695) (lf 3473695))) (node (node (lf 1319057) (lf 1080973869248479260) (lf 1319057) (lf 1319057)) (node (lf 8486466154191170060422) (lf 1062972117002059788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943791) (lf 9002956938666584981512) (lf 16040943791) (lf 16040943791)) (lf 3539279)) (node (node (lf 15906201741) (lf 15033172020) (lf 15906201741) (lf 15906201741)) (node (lf 16309215443) (lf 1004411579963850794) (lf 16309215443) (lf 16309215443)) (node (lf 8121147481) (lf 7305712384087305895972) (lf 8121147481) (lf 8121147481)) (lf 3506559))) (node (node (node (lf 13490069641) (lf 13087801408) (lf 13490069641) (lf 13490069641)) (node (lf 9076653869361651925142) (lf 9150566955237920948296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555800609) (lf 1098987168514957382) (lf 53332555800609) (lf 53332555800609)) (node (lf 8658067553) (lf 8117414162626811232298) (lf 8658067553) (lf 8658067553))) (node (node (lf 14429905047) (lf 1080943082922737680) (lf 14429905047) (lf 14429905047)) (node (lf 70922862567481) (lf 1004410478170505224) (lf 70922862567481) (lf 70922862567481)) (node (lf 991345) (lf 6936723444023752441864) (lf 991345) (lf 991345)) (node (lf 3408175) (lf 891816086218522684) (lf 3408175) (lf 3408175))) (node (node (lf 6778429477) (lf 1135039055815114780) (lf 6778429477) (lf 6778429477)) (node (lf 13490495625) (lf 1004406082002976804) (lf 13490495625) (lf 13490495625)) (node (lf 7852679251) (lf 9002749775282748817420) (lf 7852679251) (lf 7852679251)) (lf 3277149)) (node (node (lf 11142328850567594819598) (lf 9150449851752004452406) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 65426915254343) (lf 1004411580500721714) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389615731) (lf 7453331372673524531236) (lf 8389615731) (lf 8389615731)) (lf 107214061027356))) (node (node (node (lf 7453250302387237781643) (lf 1117002671837872200) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16711688377) (lf 136353804124246) (lf 16711688377) (lf 16711688377)) (node (lf 1892581) (lf 990907373118521426) (lf 1892581) (lf 1892581)) (node (lf 17248952513) (lf 7305793456577180106802) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698373275) (lf 11677319196) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 1098953083654496264) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 7305712368694143107080) (lf 16040943787) (lf 16040943787)) (node (lf 3522871) (lf 7748542345840383574084) (lf 3522871) (lf 3522871))) (node (node (lf 2617548809) (lf 131953073193006) (lf 2617548809) (lf 2617548809)) (node (lf 1053962173196812426) (lf 1004423674189283364) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2007157) (lf 7305793435686459179020) (lf 2007157) (lf 2007157)) (lf 3342691)) (node (node (lf 1466419) (lf 8265006138411358617658) (lf 1466419) (lf 1466419)) (node (lf 12691900407449987498056) (lf 122607895248952) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 68727732084797) (lf 9002902910864219226148) (lf 68727732084797) (lf 68727732084797)) (lf 136352529055772)))) (node (node (node (node (lf 106663500660870) (lf 123158389325876) (lf 106663500660870) (lf 106663500660870)) (node (lf 64325255864371) (lf 9150485886046581620800) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956933029675210) (lf 1098981670956818492) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345131228) (lf 7231952430489609371686) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7600842263877932630150) (lf 1080981571400237142) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9224227823600260169882) (lf 9150666044325327929434) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693605) (lf 6051162634893771505672) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 7305793459875714990136) (lf 3457297) (lf 3457297))) (node (node (lf 1826971) (lf 1116994970222805020) (lf 1826971) (lf 1826971)) (node (lf 98531217821735768159698950) (lf 909832137485139980) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1135039063399416036) (lf 8707709954294892953608) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3211591)) (node (node (lf 15772115115) (lf 981890277923356724) (lf 15772115115) (lf 15772115115)) (node (lf 131956429406408) (lf 1004423674323501094) (lf 131956429406408) (lf 131956429406408)) (node (lf 16712130803) (lf 6789167521225479897124) (lf 16712130803) (lf 16712130803)) (lf 3449251))) (node (node (node (lf 13355786375) (lf 1116999922186387510) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730989123407855638) (lf 9298276011418640646208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553499295962) (lf 1098986074036666436) (lf 138553499295962) (lf 138553499295962)) (node (lf 2056431) (lf 9003074048749571244070) (lf 2056431) (lf 2056431))) (node (node (lf 3422773267) (lf 79168327090192) (lf 3422773267) (lf 3422773267)) (node (lf 138551351550138) (lf 1004392885984198664) (lf 138551351550138) (lf 138551351550138)) (node (lf 7449927751) (lf 6936714436824497684488) (lf 7449927751) (lf 7449927751)) (node (lf 3227941) (lf 1062950674377670712) (lf 3227941) (lf 3227941))) (node (node (lf 15101075617) (lf 14362001436) (lf 15101075617) (lf 15101075617)) (node (lf 4899528773) (lf 860278799299035172) (lf 4899528773) (lf 4899528773)) (node (lf 8855513644349823500462) (lf 9003001974662858768392) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277139)) (node (node (lf 1548429) (lf 1008919572671742004) (lf 1548429) (lf 1548429)) (node (lf 16443482323) (lf 122606955724842) (lf 16443482323) (lf 16443482323)) (node (lf 66528305946681) (lf 9002812838871671652388) (lf 66528305946681) (lf 66528305946681)) (lf 89619861569552))) (node (node (node (lf 2885787659) (lf 1008911880586788928) (lf 2885787659) (lf 2885787659)) (node (lf 35737953558581) (lf 9298167929425630068808) (lf 35737953558581) (lf 35737953558581)) (node (lf 12987084341976450662432) (lf 111063492919370) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658034753) (lf 6936804531906789441586) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319049) (lf 9150449830861283524624) (lf 1319049) (lf 1319049)) (node (lf 11806492703664705601568) (lf 909801897895477256) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925227) (lf 8117315064743311228936) (lf 1925227) (lf 1925227)) (node (lf 3522863) (lf 945859281747066940) (lf 3522863) (lf 3522863))) (node (node (lf 3691372583) (lf 900815587817979950) (lf 3691372583) (lf 3691372583)) (node (lf 12175328519692063694914) (lf 891817740586237988) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255332435) (lf 6936777489418304241676) (lf 8255332435) (lf 8255332435)) (lf 3375457)) (node (node (lf 16040452263) (lf 9150485880549023481910) (lf 16040452263) (lf 16040452263)) (node (lf 47834326425623) (lf 1004423675128807474) (lf 47834326425623) (lf 47834326425623)) (node (lf 8255135803) (lf 8707709969688055742500) (lf 8255135803) (lf 8255135803)) (lf 107214597963804))) (node (node (node (lf 1206973497100812292) (lf 14362894422) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 32439015923739) (lf 136354072559706) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876131) (lf 1098993765584617535) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 9002893911361545863218) (lf 3187075) (lf 3187075))) (node (node (lf 51131384569869) (lf 109955995041820) (lf 51131384569869) (lf 51131384569869)) (node (lf 1728707) (lf 1004392886252634124) (lf 1728707) (lf 1728707)) (node (lf 9224444023324234301610) (lf 9002812823478508863496) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506491) (lf 1098986069003272260) (lf 3506491) (lf 3506491))) (node (node (lf 319497) (lf 9150548926545760272430) (lf 319497) (lf 319497)) (node (lf 43435743043599) (lf 1098983323445657636) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724918087124272316468) (lf 9002902897670079692812) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3244397)) (node (node (lf 63225878454323) (lf 9150485882748046737466) (lf 63225878454323) (lf 63225878454323)) (node (lf 1549304248956297288) (lf 1098983324787834936) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 68726792364093) (lf 945846087607533604) (lf 68726792364093) (lf 68726792364093)) (lf 11678277678))))) (node (node (node (node (node (lf 286725) (lf 102265520603188) (lf 286725) (lf 286725)) (node (lf 92484965266054652776169490) (lf 136351925076026) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 67626072694859) (lf 1004410481660166204) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245757) (lf 1098968476817227812) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3154255887) (lf 16107724912) (lf 3154255887) (lf 3154255887)) (node (lf 138001394393267) (lf 136355548954736) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990891) (lf 129755190755416) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 990889780731117618) (lf 3318163) (lf 3318163))) (node (node (lf 221199) (lf 131948911951900) (lf 221199) (lf 221199)) (node (lf 11953940559313576148996) (lf 860285394758287372) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1639371844329750628) (lf 7748461248061741924360) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3473729) (lf 9002956974950468698186) (lf 3473729) (lf 3473729))) (node (node (lf 1333096278577676296) (lf 1135007169977434164) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 16040714439) (lf 1004400584578973734) (lf 16040714439) (lf 16040714439)) (node (lf 16980549875) (lf 6567788577942053109796) (lf 16980549875) (lf 16980549875)) (lf 3375473))) (node (node (node (lf 4630618117) (lf 878304194132918326) (lf 4630618117) (lf 4630618117)) (node (lf 64325524332597) (lf 123158187999296) (lf 64325524332597) (lf 64325524332597)) (node (lf 1810525) (lf 1004413780731969604) (lf 1810525) (lf 1810525)) (node (lf 9445872510601273245884) (lf 8117396146029278461990) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1224996691971784716) (lf 1008926169741606947) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33539064504349) (lf 122606552866852) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906676933) (lf 7305541231908302716936) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 8707746009480191049784) (lf 3391773) (lf 3391773))) (node (node (lf 1318945) (lf 1080969471201902620) (lf 1318945) (lf 1318945)) (node (lf 118210990497927) (lf 105012756414476) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927727) (lf 8707745983091911983112) (lf 7449927727) (lf 7449927727)) (lf 3260747)) (node (node (lf 1548459) (lf 963880277192015924) (lf 1548459) (lf 1548459)) (node (lf 131956429357200) (lf 1004403883382341674) (lf 131956429357200) (lf 131956429357200)) (node (lf 16577880247) (lf 7748398213060121411620) (lf 16577880247) (lf 16577880247)) (lf 3391869))) (node (node (node (lf 13356032135) (lf 13087752250) (lf 13356032135) (lf 13356032135)) (node (lf 101717107859607) (lf 131954818023496) (lf 101717107859607) (lf 101717107859607)) (node (lf 778319) (lf 1004418178912763974) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 7305739408983605051434) (lf 2023615) (lf 2023615))) (node (node (lf 5838659591) (lf 1134986279256293392) (lf 5838659591) (lf 5838659591)) (node (lf 516143) (lf 860285394489851912) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 738665111585325064) (lf 16577781959) (lf 16577781959)) (node (lf 3506473) (lf 7305793462074738245692) (lf 3506473) (lf 3506473))) (node (node (lf 417827) (lf 16912449564) (lf 417827) (lf 417827)) (node (lf 5973286981) (lf 860285396368900132) (lf 5973286981) (lf 5973286981)) (node (lf 16175194349) (lf 7231862344203410636812) (lf 16175194349) (lf 16175194349)) (lf 3227993)) (node (node (lf 1062952877562298508) (lf 1135030259721961524) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 2007261) (lf 1099000916034355242) (lf 2007261) (lf 2007261)) (node (lf 140754200477940) (lf 7748461263454904713252) (lf 140754200477940) (lf 140754200477940)) (lf 864780748316999696))) (node (node (node (lf 11476770955) (lf 13423370312) (lf 11476770955) (lf 11476770955)) (node (lf 4362543157) (lf 123159127523406) (lf 4362543157) (lf 4362543157)) (node (lf 876647) (lf 1062960569982378058) (lf 876647) (lf 876647)) (node (lf 17249050865) (lf 8117396152626348228658) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269787) (lf 131951059927056) (lf 1269787) (lf 1269787)) (node (lf 12953526433) (lf 122604674023432) (lf 12953526433) (lf 12953526433)) (node (lf 8255266891) (lf 7231889363602151653384) (lf 8255266891) (lf 8255266891)) (node (lf 3391797) (lf 8707854098070271393852) (lf 3391797) (lf 3391797))) (node (node (lf 127005875298439) (lf 102266258800686) (lf 127005875298439) (lf 127005875298439)) (node (lf 129207314800843) (lf 945846088077295652) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662515) (lf 7305739392490930634764) (lf 16443662515) (lf 16443662515)) (lf 3514795)) (node (node (lf 1974447) (lf 8855401025763917086774) (lf 1974447) (lf 1974447)) (node (lf 1108007568553951382) (lf 882810542673657912) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315739) (lf 8117450188125295378468) (lf 16846315739) (lf 16846315739)) (lf 1597468)))) (node (node (node (node (lf 155659) (lf 1335348) (lf 155659) (lf 155659)) (node (lf 133603213631667) (lf 9298167921729048674362) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439179) (lf 909830485197799484) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719037) (lf 6567806593440074252326) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 9731956875) (lf 16913031292) (lf 9731956875) (lf 9731956875)) (node (lf 138001260109995) (lf 9150593980134220103758) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876069) (lf 134148203995224) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 7231970454783723536440) (lf 3326217) (lf 3326217))) (node (node (lf 1319063) (lf 1080963973643681820) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 846753702135431180) (lf 1630279) (lf 1630279)) (node (lf 139104396091627) (lf 9002839845076273135624) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178821) (lf 1062970465587003480) (lf 3178821) (lf 3178821))) (node (node (lf 10994520702000933650442) (lf 963872580610506804) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16174932169) (lf 1004406082137194534) (lf 16174932169) (lf 16174932169)) (node (lf 16980549861) (lf 7305658340891777351716) (lf 16980549861) (lf 16980549861)) (lf 3178869))) (node (node (node (lf 2617319431) (lf 963870386754863158) (lf 2617319431) (lf 2617319431)) (node (lf 93091568025198314593337380) (lf 9150512907644345892928) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725987057693) (lf 107758515585092) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138689183988937637950) (lf 7305757421183091310630) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1187983) (lf 1080987066810892384) (lf 1187983) (lf 1187983)) (node (lf 68723839311925) (lf 107764958093380) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369543845) (lf 8117197971152999383048) (lf 15369543845) (lf 15369543845)) (node (lf 3522845) (lf 9002902921859335503928) (lf 3522845) (lf 3522845))) (node (node (lf 4362346513) (lf 963880277192015900) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489772093634) (lf 1004423672578670604) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175194319) (lf 9002902895471056437256) (lf 16175194319) (lf 16175194319)) (lf 3408207)) (node (node (lf 11476967565) (lf 13825065012) (lf 11476967565) (lf 11476967565)) (node (lf 12470512451469747699730) (lf 882798991828877354) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9150697582724241866934) (lf 6789203550022498926628) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3359103))) (node (node (node (lf 9740205138888510980100) (lf 1116999922454822970) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 135801968418983) (lf 8855401035659521736776) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827023) (lf 1004423676470984774) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 8117396148228301717546) (lf 2105473) (lf 2105473))) (node (node (lf 1761431) (lf 9664102416) (lf 1761431) (lf 1761431)) (node (lf 1564847) (lf 1004406080123928584) (lf 1564847) (lf 1564847)) (node (lf 8121098343) (lf 6272640657369000624136) (lf 8121098343) (lf 8121098343)) (node (lf 3309867) (lf 8707746011679214305340) (lf 3309867) (lf 3309867))) (node (node (lf 1466531) (lf 1080983764853276700) (lf 1466531) (lf 1466531)) (node (lf 13490512069) (lf 1004403882979688484) (lf 13490512069) (lf 13490512069)) (node (lf 2105585) (lf 738667310608580620) (lf 2105585) (lf 2105585)) (lf 3490139)) (node (node (lf 61026049810447) (lf 9297996782744185028662) (lf 61026049810447) (lf 61026049810447)) (node (lf 48934106587207) (lf 882803389875388466) (lf 48934106587207) (lf 48934106587207)) (node (lf 140754200477880) (lf 9002839860469435924516) (lf 140754200477880) (lf 140754200477880)) (lf 963877532305375248))) (node (node (node (lf 11476885643) (lf 1008916280780783688) (lf 11476885643) (lf 11476885643)) (node (lf 12953526455) (lf 119861129461846) (lf 12953526455) (lf 12953526455)) (node (lf 942147) (lf 115461539430482) (lf 942147) (lf 942147)) (node (lf 17249018081) (lf 846774592386596914) (lf 17249018081) (lf 17249018081))) (node (node (lf 6107389979) (lf 9150666003643397701648) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 1062924286098661384) (lf 565315) (lf 565315)) (node (lf 15906726091) (lf 6789203534629336137736) (lf 15906726091) (lf 15906726091)) (node (lf 3424567) (lf 7748524331441874059332) (lf 3424567) (lf 3424567))) (node (node (lf 1035927981061849222) (lf 7600959373956556062766) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1053962173398212802) (lf 122606553071652) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846315699) (lf 7305757406889440149516) (lf 16846315699) (lf 16846315699)) (lf 3228003)) (node (node (lf 1974465) (lf 7379562422871689527354) (lf 1974465) (lf 1974465)) (node (lf 66526963769431) (lf 1004413779926663224) (lf 66526963769431) (lf 66526963769431)) (node (lf 9298289549712696230074) (lf 7748524313849688014884) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 123156241842204)))) (node (node (node (node (lf 1597575) (lf 117660831105076) (lf 1597575) (lf 1597575)) (node (lf 133053390676130) (lf 8043681241621995257920) (lf 133053390676130) (lf 133053390676130)) (node (lf 120410684874907) (lf 122608163684412) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664527037) (lf 6936777503711955402790) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11745222791) (lf 981902379597906006) (lf 11745222791) (lf 11745222791)) (node (lf 9224227824150620029098) (lf 9150593984532266614870) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 827429) (lf 1099000919389798492) (lf 827429) (lf 827429)) (node (lf 3326221) (lf 8117414170323392626744) (lf 3326221) (lf 3326221))) (node (node (lf 1269911) (lf 981886979388424220) (lf 1269911) (lf 1269911)) (node (lf 98530627489893313900199942) (lf 1004410478438940684) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175177957) (lf 7748479262460251439112) (lf 16175177957) (lf 16175177957)) (lf 3293509)) (node (node (lf 12550791339) (lf 12885426228) (lf 12550791339) (lf 12550791339)) (node (lf 16175079625) (lf 1004413778718703654) (lf 16175079625) (lf 16175079625)) (node (lf 8121147447) (lf 8117315080136474017828) (lf 8121147447) (lf 8121147447)) (lf 3342709))) (node (node (node (lf 9597689991) (lf 1008906383028650038) (lf 9597689991) (lf 9597689991)) (node (lf 1499191) (lf 9150593972437638709312) (lf 1499191) (lf 1499191)) (node (lf 139103322218715) (lf 1062957277017636932) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105567) (lf 8707745999584586399782) (lf 2105567) (lf 2105567))) (node (node (lf 1319057) (lf 1135039060579942512) (lf 1319057) (lf 1319057)) (node (lf 139101174472891) (lf 1004379691844468744) (lf 139101174472891) (lf 139101174472891)) (node (lf 974951) (lf 6272631650169745866760) (lf 974951) (lf 974951)) (node (lf 3490079) (lf 945857082723811384) (lf 3490079) (lf 3490079))) (node (node (lf 1581217) (lf 1117002666804314140) (lf 1581217) (lf 1581217)) (node (lf 8486466157489704943750) (lf 1098983321835044876) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911055) (lf 990866690986934280) (lf 16040911055) (lf 16040911055)) (lf 3162451)) (node (node (lf 1548453) (lf 16107044916) (lf 1548453) (lf 1548453)) (node (lf 16309248211) (lf 1004413778987139114) (lf 16309248211) (lf 16309248211)) (node (lf 70926621122649) (lf 7748434241857140441124) (lf 70926621122649) (lf 70926621122649)) (lf 3539327))) (node (node (node (lf 109960827576454) (lf 927847087293972544) (lf 109960827576454) (lf 109960827576454)) (node (lf 9076653869361651826838) (lf 9298140907827865796680) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12986944728738600517664) (lf 1099000917913403462) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8658067521) (lf 9002902914162754109482) (lf 8658067521) (lf 8658067521))) (node (node (lf 1237129) (lf 1134986279256490000) (lf 1237129) (lf 1237129)) (node (lf 11806208975238779568160) (lf 891817738707189768) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 925769) (lf 7231871349203642138632) (lf 925769) (lf 925769)) (node (lf 3440943) (lf 9002902924058358759484) (lf 3440943) (lf 3440943))) (node (node (lf 10773348927598900822020) (lf 1135043453861691420) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 110514207752328) (lf 882810541331480612) (lf 110514207752328) (lf 110514207752328)) (node (lf 7852679219) (lf 6789149493632830849036) (lf 7852679219) (lf 7852679219)) (lf 3293533)) (node (node (lf 91277957943849737030778894) (lf 9298023804341949300790) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48934106488855) (lf 1004413779524010034) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389615707) (lf 7748479277853414228004) (lf 8389615707) (lf 8389615707)) (lf 10939170844))) (node (node (node (lf 1155085) (lf 13825761358) (lf 1155085) (lf 1155085)) (node (lf 136352328261814) (lf 138552827412566) (lf 136352328261814) (lf 136352328261814)) (node (lf 1925349) (lf 1004423677276291154) (lf 1925349) (lf 1925349)) (node (lf 17248821441) (lf 7748515314347014651954) (lf 17248821441) (lf 17248821441))) (node (node (lf 119859250946186) (lf 100059182432284) (lf 119859250946186) (lf 119859250946186)) (node (lf 1614019) (lf 1099000913752653832) (lf 1614019) (lf 1614019)) (node (lf 16846250187) (lf 7748434226463977652232) (lf 16846250187) (lf 16846250187)) (node (lf 3359035) (lf 9002956971651933814852) (lf 3359035) (lf 3359035))) (node (node (lf 319525) (lf 136351119769646) (lf 319525) (lf 319525)) (node (lf 8634058124478159274122) (lf 1062954526426628132) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727329415221) (lf 7748515293456293724172) (lf 68727329415221) (lf 68727329415221)) (lf 3178857)) (node (node (lf 32439284441139) (lf 8855301948771138011194) (lf 32439284441139) (lf 32439284441139)) (node (lf 1549291054346977352) (lf 1004423675531460664) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 68727329366109) (lf 7748542328248197529636) (lf 68727329366109) (lf 68727329366109)) (lf 138549404860444)))) (node (node (node (node (lf 872488965) (lf 131952334995508) (lf 872488965) (lf 872488965)) (node (lf 33538661834789) (lf 9298059838636526469184) (lf 33538661834789) (lf 33538661834789)) (node (lf 8191345281055680184474) (lf 1099000917242314812) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345131196) (lf 7305739406784581795878) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1187857) (lf 1117010363385823267) (lf 1187857) (lf 1187857)) (node (lf 1548349) (lf 9298239996915272777818) (lf 1548349) (lf 1548349)) (node (lf 7852564549) (lf 6124949611188743929864) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 7453367412465659838520) (lf 3490065) (lf 3490065))) (node (node (lf 1237135) (lf 1135009369000722460) (lf 1237135) (lf 1237135)) (node (lf 118211393167559) (lf 909804096918732812) (lf 118211393167559) (lf 118211393167559)) (node (lf 1957999) (lf 9002857859474782650376) (lf 1957999) (lf 1957999)) (lf 3260743)) (node (node (lf 15771984011) (lf 1008911876090232884) (lf 15771984011) (lf 15771984011)) (node (lf 123159128375440) (lf 1062972118746890278) (lf 123159128375440) (lf 123159128375440)) (node (lf 16712130791) (lf 6936741473815424745508) (lf 16712130791) (lf 16712130791)) (lf 3539321))) (node (node (node (lf 11208351879) (lf 1135007172595253302) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407757334) (lf 113263120072776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826911) (lf 1098986069003329604) (lf 1826911) (lf 1826911)) (node (lf 2056415) (lf 6789203553321033809962) (lf 2056415) (lf 2056415))) (node (node (lf 5570256915) (lf 864770297587531792) (lf 5570256915) (lf 5570256915)) (node (lf 1564735) (lf 860278797419986952) (lf 1564735) (lf 1564735)) (node (lf 7986798663) (lf 7231862342004387381256) (lf 7986798663) (lf 7986798663)) (node (lf 3260709) (lf 1098979471933505592) (lf 3260709) (lf 3260709))) (node (node (lf 1335331) (lf 14630469660) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 747687704472633380) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974385) (lf 9003074032256896827400) (lf 1974385) (lf 1974385)) (lf 3342675)) (node (node (lf 1941693) (lf 1008923970718318644) (lf 1941693) (lf 1941693)) (node (lf 1810643) (lf 1004423674591936554) (lf 1810643) (lf 1810643)) (node (lf 8120901689) (lf 6936804524210208047140) (lf 8120901689) (lf 8120901689)) (lf 89619861766160))) (node (node (node (lf 5033271307) (lf 1080969474624847936) (lf 5033271307) (lf 5033271307)) (node (lf 3825655861) (lf 9150666034429723279432) (lf 3825655861) (lf 3825655861)) (node (lf 17248821469) (lf 111057050468426) (lf 17248821469) (lf 17248821469)) (node (lf 8657969249) (lf 7231952437086679138354) (lf 8657969249) (lf 8657969249))) (node (node (lf 1515681) (lf 109960827043856) (lf 1515681) (lf 1515681)) (node (lf 11806492703664705568800) (lf 1004413776705437704) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449976939) (lf 8707610875103090622472) (lf 7449976939) (lf 7449976939)) (node (lf 3162419) (lf 9002956967253887303740) (lf 3162419) (lf 3162419))) (node (node (lf 56628003266567) (lf 927837185984856110) (lf 56628003266567) (lf 56628003266567)) (node (lf 12175256455500754599946) (lf 1004411579561197604) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8255332403) (lf 7305712370893166362636) (lf 8255332403) (lf 8255332403)) (lf 3408225)) (node (node (lf 16040452239) (lf 113261912113206) (lf 16040452239) (lf 16040452239)) (node (lf 103367511432038939215052822) (lf 1062972119552196658) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599027) (lf 9002857874867945439268) (lf 16980599027) (lf 16980599027)) (lf 102265520603164))) (node (node (node (lf 1206980094170578948) (lf 14631329882) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 67623924949035) (lf 138553095848026) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925351) (lf 1099000918718709842) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 7748524321546269409330) (lf 3219847) (lf 3219847))) (node (node (lf 10478020867438799962124) (lf 426012) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1613893) (lf 1004393985764278284) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 6936804508817045258248) (lf 1941613) (lf 1941613)) (node (lf 3350935) (lf 9003074065242245660740) (lf 3350935) (lf 3350935))) (node (node (lf 3825508361) (lf 9150666020136072118318) (lf 3825508361) (lf 3825508361)) (node (lf 12322920488879339945998) (lf 1098968476817285156) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724936101522781798452) (lf 9002956940865608237068) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3260781)) (node (node (lf 32439284424723) (lf 9298059835337991585850) (lf 32439284424723) (lf 32439284424723)) (node (lf 1794139) (lf 1098979471933562936) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 8117513238520078680100) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 13087653934))))))
set_option maxRecDepth 524288 in
private def p27163 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d927aec2c504c63d6e09982de82130b140ae852303aa042411f4f35819a04dc13780e481df177407782809e4f14ac326472388960b2c2f6864c8d93162c31046838ae2085233ec4731f3e142a238c4c1006a0c6a180c3011a1211c436483011a121a0c33e8eb305e612a475e84af1d4613841a5848f1f1917462f2864c8b9b174431985cc8d9312a475e8f351ec23afa341c02300423e0c751467d8d9211ec23b867d05e23ab41c183728cfb0c04684867d0d063a8a38dcf870d7919f636483011a120d2c391870f0cfa1c6c23d84771ef20dca391c48f060d1b261808d09091e01a46b5801f0e463a8c177834b060e0c0468486c91d7a12a423846c98e1e19f43b5871b0d920c0468487231d460d2c17780731c9a051402c8f351d7e138c7ad8e651ef23dca391c3011a121a0e257847183063722237c5f70a150c0679a8ebf1ec61a0c2ab8e6506023a8c25784a71b923af42378eb300d235ac0128f770d7619f43648f9b1efd11be7b183011e4e3a8a180c68308de3d8c2478f6f06021c3c33e86c90e4635ac0338e4d1e6a3afc34185571cca11c42358f6300b23d6e23e84791eb91c8e17f8f351d7e1a0c2ab8e6508e211bc23584691ec60164247847d08f23dbc391877d09621c3c33e86c91eb639347aec19504f2085a7adc0271f1d1a0e3418ebd0e47123c7b184a71d463dbc3be84a91b92004c3918eb31eb63d747264f5b8e1e19f436484a91b92050402c801308fa11d4274817703263e64712472397e62fd4038806d1ea91a0e7b18059091e3e746e484af1d460bbc7b7877d0e1e1c4c33e86830ed61c8c3498eb300e601a47268d6b028a138c013807d08e6027c25c8f5b06a63ab23bec2ef06011c8e2708f631f3a37242578ea305de01640098f351d7e123c391876b06c20de47d18ead09720cf4239877d1ee23a547d2c5f90a153e8e23d847506a60cca7b8c145028e39347b88e648efb0bbc247877d0d061c4c1804f9d89fe3d8c79a815109623c9c7ce4fa188e63e7e3bd87a10ed53e7679a8f631d7e123c75980691ad600940bb8e251f361b2433e86bb1eee3e5c1118e649f373d8c75980731c9a138c0a08059002611f423a81931f3307240b64f97828200940ab4f7b89c2141a7b1cf631ef53e560a08f938456055a7c8c2ef06113e1627185069f0317e42844f639ec600ec71281771b9212bc7518027037235aa7b1cf631c9a00ec7128f851d463e046e4803d1d5a0cf425c82f10056123c182870f0cfa1c6c18c837909523af40a18f351d7e11ec23b8f8f09c20dcc7594f8f891e0c14387867d0ed612a475e84731f1a155c2fc8e651ee23a527b1c03b1c4a3e147518f811b9212a475e803d1d5a0cf41788f351d7e123c2718f629f1b0c147c5c50b1f131c4c7c3c7990ef93e1625781771b913e0e2578dc89f0300ec7bfc1771c493df611585f90afd3cd679a84ad1b9205dc0c18e251a1200ec7bd4f659eca1b227bdc47d08f600727aec47d08ea05dc7ae4f35895a37242558ea300520bbc2478f35060a3dbe19c8f6e9e6b12b46e484a51d7a0164009814108fa11d4387867d0d9205dc712816d03b2072479a8e4c9ef30de41c18ead097200c418c46858d0a1e4c2bf4f778282123c23e847b08f211d45f98bf502ae060c0bb822b1a12389410b82151d2a00ec126816d050a007404980dd02493dd60ca86c90cfa1c3c1844f7383ea051c247847d08f611d45f9855708e612e425d8ead1c4a011c19b816f0b5a035412a4f7188fa11e414182169edf004c1a58f6d9a123dae05a80569ed3135c2834f678e463d963d0870e9eb712bc75184750036004c7b2833d1d5a0ccc1c184af1d460bbc0a28eb31eb60c227b2c4a91d7a138c2578ea305de12b475f8f63860a1c4c341877d0a163d862fc8f5f836e3a527aece2503b205b27adc4750e1e19f439186c900b2006400984e903260d840e483791eb637240b680571c4a05d46844f5b8e261a0c3be84a91d7a141c7acc53f07413c9e02c84a71d7a138417984ab1d7e123c1e283c11d763adc2fb84011e8e3c9c1b14f578e461e8435d4f5581ba035c0924f538ade17b410b4f518b5a03541f34f4f8112142c28386530bfe02a43d387a90d353d36085874d0f521aca7a2c5e30841143617d8f448a13143423285089e97037c7a4c0d902493d1e270850a9e8b13ec03983729e8717ac14b4627889e14ec1c546258c4a18c43134f4180d2020272ec14f1cb91c863ad87209e7f1ec43c34f3d8f421c8a79dc67d0e35369627184e11b493ce63d086c89e5b138c7964f37800e000c79ac4e303251cf6342873c9e6700240008f3189720c623bcc4af0e5119fe33f87788dc71a14371471d8cfe1c72797c7250f321cea796c77b0a153cae34386ce9e53142c793c7230f421dea394c14902b11a1e34387288dc31b84365c7990d953c960558f238ec61a763c4869c9e43034c00e40d181a2007278fc0cb00393c7604380a89e2f011c0b742dd85820b724eac26704d6097c4ea4e5d8ace08526d8cec30456372a696c33d06960d1c6964d739e2e36c472e4d5d9aba35141118d729b6336c46ef821b1ce53c6e31c863103360a6a78bcf17044e08641128dbc9b6308741148db09e33100443f4e5d9cba3c5e78b8221045636ba78bcdcf043e39aa72ecdbf1cba088c74d430385de0c0a78ac13305b5) (q (ReplayFast.packedGroup 6 0x3f9679180a89f5f3ebc16d4fd785ba3ebe384876508b53ea638b86b49f2b1b4435b4f8d806e00e40924f259e4a1b827bec10b0ee11a8605385450d421e327b1c49f202d3d7618f83e89e6302240544f278ae2085a78ec2fb1fd93c560a28fe68f6f0bbc7c6416d829605b23dac14b1fc9064611081908f67052c80947b189423df2237c49908dd1ebe1608f628f53112480147a788963ff23d1c5e11e4d1e861638fd68f3b0b047d7430985de0c22182c2ef06091e662748fa88f270bc4798478989423e523b3c6631eb91d6e2cf85c68d9319943644207828e081a16fc2c105bd06560a28194832705140c9436585e60d923a7c12f1e39116e220845a862b0bc418a431b85e20c6a11fc2c5047d075616381d483a30b1c0e8436185e60d820ebc2c703ad063e0a2818e82af05040ab420d828e0832105c147041508260a382088e1b0b0478a42db85820b6a16cc2c105b10b5e16082d6875f0bd41d7431785e20c5a18cc2f106310c76178831c875b0bd41d6440b8886102a1bfc44706fd1a8e38686a28e171c3438546f58e1a1bd236ec70d0db91a8638686a082171d9c08546ad8ece1ab2399c7670e651bfe3b3874e8d3f1d9c34f40118dfe0042361c6ff0d851a5e37f86968d1f1bfc34747578eb61d5a34ac75b0d291cc63c487308db31e2436c46e98f3a1ba23a0c79d0e81030e3d480c28f0b1ea43d3474d8f521d3237cc7a90df11b9e3d486e68edf1ec43b746898f621a223a5c7b10e951cb63d8872c8def1ec437b46eb8f621baa3bac7850f251d563c287548e931e143a447538f321d4a392c7990e491a4e3cc86928e8b1e8c3a246b98f421ae233dc7a10cf51cde3d087368c5f1ecc31747738f6e18ba3b8c7b50c5d1dbe3d7862e88e71dc4239476d8ede11ca3b5c76d08e51ae63b584728d6f1dd423946b58ee611ca085c6b702151ac635a810a8d471ae408546898d62042a061c6a30185004634480108d031a04008467b8cf60042353c12d0882116c3af87a90d4e3ffa7c9c14109323e4a140c2c305011036221840c87bf11141ef4381888e0e021afc2f306bd0d8e179836286bb0bcc1ae43b185ea0ec222cc44108b1115e2208456a023112c8085005826640127fcc2cb1ff13d162258f449fb70b247ed4fe988923fa27f1c14b1fc53f062268fc09f3f132c7cf46e182621b827adc6631eb53ef62748fbc9f3b0bec7ce43b98ae20ee27b8c2fb1ee1408624e8f969ea7053c7a940ef858603ba238c2f108e13dbe2258f6e9e870b2c7a141e1859e07821c5c44f07150c3617b830c883b112c20e437785f60dda1b8c2fb06e10dbe17d836e84a70b341294257859a095a12cc2cd04b10a76165829c852f0b2c14b429585960a520b7c14b02dd05ae0a5816a82e3052c0b84211829e084210ac14f0429407e17e83b882d3052c0b4433585f20cd21f5c44d07d50fa622683e887cf11341f34251859a094212ac2cd04a9084e0a78212842f053c10b41a3829a068a19bc2f9066d0cce17c8332865f0be4197433185f20cc21b9c2fb06e50dd617d837487c711341f143e5889a0f92175c2c905d5118e2248462884b112c21244218896108220fc44b083d108e2258422a01b0be4806500784e6401a80ec4ad0e513d462268f508d07053c3414fa389963e8a359c6b3021505b623a900f02d9406e24085908d8b1e7436246ef8f3a1bba80cd0150af905660b5847502b1405e2be8307202b1c5c3ca5013807e402c7bc451582720392287c50f0a2a1232808c0f31e89403e01d804706ad403602384cb066d402e04b809300390c1e1778306a013120c00b8f78a00f0b342d180cd04a94016220866308b1400e21d84629e3703c478d4fef819e3fba800c12b05463ffe07581009ffb03cc04781249ff704b43b481010d5f1c343574ff98bca0a5a22ec44108b914ae296852b09193fde16680cd04a13fd63b0879b8f3a1e6a7f9c6330c7618727f8c6670a32187a7f7c44d0b520c941f44fed86ae0e0c19b4feb889204e4334846285330b2c14c4fe98272118a7f3c4e300ba11cc0c987750da31bfc3684fe59fc23f8e01d816e9fc31324262864c9fbf28ac4a282a3140d3f7627181450cf93c9e3338f269fb719ac1754fd9826a03927ebc08703a90a6e165829a9fab0b2c2f2829a9fa719442bc85fe9fa33f1c7e54fcf8a7214d42464fcd879e0fea7e5c14500ba06527e4c357070e0cda778c34b068a3bc27e3cf390d213f1631d86310b9d3f0e32985fe9f83033c1f34fbf804e0c227dec14500c20652184c49b06113dd624d84e305de051402e80271ee91c5e3ad87169f77043408b80e49f7312b42c84fb7894a185c2c84fb588fe12042f74f1789963c5a7d9c2c90cee04f41754fb18cd6188a0e9c523058e021c0e94faf8cae0b6a370c4410cbe116a0c8c1450aae09ec10486e103213e9624c8fa49f5b1274271814500ba3e5c0c98f390d753eae17c844f089a0cda7d4c06103251b7e3d086de847b0b1411e4f5b85823d6a182c02306093e9e17c804101360cda7d1c14b008e07740b64f9f84823c5a7cec06906e13e6e38086d38f621b4a7ccc7a90d4d3e3e06780e49e7f3cfc3964f838bc2177c2464f79829605b278bc14b1e2d3dde16481bf05d53dce291815d03a93dc603483749edf179c1db84209ec711040998f5b08b63d8638487658ece) (ReplayFast.packedGroup 6 0xb2c16682128407080c56b89cb158e2d745ab4ac796fa2e344dc85b916d5272e1018ad703062ff489e89cb158e2ff416582cd059e0cf47b4816902d64404009847f03460d5c561827b1315272e0c189ca987b121c2c84ad785960b24881914116ae2f3456b821f187a44fc6015141a206450c5a3914516962b6c8a18b5d96d62ff45ae9101157200c4011833d0972450438783c31e762d941e7831aa28b0b2c164821d04322df489f8b50a2872b1c10f8f68a2832ff418383491de13da68808f68a27f185c15e4f69830606fc5664ac7a206060c8808ac695b70b341648b3c95af2d5c1118bcc95a30b2c16682cf15ad080e16582cd059e080c5688ad7842612040b54ad1859a0b3c5a381690076060c563476d80ce068a102c05d00f9080e10182050eda272e8808ad08edb1db48808aec8edb1db40148bfd2202272c56b8f3b067a1c3c18349cb97fa0b34167816902d64404015801308fe2b5c56d8373067a0de43c9476d80520bbc8a0814709c244fc4e586b50eda1c5c7c38f69060d45065fe82cd059e12cc25c817100762b5a89fc02917fa055c3608717060e0cf489ed10115ad272e16582cd03fa07e44e542058406440455c420397fa0b2c16682cf030605a40b58b5716ba2ddc015801308fe12cc011834b03462d0c1018b6106e60de43c98f3b0e1e0c12101c4e305de051c16582cd00c20c1c38786b90cf6081410189caa2770b2c167913989f601cc0d1513789c61ae289ac4e906c1441655f9101220944ce18d9131875e44be39e871ea20b191c090863902260b3416480e5079244127acc379013e3d625fec2cd059e132c023817097e72fcc2df85bb19192fce5f985b917f93dc62778f70a1a7017c869807ea25b004c040512b9f222e1438c5129a1260402893c3830a1942468488156862b12e418a512580c213a41b1512380be01fa890c4ef0a39447e1518992a23b420c03f511b80ba01fa88cc27b222f138c7e548f986920c1a152c8fb11f20a9448451158b7226e2889c34509724446018831aa21f18e432385cea1bf00a486f510d8ac203041d7510b8b9626e2884c7750d7d2e262f882bc967b2e3413b4abf9712038459e8abea20f12842ab87978afa1e5c5c2c6c302ad2cf65c2818316792e265c48b8503022cf25d0c3c708c52e1680e8b8517420b341648b8d137209dc2dd8b88971b18e432385c6970b440c5c282cb059a0b248838b3d0436088c10f8b8917422e3413b858b0579441e8818b850c720b3432382c9203a2e8410e8b89220b171c13b510385960b341085101859a0b3c87fc03b02d143f6157879ca1f70b0c2ec876ea1f343e44ca82a5131543e615482af13dd43de15280c90b3607dc12e823d0f3a1bac38050538cc204bc82950f58e161dca2b5c56f0ad541fe278851ca0df023483f4fed8852175c32a812d20de0acc7f650f381ea17b421050f18cca162c2e550b58caa42d2877c66f0b95023e0478091003940b681682dea1db03ac2ec8280a1d70ae47ea50e98b560962873c66321cd029e09880a6a1cf04c422e50e58b36032411f50e38dde1bea870c6c30d6d437e2518306a1bb14842a250db877a109286cc5b90b7e3b121f5c0d507d5435e2ca85c0a1ab0ecc1f150d3885a0d8a80ad0150af542be06490aea1a308446b946f98df21c0a815c1332055433e0cb829aa19b0ecc1f350cb894a1642864c12d20dd429e8538100a18f10bc4a250c58c763d4c12a50c38e621d8a860c15b03ea096285fc5a7042d42f60fb80eea17707dc14050b3819242ca85cc0d507d142de06783e8a16b11647f6cfed0bfd42ce22282c30b3607dc11e86f58dea1dca300c6550c0142c617e82fb083d42be2cd823ca15b1d7422d50ab8d461cd2854d0250151282e2ec85d71415429e35686fc8dab1be436a46a7885e1a9a852c0cf1eb9428e0fa8254a0f70e041bf84b920f60d8a850c3b31ea1427e34b8718a13b19fc388509b9fda116237fc6ff01da175c08583d30819409e3349026a133066c00e5097a05a3d6a84ac26f1f65424e3568708814f02240535091a0c20c1a847c125049a0782358c69d0d61423633b8462a1170c3c0258356a1130c3c1c050878c6618ec31150858a16420e34b8782a1031694326507f8a520dfa2b5c56b0c9941f6384876508b941ee34386b4a0f3009c03f45eb8bd60a6a83bc3b3084218ec1f35075827a41ce33487a88d43021c29186a0a0830ac482050718c860782837c42f0caa116a836c7630d3a1d7436980870a4641ae3d0817d015141a61589046a0cf1e14381506582663f5a831c3b31f81413e330904ea0c31b0c38c505f9e46117282ec6d30d3106660cc84fca0b7034412b5059811a0e02823c12b208d415e2f6842481d303a408043df8b3603241ef5055819a0952829c2dd205a029a828c523209f40c4826c78d0a89412e35787aca093161c30e5047885e3f5a822c0cd04ad410e01d8f788c03180422d50418cae0b7281fc52106fd40f602680a8a077132c19a50398112060c0545037893a40d6810871b0a1540ce07a85ed084540c6095902f8cc20b72816c69f0e1140ae33182dc9faf198c7eb502986220e023c6c70b0f19409e09d87a89f1b3e3402b478b88b61d943c550258e5a1a62811c52903a9404e39e8714a0070ad410b4ffd823e0392300c6011fdb1e143af4fe78dc2))) (q (q (ReplayFast.packedGroup 6 0x11e42bd857d0bee17ec3948b9d0282088c35c8bdf17ae2f2c27481b317492e7624a82ef16c62dec5a48b55028e1ae427481b316890006017844d0896325c2498001173a30d460c8c7705fa0ee45ee8c85203e155c1a385b908f2405c111872916e930660178b9d07520f2a5cecc970c6e19141e08c770b8e32142dc844d089e30641e78c4f201a464c5ce817d15d530662268a7480032aac0008005004e007c61a8aeb0782464c63b8c85189e15541e7834122652aae226844f097612e45ce900d189d260624b8f968e57100448b402f87920f0c64a90d30e562aac271802f07ba09e47e58f750d9e30b46138c350d0e4502017c4e3092201740a283c30792260460c8c5b184e2f5c2b080271f221c3c38c8737005d306660c8c2d08024504393873d122e2f4260cc0271f221c3c38c87131e7a1a5c89f4981986a2f747ba91a104f62dd40db8c188e570f241e18c9521a601740a2872b190a31dc6328c3505ea13a424a80271f221c3c38c8f390e6e46941ee8bdd018215841d780110d720f3c01584b31f56313a395c3c907863254869805d028a047431f86370c8a1cac62d8c61184e12540138f910e1e1c6439b898108d600bc5eb856707ba0a6c0e28fb716c6173c12d8177234500be1e18c5b05ea3184226844f01820ebc00883cf0056310c198900d172e00bc1a98ade93031cdc79c82f500ba05148d283dd17ae03042b083af00221ae41e7802b09663eac621472b89d22604616840122821cac39386d10e7a245c5e891a507b926062748495004e3e443878f391e7a45048d283dd17b2469c5b489810c2e060415e82e117e1469e0e28c1304f63ef28d2c2791f95434e31f844d023a113c5d88bb717722ef45df8495004e10047c8870f0e321c4c79e87370d2e3e1c8a0891721a611ac5d28bc1075a159c10b83cf05362ed40e2900d168a05dc5c14c9587860f2431b8449089a191422581ab155632546188c2d184e30d420084e114de29e48a083ef0e4e29f439e85cf04e6245c72e8bd0992b32548d081a516e946866328c7700be0bbc7df870f1e7a13841b1840722a21c4c7c387190d2e009c24885751302454c03f829f030604a47a74c9585de3efc3898f870e321a5c3878f3d004e124486981a516c6069c4c04aab8c6e11242268645089631a464a8c8b18f630ec2008495004e29bc53c8f9107de1c3c53e87370b9e09cc48b8e5d17bd260601284970e1e1c6479e87370d2e1b0c4c0818102ee060c8d2805f00fe468460c8c1308022aaa8d2cc11043e468a555c575122e2aac8d1cb9717de2f5c1208e5c9557245c02f835f00fe0d8c03e846b025202241d880bb017e2aac8d0c0fd17ef2bac0708bf6955710fc55582310dce1aca8cfc7190d2e01fa8ced11b213e0c228cdc46b06c54666270873b0e7a1c9438a836300060c228cbc03d1f55464e226844f232546564da88ff085626ca8c9c03d06a20cc28c8c3550619463e0db8622a31b1124225843ca3170f1c30f51898896113c8c3c07309f60dda1eec567042d0f6e1ee83db230b0df41bd8f7ca3071dd42bd5181889a112c8ba517f889a112c227832f066211fc0098376a2fb048c08a805501c945ee1fb91798e8a1c42346c6930d191a0603e86930d0145c633082d8a2df04cc33185d708520abc87e9067a0ce17fa55bd16f22e2407455b8b0aa2df2cac31b86451676171c2dc916ea2ef113422585510aaa407c592516f937245dc588822b22dd45de8b88b0b038a2ade57e818301c22ada8bac2fd077145ce2548728a2e306048b7c1bb15f945b658d900d15fd45ae225844f22d313bc1b75167889a113c19c834b067a2adc58d9165807a0cc2301c6550c05458e2f680f50535458627091458936451281dc0472075457e33685ce8ba3199c2e8514180be45028aec241042100361d7800d0635456e89783aca2b3178c20e515789de0dca8aac4fb06e93d66270915122a63d64283515380be01f28a8c05f22a10c6625c834500620c628a8c4e106c1453e120816ea29b179430f514784820852794c33b060d0fae2d683ea96fb11dc23a838306662dc6009837296cb017c2708f2906c12d86012802119491b7e0cd80f10529082e060821f04161b7c0ab4b47a0263e4257cc17702b12ace1a3830693e7038455949d78946260601481568dbf1b7c35d4917818215841d8479f8e161e7a278d10315f2451c5a88b470c8218e416682c9130208845be8917055209ec0fb82a11686275c27883c70c45245e5a8822116fa190416586390226046c16483c3078e2d942108b7108c64534506862316c227cc1568916a29b0b2c16482af05662442506ca0d141e10ac48f49818596451c5a89103168e2be40d48b4304f60b344c08159059e05744ac514b8eea1dfa8a4c79f0e160b7a7b8c65d05bd2d861ff86151ee22dc42008b60a28f06f457c51459f223e242834f938f6244247c951438b7615f23b6c0b3010113c616582cf09e21db2237c4e308dd450620083628e371c6c283513f9f0e434e7a384e121a544f616782c903e544ee259816a963b2c0489d8b1ca20b1b3c34a911aa12305ac23a87289ed317dc7a34abf84f62eb2101c4870345056655f815904052ff67b2830696bb3ce40ca415982960b341678158840744141018497092a2d5a56bc47f0a39080e55f910504052b1e01490909397) (ReplayFast.packedGroup 6 0x48c48181174e060c0708ac4805f45ac0004011a13a0c1a003d19f1f21000600083bf002202142488007005e0e942708409078a15f45c08b5b149a2dbc1a387b70bf2069c5aa457d8c8a18dc2e3808509c2001c24883bf089a113c0a0869b030615f40bb8ae315ee2b0456a8ae7201a16e41a38ad906ae0f3c528469b85e61aec36087171f2230b4620835b0aaa1ae22bec04b02820214270805f05e6001c2488427204206042028f9122c21c3c38c871309ae134479e86b90d2e3e1c3db915106c6454c03f85d70aee04a41598f4e88130f1c000440595aa03845f543a5874a2d8a1edc34b06090e961d2818315bd0e96070818117dd00be0008011010a12441df83c7080a0004008808509c2017c1df83c5074a10240038491084e10fc7c8870f0e321c4c79e86971f0e45441b1915300fe141c2858089025203b42a085430bae02a434c869b0e5a1d2c7cc8381081a040425c85f915620f6c01744098922309c1ad8c2d05e6407420443a5800200441e28085077e15f417983a5185a0f1c1ad8491081331042aa81b7034a301c2048bb0874b0004008808509c2017c02580070922109c224844f06960c143db870f0e321c4c79e86971f0e45441b1915300fe141c076809f0146028429f8541078e0e941ab830f07021cbc7cc81010bf205f44a4457d89220efc202cc5b080a0bd480e81b7034a31b46088bb70aaa10262fc8fdc800f009c00383c5184d001e0128027010a001c1e28b5a800f1384004800709220efc1e2835b185a407462085550cfa17e40db8c06810b0214013802518761de45bd408598d2017c1df8c7b010a2bc41e283c7081230ec64d8c8b0e321c5424a85550b721a5c3ba807f0afa15ec0c182b316f606dc60d408598d202143878409878a30ec24a8f90810b017c17983bf18f62604204803b173e050c33d80c117be0384091864504ae397410a808508f21ca45bd4981805610260708bfb077e31ec64585bf016a015c19c835506a630ec629849515661c543a48fcc818f314c8068b9e810b2fec31b8645193617242dd82291371004600083c5130202140088495173502160138b9a802300044c08ba30e320f1452a870f17361c543ba873703761a5c1e382ef077e109c21f8b4917022da45538b63028e03042b0891700be102400883af00fe01f404280c702521a245b786a50b720404110857c974726041e28f91173706ec5ad4981877e0f1c4c08181030630040708af69303009424b8a5517363e4438c86c3130208ac11181bf17952e6e24b814114aa0f146138c2d06b62f4417985610446260435d86b909d206ac5d84a55878a18fc08e9181078e06ec0d581bf053629340a08497004a295435d86c10e2e3e446138c41185a0d6c5d882f30aaa2e3e27486b894ab29540c08177180245745d14a55930206040bb822b04222f941208b8e949b11342278b5b17022da45b18b4505de125401385551f220514274870f0d721ac625d84b9038b2d048068b5e836704cc33182df1ec24012019d09f060d00be0138495067a0c1c3878f3d22a20df438c86971e76017c21f831b006200cc03f81290d6202a2000c02f000206cc31b86450b8e11240e28455950610ac4a241c5889629f20d9c001005e06cc22a83c113d629342dc8c7308022954225863f0c6e038449f8ae701fa10bc60b8a7f0c3a0714556c18316dd2956224844b14f12936224844b192231fc2008a79089a112c1f78a6e93d727ac2dd85b917e927ae64885bf1801115663689eb08aa16e463049eb8c6e19142e3445598c20f0462d845513d60d341a08adf2326310a4f5c4490896295452d842b126d1156226834f1886114e1e78a74880b113422784bb09722e5c8068c4286ff42ac1bf400d88d6119c00643ab87560c4c33d4403811204c41bdd05f01510d6e226844f097612e45c9900d184506ce000802f0c6e19142e381b3184e310461885b906f60d6c5c984031726048c2268645089622ac1e583b917a2096407089eb04722faa201c401185a2e9423c817708090d6e6208c310b72124c179844d0896113c8068c230972100c2008c2d05fa0ee45d28bd106b6154423c81470d721e3c2be8223080b1ca45ad440382461134322844b11560f2c1dc8ba50902038412a8fe286f7310461885b9155a191431b85c70892113421f844b089e2b541a6817d172640346118357149a296c52a8a5106fa0dec22a8453080a100c1eb83d51ef906ce0178001092a009c7c8870f0e321c4c79e86971f0e2f5c0d985bb0b7231845fa8b9b181a05dc5b74c0da2e63da46454b9b889a113c5cd900d151e3184013849501c22b9c0c18b6f03763d6464541b388d206ca5eec44d089e2e6c8068c4a97af2f5c25d84b912912f5e64881b30b7e30041e58ba508f21ca45c08b9d81c2060c57b4a8f81c20d5a234c49508d212ec25c89490796009c226844b089e0bf41dc8f910e2a1dd42bd857d0bee17ec547900d181a314c5ea81c504462d7a547cb9f171e2e1c0e2822316812526226844f1746403462b41b3804e1254177844d089606cc6368f910e1e3cf45ce83cb05fa0ee45f081470d7213842748c9b03562f1a1adc449089e0d6c547842b12912e96226844b203d2e76226844b08d615448a0901f18fd06ce01384951f221c3c38a877507961254177844d08960bf41dc901f0aa2)) (q (ReplayFast.packedGroup 6 0x430c1c04b2b808a0cc2592c04102492c8616b8f9b0f412c6e80e8ada962f047408d8b118ad6085a582c14b05f2132c7c14aff88561162528c3ef14a12bc615082a31209240615082a312012bae0fb823095bf14cc24647af8cc61eba56cc0890a420e02562c13d21192ade038841306e92ac6014912a955718d431e861c953f19942e34a55825a0402528c65b21ad2936226844b130310ac5374917889a24f2476c3cf221918ae206862b0d1122e617083b88eef1a2485643bd877a171a3b5c2e104ed11a60cb90ea80cf019c00681c5889a113c0e2406780ce060c44f43b9848209da1bbc03b00ad019e0da806713022d7a033d01d00cd06d61a9846880cf245c242848308fe12dc226844f1292124c1dc81b5201a464c01e846917260ce41778001001a1dac5a08377028200a400e8b97060e019c3878b8f17050ee6226844b0aaa155c45c83b911d906d60068b5f028225242498917090211fc25b877700021dac5d283771172310c17a86b909d213845da81b518a51dde3c78b950926245c2408a4d01c2450c3bb4a4d844608a447691470eed26060c08980922f465c48b8a0b801a2d7a48bca0b122e23b2506c029092e3e42505d197172a00ec091864503ea038412a816e930303843bb4917922e06043bb4917a32e245a476c44d089e23b248bcb950076453a25bc917097212ec00684b70306038444f4917897612e43bb800d030212da476cbd5201a2e1a45cc44d089e2e648068c46913f11342278ad9201a2b023bbc44d089e2fb48068b8a8ed71134227916c8d6305dc0c18ac0899f08ac88a44b7889a113c3584469889a113c8b244058002070455b43778896113c0348376801b06e400640c786820cf4618400d818e109c00086370892113432283bf164a2adc59a8491080a096c25b8b1b203a2cec8bb83c508d22c5c2e38b2b15fe459c2dc83cf0e52003454b8a5102da150c3d781e3146112de55b8b35089e11348068aff08d312441df8b2505ea0f141e38b171676459c8bb84690e1e1df2234c4bb028612442344405961610140bd8afe88d31ae41d284e1160a4624590440989c21ae2202cb0b077e2c94213863708921134322844f201a2c6c80e85c9167616ec20283c5162e2cac8b383cf14a22a5c1ab8185016a23b40988f24880b407459d91770b76113c226900d16362adc59a8491001b12e41df8b2505ea11341e28b171656459c1e784db113e1ddc79d8737001a1ae21d2c145092244da063c63f0c6e06ec8c781bb0002031c0dc8b2f166a17f40db8b10818f0004063435b842a0a72063c63f0892047422581b9034a06dc597829b160a2c44506827b161202160428216805f0e944aa4001800245ac063802f000246241ad8b45080a2dd42048b5b07822da45b7846907922e02234c4910b721554237914b0e5d10265b7857d1702009c271805d09220d1c3db83071eea1c3c38c82790e6e1a5c1ee807f169210b448b83c316d110168c48b4509c612441e28b5b004e2dbc1a388b886b7031c24880012312112c2278779080a0efc23484cf08122ec41ad8c2d028a138c17a876b1e2a1c740e4837106de004c23f8fab18460d041e784711ef22e4a204c001018e1de420284cf08d210248c483c7096e2f1a357c50109b512de2488027068e0c1c38a87750892112c2dc857b0be210f2204c0c70922009c0008779080a11a41a383070e263e1c38c86970e1e3ce417784cf084e18dc21f86450896051402e84e3078e102488b807d0f6e446c28386b90b8e0b0c13c8a0b01d60aac09485410a8612dc08086af0ee5133e234846b099e0d1c248802711731edc2f8918c88d30efc2348c730aaa0f1c64844cf877e30b42aa83c7188111a66189189177a0bbc248814509c63efc38786b9097612e45ee44058ef246242678469177a2ec40138bbf09220d1c18387150eea1014397901d178d1cbe2fb857a880b15445d28bb9203a155420244698ef246242348551174a1cbc80e84059922101464b4469899e1de4248863f0c6e191480e861d0b8e22e44c08469155522e6271814509220d6c61a8c410bee22e433e498185de138c0a289808e5f138c0a284910e5e0bbc2be8aab18ee15544c0cfa91f7d1cbe2718145092230b41ad872f1869133e3bc84ce8e5f0bd42fb85550cf9133e8c484cf0b722ef46188c850afb0bbc2378f891f7d133e8c484cf177a30c464880270afa0ce419e917f189515f627185b109221edc20485f10aa23ee2267c4cf203a325a267d189203a1012204c4e3028a124417783070e1e1c4c35c8f87099e141a202c49118822f1c013834709c61edc2fe81b7183d031e06384950926102461d40c7805e2dec06380270af9031e000802f16f6101406383070afb1de461d44098792326a063cb7b018e407464d40c78e1e102463d82f523122f040a28405018e112c22785550d7213741bb80130e1e1cdc79d872908ea3eac629800d079e322a204cba5010b11e4394402f805e021420440c7889a113c25d84b9018d10260c1818115e203845fd4405867245fc62983411915021604284e30002009424b84490896113c1b8836f002611fc23b8183030205dc204857d080a141c29f84d707460c1c04f869b8e321a5c102457d87920f148c88aeb08de2bda204c05d0ef63ce40c981c91ef22b040708b8a874b2a7c2158aa2810b) (ReplayFast.packedGroup 6 0x47562d483e8a3a715ac109479789421e5a67accf919ea0cec67951d18ada15a432651cf894e0c322b2c5650ac6193281ec12f2079408e0469022a39b14a40ae87a0a0a3198c82851cb9f321c0c16b51c98cc241460999050a38f167c2ce848c91af144c46b502d825e40b206ac5ad01a947161399044a38716842e3502da05a02a28a4c65b04d2452452851c186d20e2a8dfc6650c3946f62d08275216e2e0c8ddc353234d46e62c18a9ea36f16841f450b384ba42ca8dac32f123e46ce263864c93ff43e44ff51b18cde118a8d7c14b03c141c683882588083010419851ad825e0b724ffca1f054227fa8d5c52920de465c0ea51a98a421e32324c14f019a19228d3c03d00ad469627b836e980f18c431d85ca81ab03545a08f5117be301a8d1c13705763f6a8d0c63b233f162c54f51978e661b6a826c661209a0b6262dc4a70a392ace24a8ab29747126c5d143b58b4a0ed251ac659146912a62548c5a8f5304e43d450598a52416247cc02311f130662d68c1897bf132c5ef46ff88861bfa1bfc44706fd0eae17883aaa11f0b3c8474fbfa0963efa4eed19713ba28aa8cbc26304da27924eec26513a527464ee826504da27428c9cf7f1b9127764ee82631439463e0c0817b1b29463632d84588d371a6c183518982f606046cb51819c5605dc6e7517f88aa29f28bbce2702ee372a884c31f168116068848580a1a700ec869516d822e10828b5c7530e25459e038841701ed45860bb8e38a2570a8c5014cdd99ba060c895514f898a05aa7cac4e91f2a1e623c5c65f0f1615128a1c4e109c6392266fc18502f6337a8a0ccdb02ee331a880d101199605dc66f51018306440282fccff02fa386a29ec4c3070e14f27e4cfd71f911e36817878d20bd44d60309134a27f40448ab4cdd99ba05dc664513782ee327a899c17d1a8144ae0be8d969b2305f46c8510182fa3662830c9d720c2437a876d0ed19a632d40bd8cba99a7060466950ed830a060c0be8d88a1a713147bc4cd382ee334a67bc5550aae33da2bfc5570afd430e6c6817d197d333e0bb8ccea17315542bf50ada15a32f40bb8cd4a15b060c0be8d8aa157285450e50a79a1237240ba8e24a13f38940be8d08a13b136426b8a86a13705f40c18d84a10b138c02e908500f94236076842b14a941f633082dea0bf19842a25051a0fa3d6a7b0c1330cc611747b0902aa0970be417b83569917085414b4c7798ee322a324c21509163c7a2cbc117023e01d478f44f58c96192427a81a313ee01ac09241058b2e0414140479f887218722e0c79f0b814126087846292570a9c154892a92f70224043897a99370acc64d4a0f8566283a789cf1314594106275851ca02f04cc22e48d78a36123221bc4370c390c7601a831c918f0aec7d848bd918e0abc15888bc918f231c15688d6a00b00640404ffb8c7a18d482441d7811a075a7eecead067a3a8a4f7c2a713dd3ebe0cd807493ef01bc7d7499188562892493c991134227dc1538926946b196c32e8a34812302440244fd7868e0d346884fd3856628f27e4cecb069634627d7c4f50345247e261832e90eb11d47d746e7845a1b9c381486f85420ab4157891e90d721d44378fc907de21aa43ac87511653f261f9886e9f7f3f24261835690eb228c1f6887490df226c1f8886e942b0fcc1f78a149f7328dc7dbc3ed14613ebe23b853c9f5710b453c4f978b1e2aaa07fc12b055a34b484980fe9ee70ab415789569ed30ab4150891c93233da448382a313213da615682a112353d6615682af12a90196279837280c70194031812495330a141084a5f83ee42ba527ca4f15320fb452f4a4f87e60fbc5274f4f85fa0bdc1e54f29869632b2792c5bb1e213c560a6814f10b62fb44214c9b8bae10b40768c9a9e2710b45124ef182ba4392697c7330e1134b609582ad05b5349624084870a79326e080904b1fa50ed61da83e6992f052c0a78252992b2e2c15580eb214d2b7e29b8ade99171234642c2fd05f20f8a63dc14f05fa15c42464c77876a3f02636c3b51ea131a613390fc917f04b445f4c658bae03b42ff904b020108f6377823c98b712bc2568efe8dfb1a7c37e4c578cb61172629c0d504b1180e84d8602989f18d432185c6988f3fec22d4c43856e085a37ac2c50b361bd48724c3b821a108261ac6631f5d309e32f845c98371bbc11f4bdd9de22f722f9c5f30edd0c76260831c9833035412b479d82560ac43ce46a78caa1a9a608d09d0ef93036021816e980f3c9c12c4bf5950e0fbc5394bed81ea0a725efc0471ef12efe0218bbe97bb34b46924bd79a5e0cf46944bc7850a085a2e0c6510af217025e0cf8906112efe123816e97732ee45df8cbf067633025dfc343069237825dac13317692ef637790e49773331c6f2833f1be12ede3878f3b06352ed6331907d0e192e962dd8f128417158410547b789361eda590c12f16411cbe24c872e9567009c5594ba3804e3ca25cfc66120a105b6257816c8d4f0aa435347b5a2021ed25cdc49b0ef92bfe0968afe8ba30b2c2e84b99804e3e425cbc49b1e8d2e560988fd6971f0b1c7b94b6180522d825c5c2ab21d92e1e0959040970704e47c74b6385de3efa3ccc1450f311c36331870c87b712541ed4ab189462ac25afc05d168b138c0c948f9893e23e25a0c5ad2171165e2cb823c966b065c8b14b2f88b6)))) (q (q (ReplayFast.packedGroup 6 0x220c09488870cbe41b457f415f81c23aca030c0611b520d846dc8dd905f237c417e8dfd05f637e417b8de5209649246a7805f249a057c9258e031b920f1c06b83031c0e0f94387822703563cf43dc88171c0a45441d591daa49b1a5c38c8302a4970384825524980c206a46d44db985ee379401381a91a9d0d8603081a71b51018617c8df105fa37f417d8df905ee379424582ed028a018427492490d9e3ef413c82171b7209ec6ec924b01820c0c3878f3d0e6e19ec1b083132219492e17b8de5004e06f46a7524985ee379438b9247892a1df2825c2f705f22f7482552459e723ef25fecbfd16bd412e8258866a487148c29092418ffe46bc43c43058936141c7c48304a47f11ec394523d819a09cc28a523b857606c27a6c401224910361e8840c87b31dc41e883d91e9a103291cc24902dd44ce0c191328a8b13fc2a25237a20233742fe90aca46b078c42a4d839c1636ec10e8dca9ac335846c1523385f60bf48ac523185f20bf4917c0cf07c9486e33487a890ab005c00d8854a38b162c7a751af8a760be417d809b0715456e07085cc8c4f026c313514d845636e288fc2b1035d21be0d7886f223d444e30886090c9944161348bb4a1c709bc7fb4faf81e23eba869c12d0856311a275c4eb09da193285ec229044a3b92854c6310ae542062d190f0987b11dc61e50538c8618d42e74589892e12542488de88b07160c2c4848ca06b16ec7034b138ce22c4a646c2cf012601c409249f9856627e2643c66b229931b626385a1066d0c9617c832518da1232642ca2707de288a640c5b91b9d31be2d083e698bb065c0f04c57825a10ac22d4c538262315a60ac5ad18a52f6e882911697770aa40fb90bd21c642ba15fc2bf20192e268ad911296fb06940f04b6b8026015a1cfc39f03e20e72593c03b1ed5104627b841106e9264e20891a48187030c359491196fa0c32484c5550f2d0a960098f6a8417168c8e241fb854640c20d8c671243502f605e8af916d502f605e81b0835f0a94437892b122102f605e80b9078a0b2c166821117b606bc6468221053e190431c82c9190218842fd899313460a8c48441af817a0f2405c415f80be03f403f40bd817a321c0dd80bd190e06fc60a8b6b22062f6c10f8ab0817b02f48818bda817b02f457c9080817b06bc5dd8b2704162dac62e8c1500ba009c271849b05de056416582c9017a3ce488b8b5f02be2e2481a415f828607f40fd86b902be19ea05ec2cb05921dec05e4c5da232087c79c86bb2041082e59381af177606dc60a827b1ee906c60db8c14835f06c40138029164e06bc5b541b1834e305416782cb227231740d88c8d093606a4593820b034a2daa105c05f09c2087c81090350d821a5403f82ab0786082c63741b189360bbc16582cf190a2eec89c8c5d09c206c45938b630e1e05640a1910317b6155c25d86b8836306c40d78c1523fe2daa642cc8520a631ba642d0a9190a2c9a854c57d077e3202642cc85210306e45b55053990a2dac8818bdb0aae03048298b6303722c9a829c4e309360bbc0ac81430e1e3ce435c81b9164e01745af815f004e19ea642c2cb059a2ac4111821117b530de2269080820711e428e40ab8d4e26e2052c0a5020602aa601c08920a52f9e04490a915b12f362f28fb0820b0aa40824bad82ba021c29187a116af41740544b1384e22afe2d185ce90ab2154429801c955f195c32e8a8a90eb21d482049c98c86434c12b4965990a023c092496388ee1ca216ac48908fa1472169c14d235d0afe7a88f16847311fc1ba420996822f7c60c420784d20abc2bc8230839b12bc18640b981722be45ab40bd857a17c491540b9a2062f344b18aaf02b20b2c15f82cd05922c6c5f3823903722c4c0db81bb034a25946018c37175a272410c911905a60b540e681cb0d9a1b8c1038209017a02e42af855b1ef9258e58d896322062f344b2c1b7034a2afc601496397ce0b2c16682cf0592258c1318964962f03341668b16a45b033416685ad162f193412c8291162d48ae271850a97ef420c88d4b7597ee00345ba5229879e444a5fbc18103062fda301c6550c052bae25391208dcb3ce40c9410584c207dc2ec8579020a1b9457541058dd61bdc08250b5885e04b485a52278b1a1614246522581e60072911c4a50a3948862f3848d06ce108a90fc1ef0579487607a85ed0531486e13a813705d548663d6870b05b93d762d08f5ca42f1dec7c2521584ea07ca909d09305b5484608c8424a0af03d482b45e78bce17a4246520f876629e285cc4a10bf608ac85c520d893e2e628f7c49f23dd482e0ec8bdea41313b4277841ca40f479c8f6520587662992901c1bb03822bea900c02723c63d9c18351ff84562ac28fec0250f1147ee223844300c213a41b2475186ba1d448f551f98cda470a8fbc66f238547d679d8315189147ce1a891a6a3c7111c22191e2a3e30efc63851ef860e404c8f6c555088611141d651eb888611048f551e9888611142aa91e9061147ae2fb8430a3d3404c1d651e78e6e1d0a8f2c7490e3d0d76223844309c20d7218ac447088a0c5264cc1bb1931478e02f835e8ea33cf43a851e1821e0f928efc5a11f8147760dc8b3880a301447ec51db89c20d8a8ecc66f1fd146ae04691aa9f2b05147ca4c35826630d28ebc2cd0b4619328aac07322a935866a882231ac1) (q (ReplayFast.packedGroup 6 0x30c00b888b086a10ec40a8206818748c421382fb05fa057c061889b112e04b482b84391092325445240c382be005c17c82fd11060fb4061848301f205c41e78d4904560f1c6be41719a9a08ac1e38d7e81f30bdc17e80f9079e35348308d7681f30bdc17c8d7520c23522061c3ed05ee0be417d82fd02e2030c07c82ed20c23bd41e78eec85db0be417d82fd1bda0f3c6fb40f985f60bf407c83cf1bee08ac1e38f0681f30be417d8ded04560f1c78040c387da030c1e383cf05ee0be407c8de11de608ac31540f980be122c17c802706061c3c38c87151e7a1b0c3ba836308ca11ac07c87fb1bea2b1c1d582ad1d5e0854137885481f33d8c159857a81870fb417b82f905fa0f1c0618f031bde3bbc11590608187017c07c83ed025a111417e83d507ae030c32a82b305da009c83083031c021c3c7b18f3d23350bb602f82f705fa378c6148ef7004a17d43c487970d7611ac79e918506c9030e17b82fd0186378c77b822b004a12842c087888187017c22282ed05fa009c181870f0e2a3cf43ba836306be1194235846d06260df42bd867b18fa030a0b8c3ed025a109c17c82fd02e2017c260802706061c3c38a8f3d0e6e1dd41b191db08ca11ac27284e707a218042bd8edf1116162c44743d1825a111421383cf07a20ec460480bf02021a941e3876f1dae19542bd44c185ee0be417e8ec9079e3b1a241c2f905fa35bc1e78d7088b30ac41568822881b110c08586b30ee21d34206415f802e109c0af8882840f06c442a417185f20bec17e8ed3079e3b620afc0ed025a222c0d888550cc6204c1568c46802f48c400b40358b46172a00bc7e702be0f1c32480170906081c16892350dd605c4170848b042a0bdc17c82fd0de616f470a8e5f1ab639847318daf006a130419d8459079e2eda379c48b042a39ac3fd826110611bae245900304de0b4491a90091fed081e14f842710aa09a432e812b05b61c1438486e90d5a081c43786f307de1fc43e088ac8c93057c14f842705f60bf4324825b05c2215437582730fea1c3438486ad200221bc427905711551c36386879d1a5a22cc45d864f0f511bae170885504b60a7c21386eb0fd204ac8e586f385f60bf4800886f1092415c44b46eb90aa0a7c21382fb05fa1bac85787dd02560b5c38486ad200221bc413905710691bae42a829f084e1bcc37586ad0e021c343f8881d10de1fe432b82d88fe30a7c21386130f5210e43f888a910df04ac0768100903b21543e08897115a20d485786eb0e021e743f648198bae195c2ff47c185f60bf482b82bc8c93057c14f848b05f60bf43248215042e415c3e088a30b46225c3f480ed078e172c877864f21a6226a3e0c3c70916085c141827905ee0bec17e87c110320f3c7838d7f1c0239644058ef690330bdc17c82fb1e0235f47798df51cae202e02f8025094613a440e8f908f830bdc17c82fb0f82206425082291d56359c723880b1d3920765ae870e90330bdc17c82fb1bc237b46d188191a911f0617b82fb05fa0f3c3e082291bc637dc6a68da71033127c405cb99248a1c3a3e0c2f705f60bf47588dc71ad2392c750805f09d2065419d8f6521bd19260af82f905fa21f432483c70ff608a43e047fb85f20bf474283cf1d051f0673083cf1cc5192617c82fd1b6e0f3c6da462b804a24220afc3c7084e057c918881682bf0a7c245801b05f60bf443787d9042a085c32490571032057c1f883ed1372207413985a321dd057e3fd80ed088a0bdc17c82fd10162a3c5a380550f8204a40af81010d4a18ac34483d317163bba3fdc2c1058e48d43fd4b8b85f20bf48308dee8c571d2c22283cf07ae18aa5a3c0ed0a2a3cd440e88550cc6434a547c2f705f22a3a437c2fd10de2d1c5c583cf1abd2e2e17c8b8a9abf41846db4b8ba0c236d25a3c86f05f20bf41f8833b1b6a39fc6af8e830946155480c8b9890df0bdc17c82fd1cee0f3c73a46f98df22e2a40ac4270fce21fc447812b01da44a45c347b9823a193230cc02909462d1c39542538b46094a030d23f00c1185e79c92168c070cf476a445989462e621d5c22513ad0d860a0849d09c243840ab406180c20ce482580b52096005c02b415f81120eac40a91af0ff503a688f886e80c30184825848b06c20a7c40987e708b215d430188830c3203a4070888f05760ae430b8855042e057a30cc8830aea1f9c14f82fb05fa1864447843d216a415c2ec88468c071164245847b078e15767f591d90b211166409904b01c21ee20afc2f702be3a8c10d8e7882bf437c133871302be3af47c38b9681d304b417b82fb05fa10bc32a90b50c063be47868f0918ca11642ae919907621d7c7cc80e88f73122c17b82fb0f7208a410d8e891e163bf410b90df04f20a0c38792451cb51ee624582f705f636a4751821721be09e4141870f1e721ee26d4ce6504463afa3dcceb31f7a39321b0c06106c21ee257fcf5308391ee617b8ecb21be1c6436187131f0e122c23d87b91dca2bfc2c8888f078e1f9c770842f23b2220a57fc2fd1dba0bec76d82f71d9617c45cb8ee30c2a3b849198f188f730bdc76589d7209608a40708e9486c301841b088130456089482583c701c23afa1d5c087011a1f041c8881486c30d84409415fa0960bec0af43618fce0acc15382ad111e211c91a88550bca48cc3ff81ed1f622b1443f87cb0a32) (ReplayFast.packedGroup 6 0x53c0a680191ff2211407587e4818b1f6442980c520561c0433184410296074c0fc81cb029e385c0e7814d00323fe4163884504fe1dbc2c98545819a0962062c4410fb2053c0a58c15003207e41638853026640ac38287090f36042c062825104b2096c319863b0b46419421386210aea21ec528888883a71fa40f787e9029e053400c8ff903a6212c3f785450f0f0a9c40d4545829605343d58e1283a71fa40a7814d00323fe40fc81ed0faa21343e285230cbe074c36987870a8a1fd23eac1f9029e052c0a681b10fb21f543fd815d03ee383a3fdc83b0ff3135441c47f58fd21f060f68149029a1f023f4c7e910a51abe35780188fd31f2c3f482a30fe30a843eb47ed8446441a3f4c14d0292367c0a581771c251f9e15688068f97053c0a680191ff221123b6c5d30bae176478a462b907e1db431587da8edb1f6c412861907ae20ca244c1771a8900660a48019029a1db43e581f90392052423e8489029a07cc28e80b3038d1db62a6876d038d1f86013911a8f9707b43e547dd89aa26e23ecc14f0296438a3e5c1ef0f951ace00a86b28fab26e43e7c4d5103d1f2e0a4847d0912053428e87c1a00a071a3d6c4d511611eae0fc814f0296057487188368f5304dc7ed41f98ffa07940fc479da31e464a0bcc1791b291e360a7814b1fed1dc60f383a28e9b13544304731819e46da169c58b0b9907e60fc81e70ff907e60fc87fd05a60e8a386c08920591bfe71481771b991bee097907c8de7136426b88b48dd701342fa46a38292052c16ad133226e32720fdc12f235107e63fe81e50ffa07e40f382d3074107e63e490050dd61f940fc888d0ffa0b4c43b8521025202243dd814f0292052c0a681e30d46214c42281fb05461c243c6869f0e6612442688f31207e40e484d817d1f2a361c0fe880e83f31ff416988770a4214fc09480890f76053c0a4814b029a17c416a81e3038e214c14f904f170e140c38484d509a21a7c39988891e6240fc81c804b213605f47ca923d1b0e20ac0fc880e8dd70e5c44242d3813614ec16946b3872e015a357c149029a14640e381f12009185e30b8b5e8d533ba46ed82231ce11a8e0a7814d05723fe233dc1bf0c391926216886e8c571eb43858b868c3310b440c43d781ea0f5a300c53503c117d632e902c8b230f0c8ef43bd8cde0ef48ec42f785ee439a2c0c17d030636522aeca5d126610b452944e7828612ec35786b889cb167c26644c18cae419c16c448b8cc640b2241c2af128d11ee44688810fca214c236c42f0f5d11960d3829c88b333dc67e85611a69103615589a287b304b4095812911b50f5e0a7814d0bda0a721eac3b323bd0f462a681c687570cf41a28d108737127c18343638d3a0d8a1b2c66d0b8d0d8e38382d685fb1d3c82e87a085f718f431042f79e461d3a11ec5e505723fc2061c63b0c410186099914880370aac7ff401780c248c400d888306c6005c245847b05ee0bf422883ef018621ac3fa83cb1372164491988ab047a0a7c1568855026e19ac54782ea847b42347cc8703047a099c386423d8d521bbc42a8137246a200c245900901f220f4066826f04a2310c7ed40f984be3bc2061c017091611ec17b82fb05fa03e41e583650e5215d43ec87f9018608f491a88550faa402413a820b0fba085412f815d1c4e38547108e231c3a18646c4423d85f60bf40998c6904ce1c148b786e90fda08c482b81f50fc2401c0fb87dc81870a7c06140f9847a0a7c07c81b110aa0ab41b28822847b08f400b82fd05ee0f2c2ba837d06ca223a1bec42b025a19546324365802e471211ec365047a198c32a865f10aa162c0f788b686cb005c7a7423d8b160d8c00b82fb05fa21fc82b90b1083a0d941ee80e70ba610bc803882310a221040fb80c90b360a0412f823d0df50d962ba82fb05fa415c858841d07ba039c2e9900714aa1a9435686f70f5617fc4118851217621021b1c01705ee0bec17e87e9079615d440b801b113604b41b1858b114a10bc32a82b318ca225c82b884907ba325480381f710610d8e3f4801b113604b417e801705ee205c1e5848b08f6228c2c8865b2466225c076842b18ae311c156923510aa20040f687cf03de41b444e401b85fa005c17b83cb091611ec2ae4017802e006c3b6431384e6420217cc3c70b990bb67e683cf018215848f383ae840f0ff48bc8302802f48fc00b41718cae40b20afd057087903e614f82b1040d005e0af80f9002e220c1f783ed1116219c0b8858b05ee0be48ad835682e307d4803882d087a0bec17e9057108e07dc409415f82be10ec07c8171072e223c1cc87cb110e490c329843510fe175c1768445084e1f9c09480ed0dfe0f62176c089010e49020b8c0f9002e10ec0fa886707e2111421384350fce222c43f888f200e175c41682c50b360bb43e5839b072a221c43c92430ca60c443b7862f0d4a1cc40b842ed81920b142eb80ed02520bb443c91af07261ffc4438523010e194c20642ed8252032416280ed088a022418886a30d121cd43528171a0b21ffc91a82b110dd057e16082c7246a1ffa00bc0170fcd030e0d88855055e1f6200bc171018603e400b815f091610ec21a888f078e205440988550af23ecc3fd826f042905c60af8813056610ec447415f818603e41f7888281f348c443e40c381f2030c00b843b08b221540d8888a81f3))) (q (q (ReplayFast.packedGroup 6 0x1c0c377878521ca087413f888c843b164444a41f780120a7c15e87e30fae1fdc1eb87eb22de175c3f784c1084e476209dc10b046e030400482e104ee042c0608009037a06fc02a814f0292052c09d81f71b0e03840c18cd083ef16c40a4814b029a155c10e8d851a8236640708d95196a007c1298d97078a36347ba834903ee3d8a129c46f22961cba10ec14b0fda009401080e1193d04ee06080550292052c6cd80e103063382085c00901820b8412d81bf021609cc09d821d1052002414f87db02560b5c38486ad04a6199490d827d106e423441942538fb620a4004829f107e094c15e85f707ae21bc41942539052002414f82bd04f218aa10ec10b018209cc0a4814b01c20f1c66e858b23b21f6c23e883e82770304004814b037e052410e410b821620ec0fc80550182096c00482e110c2094c38086d32046224c0a5814f182a04ec0f88265072a1eb2132c39507221eaa129c009053e45c416b88b5025e07c43e9410b821604ea10ec0e1220104ee00480c105c2096c02a813b00120a7c0fc87c910a621dc2948b2084030f2430e413b8012030417081f9039207cc1c7800901820b8412d81f90f92021c09d410b83e2002406082e104b6015414f81f90de61354438885f0cba0b6438086d320460e4444840c18182052402a814b0216362410e82010f1a2012100c0c1029201540a5810b1b120874135878d1075042e0608009037a06fc02a814f029605343c5810b043a38547088d571c521acc1008009037e01540a580c10f16042c10e8e29093a06f46ab90210d7a3e1c4dc87cf029605343518e10843b097c13289b882171e34060883b021607bc3fc410b83f21f0c04380c1107620a413681830be903060a7814b04a60304348821d0302042a10ec1ed0439042e3e1810b043b20a41338804821707e404381490296053c02a8d87167e0b1c00481ef056a20e440288250fb6148c10e80eb02521e846cd86db0786042c8ef8d931b2a0f4c41746918182052c0a782530d222012351c53f1f091a4602a814b029e094c0608e15029236241118e2b0b160f1c3ed883f1c4e476423ec42f106d08061118e2b07922d8c70e40c1801206f40df8055029e05240a5814d018208046c48e151c22355c7148025040a1a4434a8f390d821a8a100c0c104be098c3df81ed1011030600481bf00aa053c00a81490296053404f847d0d9a1b8c6c28d871b32030402b835506a6463c6c682011b1d1b8e0c0847c8d9b00240de80550292052c0c08d4088fb027c00481bd037e01540a780150296053470a8e111aae38a4060805708fa3892359c70f0e323ce436186a3a22e07dc810447d86a60d5470f8e1d040312e41788ba30e1e3ce41d28201222d03060a5814921d901563cd805500121e7c170825b018207e40e481f30d6607e40a5820b072e1bd40e5813b8f92214c43286eb1111030602a879b0296053c06682590c660e6409d80090f3e0b840df878703f205740a4847d08c602d488086f50d460c3490d83bf057a09e47ba91170d9a1b8c0bb80c080ab00243cf82e100aa1ee40f8885f02961e6c105874c8f7300243cf82e100aa21740a5814f0f36305442c81f90f8e021c098820b10c2196c1f7845d02fa3f92242c0e7020101563cf81f900aa052c0a7879b182a096c105817d090a021c24585f511611216004829f0fa21f4c3e683ef1ec111ee7a282bc80ab07c40a5814f0f363054004879f05c2096c0df8015090a033410582590f5a1eac02a8391066e0d5c1e483c51fe611ea3d5c7ab10e621b41f788688f5b002414f8f610f5a22ba3d5c7ab07e60fb445047ab91620fc444c479f8f1a1e6e0fc815d10551e2e0a4814b016a43b23c3c1bd00111bd60a5814d0292083684d8ccf196d03060a781491bc636cc060856104191abe01383028d43009c6a8468182b205ec5a5462f8b42457a30cc1771c2116660bb8d568a4f046c3dc427f85621862074c2d101d109f62f1879e8477022481e41ff8306334a0e9c663202d01460658050839f16748dc418d869e24420c5c017039207e4805413f888a1bd2062c2a11255022e09786990d3a1b4c38387a10c520b7a00cc1b1137100260fc81c900121abc04581f28013006481380088117006483a8009829e053400c8ff90012031404586af0012053c0a680191ff221343f982a7103d022e09f87c1011504fe32f81f90a461eac04582d1001213fc3c5818b0fca03f4350408b811600243f1814f029a00647fc8843054e2022062c84b0f0e1fba045c14d003200240a78ff901161fc43ef408b829a0064004814f1ff20a8c3f34009818a20ac3e581d3003217c40fc814f029204fc0a5818d0f7a385c6c5820103ee022c2918527103e1464719849d0a1619f43c180091709022e0a7814b0f7a385c0fb81d304fe09f40fc81cf0f561104163808b03fe075411d879b03de202211dc6db0db2042c11d862e83ff07e4043818b90a607b43e4408b829e052c3de8e1703fe08040e9827f03f2062c0c681cf08820b1c331902b0f8a1c04043808b0ede16643408e33029605246c5849d003217c409f87bb0cf91a060a581491b1604fc0e08d59004a1eec34047c5a0563e6c0ea47bd82ba07e23d5c133026204b43f181ed0f791e6e32f881e839f031441b81f9029e053400c8ff91096052c0ae8e1703ee206a062c881018a) (ReplayFast.packedGroup 6 0x11d418640bf817e003455e800101de15fc8308ad481df02345ba80ef078a2b52077c2ff080902fe1a680bf001a00040468b75078e0f140778b80831f03b486940bf817e000488a411583b2071a077d061188102fe31b86450f56171a05dc3ef1371003e8308001835a06dc2248409022a1eac0468b75078a071437b80bb00022e045b48b5b157a127c01183070e1e1c6438a8f3b0e6e1a3c3a48471038500060468b75078a1bdc3d58001017e310456a8c2d00620f3c2aa80ef1f9a1d0c79c8f3b0e6e11c418d83af172612cc007824102d608440e481d904f2063c5d840ef835a00042d8817511722e4a05fc4a3005202345ba83c50dee0c1c38a87490e1e3cec0d6800103062b8c3768fcd048216c43b540bb881202345ba83c5038a1bdc1878449022a1eac077843f17c22d245548bd90eda2f4416d8555004200c447c870f0e321c5479d87370d1e1d2418d8317075e0eb40278fcd07ee12f425f8089017602fc09885b706fe101c7be41c5881207142258177113d112e0ba8066838b10242ee81c4889310245b7818315cd10260708000880b0ce41a386f2835b1eac0d6800d17022e7400041ad835a00345aa800101c2060c56741ad835a15540068001045615fc5ad849f16de03842dc8abd080a23e45bd87150bf2460a0e1caa70aaa023421f81c50f5a00c47e683af062e0fdc02785b7017602fc04481310eed06b6006811516d231fc1158c12822b02341df8b74800304543d58c0100022f94115800d169d0006000844b011a2dd4224843c800304543d58c01092612dc225844d01de2f248ba8bf10aaa0bd40468b75089e17c430d8bfb035a2d3c0a08001161627ac7ce857b17de10243c741ad822a112c22680ef179245d45f887ab180215fc5f5808d16ea186c5fd84b70aaa0bd40e18b0b16c61c3c1d281ad174d03be0778221043e1eac0068b8082470d043b840ef83ea03bc091457f811a0f145ba40ef800202345ba83c703ea15fc0de80ee8aff003433d41238f5615fc0068b54822b00343d5826b04be096c091863708921134322844b089e172c08a829f0d561e145468a93152e27a44a68257211a056c35286d32046078c4be4785811a2dd43cf83bf0f0a05ec3d64785845205cc63f83cf12911aae08a829f0f0a096c133826b0c8a18dc2e5879f00961124226844b089e24a45188a2f146628dc096908d07da1aac50e869d22fa3cc446e41158c8a096c31b808d16ea172c3cf83bf04d6099c091844d022a0bac4ea8a3104ae056c3d68229044a307a3d6cb69079e07123c2c25b0f091eae04683c716e91e7e648822916dd1e6e807816e8f2f26744cf842913451b8e371842f0852240a3c6c22915611e16091811501c91dc61e78471225e443237bc6f715ce0cfc618457f8afe307c10f8be088cb119415e476d95ee088c56446f786860cec56a46f3818e11342278c3118460d348b28ad48cf7000433d46ed95ce2b045718471879e11c2364c0250f2d01d603a801c8aff088c1158bca89431284111857e8d63295c21589388cf706f457e463f834e07822eec15b0d6205f455e458382660fbc2ca858285b72f641e78bd481df2cec1118b08811b109c077876d0c7e1b2416d808d0892112c37683ef22fd0b6e225808d0eda18fc0778637084e188c28c86f3089e45a43108449182e0e8c0f68787055a1e1449f411d82b6082a077c0ef084e18fc31b867b0ed903be14f808d0892112c3b682bb0f0e45fc04686f30dda0fbc882408d884e11240468a030eda18fc31b811d057243ac0d58622811b11244da808d11ca1dc454180ef12e6079c161c4d5150103be226844914e226d404688e50ee22a0c2ca844b14f21774161844f14ce10fc294878d03de289c150812f04d2197487a82da811b11242258a790bba113c533844d14e2048c32281f103ca07b45408973144e148404682a10cc2099c859917113c21c0436986f703aa430407747718892113c04f879b0ee225ca3cdc449089e299c4da85290f1a07bc51382a104ce2c840ad815d041627823c6c09f0892113c1d1478b83ce25ca33dc58b0cf51e1e4c889228f0b0f0c630840118e51db6224844b0e9b1c0c5428a79085a2502381c6f5128e10a449f46f5885610bc53f46f38892112c8ca46f18dc6271a376ca4d122d1a0657c86808dd72f7c5a04099812a0262371c905085a270a348c0870d211b660948c9a8d9b0ecc1f246c1a24a3cf479646bd8a4604c404387090e021a7c369906a8d67011459246a38b0e0edc1e5409981320072348c1311fcd16961f18b410b4a0852315c1e7227117fe024801c8bcf0474916428b85160af20ebc52903ad170621a8463021e43322cbc4c32365160e13485c121f9005e00b85828b23005c46b452b802e489a287c0172441130600b85e6891b005c912447d802e471a1ebc01720b50f4e00b8596877b005c84c437d802e2b7a047c017011d0b1e00b8fce84ff005c3d94265802e143a10ec0170a5507de00b8f8281a3005c068413b802e3c7a085c0171e41007600b801c8183005c246405580120154060825b05c2042c11b813b0aea09dc2e1858b03ee15d4004829f057a0f5c10e886310b610b41be826510ba43941de91df10b109963b68009053e07e437686f10f0a1b647e185ff2046217c32a88570726217210ec57500120a7c09582d70e0a)) (q (ReplayFast.packedGroup 6 0x218e33288629167135c26c89529163407c1e548af9492135452348ad928622ae26a89448207121c08148a989aa23a2452c4d51239228e7ef88a189aa249a44fc7991e56449244ec5c308a614aa017c451005d1a8e24e922a8cb310e435145b7804e4672214c659085115be29985b6852315bc148489b86aa473a092c15b0249139e24884e6860b138c182489985e63e521dec14f0779225e4b5815d13a522568b19174843b015410e4893990a28aa442c06b00de0c6a441c883110a0abc158890490db08ac1108dba8fef21b415682b3142a28f2381c29f057a03d43818a151f6e1fda448c27d08720f0c20e488f945a10bc491488d911a21741358a2a911b21744cb488b9fa624a23fbc7f7142e24847f68a1e83af1b4c39681d720de06241ac84fc91130dbc1b8847f110f004c7bc4885933e0acc492488392a228e415689c687af325c1eb488184d209844e945059f12141243fc3431d3921f66e490611d4521ee2e8800e90f328ac2bc8a2c90ef454c8418f7a8e071c0c61a435b81e20d6a439ca831fbe2ed4515487190e244ac4cf82a713e921c64928af1123100364998a5b143227ec32e800c882b105421e440d881a2622062c0c513f121b643683f31ee624a2436c92f07de24da328ce03030634da10ec21d0ca11a9e4a28a8b0d4e281a055ca61126e02ac4fe486b80de068a434c5a121e116a62d4806690cf199c311486581220072431c47d10021814033486180e20dc242fc4250b4e112242ec26704da26e242dcbdf21d909960e7858b233e18ec2cf8265100d21662f1806690af18f431145818b024502429c85310ab06040c28cbc90a736fc0c18cfe907f20fc6df817b1b1520fe0c0883e90a3197416c484f8682344a426c159159a05d45a8484b9b9205fe0c18d0882e705fc0b98cda909316b418b48459f2e2112423c15b02d604960ac8124908b3fec10e484396562f7c874832e86c30bcc1b046eb8dd63052420cd1102fa38b2358ce1d02fa34022aec55d0c9a1ac241fc1771c3520f6246841e9077376c0c18d1a85230a4410948398dee0a5a2e8c48d0ba1136e68581831b95004624a801109b520de0ae9022906b10ac522481f903e25b2416ca41105a2922419c0291a85208e24a8822906338740bb8dc0905f05ec0c08d8c8b3316646a1482d87de2912415c009002e187a414c58b237d011602280cf066d209e0be8e12904b3644661448989123562411cc1109b5207e0ae89d8903b284c131820b13b106ce4da81b3132d206e719817d1a39205e4cb8f61136920560c28cc681df03bc0b54813948a292c496842f101f29148328a12901329242bc8a4a900f199c30f45839482292c4d28a131492160c52248059426414452248038b4e4152328c4fd018110a632d8651154500be017842f0852253a3ffc63b0ffd200623e85c68fff13f42d347fd8bda2fb23fdc671096d1fe620390ca8fef287c4ca857914391fd613e83748f830c7c3e047f380020cd23f8c04302d11fbe31d828704b11f4e30587d28fd7169c03347e9819601223f3c12502dd1f8e12480668b4b1a0c2d245a9986e16a406047df885e23fa3edc347068237823ecc38f20191f5e16784a31f4d1f5686c8ba48fa7184c033433389460cca2d3c5ab0b4e03023e8c439083914e6246842283f307240fc85390a6a14ac62747cf89ee019a3e6c5c30b8a019a3e5cde5067a37c23e4ccc7069637923e3c34d0682329a3e2c5b91bd51f0656283a28b771f042dd85bf1dc91ed61a383411d8d0eae1d587b51d8d1f0e7948d788f833a6c2dc8e948f7f188431d84cd03ed1ef626492388f77199430f47b9897638ba3dac34b1a251ece1c583a281b7038c06d80628f5b457c2e684a508f91eae7e882048f4707dc30e479f80e2003a210c48d08411306260841c8f0b43cc89c4777a3ca0fd23b8c74907e9070e0e189b88edb01c4036831a8ed70a1414681c68def0b6c10a46f38832149a376c5fd0a111ace0f782768b97172c11d46ab81fa06ba149c29303451a962f180f68d1f3c9c81991748387070c346c3f307e226fa33dc0670c3a0b2c15e464d885e10a4498464582ba04fa31bc0f10039186e1f6899a8bbb035c06e85968ba301c41ba45cb84c605740454425859a033400740f381e63d4c21245b786ce17a4908838a85070a0c793459780c602022bfc435219a18cc231456b83160782021c043007e003a2b2c571228d13ae346807c897f01bc00744bd8bb20aac85a44b78b42173a259c35307d1000600086b2894700042cb447180023232229c00109d5113e0009112889b00044b2444b8002474a224c001162d10fe0008b1080c70004031440980024742203c0010ac9101600091b4875b00047c6437f8002475a18dc0011ea90c5e00085d085b700042b541b58002423a0d6c0010f4504960008fe0818f00043da40bf80023d2a046c0011e91019e000864c801f0004092400d82560a8c9099000800300040068339035a0bfc227844d017e45940638c4a801b0004006800f16dd00060468b75077e00340d6806700020f3c19d8b69001f003c0d6406780ce06d40bb8a0a836b06d405f4001800211344d841ad8afe06b20e2c5b908a506b60d68c30838726a41f789a6835b1eac62081c30b7a06b45f541c38f56000431b8645221606b607080bf817e2b9c0068aac81df) (ReplayFast.packedGroup 6 0x5d40f281ed072209dc2d387eb0a7a0df41df922f0ae60ee41078581001a1ebc8554175899a184430485130a3617c407081bf001206ac0dd81c1074e2bf41ab832105920e1c57985910aa20b6c4948ac105aa05d44368027065513360df82fb01860f2c289851b0be2038400481ab0376070419283a707460d5c1908af106f20e0c2c88c7b0cd6154432c8ff916a2465456084cd1592228c5734ac9892a1df43878f3d11462b22266cb6115c62b9c588832b8b722c5a192c00903ca07b405b80af04ee0c94212839d16aa15142248f2718f63c6c266832b00392d561208bdf1ff2459c1c542fb8c6a0bea192c27700120d5c1928bdf0a8a225644a8f2696a31aa44944b4f94260ab449640c38c66030a5a5ca8112e62e7c4a04b4983e607742a2c54504ed2d1e89f9168967f0d145dc8cf516c21fb259dc0b9068e02f2595c34504562ee2592c34702e921b68568ae315a905d6573886d044205d258bc39b093e4052588c1831a3d2c2e16680e1037e002428d85130c1218442d380670a7a0d5a0baccf31c3205d46d94b0982ee335a57ec35715e62bda55cc17d15712bde0f9853b074501d61918389070601d2579cf171f461faa578c3210012146c0fb862095cf374473682231da10346068825895c7087c1158295830633f2086c297052a18c4086846295bf14ec0f94ad78ad607ca2d4d1df1ea209da1f3c0cf07ce18cc2d44ad195a22b5a43dc1f310f60e8a436cdeb1a5205d471c432186420d5a2d4c63b0c8616a2190c32107451aa643686a895af05ac3f8829102492b56666817d1b352b3e666822119712b3656682131a4a112a566c8391a4a0852564cdd5226a367a4e7c5870c0a128c2c8496992d205744e741239d9638b47638e6d02463b224a8c05f1ca524664a882a912312b1e2e184f290db21b4705821f1d152b065608ac704424532563ce89043e381a560cee51cde088c6ec4abf8c76190c32385a890f714ec78b862689df13bc1c2887a957b269c4094aad80e60a3c0d146b18d62141a508c16b024a17945084aa988ea11fc2408217100528460ad815902d605a43f8812500261a921a2cbd706960d14779497d92fa004c5084aa789c613847294aa395060fc453840498276012254bc5a720892a4e21381b2897f2f04284406b80d612fa3f9c3350fe6004c07b4a8f865e0cc443fc47f16e11f0e3e1834d068e329219fc87f1a120cfc75147b989721ee210ec59f043929fe5668af30bf22bb219fc33f1d592976013914494a3009c3d6c4e322891ac67c4830681a715340694511804600a465d42098a221eb2069ca5d0d62079c0f78bdf14fe034c1048bdd145d082606986b103ce29fc0f78a5d02b605647dd8111151e0822069c6b103ce2f7c29f890901a620540d28a5081a71ac40f38bdf121229fc0698a5d02b605647dd8111105a2a3e09c84250fe12a36009841094ff19b48298fc506fe211a52ec6b106ae295e0f38bde9437161c2c780c08d631ac42e6901d21d91ac63588a1583de2232358c53f21da069484f8a570d62285424a877d0e263e1c7c28a1b1a19295e1a3834d1a011bde88186f694ab01b404e471b893a1c6c0ab47f783861fdc441406980d202024fcce5f1b82088c754487f93f221fc680406980d2067c27e4a538ffa10f2282c49b0a0a0c1a104c9dd0412070c13582671f7228ba528cea31a123af41828e4c949b04e41e28462947b173451cc3c723b128de1d983e106dd10ee21d86249467169c0b1904493d33efc51949d593d2275251ac34d1a4128ce50c83569123178c4484045808a0d5a518c1370cea0baa090c0cf168247540b7411382260484072421d8c76167410e411182223ff2517c85d143a09ac4ca4a1b82fa38a20b9c173214d14ee29d8a1a909705f471248159096060440a4a1f998e0d146f84a1b8136078208fcc19023e3e9c2d582568fb31f641ab4a1980ce128c2d74a17802603dc0214a1599c605f47084a1181ee0002505c28d01ed280e38a87718b721dc24ffd0dd1e7e2b624fec5770d7105e6806835682e705cc0bc49fb9ea23c5c1f183e5099230324fcc3490676340a4fac5a322bd034e104816917be05ac06991d493d7342c2fb8d0c82f305e466349e9a17a37641138e0693ab372474a822b1d7d26b68798683243926ae15382b3142126a683e82df146a2a824d3ca4b14260ac449649a3943a135450d497d92fa0cd24cfc7fd034e48724ced0f913fe26b24c8c48d10c126267d7801c8c0311fc7f186008e9726244cb88ff056226ea205c74b08151f3e3e7800e91b7144c46d4989890628b4159892289070ab4241497d9f6a128a205c0ed08151ffe32187fe92cb11d480d494f842e349421f47db8a5a13323e5c7db0f9525363378abe9293191c31c85c8921324247ee49338d4e2a0a498c55707491f3e12c80f107b913ce22987ce86df13cc1b7492b9372136426a89aa915f42744574929937213544db49178cc21c3242cc66b10b11f3e2c5922289e713cc3e7491189c61eaa431cc3d24451f9e30388ba858f0dfc3f341cf839e0b1c431489d88ea2b5a2e2c5c5113924261a083471d39241626c84d71475240e33785c68fd70b343f548dd839e164246dc51b10c5080e14682030425235e2d59042917718ec31885c6916b22d489c48b9873a0e2c45bd155243a44e245ad21d230d))))) (q (q (q (ReplayFast.packedGroup 6 0x85436f47d782720e34022462180a645cc02a801d0dbe085c4e580f10c411b7e6b986df018a16ec4dc46218636062c0f94045808a039217dc10d05c20bea2e1cfab15090bee05b810d078a2b1425382e705d2036417d851d95d641043eb42fb878a2b1416480550a26030c17d88590c421f5c1ba91a5002613ba279c4f32159043605b810d239d13362e189b8821b073c05b810d078a4762086c0b71086073c0d581bb037e07cc253851d208213fc1e283c1241215ac1c683b9021a031426686a9109a217c436812f03f62a1c53d8a891936250a436cf131245217e536893b085a2992426c8eb118210b44714843a436073e0e783a68dc71b8c4e041cf816e073c575834f0746189c0f947b3894e4104575834380aa0e8c04c85fe839f07cc1678513035606fc02a80b7094e2bdc0e783c501860ee413b816307820d0a364c9b507de26c20afc15f057917fe3d983a6807f3c5c313803e876f12042ef8573076e1b222f5c5eb023203c42ff48399e360072409c98f1202266a3f5c34f16811f5e02a834f06520e8a3e7c4c1083e059c24647b3869e1eca3e1c2fb20810d161a282768f830a1415e47b5859a2cf2301c7b50c063b2a27ac4f507151ef6122828700cd1aae15e82cb0d551d6e5da87868d5f0d3435746c9942e3de2357cd2b067a348a355c00f0516019a346cc151085196642f82768c2b2fd4540404980920072154c9ab12ae0aa448e461192320a9c50745c58c2a3faa266c9af136e233c0fd89968897262c4ca82a311f90d162d38544868716440fb857283f34134291852112e105e608b828504b105d64388fdf11260fbc4808a00816f05d405b81f9158a227421a82e905ce06fc0d580e102f22cec19c80090376070426685b10b8a09c48e188bb189e20e4225897d17722f741a28b3f16c21fb41a483431ce913360708175016e05e40fc8103113a078c0df81bb21960ce484a821502d6133449545e78dbe00720fcc1bf02ea03840bc874b1f9105e60bc80b702ea07e433785e7158e182616482cb0189179e05b81f902f205d40df81ab0cde171c2d18c4f11762e3441c8563836203120fcc17510c603840ba8179113a07e42f389b9037616042b190610b7245822f3c74b134a078c8078f788b873dcc44541f9816e05d40bc8103113a03840fc456d8456060c0bb8ce083f306ec0df81f90e95158e2dc8ad483f3078c84a81f9042a13ce4368ae304422b3c0be8d8682f302dc0bc80e1037606fc2b185c30cde2134279456382f202dc0d581bf01c206ec3378c4f171a22ec1bf883923b204e421a90ad142e0b1a229c6af08331c543a483fc82f305d408190cb016e05d407081bb037e05e40f1889d215a07e684a816a82f305e449441af9bb216e46ef4179816e03840dd81bf0382114485683b915ce2b046ae86af0e2a1d241fb83cd115e03a61c68178818b10340d780e9018902de05b81bf036205d4081889d037e06ec0d580e1016e07e419c83a703ca10640048453042a2cec7e485c511760a5c20684cd964a2b02229c273016d106644e841883f302dc0df81b103f100fe5ef8169229e00fc1c544298d5e1c6434b807d040a25420fcc1f9016e05d407081bb037e0e9c0f2889d0832269c856441984e605aa0fcc17501c210640fc81ed037e06ec1f3440d81d210340d741f9816e06fc0d88419016e06fc0d581f3001207e40f08093012e007220cc0b701c210561ab82731e2d0ca604c838a85b70ca45a040b7816e0e9c0ba8103219603840dd81bf03da079416d83e78e9642b216dc27704b60ee437582db0fee3f2440942db958226d4125d051132d02de12581e502ea03841ab8bdf07ce109c1c88875020607b433c80af016e06ac0dd81bf09fe096c8658277084a10f422485e722c6091416d43e7849605d40f2839110ea07b433c80e106ae07945ef80af016e07b40d581bb037e070413b8425089218ec122829719ba42b435582d4864710a432a865f1549092e070835704960ba41648175082a0e8c1c48323063e106406c83e68833040c164826f13d1105607083570496078c17482c902ea106420a863d0ff1105616484150c861fe220cc0e106ae092c17383cb08a615b416483a30f820e2480f84190119114e0f182e90592128c20a856907c209bc2d7441588a614f4033424b81c20d5c0ba81ab0cf207cc167824b15ee22748078fa303b62efc3de806707cf105406f800e849705d433c824b219607cc16785630ace2d24203424b81c20d5c1e5824b0ada06fc00481ab03820e8c18f901f083201d2125c1f3059e05d433c80e106ae06ac1f386430ad20f8450c87d7048a0924125907087cf03841ab81f3059e05d433c8067070e0e8a195c99712460a9c4f8417582ea0c960df80090cca162c3ad88dc86430a84489420f841e3fe20bad21b02ea06fc004851314360384190860d0c0a06fc00485131436049428d81ed016e02bc13b82cd0b4e03343e789cf10c90c8619083a682eb144c28d80e1037e00240d581bb0382486c0ba8339074e0e740f281ed04ee0b342d38fc90f860c9422783bf0a7a0df41f3834517722f7459585510d1a1b22192c1ed04ee00242d3921b07960bec19242db85b6265c4498ac085b71ebc4388b4a82eb13340ba839d074607940f68b0b04ed05d626686110c12109c289851b01c206fc00481bb04b6) (q (ReplayFast.packedGroup 6 0xb841e283990ef20f0407083c9013e075c15e90f30e9a0ce41a7803083af0f140df83c91fe62aac15c802f037a0e4417083c10b52069c0f2829f07320ce43bc80e104b607c404f834f153e15140ad82c3006213ac80885e304fa107432783731126185416c870109aa25dc0eb8a6a83f3224c0fc861489d707c4218d17f07ff135430a404f89d6013a018c6011ac2217c00f82f1097200c40c1804f1b7636ac7048e0b12621a2a161cff3153e17c40f8865105860ffc80885e3083a0dcc26e855d092221cc28587810eae10c4828861b89aa28a22aecd3903063812161d17f0eb60b0a142c2cb029e0a1404780be805f0f14436855d016602bc8e7877907820f1407083c9026a07c40f681e5038e16a443d888b1142189412d802f11a2070c139861b12c2271c4df89c51386261429186530bae191230dc7af0c3523467438d371e1e3c446c08ee11c06155c00f8f9290f7440c43d88850119222e3bc855d239e02cc0e381e507820f1444588a1933e44e420f841d09f221aa445c55d0ef20f241e286a9239e18943a6488580de282a43dd0f3042e11e4186455d87820f141e4855d10db47643f6c1f1115d15760f8855d04e622ba2aec135239e02bc0d381e505c216a4059877901c2096c0f887ed10da0af413c82cb21e6023454c855d005e03bc66e455d813e21ec2ae86011ac2007c0c18dab1222382243dc74d069a1802436c2e104ee473c42d461b8c36265242fce811be6088c78247ed85c209dc2d880b3015e473c3bc80bd011a2a6442d82bd21e61d3469b8e871e223604701801f0fd9216e7f98a9e8fab3a1c78882231c05113e22790510fa9213e312876b01890a46101829115991f5648289a2889f213c3ea844e909f136426a8a588f2f34640be8e308de3287c1a68341198115ee2dc857a8407080c007429d8f7e20aa09dc117057a0a740a6819b02751b8e1a6884e805f1bc42ae86e30f2e00bc1f691c890571f6426a87d48fb3296454a83f115411f5626b8a5a8f7f293c26a84d70f5e2872030d1950f0e0afc03083648ceb2a042f9c4d515050d96228917e857f260449e428f8a8217ca144c28f0cce0a242a48364851303840f7810d051e01541c783570a92199c13e87b5057e06dc25882890c3a3fcc3f38b050a890a2606f8667077e182c3e985a909460cdc009800106e203dc14487d4857f201c31282650c760efc15f854486cb440c21f86f7048a0c5a147c28f06ca440c33a82bd0a9e15243de86f68ceb0b841474365851e0b8407082bd036e079c4cf8397071e0d943a6835717be33721b2c3bf0c0a14340af428f821a0ce41cb80e106ca19d4881853f0a9e152421f86f70f7e091421e874d00ce0a3c3a58e551dce3b341828d1a8ceb19d413787b38a921bda1b2c1ef06ca0f2c07083570f6647e41f08a570a891ece06c80df03de1ed42cb83650796153c2a4840901c20d5c1c7853f021a407c3ec921d018a1fe43d9916710550d961df8364905702fc0008a5486cb0e5c21e921d01b2037c07081ef018a0e3c29f810d0b521ed41ab87d90b2e216c1b2882b18d9216e3da827721d20cdc415c00108261fe630690ad103606945538a5d108106ce36481b28fab08743ff82768f7f1c8c122921c8d931b244dc46558caa11723d9c357071e143451b87d90ad51bd6260874c8b4b2d042d2460d994605f46ac460594a60af2276c4ed137118066648d3d044633ea2c8cd3b19f2088c663410d837e04322a5c6711eed151e8218aa921fd146621788ea8a2b3a5c6e5821f1ccd13b646983ef11a108264cb8c351369073e442801c821b043410481ef016e0f2408681ef0362073a086c54d021a08241e480b6821b08242a6810c880f06140c08cc886530154338822788fa173a104c227041207bc0d891a310c5082611381bb00aa0ca42a585190a8e082434087f88653089c0d58055080e218c302860d0b8a0ca42c8812515ed0ca630681f3059e0ca2203c2270b16089c91184ed094a41048908103038206ac28a4329880e077457b42278a9a1802112c86d0652089c1128e0a8c0317340e7451583e601540c5856b07a61bd4300851510f51bd62d1905506fe058441c821685f70bec63b45c38dea170a101c06f040513ee27d8aac8647114419144b78cde12da352c2b7190d18860a7801c8b4f179435245718cca20aa132c00904c9147612d87d48a3719ac3df44ef80ba446c7e38192889f2a848288a3a8653376c1148ee885f718cc55f41cf8652073c310844e839f073c17d91a2865302dc0dd81cf03c60b243108055026e3ddc31a820f01ae014c1d1835309de0ca2227c4a70a39083e42d8356839f06ec0f9844f0c421ecc22783c110be3d4431081cf03560154445820f114227541aa817510a5113e0f9885f0c42073c02a844f0a363fdc36f900f0039146e0818217166a10f41e5917522120e8a227c2cd0a26146c44585a7152e200c0ee8571089e0f2a46ec197042d217e310885f039e040c10a8d7313721d2c2dd485f8c42073c0d5805510be35cc7fc88a1937222842dd485f8422217c45fcfbb114703c4029801c9117144c28d8a330b2121d609888be90db36c474b485f842a08447ea810290b318cc824484d9e860312421cec30b723aea310c62105f63eca310d21b0206227402a810d0c4204e407280cd01961f5c253801d0e52) (ReplayFast.packedGroup 6 0x27c04885a9077e189406182731176424410a8297018a459c7e480ae818709dc33c86eb168216b41dc853d089102460068149011e04d458d808d03ca1ca4256847908ee06940db81bb005e027c0488273023622ec8488215052e03147e480c3156e02ba061cfc9189e22c416180af8c1a2104013824a812300340a4808f026a2c6c04681e50e5206940db81bb02a2036412d81f104ee0244057816d084e06cc061843d0e96458c3cb83ff1265030e0d9801504b207d406188ad055a067e514817989aa28aa061c797045a185444986e90e0a45c2057c42703e20a742274091895a11e401788b10c4a0f2c8b18417018a3f242c1816d0f2e1fe436484d51265003600681e5012207c401780b701b204d42d480c3077e476413b4091801a00bc1cc81e503e202dc1ca80d9012200240e3817904e6476433783c712061ed425888bb08fa211c202819f10c902460068399015e04d40f2839520e6036415e82cb011a0a2c078817904e619bc42384050122067602a801c82f300340a7c3990fd90356407892d106a290a061c2cd01a90036017800d0b520ecc1e1813503ca07c405b80d9076a1ed425880d504ee1cc42d08055089a030c0e3806f01ee00740ce832d0181030e0f8802f001a16a409a80d9016e07941e187b501aa09dc02a8731076a2f7c45d84b1077e027c0d380c306b609e400e832d0182137416a910102f2083206ac6eb01aa16b40a7876b089907e61a68cbe82cf10f44584031a3421eea006c00d07220364017813503e20d5c057900d0062143405b81e5034e07e411c816704e642b430480c50406267a0b3c27702ce10943b5899e84731d3421e8cdc83f3005408d82770a8a10940fc828d1e4e10e457f4167818a42b2018c1f1005e02dc0e3800d07220d5c8068031057a0a141b2403183e200bc05b8589001a0e441ab900d013e17c4106910105aa421401280272185003609a81e501b207c4057800d029a069c018827302ce0e7411c801d0122056c8a78159040622e211cc19b00e613d20b3c1f1005e02dc00681a70062046c81d83e6823700548cf4031801a069c0a68135005e02bc0f281f1016e036412d8277084a01bc00e803101220ee40b3811b11720afc4fb87f7243a3f243a6880e823705340f8839d117218d431e85331436187a018c1f1005e02dc81d83e7026a09dc21281f1073a449c1c380150a8a11240fc828d1e4e18c43e840158c6618ec8c59086801b00bc05781f1016e036409a81c7001a005404686470c72192c08d4015801a09cc0178015015e01540f880b7038e079406c8a99073a00c415e899f01e20074048816b047200fa018c2b90b16199462784b104fa20041c5836b01ed0036057813504ee109400a81f1005e02dc0e3813501b2096c00682bd050a267c30280310e9a1944381882a801b07c41ce837900aa02dc0e3858904b617c415c82d9178e0ee479383dd090e02441e585d1084e0afc88082d516ca1abc3df800c85b309dc16681f1016e071c16c85870b1e181c307837d0fc60d1216cc1f1016e071c15c811904ee0b340f284b1068a09241db837d07161f4c16c434584ee024412c8345003a0dac218401583e200bc05b81c701b204d40578015011a109432386390c9609dc08dd19f0d55005609a903b03e200bc05b81c7023600541398a9906ca0ae42c58665117609f425187f286cb071c15e8605133e106a0bccf750f5600948614015a07607c401780b7038e079413b836507060e1c0bc85ab0862005419a417984ee05e42a28449057a0f747938613079510c631d87ff09620f0c2c783c70853107420dc74d19b90d9681d868d065e12045e342d9a2ce0f2a161c413082e106c3e683ca857f2f744024291a076078429d891e8497183421488408413209c67241f9910a1092017c0b5005d07a63f890ec83af43cc23d41c38b7e3c92017c13503ca00bc7ec8fbb022603343f8877921d905d6249857a818709d445d91bf057902ee24b849309223832018d19503861942017c03101760f14017839906160f041e48391069e0364004808f220604d404680c30b4a1de407081f103d2092c3e181d711b6144c1dc80910cb2188478d90ad02ea16020f4c009011e04d4881808d01661de407080d903e220ec42781ab0f8607a462d8103018a451c2f541e9a206002446d83b919b9030e09a81f104de07a41748290817700c41e2802f06160f041e48009011e0e643bc80e101b204d40f88391069e030c56d808d017646543d3820903ae455c8ac40bba45e1de40f881f903561f0c32881ed107602ec4268c5a817700247fc88db102602ec43841f98ef218940f6874b1075030e9178009011e1de409a81f10d522b6c04682bf0f86075c061826f03d20ba4508851a818707c40d581e50185075e44e8aeb0de9030e12d87c309fe1aa4560800901862d1c7fc88db0a8a09dc3e781f903ae21c215fc7790d52092e312874d041343cc059800903ca071c286886b08fe13020ebc2bf07de0d92018c02f07820f141e481d700620e4417085a9037e07941cc825b041246544cf82bd1fe6178c54f841d0a8a0d640ad82c30d92092a104c29f04b60822161c961235626f20ebc02f05c20f042d483c507321de407080d9026a07c40a79103050a023c108915d011a0d3c1398091091a33742188580806300bc0de81a7037e))) (q (q (ReplayFast.packedGroup 6 0xdba2b1c0b90fa50cce05c83328abb02e43e6453d81721fc2021c0b90085000605c8000887f02e421f40638172018a204c0b908110eb605c83ac863702e418d41ad817206b205fc0b9017d023605c808c80cf02e4033400f8172003a29ac10d038d141e86683b322d913c605c894e834702e403581a2897709cc4a64407825204ac1dac00d11b10d864478a26867b19cc22942cf87062a3a166c997136e26bc48b88ce859704144a9429b817218cc31d8643053610fa149c2930e510b262a4853c84270a7481a8dc883d302e42cb41598ef2071a0a1c1c7016607ca004c0090bcd02e60a1821303d2056405c86410596192c31c82cd0c8e0b241e48bf3137243440df867a8427056488741e98ef202e20accadb079202e20a1c3c5017102f61e785348173050c05c815903d2009c00681a7037e44f405e853f068e2be45bb854b168507a60f48563080e27ca0f4c68102b306dc0a1c14302b207a434041598376050e0a18213203a05640bb8ab88427050c80e80e10d01050e05c81590286440c16784f10052084a167c6390c82187c0ac82cb059a0b3c0dc81a5161a2c1c5988b37160217e413d89688427101c5868b0716622cdc0e3822b0976155c0c483611639050e0a181a515b61a020a1c0b9092a0b34164855d02862b6c4a489dd17f1050e01382cf0592050c5d48bc30bf200340f9853f0a121e0438b830706720cf48d38bb2828702d427181590976009c177814305960b3416782c903e614fc28383b508c61dec2a88339067a3ce48d382128abb02e4013855d0ac62b0c53f84e316761eda2b1c17d02b115760ac817d15d9084e1098c0b22322f4a2a5c4e308c514d689891108a4f169444a44a98cd60b9c0ec8a10852f06940db8729203a11d423b84a90a6a149c2a582970c7618c42e391151df5152e7678efb0b7226e445d85710ac514d639484a9036e3b3c1108e7b0a4f1ca41498e3701c205f4693451b80ba001a28bc3ef2319137e1cf8285074512d625a84df0cf914565be81f28a1f0c8c22d450b9152239a27cc339234e180a27ac8a512350d4601e83511ed5091e12387f083ab148c0ea4233846a08cc12d90a2898f0b342d681ac816302c426344eb816644b226dc549074d07b600481ec865b026c19644c7880e1772260c00d237910de33484368657190c1954057816a015a128c27504a112b615b8bcc894702548e0419b8a2e066a249c133001a21d223ecf5b135111ee0a587ce88c7126c35843998732043200bc017237d10de2f1843688a704e421a8462889f16342e6444d889a198432b8a88889b28a43298a2c889718c423244499f8a414c27e44319ede143a148c4af2321086e10d8294808340ec29d80410521106e7d983a6833314d40cc4417801a07ca203c1b900ee2be42784007804e001a202c00d2429053e0a789b487ff3dec02f911c87cf20bc41843e19a1e088c67743b7804a08121dac4e31f423e12126c14b049a262410b424d829609343cf801c83db18dc7ea41258c7618cc09281ec865718cc12286f6806b19c4138803485470cac1518915054223fa151c2a3055a26321cec1e712d50dee32d83f3009a0dea163cfc520a60b1a0d0c1a10ad50e560f3881e855710b48ed4295855636f414a82ab1b7a03840c08e6a87233d945af405786aa015a155c1bb05550dae0068f4085573a3424881b71ce61de473e81a5037239046b1802700fe1c4c5b1407f80ba1b2c3498f87222e01fc155922a86cb0e0c1ab41998bc206621add19720b10d16006810c866b069456b432d8522189a190c445088629ba16cd16b1f210b0e8c78300857f46248bb429d8b7e3202149c479228d0a3605a91a685171a0c879821085130d4c1d3428583e20a22128c1370a95065627181948067009c019907884971be45c342398c6a215a101c43507661704231863b1875027601b809c83db09240b541e98a9a02da0d9c6332151066e25380b682e70f8426385690b5d053e8328996826b18d431e861e8247094446b9054823712c44004113982a43a419b405188960144156832080df01bc29384f90525030e5a789a4815f22cc49b84d51269011e0a580470039027e0388372811f101c26d4061892a12442498efe80a327bc490400d81660032017c9bb0fbe26d2006c09f0012023c05a800d026a3eec0898425005e07940dd81e8805f027c004800d00a2007409a8fbb084a044c7c7802f03e207940f687f1015e0e441cc8045038e066c0398211018615d41e383c3107a01842c5823880c3277408d867500c21452061c0c30b9a046e3648172808b011439440af801a3eec09a84250226079404f800900a200747c7802f02364074057411b83ca1fc40f6800903e2046c09187290b9a11d423c89dd066a085448485e7133a417a091c1ed038e066c10885cd0dbd046e83980150c4a43c421389dd1256030c394829d0601030e0e3819b21a1011623a8044813f02d404f40af801a01440b490ec813f003409a81e5013e06dc08980e5019a07a204fc0b51f76003605a81ed001902462098860801b00bc09a800d0e5206dc0d28479095a2c6c0f2809108a241cc1ca8399013e16c413991d90cde22ec8488215077e470c2028297018a3f24091860d08a61e5a04fc14f012300340a4808f026a2c6c04681e50e5212b423c8477034a06dc0dd802f03e2) (ReplayFast.packedGroup 6 0x52408581ab095e092c58a8c3918661d447a08c2484970bd416c814903560a0c64981b916e600a41258f4118c50a0e17a8315050606e45b64283835612bc014828319110c5628d84ae85eb12bc085851b16510b6616c80b3021617aa16cc14902160b6417a4283893e0a0a16cc02305b10bd60598b1485b302cc257849f021606ac5998b2d05070b648f54149877e12bc0d5828318720524615855523da1cdc3c782f5180a1ec40dc8b5885eb052414184af185647b439d8725034e2ebc8fd836b18490a0e17a828315ca008c1a584af23de47c2141c00d05ea052418a82831e822b72141c283095d0c56257828303562bbc125802903722aea17ac0b10293042c0a48b148507111422088f9069245ea125c35d1ece0c220a4c10b077e2c8c08584af165247b439c8745088a1104219410b895e0c54085802723d2052428d8c708293042c2578315077e009c24c8f910e2a1d548f5851b1905042e0a483c1021506462dc834d07e905260858341062a12bc0a48c5923da1cec3a991eb078a318a0a4c10b088a11040c68149032248bc5384191831a064486a8633040506460c88447088a298c22283931482111426b8a7282930c840c6922e82170d042578315093206442218445088230941418c2b05ea15548f6873f0e721cf4368871d07760e7c1c18c21063a2e440859155114e2a445d783eb09c62d7c23981c92275042e1a08c25077606442578315050630ac1cf8383070a47b439d875323d630cc125841306d211142208a7123c20524085800e87770c542578283185647b41a08c250e761d4c8f58c33088e110c21a8a6506420e6e1c1922e85070d046128315035612bc22283bf186617dc8f587550efe11bc5d7839b22aa10dc1d98a76849712bc5ac8191062a0d04612802509320a0c61591ed0e7e1cec36886970d863e1c81091fd044608a46028be905c2179c0d38baf2456445c125911a85070eec61985f723d61d643aa87570d861dfc3ca91fd08de12846028baf05062f3a1ddc4430882103c3098a7914860e4c26b8a7a868312bc18a844722a21c9c3aa91eb068230cc39e91ed0b790e6e22184450882483c5384341878a111c8a887270eaa47ac39e91ed078231d218ec447088a0c7218ac1ab191206ac257831518a2111422083410bf50c560d583151872063463381ab062a30e40d5839b078231e21cdc4af23da1cec39291e2862b06ac1cd41918356064418a8c390737009c64483f9095d0c560d5835515de060c3bc8b7883230ce42578445088206441a78355077615442dc83f50e861d1c79d8753062a47ac1cd45518aa21c7c22284410b720c541fa92071889154622284410ee10eee57281830ef22db21cdc3bb1899064619c84af0322009c1cd860907f247d43874191895e0ce4222844103222b4c1a98c210bf630ba0c8c19103062d620c8c4af067212640be818517222fa40db81a5180a2ebc0a284e30aa230847cf8bdf1e2e2f3c0e4823703211546178831509721c8435a85510aae451c5e74613888e110c222920514c50e6e3098339095e127c90080270356111c221839b07f21c546448c5f0eaa47ac1c18c83081e2992309c339095e009c8f783f918e117ee2dc8777062917ae05a8ab48a37111422085b9068e0fd48bc924687f3111422083f8886716e41a383f4835706ec0d543f9868e280c1cd41ab801a04340e084af035606fc8e783f916062c549018b0f0a9a08ac31c83a116521aec79e906123f60cec58f838316310fe6257800d021a10cc8e781bf07f217ac602854d016e146a2f5c4af001a10cc08691cf07f247f435d87370bd647b48f845eba3fa1aec39b822b23da16f41a390608b7b0efc61543f9888a11042a680b716da2d342de83f90e861cdc8f683bf16cd10ce08681c1095e19048e781bf035610cc5ac8b15004a184a219c1ab037e153405b85eb086617ec07e91ff240517ae59685eb16e519060df810d038212bc8e7854d074202dc1c1864116e608946198c4d20c20cec64146418a9a02dc0df81ab086617ec07e8b1524062c64115906106762ca22fdcc0516a6146e3c68be2886710cc6028b0f1756127c28d4433888611042fd84330eb21d5436187150c722bec9068b588c7308ac8fe89d7162917ae01285eb0c272ebc6128c050c261e222f5d20d0e1e2ac479e822b23c6303a257c5eb095e2dfa309cf5723f512be64c86390c2612bc635818d187e17ac5bf81b91672009c30487130936449c5e2807f0c81191601e83531ed512be31c85eb16fe12bc61f849b24024772257c6130bd62dfc257834f061919060db8c1c8c7318e457a834d191d18e619c828d0c2731543098341191d187e01386088c2717ac5bf83151e761c3c3bc8c8f187e06e45d18b388c13126c18345eb83062bd40c080e117fd179e2218a25088a288c2208a270aff04e4067857e8bbb34f40c18e0a8ba31bec6978ad88b833ecc0f945bf97ba16be1a3834114690cc600083308b33033c2598f8e8b2f15c400e436f80ce178c1b7458f869a353a2c3cdc51b8e10046e5428181d60a0220dc54d074206fc0d5841b15bd160e12385988af706042bd441b83de106a123c181048d15ee0bd8d98848f05ec6a040b98172091a126c0b90499036e05c80da8ae302e43b6406b817201aa163c0b9058d15a605c87bc839f02e40e7436f8172)) (q (ReplayFast.packedGroup 6 0x17f41e38eba8047008c0c1817e80473a8c0258023102905fe3bc8dc8804705fc75e849100460f6c38981b9034a06dc6b58e4d00fe3a520bfc1bb00962052086c1a51c9902ce059810c82130f244ea40b3816602d408481e5050d04266b581f102fe37241e28ebb021203f47af417f816a05fa143cd0906ae2f7c425426d87c232ea134c0cf20ed0996332827c84a3197432b8aa48477019c143843e846f0c8c22e421b8452086a113cbf71f0907ae90581c6827f06dc2e0411d84962592041c027004600a464e4035810604744918035128204fc8284035821200d41cb84d91259020e0848083127a00d41f883ef088104fe13480348107020c49684d90069020e041811d83de042601a85b1115900d6084825b03d6250c01a8451128a00341398275121a23fc491876709061c1449e86ef01f2297c08e88f5046e2452084c03503d6250c2288945027e248c241893d044e08ec486859b04c61d9c38287010dde1b4c872810902b623d429d81a5034e065c151883e847704fc4918443128a082c11381eb128600d4228813f1246003446087e51eb61ebc213844f21021d3435e88f502c605842468430823b07ac01a80c90b36098c3b3811d0e0a05f460d4227801a00d40f58451074504fe0f181eb1286089c49d8521128a09b449e81b10ce200d432f88f523460ad44a388ff122a13c42ec9007121a057412f813e844f25140d88671006a07ac4a1800d118204c422887e503c623d483691a304a2069c370874d089e089c29985e906ce13f20f5c1ef03d624b411d892303e2230401a81e711ea013417b41eb83d60e3c49d423b83d624ec491823b04ca0e3c4964265806a25141f68445127908ee0f5893b0a5e248c01a894504b60e3c49683ed08d624f20f5c1f1118200d44918451128a07ac025823b1eb61ebc38086d311fe099418a8273121a47342504315884e17347dd82d3203a0f0c0ebc74d03ae214a11dc25b04c6457c2d1890c83d7022401a8443091500d64a280351281047646089430cc21c3449d4035827204744a181eb124600d4839894683d704740f5846f127507ae08e849f127a250c330800d118204bc25d890d04c641f4386870502fa2ef208ec00d11820e5c1c9892d1276013408e88f503d6248c11d86990d3a1cb438383150887099c47f4315801a2304097808905be110c3149029127904761c9893b072e24b408e81ef12450476294800d118201342e582fd023a243201ac8ab03620a7c15a88ff122a2b142ec8427062a3f0c2ba8035121a10d412f893f1776130449e431589321e9415a89150cee194c1c6893b0a420c542c982750b9d09a613588fe8107248c041892304d225148ef849f078647e2134c92304d219742d8800d118204bc16f87090e66111c187831f095e24ec56c8942888f48bc1e0835684db09d43fd40838106096c1368945088b18bc24f4083801a2304029804b088624ec852831f0c86048400688c1025e110c49d844505be1c2434f80cf088e1d3c04188f5071614ec3669154895f251432e800d118204bc16f87090e660c3c18f893b20b212860f388f484d309a447f449f928611cc241c731061e003446080cf1282120c49d8f5d0933135c4964483825e1984044852115b227fc59787350e161bec8d6825b0bfa21a44a34473a3b20efc8ef446f871a24b426b894288d716841c9866d1282019c3d7906323421d32223c443127640b4222c6610cc6250c1c98940888704bc044870d1e6217d43148699128a1cb48448730888325041cb892c846f065c11b853b02b63c5c87287311279099614f8265090510de0bd8d9a8867069c29d40bd897202f2209c00d00aa3e3c01e8b6b003901a60f882830b9a457c2cf8fc50a9207040f8805500d214aa040cb6b0101103e2e48c070b46211a1fcd02520b10fd62a4806687d70d1c1a68b0883f30d1c0fc43e5806e0e2a100c3c504010f8e4168aa307da0fcc53a43bb862a3f2a1cdc6bf08d61a1218ec5d706390e1e460851911c902761c2809c86bb04e421243419f121a8a190c5670572085a147c387065d042e085828e863b042c7be4315821643ea181c10b0d110bd6085877285b3042c3b7424b8c1e181c0334043808605ba101cec31b96088c73341ab801a0e9a0c8c00d1185042e10181ab0322042c2228441078e0f0c20e841f0c76045c8668a708407110c2208a79035706440858203078e0f0c0d542038272042c1e183211f8218cc5d041ab883a06ac31882f48323042c1e1824b05b20e6c0c8810b0786092c16c8203088e11045334203888e110c181838314ca06ae101863303550c0e1f1885907c90b66223844505b2298c539838d14820bd433784d314e90bd6229832085b311142208a708497111422082d9049629c216cc44708860b641c986730406299216cc10b0786111c220839b14cd092e22384450726298a0d5c6310a0d06461e3810a82930d1c181410b821606ac0c88b33029212bc1258b230aaa0f148f68b29165a1cdc2fb878f02e90a0e04080d901be018a0c8c0b105060b642578555088611140c882f51712312217ac3a9069a15420c8c149035612bc0c683c523da1ce43a2819118be320c3a88c8883231114220819085b312bc2aa814903562b9457785b923da1cdc3c783c50e5e2ba2141c1b90162092c570818316cd092e1e0814985b2) (ReplayFast.packedGroup 6 0x173444642f780ae0bb448481e703e20e5c1c981ef00960bdc52488df142619742fa870d010e25ba17bc05705da24240f88397072607bc025894d11be28fc509896d103e14a417e42ed872e04e41c9841322c907a6097836282cb062c28a414f87ae411c49b40498792007406f85cc803b0f148ec800d00aa16c419182f7016e09d43bc80e101b20f041ba8339069e07a41e488bb189e46fc21883a3061602641a180bf00e20074024840502ca03042b7874d0042053c42f87d50c02060c6ff82ed1b750e8e00683a286eb0f148ec81aa86470bdc1e291d9001a015413982150516084424383a301320c8c05f834301e20dd225cc0270d3512be4e98f6113c10d2688081b71035096600787c104b109b64fc834904d9024619c80910b7d12b60c18d5289572efc1e08c6e894f132c13f44a1878a18920abc49d02ad127e12082e705d22b42055c0ab14b5126615e80c50c05122e0cb87fc874300341d0448980aa165a1d3c0dd001a41cc1d340f7875a2dac07b4283801a0a0a241c2b1060111f63398fe888df04bc09588c488d70f1c68544618352338a223c0cf1eb90ade25682b7016e3f6a125c24b05790cce0f982e1038d066e2b486f6816f153405b819b066511160cb853a8887076c2128042888305dc66840f38c423d4c29c83bf01e507f62cc81fc886f0ad40d844318b3a15ca1ebca1d056224da009c01302c20f5a20fc6fd01510ebe029819c843308645938e3d01c210c210cc41f1c1a06e4394847508f206dc77580e100a6037476283af0b9a05ec4dc8e3d043209fc1268294886305ec762441f83020384762441d85c212221f6c1b71f650d7607280530b2d04467dd811106b90f968d0882887c31e148aa43bd874644241d343b19bf6060c699425787de435c7fa851684a3094412b43afa1b2147401143a58a6215aa1becfef098e0bec50d830b05090dee098837a815b086c6d4409d815a027208bc49d1f0902e608b80b886ef167c2e742658b160992147c4c3051d06662898198849b093410a40458ef201121afc0e10a8d042e2a1810a85870b4423e423d8af61bfa091c0cd0245080652787d8839f07e43e4414d829a073a0ebc6f7049e08ea0b7d181030210da0a5c14b090205bc24385671005029e81280a6807300e402bc673149900e601c81ef0402075a01cc54906be07c417b83550522464402b839f06ee2dac23b82c3007200f41f186cd06e9075e7dd83c1078a1de43a581d7011d08062a7854903e20cec10083552322015c1cf8b6b08ee12ac3fa803c8403153c1af82f706760f241e083c5040209f411e922f0ef222342ef8217102a023c364917f04da060c14e435f83e2295c8f9834f039a43b219dc4a706670a241cc830c85130d142a681aa81230e0c1cf80911326118422f80010665094685f8ff6831f0b748178250817b289c0c78a24816b107c20e81172189008614f80c5032e071a002c59f0fb5000e05a8083079202d414480031aaa00846594003851202d4041833b00420d7c6a6855500420de4002858f1a9e02f46a483831a960f140018d5086bf02d41be433b816a0de41448083000a32b41be8cab0676329c3e38f33225e0d7a19dc37907060f1419d437d8782020a144c379016a020c002801f004a33341448339069e331c6608f330e3e1cf41af83c119890d7e2aa83cf075d0a2605a83790106007c0128ccd078a33248e78ccb0bee0f0445d8cc510520a24661818d0de2292a19dccb3195232bc65582898aaa000e002800308020ec4797835e8107020c5b08cbf003e351a05ac0e10b9a28e407085cd016a015404c80e10b160f1c1e4833b00aa16342c2837d23760e2c2cb803b051214ac1b3874c86770cec6bd80251bcd0cee01486a08647313c29985370a55080e09782d70e121a7c798874f12bd0196298852d0a5e221c03241098212080a18ac12f0603195c90c881882ff03840bf42f7879217320bfc3550ef205fa144d05309c90a1e05a828884f73ecc51881aa807b00f41f241fd819e104c1f441e58786345a0e0c33b11da404c86f417f9ed600ec41f410d89260f64492410984b6086c6c140b38076015a011c02302fe3aea011c0b3004606f474a81a91c9a070475e810d1b9217f4351877b0efe3ce43ba81090006065413c827b1cca0f7475f90b907823ada084c10d1b92008c0d48e4d03823af435187830d8602cc24e81bd0212055a0bfc3c50167008c0d48e4d03823af427181bd1d2a043475181e5050e05fa011c0231a1202d40868dc91efe07f40f380b3029a008c68483010076410c87f847f0902200c1de821683fb02cc0868dc9004634247bf81a7029a00ec0ec81f3208643fc23f8137019a0bac41c81a2816739340868dc9092e07f40598d6b1d7a138c0868dc9004a008c6848f850ef63dfc79c803b16be015c0e48ea317be0c8a0fec10d1b92125c6b58e4d00ba00940118d0901663af40e38541053e3dfc0bb84d709a200ec02b8ea310fa0bbc30480330e1e1c6479c83a50d2e445c5af81fd0bb60edc3d086d5050102ce05982f6821b06ec75e80231a1219140dc8d6b062a3a8c484810c864724242314315804634241809190821b126c0138609021a1c4c03f8f5e85ef0bdc0dd919285ef008c684803b00463db2143c9090046191468441e5804e00a46b581b91b9105fe43e87b713aa)))) (q (q (q (ReplayFast.packedGroup 6 0xa2405b8111074e0a242a6803b016241cc081824d01320e821d3c0b7074d058e0b18416838708944dc81c310851016170801887c301241ab43d98c3236721ebc1dd082d0646097819087ab053c35942cb9b4a1eda045c90f12aa241c165891a801b003404542f7801a0bda07bc00d08dd03ce00680f680ab015407943d380aa22fa199c00d06650d7602a835c86fb01541be43bd801a0ef208dc05502350436006810c827f003409f43ad80aa228a040c00d01010eae0068534874f003420d42cd801a0b3200bc055002d0e46006850a870f003426f437780aa18da068c05501a10cd6006833486eb01543d1436f801a0e1a1afc0550a710bee02a883c85eb015421042f180aa0d7a149c0550cb10a0600685fe80eb015403a420380aa286a0fbc055132107ce02a87fe8133015404c41e9801a0f620f2c0550a55074e02a848c83a301541e941cb80aa0bea0e0c00d1179063e02a81f681830154060418d801a232a0c4c00d11bd061600688e082cb00344724159801a23a20abc00d119d050e00688ee8217003447340d58032060c0ba40ab8256063a052c1831b9d01be86d842280d306dc0708b27001a09ec034901d00de17348d387790a7e02944d38a2f0b763a3c3dc8822814b173400684f909b21332037c06901c209ec06e8b27001a40740d281f30b9a469c7b587790e52059423c86430c6a18f40098c8b018a03dc24c85bb08a602aa034c0dd001a40740dd83a716d60eb42d3880680330064688806906763472034c0691a36124400c8d110792346468f85b90bee0f0468b87790aaa1cbc129879119ca3e1c7a390ad1a2a07641f0406980320f146884019814a328c03780b71a3a006465e8027034a339403487ac80df00640378cbc803305440528ca310a642b405b8d1d0632054442980b71a3a006485680a51946003429f806919ca482c0ec8d1303e6127c67882231a3e34640e081e4814b06e414188528117069456f4069892201dc27184ff028a062426b84d100d2022c0ac8d1080d302942ab8d1f203a150456580a50abe150c2ad82f50dba158468b8cbd02ee01a41e08d10814b01dc27f8189038e33c426b849100ba138c0c287790526344466a80270c3e1edc01984b90e1e17540948f3916be445c0e5841f0501022e1778fa90c3d01be0dd8d1d0372061465140698922135c2a0861f09721e841c84019803226dc8568cbd10aa214c05b801900de2f7c092800d03de01a44ad88c904060e3c1c9895d12c21b8c8284069997a07bc2a4854f00ce02dc0bb849710aa003404588cd014a01a44dc827709b2214406a8709072e42dc3b288d309da074a052cd1d197a328c0e3802510ee345427d88b68117021c045874f015204a447d408b810e1a6404586d303a2408c0c48999038e0e3c034899509b226e2037cd1d039207646728fad03ce003446a81e3014a07a44d0401990a602dc68e8cbd092e42b442a800d0a7e134426a806f19ca0dbc00c81c903ba26e41ba810b02ae22640a18d1505de0bc4688818d1a25042e05b8d1d0a86150424b8acb05b2174c2ae8d1f0f76154c085882102850dd600686990e0202948b881e31199055e2ad855919e2159468b414389c6050435c86b70d761b4479b81568033003405b806f0032050a037c1d9024a07cc4dc82e70ce209c429e914f00dd0dbe03b815109fe339419981c91f5906160c287791a21061617f8fc90c3e1c543a4870f1e721244429901d0b760dbc0c28e9b004606941fe8e430afa0c142db84b916be1b84096906c86df16ec42982ff1f92187c38a87490e1e3ce401384911a32347c0d283fd19ca15f43d684b90d222d7a1b3c667071e0dba18bc3c501a50c062a682b90bca219a0a7c1ef1426035600688df01aa486c06a82d1029e269c1398a49149626942bc812f0ce63fa419e84270602290a06ac0d51489053e06a814f072629120a7c0cd073e04e402b80e481ab053c18983670f5e109c0a782d10a9a01541ba88450cce114418b806700a2178c06a437586ce414422885ad07c50d9e168825b13ea28ba0a7c367149641a422882d1145e053c3d7905107de1934850892e86cf292c834813304ce23f2099c66d0cc6292c09982df0f5e11b438284270dde0d9c1ea892f06ea168c13985ce86eb23f4485828b21ee03e4489848b11e50d9e32687ae86c71534132434b84de39721a1c2bb0bc610e47d880b70f510d061a2827a835f12b4658417582ea0cec6ee41759bb205fc65e834d0792377c1e28ddb0bee0f046ec834109fe18946eb855502fe32f40d7817514c21e3c2e68f3b245205f46e98d8b099612ac81d4341869e374c1e28ddb09fe37640bf83c90782377c3128dd70bee0f3c85689fb14ed0c6618c80270686295c1a0434380ee056c0e3818903b225d400688e7010e074436d869f015204a401a43418a9e152417f83ab08c6214c27084e31a2a3394315915503b20494391431989220d2c1ed83050e1e1c4c79d8f870306367c9058dd306320de42868f7b1ba90c8e1a0830885ef2a0c17b88e485fb04c484b8f30829f28740a78a5a85ef25ec2fa41f19d4e2f6c72240c785f2457c2d180570cda3f141bb85cd03e2136c1cf8055018e40747b5803d0b1614ac1b382ed8e9a0afa02bc05705ee07bc176901d05f90bb61cb8b27072e0bb417b81ef111a20740c087ca85fb) (ReplayFast.packedGroup 6 0x227c080842d16c9017e07080ad068a0d5c0bc80f11a72349c698920b17be017c5598ced03921c3c27486e481e302b4070817901d20f341ab84cb201e0d1419c8451003e067c09d8f170e2a09bc3a4827f033a02fc078921b05460fdc15e8ee2833f007c05680e102f203a41e68345067211442c4819f060e1c543a4818307ee38120cfc1831bd105e607080ad068a0ce4228817902a244020bcc1791a72349c6658ab3203a1c5410c87490b720ff20bcc17d1c76366471b80cb203a38f209dc23b060e123c39440cb8b72106447c40ad819602b445740ed94fa192454540cb815a02ac06c813904ea0e8406580e7037e003a065c035015609d4203805523b2109c056825b243611343a5912905bd02b605580d908fa02b406583bf18dd032e05580ad097600d40f7840700aa096c0658a4113b2030c16b87050dde0e5487240cb815611f41e28427006a07bc203805502720e4c12d80f324361d2c16b87090d5a040407383310b7d02b6055847d03de02b41df85a8815b03cc055847d078a0f542df8139072607bc339903b065e0a3c198847508fe046414940ab815619cc07983171fd102ae90d803501e604440568151039a0fb451e80550e9602ac38286e91256032c0db8fc8819720244e88234815b486c01a813901e6039406581111f760e845c1819d147a02b47f48ac50c6218d402a874b01561c14377892b0276067c0bc80ed094504ee01a840700aa29d44f28a8b21ee097450390af03ea04ec14c419f9102008c1f884d314e502b61e2845f086a0f1c49581790b7e073c056828f0ded05e6525818914921b6452140f381c2015c09c81791fd20e840cf8f6b007610d40798445082d067e07081791fd23ecc09c8435056a03ca0bcc0e100ae19bc45740ed886a0b3c1af406b890a000202ac179145201541c98a2100d60cf4512406b819e284c0358a2306220ed4044804d00aa00d42038f310d321cb41c0862d01da0c0c06489d3097613645154179819e135c50940cf80aa0e5c514817900aa0e5c067844d145a28a401a840700d6288c1da866f09760e344e98a21058a03242cd80890a42114c51280ed0639033e90d805480d701542bf8a25243600d4516840708e628ac64d899680ab289c1058a2b0cb60a1c02a838f14420ed4098806b00960d4c79884030d3a224c3b180cf08b61b343c3406b841628ac143806b064a0a22035c20b050e00d45138a2b0cb601541c78a21076a067c642806b080605f43ae86d320460e720cfc05504161acc4cb8a27050e0df4850819e841701540f38055050e0e3c51083b5144e04c44b5820b20461b5c36d86ef0d3e1ccc798905900960c3c1ab87310072288c12d827321ca274a105c15b0416225a0cfca2d10f23fb4512406b876a289c62982f5145501561d180550c3628ac143806b07c10156143861b1456111c5118a27076a28a432f8131017a11743b08741061e0f7c02a89d2817b0a1c0cf896b144e28a432f83b5026202f444980cf006a0e8c18f8265245e189c366845b07520d64512840b0eb902f61d18287033e25ac5138a290cbe0ed409884471446265c02a89d3019202f422d87610dde08fa05ec265050d01560cf896b144e28a432f820b200e0c4c0b0874b006a067405e836900a908fe2cd825f14be08fc4f8815b08890a1e0d58a13076a0a1c08d8a2d144e04c401a90c90ec61a74026832d01510a1e51383b5142628ac143837a865b021c1ce42f5876a289c09880430caa115c516842707c90a1e043896b03ce06aa132ca2700860d843c382651126033c18f86cc833f28a45138043076a067c143842707ca0d82143c65f026241b422d406b80960ed4513813101c201ac514865f03560ebc17a85710806309c510906d12d60a1c313406b81ae037402583b5144e04c41968a230682014c1c78a2109660d4c79885ad02421a644e9819d0da620dc03583a512d50d060708a13018e28ac1f9864500462d044ee432d81c2289c1da832d1426031c51581e706f6021c4b5432d806a289c1da804b02620e3c5108f310d3a1d8c8648a2d0cce03841d78571076a289c098804305a6224451587870a2d0bd601a8a271452197c0d58053065a224c7e285cd0b160f1c1e1874b05ea02f2196ca2909aa28ac8ef83c30b990c962d88893019e289c32d8043006a0a5c1728a21063e429491786cd0c6618ec1df83c3017a18743a542e586f20e8a14bc03901a50a262d8888d004509b61a2885a814f029c56c411b8cca0b4c05b858b04da0b4c1e2858b189e00c430580b70cca06dc0d3811b09fa0384048426d9fe6171a018c58b064a00c2071c0e30039095e0668250849b196c12b419b833610fa10ec54d0439043e27f80ba813b01b404e40b9821e02e211dc0b7052d086e02188c68433086469f41e9892212d20a5c4790295075e24e9021073640da0dfc09b082d06462a783f4821b07a42498191021906ee172823a827b07740eb410380760672056c21b04da02b2021c3450376040c05b85cd008615340df8d731255040e0df80b70682040c2e282888207153443184a50a9a02dc144912120fe0d1425b8103065a0e82081c54d082d010e144813d0206085424080b70272010a09ec10304220a242a68399027a105c22283a080873f8c7dd8042827b04f41264103868a0a2409c8102849b02dc33b8f768207)) (q (ReplayFast.packedGroup 6 0x81434f80eb0e9e0284026830304e61cc44ec80c91481001603281ef00aa0a7c03581e707060e4c12d838f018e03bc39883c5021a0b5c38286ef000a414440b84af12e603e4538400580d60a7c03281ef00aa096c1c9810d05ae1c2434f852f070600140db81a7071e1534079855d237e2af41a68055006e02ac2a6853f05aa44041068cdd021e185c3a7836e81e713dc0f288ba818f09cc035409f82321192035c6b300ca0e3c0a7838307262d041f1806503de0e4c12d805520a20594026806a80cb019404ec0ad073d01b6264904280cb01940f3809d00a607dc18d406580ca00e4069806580da027c35980f30bc606442d580ab0a1a031c2a681c701ea0ce433385f100ca09f410184dd06da0ebc14f80ab0a9a14fc1e480830692141407d8b09218503d63338453073d03ce0f7809f0d6602ac28680c70a9a071c15e899f0bda09140c8409f83de02ac28680c70a9a071c139806d013e0af44cf866d0f65027e1b1806d86e2218403680be80cb031c28680ab0a9a071c0f781e71112049407982410ffa01940d682bc80cb079c444850d01e609043fe80b9024a07bc05580c70a9a071c0328373013e01b40078139057a0d9c1cf40c7818e01b407a40c7818e03d64b18372818f031c03880be81e705ac43f8168818f1de4069803700a61222051c847151a05a2035c05502ca00f4043878a807b2a0c2fa8164806f07bc7b580f3073e00f401b806b01460c6a035cf6b006e0c6c0348f6b0076041c07080f30156153403582b901ea1dac30282ec80d73dac034803b020e0384063804b0156153429f921f04ae17c44ee802500d612fc11e40a3814618aa083c0ab07a100f6297803c815702c405540cf83060062055c283052d028e07a915480ff00941a6802280df074c037407d8b1609b2035c02710650096027800b00d6370424b80431d4e00940588d6500fa3a9407e8e8f034e39141f3864500763a74011812100fe3a841e784891d3e0bec2008a6e80ff008c752848907863a7c75485cd0b7217dc3608a8b1fd6115203ec07d077e3a8203ec3e70752008c4fd86451d3a01ec1e38ea880f715d42e681c4804b013c005802501623592012c04f001601ac6e0802500863a9c03d8e4509c607c4277827903920bc41f3407b87ce00ec0a6406b809e002c80e81a5036e3a3c034802306a63a7475485cd0b7226e41108e5f0b4a149c0e28ea080bf072413c82f0809f002c1aa8023079217341a8804e80b738840bb8dc4809f0f04055922f07c5002e0058d01009e0cec686404f8016340402d804f1975016e0058d010792343c02d8ca109fe002c68083c50782342c4f580231a0e15540eb822b003216e40d3825319c5016e01181bd0032016c68785cd099d016e00583c91a01002e00580431a19002e005805b1a1606e465d8511037a00642fe832308c1016e24d82ef077e341c02f8d0509c2016c0dc83c71976343c0a08a0d0aaa1c3c38986b91f0e06a467184d1022d016e02f8d0509c232841e38b631a1e1c4c7c38fa500b6006202fc36b00170bfc00582ff00bd016e17f805a80bf06946718ca11a02009c24d8b630e2601fc00c805b836e002e65d81ff1942016c29f815b1a02009c24d84d7060e418438787191e723cec34b805f19c6076490581a7082e340c00c8fb30456343c035803300160b943c9406b81fa11aa02fcb5f076e1f8404381d502522d5a02dcca11a02016c65d8a5119c6482c0d3801900be1bb47c08d0b078e343a02fcd010f021c5c19f90de80b73404013849b034a338c2718f8508c61dec79c8b5f03922f7c19f404f878a342c01183c90782343c68385b90aaa094c0d28ce2805b038412d80ad072e0d5c1c6830f00f6017c0c2810b005a0ed413a84d502b100b605683970216148400f8035067204ac83e87090e660e0402d802d009d017e03d801f01c202b41ab830f00be00d406c825b072e0ce409c80a3014201f406780550ba2105c03584bb150e26dc7b882ad0e0a1c2437486ad0e660e04292846301f6132c221824901ce04042138feb151215e40c1823281f721040db80f18306430a035c055061e02b41c6803504b60e5c09c8277136e19bc8ec82ad084e0b5c38486ad0e664004437806b0702281453d8c6d0a3e1c8a067c0a104de09d406789e303c625d41ad8836819f2b6439a86dd09aa27940f18b8f12ed01f6056838d072e29a403e80cf04ea03c203ec0ad01c20e341cb8a6900f60d5c02f807d097603c626a8a6a80fb0b4412d838d14d21bec38286ef06723c5c4ef817d21ca298c078818300f903c680e91f704ed01f641290c322a23d9c30f407b815a0e5c01a80e1071a0d5c187805f01e2096c07d813b00aa041c03d807d055a0b3203ec019036e01f2083c055006a096c0568397030a042c290907d0e120e44356873323b20e0421382cd020e0ab4080413b806a03ec137827503c60e4409d8a6913be2eb44b8413b97ce3cc41fc897480fb096c19c801905c2015420b82d70392069c384820d0d3e01745af86cf0d2a1c5c343807d0c3e3cc48a88d2281f703ec202840681e302b407080e9079a0d5c265838d00be00d412d8397067204e42288bdf0f36072413784bb00aa101c16682ad05ae1c24356869f01e2187c387917b1e722d7c9058cea81e303845ef81c90996348c905844309220e4467380e71e62) (ReplayFast.packedGroup 6 0x3b203dc0dd01ae014c0ce81b7034a0214394847908ea00242e6834504aa1e6c049831b03a60d4c0fe901f012a006421d8fb3018a27747498e911d3601ec0114095871a00348d181668127024c04a810f003102160dc83af0ae21ca4042847508f20f4c7d78215053609fc82240a79b0a05ec1ec408b861e029a008c4630a12119c2bc80108007000c04540e38006038a097c00307ad02f600180bc824b000c0b141218006291a006c003001901260018048803b000c00e40f7800603da08dc0030665045e00183bc821f000c09f410b800608da083c00309e903f6001850e81f7000c22640f980060cd2057c003015d03d6001820081e7000c14040f180061852077c003058503ae0018f5881ab000c49340d38006105a064c0030cf1031e0018a088187000c4f340c1800625fa05cc003028502c600189cc8157000c54e40a380062a82050c00313d9027600189528133000c4ba4091800626da039c003150101be0018a0480d7000c54d406580062a2202bc003154900fe00181aa807b06e40d480b109d607b414187a90546214a01cc18f09fa030201bc2a91371006600183a2802f126c7c58308800b087c14a4003802e0f2400280e103ce02ac039800305aa00e400c8037000a07bc02a825b006a00f41cb803f01fa0ab43d789b4807f02ac041853f215a069c106854b01e100f600281ef00e600dc00b83d50b1602b455e400380e600dc00281ef00aa00f412d800302b6049405c8bdf07d20d5c0c480c312da2c842948a3f072600fc13983e280730064039803703de15348808039034e482c1ab80c30306377201cc54d00e644040ad80ab006e00140f7805504b6000c0f38a57038e0d5c14f818912da2c840a78529007e28fa00cc0ab00e6020c01b854d03de000c29f8019197e330c66584e108c50066055808300aa15342c4800504b6000c29f80391a463294693817707fe13847bd84070e361dec1568f3d05ae00648a88701034e1b4c67390230c2d00e686f87131f0e05dc38c86970e1e3cf479c8055000a096c00180ab0a9a418401c81af1a62448c20382ad05ae006438081a70da633b43cc9023226900e600180ab0a9a14fc2a58f7b0a1233a46548cd9055e069c18c4037807a0ce401b81f9007a0ce401b85af14ae0faa00bc065002e0e7c0488005007222ec14281ef00ae01cc1e2807d01aa001413980350a9e07bc0398003057a079c035884719b900e601a8017073e00140f78055012201cc01e80030a9a1acc01c87eb0d920ab418580d500de069c0f9406f800a07bc02a825b021a00d401e86b3002e0e7c01c87eb0d920ab416b87090d5a1c14374807301220354380830b0a92153c001854d0322174c1e0806f0336151423d80990be200d415682c1013a45fc32e85b90b6a0ec411a82d905e605040c1821908b207a204ec5dd0f5e16e45414099806a0ab43a680ed0b721772037c60b02bd00e60028039002f00141c785490a9e02440f78073007a153406f80d9002e12c404c86b307aa0f8c2d7806f1fae16a416d85ad07121aac20484c701810266039854d0962001404881ef000609cc02b85c7007e08740d390ac802f00141c78549012207bc039803d000615341e283c1061a02642d4847508ee0e2c1f1903b1176005c2144091806e0d5401b8285000901ce002877900e6024401b4073800a1de40398091a03a0a12039c1ef000a096c02a809d072606dc03983d5148a00c40994073813a06dc2a487791f9201be002806f00ae1aca037c393007a0014139874b054621241f1403d80ca001401e827303de015412d800300de01cc0488037073e291402b803f02360134542801902e210cc04389728123001401e807300de0e3c048858b00fa0f141c34091800a07bc02a89b504e627841c78a67025e096c54290fd0e021b4c8e6878a80df00140f7805504b641440b2403d83de015401e86630cba2abc90d8a82807b00f4032c397015900f600281ef00aa096c08682df0e021b4c037807302ca079c4b98087000a07bc02a825b01c200f40268065071e299c811815b0f2e06dc2c04073800a07bc02a825b20a101be01a800503de015412d82a30e960ab4549830080d70ae481985c280cb3d845224057853e00c43a54039850a0e7a002c29700ae07bc08680370006015401a80390b9a0b4c7e2857500a600141af874d00ca1d2c8324065950a120c53c4039806a07bc02a81e7006e0e3c02b804b0072285417b87af08da0dbc17e8a6c807307bc44681ef0096015c01b838f03ce00e42138301054617c401a80550672000c2a6853f05ee009421584950efa1c3c3898f3d1f0e142475a8e99224a069c728403980aa22343d782f6800b17341698fc500de10f2001c00300ca0e3c01b80d30072000e0358273000a000c0f380ab0a9a01cc3bc81c722aa0a2c45b407380ca0e3c0f7806b000600c41c18393006e16fc55e400580d6000c018806503ce0e141c1866d07260e3c01b800501461fa421e83690339001603580650a5e19b41c78037015615341bf814f082201cc0e381cd0121000e032852f00d619b40d381b7053e07bc0f3838307260e3c01b854d000a1624001812500ce16fc3f38abc80070154160806500d602ac001838304b60e3c01b854d0a7e0b54880820d00ba089c30b8f85080e1dec3c082d71e721a543848701032a))) (q (q (ReplayFast.packedGroup 6 0x411201dc03f07863d442b38bc7004a15d400980d300aa069c14f81f5008216fc09086610076076c0ee81b5024e0b7438286e904ce08c201fc0250b9a034c01d81dd027a093c01f82b90222032201fcf27057a158c1e5403b804a07fa019c5cd00be0f0c7a88f1c805702b401f402782320222012c0e10066004c0a9802702ee06040258025054a040c0118f6b051a242470f81490056048438784d51e76081c3c9845106f20e7a019c0e10096060402c40278026009c019804b01660bfc0a882e1004a08a41e4816e804f00cc44d82ff004e012c02a8355164e034c0d381c900760384012403b82a2096c133824700d23eb403d403380660d5402b403382fe226c013815101a6071c0cb803301c601341aa80508067015417f804b00fe0092013c0810302012c02c80db075d007616b917101ed006e0f1801a802b019400e83550ce200742e78593067200540de829f03c600ec05581a700f60174021823d09c6006c025858907ce009c01984b90c3e152c3db8129010e02a438785230ca61a6479c83ba803b00540de829f03c600ec05581a700f6017400d82e3009648ec0298043003a018c2c483e700da292c0908033097204a48368bad2192276a01dc67100760b1a032c67103c606dc876840f162601940b540ab883a160a053c42f025a15e405380c70162098412640a78af2041425e83ef0185026602183c90941011687680e50ef206e40d2804506ca074203dc3d90302029a036c79d003a0d1c1f34063819a04dc79a81231392018c82282510c660ad41754063802a04dc593806d020601ec0dd80630755006e0c680ab12e600d409480d3013206c415d82b512f2006c4b3409992ee135404c40ab8132034c02984d512ed028e06980890232433a050c28b0e9902760f1853c812b43cc14591390169013619c80ad0099024e0d281d921d9024602a807f84ce004a02bc0e104f5013626c804d00aa024419c834709ae02bc05180f510ba01fc3d785a908560ecc055404d83c6034c02b84d70146030405c809d009a04a404380a90d321a74369876308b603f431491a30f4209bc0ae80a080af135c051809d085610bc055834300ad024604880d309ae010c05180c10172021c026813101521a743b1810b08ae19ac15d84270c46178c055842b0139024626b80a303c6015442e9050811331740694085822a034a000c001066d01e6202805880d315ec00a8cde80cb11d423f84c509920ca408e405f8892079200dd0c90ebe3e64217801a805f135403240138122004c017899700a61f72017c09100be26e4330802f0026055c09c84bb003a0e344c189af04c61744845870c80bf017c04880690cba00bc16082d102ae004c90d89b10e9600d41c6857f206226bc4d987010a42175c21683150b660b62034c013243626ea02fc013243626ec01a8013005e02442ca865d0582055c1588b870e121c0440688110e660e344d780890a4207ec60182d90a06140403c85d50bae41ea017c0ad0027055c00980d3012200bc0d887dc805f00bc15d89ba805f02443ee8013005e02444da88f1085e10dc0348958805f017c04380910a46135c01788fd0db61e845c784d502fa05ec47b89b904e2016202fc9b50262024483690c8805f02444da87650dc2109c01791950bc6086a009c013084e010c02f83e5005e004a02fc9b909aa0242009c091136a1b843b4870b03c6265c37d885d136a02440f18997172a0a7c37087690e16017c04286fb04b610342d180131f8a0ddc8674085936a024437087690e16078c4cb8b950df60a7c018885c80bf078c04289b500be261c4cb8b950f5e0a7c01889dc80bf02144da88f720d2017a042c9b501221b843b4870b03c61d9c4cb40698dc21d7c7cc81310035017e0f1899680b70a7c018888280b3003c005405384ea0be45624015802a01a2014c9b9054e281a007c04b004a00541a2833900a6035c06e800f1b9a437c830870f1e7200a476282231cd218841ae807b00b2018c75a8e511ada08f4274880b00be064a014c339009600941a28015001e373486f870f1e7a035c06e83c31d720d7403d83c71d6a39447a68ec0801f012c012833909360054007877d0e1e3cf4029802901ba035c0ce835d078e0f0c02c8dc50b0e476a014c0290096009419c849b0efa1c4c7c3800f002a014c5cb84891b8900a60078015004600a42e6829d137100a600a800f1b9e012c012833909361df438a8749004615e42bb83fd1b9e17e46df804b004a126c3be87110cfe1c3c17784e7030e06f40d386c71a8636743b290c90b6d003e025802501ba035c17f8023002a0ce401490df0e2a1d241ae807b228641842318017001e173426a83fb07fa0f3402d83cb0d1e431c084405b88a217c41df843d20ae1a9a007c0dd01ae014c0ce804b004a0d74014801500f6450c00b833900b2437c38a87490e1e1cdc79e8f3907860f1c01a805b0296021400783ad042e0bc40e48b451c92393c71f872b1c9502162f8827f010a259202dc2bf0556016a042c0dd01ae0d141ae8035078e01ec01183390b62113c8d8844907fa0ca423680bc802b407400a40378b6200c401b407b80a6053201bc0c5036200da00ac29101c206dc0d280850e5211d402980090b9a0d1406e807b0c66190c00a82eb01a6031407c85bb088626e4515803501f622340e98d2d2126) (ReplayFast.packedGroup 6 0x4001801303c613cc10a86f7078a121c1648356800f000c0698007034a40740048c4f0ad500260028007203a1de41ab81a50006003406980550026096c13b801101b200b2003c0d30006004c12d8009000e00c485682830041001e00280d300aa0a7c219801d0e0a1ba4116823503ea15d462788bb0c7e046400384648013034c02a80010006004c12d827701b2002485683c70023096c009800301a6009490d800100aa09dc06c8009084e04d43d788710bca028a004c005053e069c219801d0e0a1ba411681f5007e001e90d80188003001c17082e705d200440dc877906ae407439481e3034a189423a847708f20b241e5826f04ea08540b98067000217bc458832700110006379826900ea0002008c007158a0b9c170826f01b2078c0088fb1056e17840d1803d023500460028003246e440419c801300220f2472e858921862e6c3898f871e8e48ac412820d06ca22d2008ccdd014213ca003c0070006004c06c80270ef2003480e81a506ae004462780f880230014069805504b609dc008802d80ca00740fa86e6804f001c06980550006004c85682af055a004401b807d0092476422280eb038200841ab805b129601dc045401181a6009490d8625210e08e42ba85450022009c1ee402580aa3dcc26a80ea8023001412d8055021a03bc38286e9210e11a42a281f5045e035426a8f68800f001406980550006004c12d829f034e007438286e9046a08b42ba81f500220364003401180fa313c45d809f03c1001e0d380d304ee15147f9803e800700440018427000e1de412d872902da078c02a87af077e27ec0748024800f000c141800705c20f140f58356800f000c14180850022034c0ed812f04ee037c212824902c2158c034400380061de41ab8bdf03c6000c3bc83571e2e09cc02a80030ef20d5c80784a71e2e06dc009825b203a1ca406f808d0c4a11e402380e703a62abc4588071022e00d401680fe80070a0c003808504ea001c0428ac50026013c79a8f1706ae0f044fd83c9000a05d456086250d521d344d682a90c2213541f78003014e01aa003c0070023012420a4007800a096c14f82e100aa007438286e90d8a034c0ed812f034e0ce400983b904ee033412480bf045a08cc0a38557006600142ba80830176056c0c380111c0a06bc6f48dad0b72032c02e8b1720d2001a008c575017600e417783db0e1e1c4c7c3801109a2135435c8501162d00e600285751bca1f146f382531b4100ce069816103b600ec0ce807101e500962f98072800b010c02f80130072015c002821f02a20a0c0e38033004a01040f181b104de0162020c057000a05440e3805501a6008415082ad032e162c083403f857a41c43f7809e807300fc01c82e101a6072402a81a7037a0a7c12d8041003a1c14377804b00820b8406981c9037a054c0aa827700a2076c097824902c202fc1bb824a807f00e417080d3039201540d381bd053e096c020801d0e0a1bbc01f804b8066401c0a9815504b60094028815b1e2e0d5c3988a4121ca276201fc2e104ee096c02a829f003a1c2435680390082014c0a884b101a607240d381bd02a60554019803500a204ac0ed812502c202fc0738101084e0f2c1bb81d30076459c15e917f0332072c26a80f080730b840698055034e0a7c12d80330092007413b87090d5a00fc0868038807f0f1401dd21b057a3fa4025803b02c20dda01cc0350056036406f83c107920b8414f83c5061600fc0c580e720e20404097812502c201340ce837508e206cc01c4051804a0544106805122022ff416a406986ee0af2032d071012e044a02fc0250302060c005405980b2060c220405981a612a44b2816a80a700cc012815103061642025d21b08963fa2020c33900550016019822b000900ee319863503420342019c03307920104019803b0096078c0de8fb30026054404c83c500c60284112404b80660f24020803b037a014a020c033079200ec0de8283009500ee01983c9008200cc0a8803b00b23ecc02183c10b9a02641e281c303c6071c04a874c80b300ec02080538026013c0128052809f0ba4120849f03ba1bda01dc04105c200ea020c0330792004c0128151008202dc02780d3022a014e2b68056809f010405b803301a6069c0278245048609041e2818b0ad62aac06f8258809f00cc0248276809b0af4879874c8083004c019805504ce060c0274033802601340208033004a078c02a80531f3e0ee40188057055a0abc1ab85bf1271015e01280ce80a7013402081e30026054c02a80b7006600940a890ad220201442b682af0ace237410684e3002d01360208033004a05440f18043009639741ee8197166a071c1e3803d02221d34047404b80260154012815104ce002c429822b0149010602080d3093e004c019804b06960132028c183004a2c22026c0250ad9012e01281512159010601980d302a20094107827a807f062c05f4033804a00cc19582e101a600fc10a8683153209dc2408fc1017e3e9c04d81df033619bc1ab839e807f00cc12d8013053e07d41708055003a1c1437482310aea034c120843304860cac06f818b04b2486c1c34033806600ee15a81e300c60842019c033042a12040158151004a1e6c876403381a600940d38043007e0c841e18f5100760d5c0208161027a049407480330191010608f863f0c86)) (q (ReplayFast.packedGroup 3 0x11d43eb80750031001600280550006003c00383391b7e37340048dc1055e06a41b585110595002e0028003000e1de46df80990792084c26640098006034c007800701260eaa003c013000e000c007826700a9001e0db8013037a069c06980050672000c0e4805504ce002c6e68d9d0046350c5af86cf0e421c5c30f8dc1069e370c91483c11b8d000e015800181c2001c0008013034a40743bc81b9000609d4004800d0d4a00d4153802909aa01ba006c035056600bc545400980c20b8419c801304b601e43068349041221040be801f07b60c140a284e305de005c71a870f09a227f2000c001078e001c13782e905c2) (ReplayFast.packedGroup 2 0xac1a28003000a000400a81b0800b001c0028003001e004c00d800904d6097c4f24007800a001c00181370089001e0028003026e3eec79a809c800b0d140004003800e0d1400185cd203a02440038049068a00140094007868a001a004c1c900c5001e04880130006003c7dd800b06ae00140d281b90e52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27163 : (runProg 6 (evenMask 217) (s27163,get4 s27163 0) p27163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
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
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h52 h74 h76 h84 h86 h88 h102 h104 h106 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u90 := (R u106 (R u76 (R u74 Z501 74) 76) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u116 := (R u52 Z2647 52)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27163 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4348,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1248,(R (R Z5674 u38 38) u102 102),Z1248,Z1248⟩,⟨Z2300,Z6492,Z2300,Z2300⟩,⟨Z3201,Z7282,Z3201,Z3201⟩⟩,⟨⟨(R (R (R Z295 u66 66) u78 78) u102 102),(R (R Z4606 u38 38) u102 102),(R (R (R Z295 u66 66) u78 78) u102 102),(R (R (R Z295 u66 66) u78 78) u102 102)⟩,⟨Z1470,(R (R Z5811 u38 38) u102 102),Z1470,Z1470⟩,⟨(R u113 Z2531 113),(R Z6674 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3321,Z7601,Z3321,Z3321⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z5109 u78 78) u90 90),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1733 u38 38) u42 42),Z6042,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2755,Z6819,Z2755,Z2755⟩,⟨Z3614,Z7775,Z3614,Z3614⟩⟩,⟨⟨(R u52 (R u20 Z985 20) 52),(R Z5509 u90 90),(R u52 (R u20 Z985 20) 52),(R u52 (R u20 Z985 20) 52)⟩,⟨(R Z2002 u40 40),Z6232,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2991 u42 42),(R Z7027 u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4419 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1295,(R (R Z5717 u38 38) u102 102),Z1295,Z1295⟩,⟨Z2344,Z6535,Z2344,Z2344⟩,⟨Z3226,Z7335,Z3226,Z3226⟩⟩,⟨⟨Z354,Z4686,Z354,Z354⟩,⟨Z1501,Z5869,Z1501,Z1501⟩,⟨(R u49 Z2550 49),Z6719,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3399,Z7646,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z752 79),(R Z5138 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1797,Z6072,Z1797,Z1797⟩,⟨(R u63 Z2814 63),Z6839,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3649⟩,⟨⟨Z1063,(R Z5539 u90 90),Z1063,Z1063⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6290,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u127 Z3050 127),Z7192,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4468,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1369,(R (R Z5755 u38 38) u102 102),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6568,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),Z7422,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4759 u38 38) u78 78) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5968,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),Z6755,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3495,Z7683,Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5161 u38 38) u78 78) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u52 Z1826 52),Z6172,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2860 52),Z6901,(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3719⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R Z5576 u90 90),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6344,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z3094,Z7228,Z3094,Z3094⟩,(R Z3996 u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4546,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1398,Z5788,Z1398,Z1398⟩,⟨(R u104 Z2495 104),(R Z6612 u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3273 63),Z7569,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R (R Z4868 u38 38) u102 102),(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨(R u88 Z1643 88),Z6007,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2706 49),Z6778,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3557,(R Z7723 u108 108),Z3557,Z3557⟩⟩,⟨⟨Z960,(R Z5427 u90 90),Z960,Z960⟩,⟨(R Z1894 u38 38),Z6202,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2932 49),Z6967,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3760⟩,⟨⟨Z1181,(R (R Z5621 u38 38) u102 102),Z1181,Z1181⟩,⟨Z2229,Z6448,Z2229,Z2229⟩,⟨(R u127 Z3152 127),Z7248,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4144 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4378 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1257,Z5695,Z1257,Z1257⟩,⟨Z2313,Z6497,Z2313,Z2313⟩,⟨Z3211,Z7288,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4614 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1481,(R (R Z5815 u38 38) u102 102),Z1481,Z1481⟩,⟨(R u113 Z2536 113),(R Z6683 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3327,(R Z7626 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5114 u78 78) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6052,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6824 u108 108),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3618,(R Z7808 u108 108),Z3618,Z3618⟩⟩,⟨⟨Z1023,(R Z5521 u90 90),Z1023,Z1023⟩,⟨(R u104 Z2010 104),Z6246,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3002,Z7176,Z3002,Z3002⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4426,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1303,(R (R Z5722 u38 38) u102 102),Z1303,Z1303⟩,⟨Z2351,Z6545,Z2351,Z2351⟩,⟨(R u63 Z3234 63),Z7341,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4696,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1507,Z5902,Z1507,Z1507⟩,⟨(R u113 Z2574 113),Z6723,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3454,Z7651,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z760 15),(R Z5146 u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,(R Z6083 u108 108),Z1808,Z1808⟩,⟨(R u63 Z2826 63),Z6847,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3668⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R Z5547 u90 90),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2083,Z6306,Z2083,Z2083⟩,⟨(R u127 Z3061 127),(R Z7197 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3875⟩⟩,⟨⟨⟨Z139,Z4492,Z139,Z139⟩,⟨Z1376,(R (R Z5759 u38 38) u102 102),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6583 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),Z7426,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4799 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5980,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2635 113),Z6760,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3517,Z7691,Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5170 u78 78),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1833,Z6184,Z1833,Z1833⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6908,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3729⟩,⟨⟨Z1129,Z5587,Z1129,Z1129⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6404,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R Z3119 u116 116),(R Z7233 u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R (R Z4014 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4566,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1407,(R (R Z5793 u38 38) u102 102),Z1407,Z1407⟩,⟨(R u49 Z2515 49),Z6624,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3293 127),Z7576,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4874 u38 38) u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u88 Z1650 88),Z6015,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2719 49),Z6785,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3566,Z7729,Z3566,Z3566⟩⟩,⟨⟨(R Z964 u84 84),Z5453,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1912,Z6212,Z1912,Z1912⟩,⟨(R u113 Z2952 113),Z6976,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3764⟩,⟨⟨(R u88 Z1216 88),Z5641,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2240 u108 108),Z6455,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3164 127),Z7255,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4168 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4387 u38 38) u90 90) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1282 u73 73) u90 90),Z5707,(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨Z2329,Z6504,Z2329,Z2329⟩,⟨Z3217,Z7295,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z331 79),Z4638,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1492,Z5853,Z1492,Z1492⟩,⟨(R u52 (R u49 Z2542 49) 52),(R Z6688 u108 108),(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨Z3372,Z7634,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z744 79),(R Z5127 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1770,Z6060,Z1770,Z1770⟩,⟨(R u86 Z2783 86),Z6829,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3633,(R Z7845 u108 108),Z3633,Z3633⟩⟩,⟨⟨(R Z1045 u22 22),(R Z5529 u90 90),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u104 Z2063 104),Z6255,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z3013 u90 90),Z7180,(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4448,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1311 u10 10),Z5741,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6552 u108 108),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3248 127),(R Z7348 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4714,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1516,Z5950,Z1516,Z1516⟩,⟨(R Z2593 u116 116),Z6729,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3460,Z7661,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z767 15),(R Z5152 u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1813,Z6094,Z1813,Z1813⟩,⟨(R u127 Z2841 127),Z6861,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3684⟩,⟨⟨(R u86 Z1110 86),(R (R (R Z5553 u38 38) u90 90) u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2108 u42 42),Z6312,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3071,Z7216,Z3071,Z3071⟩,Z3881⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4512,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1388,Z5777,Z1388,Z1388⟩,⟨Z2454,Z6595,Z2454,Z2454⟩,⟨(R u63 Z3265 63),Z7432,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4820 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1606,Z5990,Z1606,Z1606⟩,⟨(R u52 (R u20 Z2654 20) 52),Z6766,(R u52 (R u20 Z2654 20) 52),(R u52 (R u20 Z2654 20) 52)⟩,⟨Z3525,Z7696,Z3525,Z3525⟩⟩,⟨⟨Z864,(R Z5189 u78 78),Z864,Z864⟩,⟨Z1848,Z6190,Z1848,Z1848⟩,⟨Z2912,Z6913,Z2912,Z2912⟩,Z3742⟩,⟨⟨(R Z1150 u24 24),Z5598,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2192,Z6412,Z2192,Z2192⟩,⟨(R (R Z3123 u108 108) u116 116),Z7238,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4578,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1427,(R (R Z5803 u38 38) u102 102),Z1427,Z1427⟩,⟨(R u49 Z2522 49),(R Z6655 u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3297 127),Z7584,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5088 u78 78) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6024,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2733 113),Z6807,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3577,(R Z7736 u108 108),Z3577,Z3577⟩⟩,⟨⟨Z969,(R (R Z5473 u38 38) u102 102),Z969,Z969⟩,⟨(R Z1919 u102 102),Z6218,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2958 113),Z6986,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3771⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5654 u38 38) u102 102),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2250,Z6472,Z2250,Z2250⟩,⟨Z3177,(R Z7260 u108 108),Z3177,Z3177⟩,(R Z4176 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4404 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1289,Z5713,Z1289,Z1289⟩,⟨Z2340,Z6520,Z2340,Z2340⟩,⟨Z3222,Z7322,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z344 79),Z4678,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1496,Z5860,Z1496,Z1496⟩,⟨(R u49 Z2546 49),Z6711,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3392,Z7641,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z748 79),(R Z5134 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1788,Z6067,Z1788,Z1788⟩,⟨(R u86 Z2794 86),(R Z6834 u108 108),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3641⟩,⟨⟨(R u86 Z1053 86),(R Z5534 u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u104 Z2074 104),Z6272,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u63 Z3036 63),Z7186,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4458,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1343,Z5749,Z1343,Z1343⟩,⟨(R u106 Z2380 106),Z6563,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3252 127),Z7361,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4731,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u86 Z1535 86),Z5962,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u52 (R u49 Z2597 49) 52),Z6751,(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3467,Z7676,Z3467,Z3467⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5156 u78 78),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1818,Z6099,Z1818,Z1818⟩,⟨(R u127 Z2850 127),(R Z6876 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3699⟩,⟨⟨(R u88 (R u86 Z1114 86) 88),(R (R (R Z5557 u38 38) u90 90) u102 102),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R Z2135 u73 73),Z6328,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u52 Z3085 52),(R Z7222 u108 108),(R u52 Z3085 52),(R u52 Z3085 52)⟩,(R Z3918 u90 90)⟩⟩,⟨⟨⟨Z194,Z4530,Z194,Z194⟩,⟨Z1393,Z5783,Z1393,Z1393⟩,⟨Z2477,Z6607,Z2477,Z2477⟩,⟨(R u63 Z3269 63),Z7478,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R (R Z4850 u38 38) u102 102),(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨(R Z1628 u24 24),Z5996,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u52 (R u20 Z2667 20) 52),Z6771,(R u52 (R u20 Z2667 20) 52),(R u52 (R u20 Z2667 20) 52)⟩,⟨Z3540,Z7706,Z3540,Z3540⟩⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R Z5419 u90 90),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨Z1871,Z6195,Z1871,Z1871⟩,⟨(R u49 Z2926 49),Z6921,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3749⟩,⟨⟨(R u88 Z1156 88),(R (R Z5608 u38 38) u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2199,Z6428,Z2199,Z2199⟩,⟨(R u63 Z3128 63),(R Z7243 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4136 u78 78) u90 90)⟩⟩,⟨⟨⟨Z249,(R (R Z4592 u38 38) u102 102),Z249,Z249⟩,⟨Z1447,(R (R Z5807 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u113 Z2527 113),Z6667,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3316,(R Z7592 u108 108),Z3316,Z3316⟩⟩,⟨⟨Z679,(R (R Z5103 u78 78) u90 90),Z679,Z679⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6034,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2744 113),(R Z6813 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3591,(R Z7759 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u20 Z978 20),(R (R Z5480 u38 38) u102 102),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1977,Z6227,Z1977,Z1977⟩,⟨Z2978,(R Z6996 u108 108),Z2978,Z2978⟩,Z3794⟩,⟨⟨Z1239,Z5662,Z1239,Z1239⟩,⟨(R (R Z2265 u12 12) u42 42),Z6486,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3195,(R Z7267 u108 108),Z3195,Z3195⟩,(R Z4188 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4364,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1251,(R (R Z5676 u38 38) u102 102),Z1251,Z1251⟩,⟨Z2303,Z6494,Z2303,Z2303⟩,⟨Z3203,(R Z7283 u108 108),Z3203,Z3203⟩⟩,⟨⟨Z300,(R (R Z4608 u38 38) u102 102),Z300,Z300⟩,⟨Z1478,(R (R Z5812 u38 38) u102 102),Z1478,Z1478⟩,⟨(R u113 Z2532 113),(R Z6675 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3322,Z7604,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5110 u78 78) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6043,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2764,Z6820,Z2764,Z2764⟩,⟨Z3615,Z7786,Z3615,Z3615⟩⟩,⟨⟨(R u52 (R u20 Z986 20) 52),(R (R (R Z5512 u38 38) u90 90) u102 102),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R u104 Z2004 104),Z6236,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2992,Z7033,Z2992,Z2992⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4420 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1297,(R (R Z5719 u38 38) u102 102),Z1297,Z1297⟩,⟨Z2345,Z6536,Z2345,Z2345⟩,⟨Z3227,Z7337,Z3227,Z3227⟩⟩,⟨⟨Z364,Z4688,Z364,Z364⟩,⟨Z1503,Z5870,Z1503,Z1503⟩,⟨(R u49 Z2551 49),Z6720,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3403,(R Z7647 u108 108),Z3403,Z3403⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5139 u38 38) u78 78) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1798,Z6079,Z1798,Z1798⟩,⟨(R u63 Z2815 63),Z6840,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3661⟩,⟨⟨Z1075,(R Z5541 u90 90),Z1075,Z1075⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6292,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z3051 127),Z7193,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4470,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1370,(R (R Z5756 u38 38) u102 102),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6572,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),Z7423,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z429 u10 10),(R Z4764 u78 78),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5970,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),Z6756,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3496,Z7684,Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5162 u38 38) u78 78) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1827,Z6174,Z1827,Z1827⟩,⟨(R u52 Z2870 52),Z6905,(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3725⟩,⟨⟨(R u86 Z1119 86),(R Z5577 u90 90),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u106 (R u74 Z2172 74) 106),Z6346,(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨Z3101,Z7229,Z3101,Z3101⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4550,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1399 20),(R (R Z5790 u38 38) u102 102),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2503 u108 108),Z6615,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3274 63),Z7572,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4871 u38 38) u102 102),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u88 Z1646 88),Z6008,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2707 49),Z6781,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3559,(R Z7725 u108 108),Z3559,Z3559⟩⟩,⟨⟨Z961,Z5431,Z961,Z961⟩,⟨(R Z1896 u38 38),Z6204,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2940 113),Z6970,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3761⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5622 u38 38) u102 102),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2236 u108 108),Z6451,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3153 127),Z7251,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4146 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4384 u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1260,Z5700,Z1260,Z1260⟩,⟨Z2317,Z6498,Z2317,Z2317⟩,⟨Z3213,Z7289,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4616 u38 38) u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1483,(R (R Z5816 u38 38) u102 102),Z1483,Z1483⟩,⟨(R u113 Z2537 113),(R Z6684 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3351,Z7629,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z741 15),(R Z5117 u78 78),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 Z1752 106),Z6056,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6825,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3619,(R Z7811 u108 108),Z3619,Z3619⟩⟩,⟨⟨Z1037,(R Z5522 u90 90),Z1037,Z1037⟩,⟨Z2029,Z6248,Z2029,Z2029⟩,⟨(R u106 Z3003 106),Z7177,(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3831⟩⟩,⟨⟨⟨Z88,(R (R Z4434 u38 38) u102 102),Z88,Z88⟩,⟨Z1306,(R (R Z5723 u38 38) u102 102),Z1306,Z1306⟩,⟨Z2352,Z6547,Z2352,Z2352⟩,⟨(R u63 Z3240 63),Z7342,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4704,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1510,Z5910,Z1510,Z1510⟩,⟨(R u113 Z2575 113),Z6725,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3455,Z7652,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z761 15),(R Z5147 u78 78),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1810,(R Z6084 u108 108),Z1810,Z1810⟩,⟨(R u127 Z2834 127),Z6848,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3670⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R Z5548 u90 90),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2096,Z6307,Z2096,Z2096⟩,⟨(R u127 Z3062 127),Z7198,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3878⟩⟩,⟨⟨⟨Z141,Z4498,Z141,Z141⟩,⟨Z1377,(R (R Z5760 u38 38) u102 102),Z1377,Z1377⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6584 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),Z7428,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4804 u38 38) u102 102),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5985,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),Z6762,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3521,(R Z7692 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5171 u78 78),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u52 Z1834 52),Z6186,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u88 Z2900 88),Z6909,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3733⟩,⟨⟨Z1141,(R (R Z5589 u38 38) u102 102),Z1141,Z1141⟩,⟨(R (R u106 Z2183 106) u108 108),Z6408,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R Z3120 u108 108),Z7234,(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R (R Z4016 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4568,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 Z1409 20),(R (R Z5794 u38 38) u102 102),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2518 49),Z6627,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3294 127),Z7577,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4875 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1655,Z6016,Z1655,Z1655⟩,⟨(R u113 Z2727 113),(R Z6788 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3572,Z7732,Z3572,Z3572⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z5455 u38 38) u102 102),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1913,(R Z6214 u108 108),Z1913,Z1913⟩,⟨(R u113 Z2953 113),(R Z6977 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3765⟩,⟨⟨(R u88 Z1217 88),Z5645,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2241,Z6456,Z2241,Z2241⟩,⟨(R u127 Z3165 127),Z7256,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4170 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4388 u38 38) u90 90) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1283 u90 90),(R (R Z5708 u38 38) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2330,Z6512,Z2330,Z2330⟩,⟨Z3219,Z7296,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z340 79),Z4642,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1493,Z5855,Z1493,Z1493⟩,⟨(R u52 (R u49 Z2543 49) 52),Z6695,(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨Z3375,Z7637,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z745 79),(R Z5128 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1783,Z6062,Z1783,Z1783⟩,⟨(R u86 Z2788 86),Z6830,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3635,(R Z7848 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R Z1046 u22 22),(R Z5531 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 Z2064 104),Z6256,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3018,Z7182,Z3018,Z3018⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4450,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1313 u10 10),Z5745,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R Z2371 u42 42),Z6555,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3249 127),Z7351,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4716,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1519,Z5954,Z1519,Z1519⟩,⟨Z2594,Z6730,Z2594,Z2594⟩,⟨Z3462,(R Z7662 u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z768 15),(R Z5153 u78 78),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1814,Z6095,Z1814,Z1814⟩,⟨(R u127 Z2846 127),Z6862,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3686⟩,⟨⟨(R u86 Z1111 86),(R (R (R Z5554 u38 38) u90 90) u102 102),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u106 Z2110 106),Z6314,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u52 Z3073 52),Z7217,(R u52 Z3073 52),(R u52 Z3073 52)⟩,Z3884⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z4518 u38 38) u102 102),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1389,Z5779,Z1389,Z1389⟩,⟨Z2466,Z6596,Z2466,Z2466⟩,⟨(R u63 Z3266 63),Z7436,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4822 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1618,Z5991,Z1618,Z1618⟩,⟨(R u52 Z2664 52),Z6767,(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3536,Z7697,Z3536,Z3536⟩⟩,⟨⟨(R u20 Z878 20),(R Z5190 u78 78),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u104 Z1851 104),Z6191,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2917 49),Z6915,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3745⟩,⟨⟨(R Z1153 u24 24),(R (R Z5599 u38 38) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2193,Z6414,Z2193,Z2193⟩,⟨Z3124,Z7239,Z3124,Z3124⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4582,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u76 Z1430 76),(R (R Z5804 u38 38) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2524 49),(R Z6656 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3298 127),Z7587,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5092 u78 78),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6026,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2738 113),Z6808,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3578,Z7740,Z3578,Z3578⟩⟩,⟨⟨(R u20 Z972 20),(R (R Z5477 u38 38) u102 102),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z1920 u102 102),Z6219,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2961,Z6991,Z2961,Z2961⟩,Z3773⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),Z5658,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2259,(R Z6474 u108 108),Z2259,Z2259⟩,⟨Z3182,Z7261,Z3182,Z3182⟩,(R Z4178 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4406 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1290,Z5714,Z1290,Z1290⟩,⟨Z2341,Z6528,Z2341,Z2341⟩,⟨Z3223,Z7332,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z346 79),Z4680,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1497,Z5861,Z1497,Z1497⟩,⟨(R u49 Z2547 49),Z6712,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3393,Z7642,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z749 79),(R Z5135 u78 78),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1789,Z6068,Z1789,Z1789⟩,⟨(R u86 Z2797 86),Z6835,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3642⟩,⟨⟨(R u86 Z1057 86),(R Z5536 u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u104 Z2076 104),(R Z6276 u108 108),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z3037 63),Z7187,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4462,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1357,Z5750,Z1357,Z1357⟩,⟨(R u106 Z2386 106),Z6564,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3253 127),(R Z7390 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4732,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u86 Z1541 86),Z5963,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u52 (R u49 Z2598 49) 52),Z6752,(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,⟨Z3488,(R Z7678 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5157 u38 38) u78 78) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1820,Z6100,Z1820,Z1820⟩,⟨(R u127 Z2852 127),(R Z6877 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3701⟩,⟨⟨(R u88 (R u86 Z1115 86) 88),(R (R (R Z5558 u38 38) u90 90) u102 102),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u106 Z2167 106),(R Z6330 u108 108),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u52 Z3086 52),Z7223,(R u52 Z3086 52),(R u52 Z3086 52)⟩,(R (R Z3939 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4534,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1394,Z5784,Z1394,Z1394⟩,⟨(R Z2478 u40 40),Z6608,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3270 63),(R Z7482 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4855,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1629,Z5998,Z1629,Z1629⟩,⟨(R u52 Z2668 52),(R Z6774 u108 108),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3542,(R Z7707 u108 108),Z3542,Z3542⟩⟩,⟨⟨Z917,(R Z5420 u90 90),Z917,Z917⟩,⟨Z1885,Z6196,Z1885,Z1885⟩,⟨(R u49 Z2927 49),Z6959,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3756⟩,⟨⟨(R u88 Z1161 88),Z5613,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2203,(R Z6430 u108 108),Z2203,Z2203⟩,⟨(R u63 Z3137 63),Z7244,(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4138 u78 78)⟩⟩,⟨⟨⟨Z258,(R (R Z4598 u38 38) u102 102),Z258,Z258⟩,⟨Z1452,(R (R Z5808 u38 38) u102 102),Z1452,Z1452⟩,⟨(R u113 Z2528 113),Z6668,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,Z7595,Z3317,Z3317⟩⟩,⟨⟨Z685,(R (R Z5104 u78 78) u90 90),Z685,Z685⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6035,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2745 113),Z6814,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3593,(R Z7761 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u52 (R u20 Z979 20) 52),Z5484,(R u52 (R u20 Z979 20) 52),(R u52 (R u20 Z979 20) 52)⟩,⟨Z1989,Z6228,Z1989,Z1989⟩,⟨(R Z2986 u42 42),Z6997,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3810⟩,⟨⟨Z1241,Z5668,Z1241,Z1241⟩,⟨(R (R Z2266 u12 12) u42 42),Z6488,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3196,Z7271,Z3196,Z3196⟩,(R Z4316 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4370 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1254,(R (R Z5677 u38 38) u102 102),Z1254,Z1254⟩,⟨Z2304,Z6495,Z2304,Z2304⟩,⟨Z3208,(R Z7285 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4610 u38 38) u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1479,(R (R Z5813 u38 38) u102 102),Z1479,Z1479⟩,⟨(R u113 Z2533 113),(R Z6676 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3324,Z7622,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5111 u78 78) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1735 u38 38),Z6044,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2775 u22 22),Z6821,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3616,Z7793,Z3616,Z3616⟩⟩,⟨⟨(R u52 (R u20 Z990 20) 52),(R Z5517 u90 90),(R u52 (R u20 Z990 20) 52),(R u52 (R u20 Z990 20) 52)⟩,⟨(R u104 Z2007 104),Z6242,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u106 Z2994 106),Z7173,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4422,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1299,(R (R Z5720 u38 38) u102 102),Z1299,Z1299⟩,⟨Z2347,Z6539,Z2347,Z2347⟩,⟨Z3228,(R Z7338 u108 108),Z3228,Z3228⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4692,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1504,Z5872,Z1504,Z1504⟩,⟨(R u113 Z2572 113),Z6721,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3451,Z7648,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z757 79),(R Z5144 u78 78),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1799,Z6080,Z1799,Z1799⟩,⟨(R u63 Z2820 63),(R Z6843 u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3665⟩,⟨⟨(R u88 (R u86 Z1103 86) 88),(R (R (R Z5542 u38 38) u90 90) u102 102),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u104 Z2081 104),Z6300,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u127 Z3056 127),Z7194,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4478 u38 38) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1371,(R (R Z5757 u38 38) u102 102),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6579,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),Z7424,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z512,(R Z4765 u78 78),Z512,Z512⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5972,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),Z6758,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3510,Z7687,Z3510,Z3510⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5163 u38 38) u78 78) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u52 Z1828 52),Z6176,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6906,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3726⟩,⟨⟨(R u86 Z1120 86),(R Z5581 u90 90),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6347,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨Z3110,Z7230,Z3110,Z3110⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4554 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u20 Z1403 20),(R (R Z5791 u38 38) u102 102),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2510 49),Z6616,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3291 127),(R Z7573 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R Z4872 u38 38) u102 102),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u88 Z1647 88),(R Z6011 u108 108),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2712 49),Z6782,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3563,(R Z7726 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z962,Z5443,Z962,Z962⟩,⟨Z1897,Z6210,Z1897,Z1897⟩,⟨(R u113 Z2943 113),Z6972,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3762⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5623 u38 38) u102 102),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2237 u108 108),Z6452,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3154 127),(R Z7252 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R (R Z4154 u38 38) u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4385 u38 38) u90 90) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1261,Z5701,Z1261,Z1261⟩,⟨Z2318,Z6500,Z2318,Z2318⟩,⟨Z3214,Z7292,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4618 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1490,Z5826,Z1490,Z1490⟩,⟨(R u113 Z2540 113),(R Z6686 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3353,Z7632,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5118 u38 38) u78 78) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1761 u66 66) u102 102),Z6058,(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6827,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3620,(R Z7833 u108 108),Z3620,Z3620⟩⟩,⟨⟨Z1038,(R (R (R Z5523 u38 38) u90 90) u102 102),Z1038,Z1038⟩,⟨(R u104 Z2061 104),Z6250,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u106 Z3005 106),Z7178,(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4436 u38 38) u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1309 u10 10),(R (R Z5724 u38 38) u102 102),(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨Z2358,Z6548,Z2358,Z2358⟩,⟨(R u63 Z3245 63),Z7343,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u104 Z386 104),Z4708,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1512,Z5914,Z1512,Z1512⟩,⟨(R u113 Z2576 113),(R Z6726 u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3456,(R Z7655 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5148 u38 38) u78 78) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1811,Z6087,Z1811,Z1811⟩,⟨(R u127 Z2837 127),(R Z6851 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3680⟩,⟨⟨(R u86 Z1107 86),(R Z5550 u90 90),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z2104 u42 42),Z6310,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3063 127),Z7200,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3879⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4502,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1381,Z5766,Z1381,Z1381⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6587,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),(R Z7429 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4815 u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5986,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2645 u116 116),Z6763,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3522,Z7693,Z3522,Z3522⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5181 u78 78),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u52 Z1838 52),Z6187,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6911,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3735⟩,⟨⟨Z1142,Z5595,Z1142,Z1142⟩,⟨Z2189,Z6410,Z2189,Z2189⟩,⟨(R (R Z3121 u108 108) u116 116),Z7236,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩,Z4026⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4574,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1412 20),(R (R Z5795 u38 38) u102 102),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2520 49),Z6628,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3295 127),Z7578,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4892,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1659,Z6022,Z1659,Z1659⟩,⟨(R u113 Z2731 113),Z6791,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3574,Z7733,Z3574,Z3574⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5464 u38 38) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1917,(R Z6215 u108 108),Z1917,Z1917⟩,⟨(R u113 Z2955 113),Z6980,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3767⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),Z5650,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2247,Z6460,Z2247,Z2247⟩,⟨(R u127 Z3166 127),Z7257,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4172 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4392 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1285 u73 73) u90 90),Z5711,(R (R Z1285 u73 73) u90 90),(R (R Z1285 u73 73) u90 90)⟩,⟨Z2331,(R Z6514 u108 108),Z2331,Z2331⟩,⟨Z3220,Z7320,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z341 79),Z4674,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1494,Z5857,Z1494,Z1494⟩,⟨(R u52 (R u49 Z2544 49) 52),Z6696,(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨Z3378,(R Z7638 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5129 u38 38) u78 78) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1786,Z6063,Z1786,Z1786⟩,⟨Z2790,Z6831,Z2790,Z2790⟩,Z3637⟩,⟨⟨(R Z1048 u22 22),(R Z5532 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 Z2065 104),Z6260,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z3024 63),(R Z7183 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4452,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1314 u10 10),Z5747,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R u106 Z2375 106),Z6556,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3250 127),Z7352,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4722,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u86 Z1528 86),Z5955,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u52 (R u49 Z2595 49) 52),Z6748,(R u52 (R u49 Z2595 49) 52),(R u52 (R u49 Z2595 49) 52)⟩,⟨Z3464,Z7665,Z3464,Z3464⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5154 u78 78),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1815,Z6096,Z1815,Z1815⟩,⟨(R u127 Z2847 127),Z6873,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3688⟩,⟨⟨(R u86 Z1112 86),(R (R (R Z5555 u38 38) u90 90) u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u106 Z2112 106),Z6316,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u52 Z3079 52),Z7218,(R u52 Z3079 52),(R u52 Z3079 52)⟩,Z3885⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4520 u38 38) u102 102),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1390,Z5781,Z1390,Z1390⟩,⟨Z2467,Z6599,Z2467,Z2467⟩,⟨(R u63 Z3267 63),Z7440,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4823 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1619,Z5992,Z1619,Z1619⟩,⟨(R u52 (R u20 Z2665 20) 52),Z6768,(R u52 (R u20 Z2665 20) 52),(R u52 (R u20 Z2665 20) 52)⟩,⟨Z3538,(R Z7700 u108 108),Z3538,Z3538⟩⟩,⟨⟨(R u20 Z879 20),(R Z5191 u78 78),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u104 Z1857 104),Z6192,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2920 49),Z6916,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3746⟩,⟨⟨(R Z1154 u24 24),Z5606,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2197,Z6416,Z2197,Z2197⟩,⟨(R u63 Z3125 63),Z7240,(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4132 u78 78)⟩⟩,⟨⟨⟨Z244,Z4584,Z244,Z244⟩,⟨(R u76 Z1439 76),(R (R Z5805 u38 38) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2525 113),Z6659,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3299 127),Z7588,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5093 u38 38) u78 78) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6027,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2739 113),Z6809,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3579,Z7742,Z3579,Z3579⟩⟩,⟨⟨(R u20 Z973 20),(R (R Z5478 u38 38) u102 102),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1922 u102 102),Z6220,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2965,Z6992,Z2965,Z2965⟩,Z3774⟩,⟨⟨Z1235,Z5659,Z1235,Z1235⟩,⟨(R Z2263 u42 42),(R Z6476 u108 108),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3184,Z7264,Z3184,Z3184⟩,(R Z4184 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R Z4408 u90 90),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1292,Z5715,Z1292,Z1292⟩,⟨Z2342,Z6531,Z2342,Z2342⟩,⟨Z3224,Z7333,Z3224,Z3224⟩⟩,⟨⟨Z349,Z4684,Z349,Z349⟩,⟨Z1499,Z5866,Z1499,Z1499⟩,⟨(R u49 Z2548 49),Z6714,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3395,Z7643,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z750 79),(R Z5136 u78 78),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1791,Z6070,Z1791,Z1791⟩,⟨(R Z2800 u102 102),Z6837,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3644⟩,⟨⟨(R u86 Z1058 86),(R Z5537 u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6280,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u127 Z3045 127),Z7190,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4464,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1364,Z5752,Z1364,Z1364⟩,⟨(R (R Z2398 u78 78) u102 102),Z6566,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u127 Z3254 127),Z7397,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4754 u78 78) u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1549 u78 78) u90 90),Z5964,(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u49 Z2606 49),Z6753,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3491,(R Z7680 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5159 u38 38) u78 78) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u52 Z1821 52),Z6170,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2855,Z6880,Z2855,Z2855⟩,Z3703⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),(R Z5562 u90 90),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u106 Z2168 106),(R Z6332 u108 108),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3087,Z7226,Z3087,Z3087⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4538,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1395,Z5785,Z1395,Z1395⟩,⟨(R Z2479 u40 40),(R Z6610 u108 108),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3271 63),Z7567,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4857,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨(R Z1630 u24 24),Z5999,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2700,Z6775,Z2700,Z2700⟩,⟨Z3543,(R Z7718 u108 108),Z3543,Z3543⟩⟩,⟨⟨(R u20 Z922 20),(R Z5421 u90 90),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1892 u38 38),Z6198,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2929 49),Z6960,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3758⟩,⟨⟨(R u88 Z1162 88),Z5615,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2204,Z6436,Z2204,Z2204⟩,⟨(R u63 Z3140 63),Z7246,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4600 u38 38) u102 102),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1464,(R (R Z5809 u38 38) u102 102),Z1464,Z1464⟩,⟨(R u113 Z2529 113),Z6669,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,Z7596,Z3318,Z3318⟩⟩,⟨⟨Z691,(R (R Z5105 u78 78) u90 90),Z691,Z691⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6036,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2750,Z6817,Z2750,Z2750⟩,⟨Z3595,(R Z7762 u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u52 (R u20 Z980 20) 52),Z5497,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z1990,Z6230,Z1990,Z1990⟩,⟨(R Z2989 u42 42),Z7008,(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3813⟩,⟨⟨Z1242,Z5670,Z1242,Z1242⟩,⟨(R (R Z2268 u12 12) u42 42),Z6490,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3197,(R Z7278 u108 108),Z3197,Z3197⟩,(R (R Z4334 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4374 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1256,(R (R Z5678 u38 38) u102 102),Z1256,Z1256⟩,⟨Z2312,Z6496,Z2312,Z2312⟩,⟨Z3210,(R Z7286 u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4612 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1480,(R (R Z5814 u38 38) u102 102),Z1480,Z1480⟩,⟨(R u113 Z2534 113),(R Z6682 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,(R Z7623 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5112 u78 78) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1736 u42 42),Z6050,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6823,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3617,Z7807,Z3617,Z3617⟩⟩,⟨⟨(R (R u20 Z991 20) u24 24),(R Z5520 u90 90),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨(R u104 Z2009 104),Z6244,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u106 Z2997 106),Z7175,(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4424,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1301,(R (R Z5721 u38 38) u102 102),Z1301,Z1301⟩,⟨Z2348,Z6540,Z2348,Z2348⟩,⟨Z3229,Z7339,Z3229,Z3229⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4693,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1506,Z5886,Z1506,Z1506⟩,⟨(R u113 Z2573 113),Z6722,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3452,Z7650,Z3452,Z3452⟩⟩,⟨⟨Z758,(R Z5145 u78 78),Z758,Z758⟩,⟨Z1800,(R Z6082 u108 108),Z1800,Z1800⟩,⟨(R u63 Z2824 63),Z6846,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3666⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R Z5545 u90 90),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6304,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u127 Z3057 127),Z7196,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4480 u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1375,(R (R Z5758 u38 38) u102 102),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6580,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),Z7425,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4767 u78 78),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5978,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6759 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3514,Z7688,Z3514,Z3514⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5164 u38 38) u78 78) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u52 Z1832 52),Z6182,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u88 Z2889 88),Z6907,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3727⟩,⟨⟨(R u86 Z1127 86),(R Z5583 u90 90),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u106 (R u74 Z2181 74) 106),Z6348,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R (R Z3118 u108 108) u116 116),Z7232,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4556 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z1405 20),(R (R Z5792 u38 38) u102 102),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u49 Z2514 49),Z6623,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3292 127),Z7574,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z618,(R (R Z4873 u38 38) u102 102),Z618,Z618⟩,⟨(R u88 Z1649 88),(R Z6012 u108 108),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2717 49),Z6783,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3564,Z7728,Z3564,Z3564⟩⟩,⟨⟨Z963,(R (R Z5445 u38 38) u102 102),Z963,Z963⟩,⟨Z1911,Z6211,Z1911,Z1911⟩,⟨(R u113 Z2947 113),Z6973,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3763⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),Z5640,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2238 u108 108),Z6454,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3162 127),Z7253,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R (R Z4156 u38 38) u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4386 u38 38) u90 90) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1274,Z5704,Z1274,Z1274⟩,⟨Z2326,Z6503,Z2326,Z2326⟩,⟨Z3216,Z7294,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4620 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1491,Z5833,Z1491,Z1491⟩,⟨Z2541,(R Z6687 u108 108),Z2541,Z2541⟩,⟨Z3359,Z7633,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z743 79),(R Z5124 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,Z6059,Z1765,Z1765⟩,⟨Z2781,Z6828,Z2781,Z2781⟩,⟨Z3632,(R Z7844 u108 108),Z3632,Z3632⟩⟩,⟨⟨(R Z1044 u22 22),(R Z5526 u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 Z2062 104),Z6252,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u106 Z3008 106),Z7179,(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4446,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1310,Z5730,Z1310,Z1310⟩,⟨Z2364,(R Z6551 u108 108),Z2364,Z2364⟩,⟨(R u63 Z3247 63),Z7344,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4710,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1513,Z5915,Z1513,Z1513⟩,⟨(R u113 Z2577 113),Z6727,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3458,Z7659,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z766 15),(R Z5151 u78 78),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1812,Z6088,Z1812,Z1812⟩,⟨(R u127 Z2840 127),Z6855,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3682⟩,⟨⟨(R u86 Z1108 86),(R (R (R Z5551 u38 38) u90 90) u102 102),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2107 u42 42),Z6311,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3068,Z7215,Z3068,Z3068⟩,Z3880⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4508,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1382,Z5776,Z1382,Z1382⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6588,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,Z7430,Z3264,Z3264⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R (R Z4817 u38 38) u90 90) u102 102),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5988,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u52 Z2652 52),Z6764,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3524,Z7695,Z3524,Z3524⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5184 u78 78),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1845 104),Z6188,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6912 u108 108),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3739⟩,⟨⟨Z1145,Z5597,Z1145,Z1145⟩,⟨Z2191,Z6411,Z2191,Z2191⟩,⟨(R (R Z3122 u108 108) u116 116),Z7237,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4576,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u76 Z1426 76),(R (R Z5802 u38 38) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2521 49),(R Z6654 u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3296 127),(R Z7583 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4901,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6023,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2732 113),Z6806,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3575,Z7735,Z3575,Z3575⟩⟩,⟨⟨(R Z967 u84 84),Z5465,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1918 u102 102),(R Z6216 u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2956 113),Z6983,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3769⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),Z5653,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2248,Z6464,Z2248,Z2248⟩,⟨Z3175,Z7259,Z3175,Z3175⟩,(R Z4174 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4400 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1286 u73 73) u90 90),Z5712,(R (R Z1286 u73 73) u90 90),(R (R Z1286 u73 73) u90 90)⟩,⟨Z2339,(R Z6516 u108 108),Z2339,Z2339⟩,⟨Z3221,Z7321,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z343 79),Z4676,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1495,Z5858,Z1495,Z1495⟩,⟨(R u52 (R u49 Z2545 49) 52),Z6700,(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨Z3380,Z7639,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z747 79),(R Z5133 u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1787,Z6064,Z1787,Z1787⟩,⟨(R u86 Z2792 86),Z6833,(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3639⟩,⟨⟨(R u86 Z1051 86),(R (R (R Z5533 u38 38) u90 90) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u104 Z2073 104),Z6264,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u63 Z3025 63),Z7184,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4454,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1341,Z5748,Z1341,Z1341⟩,⟨Z2377,Z6562,Z2377,Z2377⟩,⟨(R u127 Z3251 127),Z7360,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4728,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1530,Z5956,Z1530,Z1530⟩,⟨(R u52 (R u49 Z2596 49) 52),Z6749,(R u52 (R u49 Z2596 49) 52),(R u52 (R u49 Z2596 49) 52)⟩,⟨Z3465,(R Z7673 u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5155 u78 78),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1817,Z6098,Z1817,Z1817⟩,⟨(R u127 Z2849 127),(R Z6874 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3697⟩,⟨⟨(R u88 (R u86 Z1113 86) 88),(R (R (R Z5556 u38 38) u90 90) u102 102),(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨(R u106 Z2115 106),Z6320,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3083,Z7221,Z3083,Z3083⟩,Z3886⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4522,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z1392,Z5782,Z1392,Z1392⟩,⟨(R Z2476 u40 40),Z6600,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3268 63),Z7460,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R Z4825 u90 90),(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R Z1627 u24 24),Z5994,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u52 (R u20 Z2666 20) 52),Z6769,(R u52 (R u20 Z2666 20) 52),(R u52 (R u20 Z2666 20) 52)⟩,⟨Z3539,Z7704,Z3539,Z3539⟩⟩,⟨⟨(R Z889 u22 22),(R Z5192 u78 78),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6194,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u49 Z2921 49),Z6920,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3747⟩,⟨⟨Z1155,Z5607,Z1155,Z1155⟩,⟨Z2198,Z6420,Z2198,Z2198⟩,⟨(R u63 Z3127 63),Z7242,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4134 u78 78) u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z4590 u38 38) u102 102),Z247,Z247⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5806 u38 38) u102 102),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2526 113),Z6660,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3300 127),Z7591,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R (R Z669 u73 73) u78 78),(R (R Z5102 u78 78) u90 90),(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6028,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2743 113),Z6812,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3589,Z7758,Z3589,Z3589⟩⟩,⟨⟨(R u52 (R u20 Z974 20) 52),(R (R Z5479 u38 38) u102 102),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1923,Z6226,Z1923,Z1923⟩,⟨Z2972,Z6995,Z2972,Z2972⟩,Z3793⟩,⟨⟨Z1236,Z5660,Z1236,Z1236⟩,⟨(R (R Z2264 u12 12) u42 42),Z6480,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3194,Z7266,Z3194,Z3194⟩,(R Z4186 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4410 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1293,Z5716,Z1293,Z1293⟩,⟨Z2343,Z6532,Z2343,Z2343⟩,⟨Z3225,Z7334,Z3225,Z3225⟩⟩,⟨⟨Z353,Z4685,Z353,Z353⟩,⟨Z1500,Z5867,Z1500,Z1500⟩,⟨(R u49 Z2549 49),Z6715,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,Z7644,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z751 79),(R Z5137 u78 78),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1796,Z6071,Z1796,Z1796⟩,⟨Z2806,Z6838,Z2806,Z2806⟩,Z3647⟩,⟨⟨(R u86 Z1059 86),(R Z5538 u90 90),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6288,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u127 Z3049 127),Z7191,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4466,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1366,(R (R Z5753 u38 38) u102 102),Z1366,Z1366⟩,⟨Z2401,Z6567,Z2401,Z2401⟩,⟨(R u127 Z3255 127),Z7411,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4757 u78 78),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1553,Z5966,Z1553,Z1553⟩,⟨(R u49 Z2608 49),Z6754,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3493,(R Z7681 u108 108),Z3493,Z3493⟩⟩,⟨⟨Z811,(R (R (R Z5160 u38 38) u78 78) u102 102),Z811,Z811⟩,⟨Z1822,Z6171,Z1822,Z1822⟩,⟨Z2859,Z6883,Z2859,Z2859⟩,Z3706⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),(R Z5573 u90 90),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u106 (R u74 Z2169 74) 106),Z6336,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u52 Z3091 52),Z7227,(R u52 Z3091 52),(R u52 Z3091 52)⟩,(R Z3994 u90 90)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4542,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u20 Z1396 20),Z5786,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u104 Z2494 104),(R Z6611 u108 108),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3272 63),Z7568,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R (R Z4859 u38 38) u102 102),(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨(R Z1631 u24 24),Z6000,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2701 49),Z6777,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3553,Z7722,Z3553,Z3553⟩⟩,⟨⟨Z936,(R Z5423 u90 90),Z936,Z936⟩,⟨(R Z1893 u38 38),Z6200,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2930 49),Z6962,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3759⟩,⟨⟨(R u88 Z1165 88),(R (R Z5617 u38 38) u102 102),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2214,Z6444,Z2214,Z2214⟩,⟨(R u127 Z3151 127),Z7247,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4604 u38 38) u102 102),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1465,(R (R Z5810 u38 38) u102 102),Z1465,Z1465⟩,⟨(R u113 Z2530 113),Z6672,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,Z7599,Z3320,Z3320⟩⟩,⟨⟨(R Z692 u10 10),(R (R (R (R Z5106 u38 38) u78 78) u90 90) u102 102),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1712,Z6040,Z1712,Z1712⟩,⟨Z2753,Z6818,Z2753,Z2753⟩,⟨Z3613,Z7768,Z3613,Z3613⟩⟩,⟨⟨(R u20 Z984 20),Z5506,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z2001 u40 40),Z6231,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2990 u42 42),Z7026,(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3814⟩,⟨⟨Z1247,Z5671,Z1247,Z1247⟩,⟨Z2295,Z6491,Z2295,Z2295⟩,⟨Z3200,Z7279,Z3200,Z3200⟩,(R (R Z4336 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27163 ok27163)
