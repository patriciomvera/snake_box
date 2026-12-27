import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s33590 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293515) (lf 129754318340146) (lf 57349)) (node (lf 1044936279962468488) (lf 837761893560287248) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15906414733) (lf 92365419823144) (lf 15906414733) (lf 15906414733)) (node (lf 16577896691) (lf 12819333180) (lf 16577896691) (lf 16577896691))) (node (node (lf 2885902347) (lf 3187075) (lf 9002857885863061717048) (lf 2885902347)) (node (lf 133603213598867) (lf 981870490875019292) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061472918) (lf 954863188238057518) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445145505848) (lf 1062957271447494724) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10268893331) (lf 963877533110681628) (lf 10268893331) (lf 10268893331)) (node (lf 1548349) (lf 10201333838) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 1116998268757852224) (lf 843877) (lf 843877)) (node (lf 1056879) (lf 8707745983091911983112) (lf 1056879) (lf 1056879))) (node (node (lf 1319067) (lf 107215269249088) (lf 1319067) (lf 1319067)) (node (lf 1459221259480481796) (lf 954868684588318748) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712016101) (lf 909801897895477256) (lf 16712016101) (lf 16712016101)) (node (lf 3277077) (lf 12348489748) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3293529) (lf 120958896275516) (lf 1597579)) (node (lf 129205167055019) (lf 1135001672419213328) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410953392339) (lf 1116985074618466344) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675405039932162148) (lf 14764728412) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 9887652990688889487364) (lf 13087473680) (lf 8707746011679214305340) (lf 9887652990688889487364)) (node (lf 93696104730989123407757334) (lf 1116985076766146600) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368537) (lf 116559910404142) (lf 14564368537) (lf 14564368537)) (node (lf 9187586568371679461560) (lf 1062960569982378058) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 972878685320454294) (lf 92365419511843) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685107357) (lf 1135026963066355802) (lf 12685107357) (lf 12685107357)) (node (lf 1990891) (lf 1116998268758130752) (lf 1990891) (lf 1990891)) (node (lf 2023663) (lf 7969741114352389636108) (lf 2023663) (lf 2023663))) (node (node (lf 4362346525) (lf 117661972848726) (lf 4362346525) (lf 4362346525)) (node (lf 1035945575395639430) (lf 9150566931048665137180) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772246187) (lf 1004410478438940684) (lf 15772246187) (lf 15772246187)) (node (lf 3326247) (lf 972880879511109652) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 134153707094086) (lf 2617319431)) (node (lf 11611234445) (lf 105558351282192) (lf 11611234445) (lf 11611234445)) (node (lf 134705007206611) (lf 9297978762848117375020) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980549861) (lf 1062972119552196658) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301739535) (lf 13087146000) (lf 9003074060844199149628) (lf 5301739535)) (node (lf 12953526455) (lf 864786796167823406) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956382669815962) (lf 864791190456238134) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 1099005865245966440) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111123) (lf 878307491996762156) (lf 14698111123) (lf 14698111123)) (node (lf 532543) (lf 756690505747988508) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 119860995424346) (lf 16443547845) (lf 16443547845)) (node (lf 17249050873) (lf 8117369110137863028748) (lf 17249050873) (lf 17249050873))) (node (node (lf 1876141) (lf 136347495694371) (lf 1876141) (lf 1876141)) (node (lf 1908953) (lf 9297933724652820332584) (lf 1908953) (lf 1908953)) (node (lf 139104127590573) (lf 122608700391444) (lf 139104127590573) (lf 139104127590573)) (node (lf 3326259) (lf 108862791794726) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9740061023700435124228) (lf 3441009) (lf 129757942218856) (lf 9740061023700435124228)) (node (lf 1071961176664260750) (lf 119853210615824) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106488855) (lf 116559776186412) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880279) (lf 1004418178241675324) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570207763) (lf 14228676760) (lf 8707854103567829532742) (lf 5570207763)) (node (lf 136902151184553) (lf 1135007171857055798) (lf 136902151184553) (lf 136902151184553)) (node (lf 139103053717661) (lf 9150449853951027707962) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067180221) (lf 97865662087176) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914654638221) (lf 116561320198190) (lf 103914654638221) (lf 103914654638221)) (node (lf 9445602264933595545760) (lf 783712103512260636) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15503777959) (lf 138546787516512) (lf 15503777959) (lf 15503777959)) (node (lf 3260681) (lf 8560172032700990390284) (lf 3260681) (lf 3260681))) (node (node (lf 1035923583082487942) (lf 10201333776) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1663173) (lf 7084387486198430908456) (lf 1663173) (lf 1663173)) (node (lf 13577380161132323242088) (lf 1004410480183771174) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3547567) (lf 118758665027626) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 90119) (lf 3539279) (lf 108863999754296) (lf 90119)) (node (lf 58827026571307) (lf 92366493253648) (lf 58827026571307) (lf 58827026571307)) (node (lf 43435743043599) (lf 116559507619880) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 14966882372) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403029131) (lf 3416479) (lf 9002893914660080746552) (lf 10403029131)) (node (lf 16443187379) (lf 1134992878205894684) (lf 16443187379) (lf 16443187379)) (node (lf 1549304248956297302) (lf 864786791201767470) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 136905775456441) (lf 1004418178912763974) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12282159251) (lf 1116999920441557020) (lf 12282159251) (lf 12282159251)) (node (lf 33539064438813) (lf 117661972496470) (lf 33539064438813) (lf 33539064438813)) (node (lf 876647) (lf 116561118232640) (lf 876647) (lf 876647)) (node (lf 974959) (lf 8707854069482969071624) (lf 974959) (lf 974959))) (node (node (lf 1826977) (lf 107215269396544) (lf 1826977) (lf 1826977)) (node (lf 1613957) (lf 864776897878818844) (lf 1613957) (lf 1613957)) (node (lf 1117020816129425576) (lf 1044940126038065160) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3473693) (lf 13556596756) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 108864805060676) (lf 1409359877)) (node (lf 1053944579064430763) (lf 95665028186128) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 133604958691475) (lf 9298275998224501112872) (lf 133604958691475) (lf 133604958691475)) (node (lf 136905641320661) (lf 15571083368) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 95118293049483) (lf 107213926793232) (lf 7969903270327254335548) (lf 95118293049483)) (node (lf 7010591510958326464662) (lf 837764098891923500) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 981880383795314734) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 1099000918718709842) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269787) (lf 92366493474856) (lf 1269787) (lf 1269787)) (node (lf 139100906021021) (lf 136349643374704) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 14227865678) (lf 1876069) (lf 1876069)) (node (lf 9445859000902036996286) (lf 103363488743436) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6510092321) (lf 14228676704) (lf 6510092321) (lf 6510092321)) (node (lf 13356277897) (lf 1134992876326748188) (lf 13356277897) (lf 13356277897)) (node (lf 62129722712109) (lf 1004421473555382284) (lf 62129722712109) (lf 62129722712109)) (node (lf 3326251) (lf 990899676335603732) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10134560903) (lf 3342691) (lf 134153975529546) (lf 10134560903)) (node (lf 15906349229) (lf 105559559241744) (lf 15906349229) (lf 15906349229)) (node (lf 134704738771141) (lf 9150422824656682041388) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023543) (lf 1004410481391730744) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 92369177608227) (lf 8707773037675025088580) (lf 11745222795)) (node (lf 106115288719529) (lf 95667712950318) (lf 106115288719529) (lf 106115288719529)) (node (lf 68725718605853) (lf 116560447143990) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732019261) (lf 6567671468958578475016) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8043618171440365453450) (lf 981879282807103532) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581247) (lf 6715389547731715719196) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 136353669906528) (lf 7047274567) (lf 7047274567)) (node (lf 3162371) (lf 8707691942095406694412) (lf 3162371) (lf 3162371))) (node (node (lf 88859811120685952419553314) (lf 138551552344176) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1044953874094915720) (lf 954858789788827688) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1957999) (lf 115455096930324) (lf 1957999) (lf 1957999)) (node (lf 3326265) (lf 134151559610406) (lf 3326265) (lf 3326265)))) (node (node (node (lf 92919001325703) (lf 3539313) (lf 7969840214434912895026) (lf 92919001325703)) (node (lf 63225878470707) (lf 138546787385360) (lf 63225878470707) (lf 63225878470707)) (node (lf 65426781003799) (lf 963864885774172204) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577650871) (lf 1044940129527726140) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161436819) (lf 10201464867) (lf 9003074068540780544074) (lf 14161436819)) (node (lf 1531963) (lf 1116994972370796602) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 1117009268303659066) (lf 794719) (lf 794719)) (node (lf 141304224653501) (lf 111059801817096) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 990879889489084556) (lf 116561320263734) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 565315) (lf 6863008536317934354460) (lf 565315) (lf 565315)) (node (lf 62129454243881) (lf 1004379691844468744) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195149) (lf 8117540246923703418892) (lf 3195149) (lf 3195149))) (node (node (lf 31338833174537) (lf 756690501989793808) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832722117) (lf 837761897184313384) (lf 14832722117) (lf 14832722117)) (node (lf 1657395039200723048) (lf 1004423674323501094) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3260741) (lf 134151828045866) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3293523) (lf 120958627840056) (lf 1106053)) (node (lf 90068884532266470469812234) (lf 819749693805658128) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12322920488879339913230) (lf 963862685677174824) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16309182643) (lf 13557555274) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476885643) (lf 3383707) (lf 8707908139066776682552) (lf 11476885643)) (node (lf 1548473) (lf 837761899868667944) (lf 1548473) (lf 1548473)) (node (lf 189124053827673) (lf 9298023799943902789678) (lf 189124053827673) (lf 189124053827673)) (node (lf 136905641238713) (lf 1044943978019749958) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429905047) (lf 878296496611885096) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311917) (lf 136353670168696) (lf 68723839311917) (lf 68723839311917)) (node (lf 106994141370981130044981282) (lf 963875880890449984) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105591) (lf 9003074032256896827400) (lf 2105591) (lf 2105591))) (node (node (lf 1826971) (lf 1116999922857476160) (lf 1826971) (lf 1826971)) (node (lf 56630687883271) (lf 85768350056476) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315742763) (lf 1099000913752653832) (lf 7315742763) (lf 7315742763)) (node (lf 3408159) (lf 15838576660) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 120959433146436) (lf 4630683653)) (node (lf 1417261) (lf 963870381587218448) (lf 1417261) (lf 1417261)) (node (lf 8929206034056162730178) (lf 9150368781461153497132) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662549) (lf 16375513183) (lf 16443662549) (lf 16443662549))) (node (node (lf 10537246853) (lf 105557411520528) (lf 8560262131081817030716) (lf 10537246853)) (node (lf 9076653868811560468630) (lf 963864888458526764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 1116988373153480750) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 1044953867785855064) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644179) (lf 1116999921246863400) (lf 3959644179) (lf 3959644179)) (node (lf 106115557073053) (lf 6420223628153316507676) (lf 106115557073053) (lf 106115557073053)) (node (lf 7852630117) (lf 117654187327566) (lf 7852630117) (lf 7852630117)) (node (lf 8658067553) (lf 115458116829196) (lf 8658067553) (lf 8658067553))) (node (node (lf 105563922071704) (lf 981902379597906006) (lf 105563922071704) (lf 105563922071704)) (node (lf 14564253833) (lf 6862963506918730334248) (lf 14564253833) (lf 14564253833)) (node (lf 68727060930605) (lf 1099000914021089292) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359023) (lf 990910671452045332) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3342697) (lf 134154512400466) (lf 13355835527)) (node (lf 25841409253391) (lf 14227718160) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098997070630109380) (lf 8043645201829859950636) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7986896983) (lf 1004421476508172344) (lf 7986896983) (lf 7986896983))) (node (node (lf 10035172900632860393480) (lf 94568201084972) (lf 8707854102468317904964) (lf 10035172900632860393480)) (node (lf 136901614297241) (lf 837769596450062390) (lf 136901614297241) (lf 136901614297241)) (node (lf 1567320846287716380) (lf 963870382258569270) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 68726792364093) (lf 9002641686692668473352) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237020685) (lf 94565516730412) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581121) (lf 7895981168451274506268) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 1135043459767304312) (lf 16040927463) (lf 16040927463)) (node (lf 3285391) (lf 7969840193544191967244) (lf 3285391) (lf 3285391))) (node (node (lf 127005338443943) (lf 94568200896528) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175328519692063694914) (lf 9297942731852075089960) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584210991) (lf 127556167467028) (lf 7584210991) (lf 7584210991)) (node (lf 3522875) (lf 7969840207837843128358) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10268778629) (lf 3277173) (lf 8707746006181656166450) (lf 10268778629)) (node (lf 11289920815357025861650) (lf 774704908015599644) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 103367511432038939215052822) (lf 981879284283686956) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440295481) (lf 1004411581708681284) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 151734014066692) (lf 138551552573564) (lf 8707908156658962727000) (lf 151734014066692)) (node (lf 94905178124558541550665754) (lf 963875883574804544) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 1135009369001033786) (lf 1827035) (lf 1827035)) (node (lf 139104127525053) (lf 129751499767816) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 990895282853224588) (lf 878307492936286266) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1614019) (lf 9150404801462079504412) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860044900) (lf 12818907144) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326221) (lf 9003074034455920082956) (lf 3326221) (lf 3326221))) (node (node (lf 12416524455) (lf 864776894657298448) (lf 12416524455) (lf 12416524455)) (node (lf 1810629) (lf 954868685393625128) (lf 1810629) (lf 1810629)) (node (lf 8255348851) (lf 945860936517435434) (lf 8255348851) (lf 8255348851)) (node (lf 3211591) (lf 8560262121186212380714) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3178841) (lf 107764756545596) (lf 1138823)) (node (lf 102815948431499) (lf 116559775629328) (lf 102815948431499) (lf 102815948431499)) (node (lf 12470512453668972421186) (lf 981877084186689576) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727597867109) (lf 14497079384) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1155085) (lf 3539327) (lf 7748515319844572790844) (lf 1155085)) (node (lf 134153036562610) (lf 963862689435271208) (lf 134153036562610) (lf 134153036562610)) (node (lf 16711885015) (lf 1135002771931119662) (lf 16711885015) (lf 16711885015)) (node (lf 136904835801273) (lf 972888576562495562) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 119307817394313) (lf 107213658636328) (lf 119307817394313) (lf 119307817394313)) (node (lf 106115557187757) (lf 1135024764043100246) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876163) (lf 9298140903429819285568) (lf 1876163) (lf 1876163)) (node (lf 2056439) (lf 972854491231715340) (lf 2056439) (lf 2056439))) (node (node (lf 1826959) (lf 13087014990) (lf 1826959) (lf 1826959)) (node (lf 12027736550504384708614) (lf 116558702444572) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726091) (lf 9396019212) (lf 15906726091) (lf 15906726091)) (node (lf 3162407) (lf 990889780730806292) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1613957) (lf 3473761) (lf 111063962566726) (lf 1613957)) (node (lf 59927477723149) (lf 116560715268112) (lf 59927477723149) (lf 59927477723149)) (node (lf 8929206034056095482002) (lf 954863188103839788) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641205973) (lf 1004411580500721714) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1171471) (lf 14228676624) (lf 8707854098070271393852) (lf 1171471)) (node (lf 66524279136297) (lf 1116987275789402156) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675210) (lf 9150422830154240180278) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 1044956066809110620) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361547) (lf 878301994438541356) (lf 10537361547) (lf 10537361547)) (node (lf 16980091053) (lf 756690504540028956) (lf 16980091053) (lf 16980091053)) (node (lf 16443580645) (lf 981902380738756694) (lf 16443580645) (lf 16443580645)) (node (lf 8658034753) (lf 129751768203276) (lf 8658034753) (lf 8658034753))) (node (node (lf 1417385) (lf 119859854442586) (lf 1417385) (lf 1417385)) (node (lf 1613961) (lf 8043555127638289121320) (lf 1613961) (lf 1613961)) (node (lf 16980484331) (lf 1826836) (lf 16980484331) (lf 16980484331)) (node (lf 3195187) (lf 97867675353126) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1122313) (lf 3309933) (lf 134154915053656) (lf 1122313)) (node (lf 11142328850567594819598) (lf 14227996688) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587207) (lf 116559775907884) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130803) (lf 882808887433527356) (lf 16712130803) (lf 16712130803))) (node (node (lf 1224996691971768328) (lf 107214867202106) (lf 7969903275824812474438) (lf 1224996691971768328)) (node (lf 12416524441) (lf 963870386016665654) (lf 12416524441) (lf 12416524441)) (node (lf 16980353243) (lf 954868686601584698) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672121417788) (lf 1062924286098046984) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280076) (lf 1135001672419401772) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705601568) (lf 9150359765465805717532) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911047) (lf 1117012562409160794) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 7305793435686459179020) (lf 3350935) (lf 3350935))) (node (node (lf 127005875364007) (lf 105563317338128) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772377291) (lf 954863187835404328) (lf 15772377291) (lf 15772377291)) (node (lf 16040943791) (lf 12819152934) (lf 16040943791) (lf 16040943791)) (node (lf 3440961) (lf 101166478721066) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1138699) (lf 3424633) (lf 7231970454783723536440) (lf 1138699)) (node (lf 12550824083) (lf 864776900563173404) (lf 12550824083) (lf 12550824083)) (node (lf 118211661586583) (lf 1135001672419639340) (lf 118211661586583) (lf 118211661586583)) (node (lf 66527500640313) (lf 1004421477313478724) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3691175955) (lf 878304192388087836) (lf 3691175955) (lf 3691175955)) (node (lf 9224227824150620029098) (lf 1116998270905679936) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12986944728738600517664) (lf 963875879145553984) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 9445872513899808129212) (lf 7231970428395444469768) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 188431) (lf 107214866743354) (lf 188431) (lf 188431)) (node (lf 1613893) (lf 837755300114546716) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860028456) (lf 1004406080123928584) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3522833) (lf 801734195516096532) (lf 3522833) (lf 3522833))) (node (node (lf 128104447402121) (lf 85769423388688) (lf 128104447402121) (lf 128104447402121)) (node (lf 1810573) (lf 864783494948585512) (lf 1810573) (lf 1810573)) (node (lf 7986896947) (lf 12819251250) (lf 7986896947) (lf 7986896947)) (node (lf 3162443) (lf 115460666966066) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 90117) (lf 3359055) (lf 134152364916786) (lf 90117)) (node (lf 1400875) (lf 864783491727163408) (lf 1400875) (lf 1400875)) (node (lf 15906611341) (lf 1116985074618318888) (lf 15906611341) (lf 15906611341)) (node (lf 16846332147) (lf 14966816828) (lf 16846332147) (lf 16846332147))) (node (node (lf 5033385995) (lf 3219847) (lf 7748515317645549535288) (lf 5033385995)) (node (lf 1089973376620322962) (lf 85772108300316) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9076798001593970114710) (lf 837765193437495342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554793) (lf 1062972120760156228) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10268893319) (lf 981891931620196380) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026797) (lf 10201464910) (lf 35738222026797) (lf 35738222026797)) (node (lf 876645) (lf 1135012667535769664) (lf 876645) (lf 876645)) (node (lf 1056863) (lf 9002893888271801679880) (lf 1056863) (lf 1056863))) (node (node (lf 1319063) (lf 116561320345664) (lf 1319063) (lf 1319063)) (node (lf 1459221259480481796) (lf 7896071240443822080028) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136904835899561) (lf 1004418174752014344) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293461) (lf 12616957972) (lf 3293461) (lf 3293461)))) (node (node (node (lf 873778601320824964) (lf 3342681) (lf 127555966140476) (lf 873778601320824964)) (node (lf 129204361715851) (lf 864786790262095888) (lf 129204361715851) (lf 129204361715851)) (node (lf 133605092925651) (lf 1134999473396383784) (lf 133605092925651) (lf 133605092925651)) (node (lf 1675407238955417700) (lf 14967079004) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 9887652997286160605194) (lf 107212852920336) (lf 7453376421863937851452) (lf 9887652997286160605194)) (node (lf 101717107957927) (lf 1134999475275661352) (lf 101717107957927) (lf 101717107957927)) (node (lf 136903762026649) (lf 1117009267498352686) (lf 136903762026649) (lf 136903762026649)) (node (lf 9445854497302006923448) (lf 1004421478253002834) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 972878684850667656) (lf 92365419733032) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16980091067) (lf 10201464928) (lf 16980091067) (lf 16980091067)) (node (lf 1925315) (lf 1135012667536048192) (lf 1925315) (lf 1925315)) (node (lf 2023647) (lf 93467883945996) (lf 2023647) (lf 2023647))) (node (node (lf 6509830173) (lf 119860996104282) (lf 6509830173) (lf 6509830173)) (node (lf 1630405) (lf 85769423945756) (lf 1630405) (lf 1630405)) (node (lf 9224444023324234301610) (lf 1004411577950584844) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162411) (lf 990895278289027092) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764803079) (lf 3228003) (lf 118760812511306) (lf 4764803079)) (node (lf 15906218155) (lf 116561117970448) (lf 15906218155) (lf 15906218155)) (node (lf 134704470319301) (lf 7896044227642150830124) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980549845) (lf 1099000916571226162) (lf 16980549845) (lf 16980549845))) (node (node (lf 3154239499) (lf 136352529055760) (lf 7969885260326791331908) (lf 3154239499)) (node (lf 12416639145) (lf 95667712802862) (lf 12416639145) (lf 12416639145)) (node (lf 1810525) (lf 864791191529979958) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 1099008066416705644) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627467) (lf 107213927071788) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 756690506821730332) (lf 516155) (lf 516155)) (node (lf 2007269) (lf 1117012568583372890) (lf 2007269) (lf 2007269)) (node (lf 17249050817) (lf 8707664920497642422284) (lf 17249050817) (lf 17249050817))) (node (node (lf 125355869667460) (lf 136352529055840) (lf 125355869667460) (lf 125355869667460)) (node (lf 1777801) (lf 6715398561528040243240) (lf 1777801) (lf 1777801)) (node (lf 15906676909) (lf 108858027065364) (lf 15906676909) (lf 15906676909)) (node (lf 3359031) (lf 118758396592166) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1188972292462395396) (lf 3457393) (lf 134155988795496) (lf 1188972292462395396)) (node (lf 1071961176664227982) (lf 1135026961187029008) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254295) (lf 1117009267364134956) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880247) (lf 972880879981101116) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570453523) (lf 117660831645782) (lf 9003074066341757288518) (lf 5570453523)) (node (lf 136902151184537) (lf 864793393237590074) (lf 136902151184537) (lf 136902151184537)) (node (lf 16980353181) (lf 9298023806540972556346) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719085) (lf 101164197019656) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506840682637) (lf 107214061436974) (lf 121506840682637) (lf 121506840682637)) (node (lf 1153027620231151776) (lf 783712104586002460) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9076870068535266164902) (lf 1135043453861691488) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293449) (lf 8707745985290935238668) (lf 3293449) (lf 3293449))) (node (node (lf 1035927981128999046) (lf 10201464848) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1810635) (lf 954865386858692648) (lf 1810635) (lf 1810635)) (node (lf 13577380161132323242088) (lf 1004411579695415334) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3178821) (lf 120957688315946) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155655) (lf 3162451) (lf 111063023042616) (lf 155655)) (node (lf 32438747488267) (lf 1116985074618007568) (lf 32438747488267) (lf 32438747488267)) (node (lf 12322920488879339946054) (lf 116559507750952) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577880243) (lf 13289119814) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476770955) (lf 3506557) (lf 8117459206319666413624) (lf 11476770955)) (node (lf 1548467) (lf 774711505085366312) (lf 1548467) (lf 1548467)) (node (lf 189122443157590) (lf 954868685796278318) (lf 189122443157590) (lf 189122443157590)) (node (lf 141303956283625) (lf 1004421477447696454) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642899) (lf 1135014318951071772) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860077) (lf 119860995752026) (lf 68723570860077) (lf 68723570860077)) (node (lf 942183) (lf 116561118363712) (lf 942183) (lf 942183)) (node (lf 909407) (lf 9003001974662858768392) (lf 909407) (lf 909407))) (node (node (lf 1269911) (lf 105560632983587) (lf 1269911) (lf 1269911)) (node (lf 1630279) (lf 9150449837458353291292) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 1044909887320743944) (lf 1925227) (lf 1925227)) (node (lf 3490077) (lf 14496235540) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3178845) (lf 111063828348996) (lf 4630585349)) (node (lf 1053937981860438154) (lf 1116988373152940048) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 133605361377491) (lf 783720898397323308) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114419) (lf 15839256684) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537246859) (lf 107214061027344) (lf 9002920938456868274236) (lf 10537246859)) (node (lf 9076653869361651925158) (lf 864785696656195628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398278219) (lf 95665028595758) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 990910671653404760) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946378259) (lf 107213658914856) (lf 1946378259) (lf 1946378259)) (node (lf 12953559213) (lf 138548666663024) (lf 12953559213) (lf 12953559213)) (node (lf 7315726437) (lf 14227996750) (lf 7315726437) (lf 7315726437)) (node (lf 2105473) (lf 107761535320076) (lf 2105473) (lf 2105473))) (node (node (lf 10805813401) (lf 14228676720) (lf 10805813401) (lf 10805813401)) (node (lf 1777863) (lf 9298275991627431346204) (lf 1777863) (lf 1777863)) (node (lf 68726792478765) (lf 990868890211549196) (lf 68726792478765) (lf 68726792478765)) (node (lf 3375405) (lf 1062957271447273492) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208302727) (lf 3178857) (lf 118761349382226) (lf 11208302727)) (node (lf 15906218125) (lf 105560632983568) (lf 15906218125) (lf 15906218125)) (node (lf 134705007206597) (lf 9297996777246626889772) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147495) (lf 1004411580903374904) (lf 8121147495) (lf 8121147495))) (node (node (lf 11745222791) (lf 92369177829416) (lf 8117540277710028996676) (lf 11745222791)) (node (lf 106115288719513) (lf 95667713081390) (lf 106115288719513) (lf 106115288719513)) (node (lf 68725987057693) (lf 116560447275062) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 6936606350433440595976) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286173) (lf 981891932693938220) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 7084324429206577840156) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 138552693194848) (lf 7047274535) (lf 7047274535)) (node (lf 3187075) (lf 7231970430594467725324) (lf 3187075) (lf 3187075))) (node (node (lf 88859811120682653817520134) (lf 1135043458626453624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 8043564134837543878696) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 118753631862804) (lf 7584211051) (lf 7584211051)) (node (lf 3359035) (lf 7231952430489609371686) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10268778631) (lf 3178869) (lf 8707709977384637136946) (lf 10268778631)) (node (lf 63225878437907) (lf 138546787516432) (lf 63225878437907) (lf 63225878437907)) (node (lf 65426780905495) (lf 9150548925446248644652) (lf 65426780905495) (lf 65426780905495)) (node (lf 9150697582724241866934) (lf 1062972120223285308) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 945853788618670227) (lf 10201464899) (lf 8560262143176444936274) (lf 945853788618670227)) (node (lf 33539064487979) (lf 1135009370880311354) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 1135023666813173818) (lf 778331) (lf 778331)) (node (lf 139104664527069) (lf 118756383326216) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990895282853224602) (lf 107214598307894) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 581699) (lf 7084369465202851627036) (lf 581699) (lf 581699)) (node (lf 66528037642341) (lf 74773166194696) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244301) (lf 8560280119092047478796) (lf 3244301) (lf 3244301))) (node (node (lf 57728185999399) (lf 774704900767711248) (lf 57728185999399) (lf 57728185999399)) (node (lf 13624713357) (lf 9150422822457658785832) (lf 13624713357) (lf 13624713357)) (node (lf 1657395039200706664) (lf 1099000915765919782) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3293509) (lf 8117396148228301717546) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 127555697705016) (lf 1138821)) (node (lf 102816082665643) (lf 837764092583575568) (lf 102816082665643) (lf 102816082665643)) (node (lf 100949364644899552838074382) (lf 963862686750916648) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224480056519836713138) (lf 14094426194) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624369291) (lf 3441023) (lf 9003074058645175894072) (lf 13624369291)) (node (lf 16443220153) (lf 864783497632940072) (lf 16443220153) (lf 16443220153)) (node (lf 14564384981) (lf 116559910125614) (lf 14564384981) (lf 14564384981)) (node (lf 136905641107641) (lf 1044943972181205062) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 101715094462601) (lf 864783491727163427) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723839311901) (lf 138552693424252) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892581) (lf 981890278326222912) (lf 1892581) (lf 1892581)) (node (lf 2105583) (lf 9395404812) (lf 2105583) (lf 2105583))) (node (node (lf 1237135) (lf 1135014321366990912) (lf 1237135) (lf 1237135)) (node (lf 12027736550504854511682) (lf 963886878959517724) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7181262891) (lf 1004393985764278284) (lf 7181262891) (lf 7181262891)) (node (lf 3473695) (lf 16375513108) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 127556503011396) (lf 9463472261)) (node (lf 33538124898317) (lf 1116992771199516688) (lf 33538124898317) (lf 33538124898317)) (node (lf 8043744303020015894674) (lf 9297942734051098345516) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028069) (lf 16376389748) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11610988677) (lf 105557613084688) (lf 8707836083671761879100) (lf 11610988677)) (node (lf 1515577) (lf 981879286968041516) (lf 1515577) (lf 1515577)) (node (lf 138003542139091) (lf 1135002771931398190) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599019) (lf 1062968266563772504) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107127827) (lf 1134999473395925027) (lf 6107127827) (lf 6107127827)) (node (lf 139101174472877) (lf 6715371533333206204444) (lf 139101174472877) (lf 139101174472877)) (node (lf 7315693637) (lf 119853210615886) (lf 7315693637) (lf 7315693637)) (node (lf 8658067521) (lf 118756651761676) (lf 8658067521) (lf 8658067521))) (node (node (lf 319523) (lf 117660831187030) (lf 319523) (lf 319523)) (node (lf 15637995657) (lf 7084324435803647606824) (lf 15637995657) (lf 15637995657)) (node (lf 13429788193594314408036) (lf 122606686879764) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506479) (lf 1044953867785797652) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208417415) (lf 3178861) (lf 120960775323736) (lf 11208417415)) (node (lf 11142112669538808283150) (lf 6443089936) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1098999269653364932) (lf 864785692898099244) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986896951) (lf 1044940129259290680) (lf 7986896951) (lf 7986896951))) (node (node (lf 1224988445433233416) (lf 107213927677996) (lf 8707908145663846449220) (lf 1224988445433233416)) (node (lf 12953526441) (lf 864791194214334518) (lf 12953526441) (lf 12953526441)) (node (lf 14832853205) (lf 1116992771199860790) (lf 14832853205) (lf 14832853205)) (node (lf 114852675792889672658419804) (lf 9126969352) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569877) (lf 107213927350316) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222010401) (lf 8043555121041219354652) (lf 35738222010401) (lf 35738222010401)) (node (lf 16577798375) (lf 9298140915524447191126) (lf 16577798375) (lf 16577798375)) (node (lf 3293443) (lf 8560136003903971360780) (lf 3293443) (lf 3293443))) (node (node (lf 100616656707719) (lf 95667712540688) (lf 100616656707719) (lf 100616656707719)) (node (lf 12175256455500754599946) (lf 6863008542915004121128) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449960495) (lf 127550328922132) (lf 7449960495) (lf 7449960495)) (node (lf 3350935) (lf 8707709970787567370278) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11342520453) (lf 3309941) (lf 8560262125584258891826) (lf 11342520453)) (node (lf 12550856883) (lf 783712107270357020) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748167) (lf 9298140892434703007788) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306077785) (lf 909834883244310596) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1243008891726479364) (lf 756690501989851164) (lf 9003056061838852423768) (lf 1243008891726479364)) (node (lf 94905178124558541550600218) (lf 981890282084319296) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 1135009369001164858) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345131228) (lf 134149546344456) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270351) (lf 107214866595898) (lf 270351) (lf 270351)) (node (lf 1630403) (lf 7084387479601361141788) (lf 1630403) (lf 1630403)) (node (lf 13282160193960349040680) (lf 14966390792) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3375377) (lf 11140382740) (lf 3375377) (lf 3375377))) (node (node (lf 11342766217) (lf 116558701756432) (lf 11342766217) (lf 11342766217)) (node (lf 1941701) (lf 7896071247040891846696) (lf 1941701) (lf 1941701)) (node (lf 7852679251) (lf 1044940128319766570) (lf 7852679251) (lf 7852679251)) (node (lf 3227975) (lf 101167015591986) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204359) (lf 3211609) (lf 108864268189756) (lf 1204359)) (node (lf 129205167038635) (lf 94564442800144) (lf 129205167038635) (lf 129205167038635)) (node (lf 12470404365078690807826) (lf 9150566937645734903848) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724936103172250681444) (lf 14496292952) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 15944059559947) (lf 13087473699) (lf 7969876248729490063420) (lf 15944059559947)) (node (lf 1499191) (lf 981877087944785960) (lf 1499191) (lf 1499191)) (node (lf 14564384921) (lf 963886880167477294) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812360920) (lf 1004421477716131914) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 119309428007049) (lf 116559507161123) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115557187741) (lf 119856968761434) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925351) (lf 105560633245760) (lf 1925351) (lf 1925351)) (node (lf 2056431) (lf 990868890009632780) (lf 2056431) (lf 2056431))) (node (node (lf 8191210140627507527822) (lf 13087146062) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15503909063) (lf 1117009266290393116) (lf 15503909063) (lf 15503909063)) (node (lf 15906726059) (lf 14966423564) (lf 15906726059) (lf 15906726059)) (node (lf 3211559) (lf 1062950674377408532) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3490145) (lf 118760544075846) (lf 1105927)) (node (lf 1351112876580225036) (lf 102262098051088) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 121510599237843) (lf 819749696624312364) (lf 121510599237843) (lf 121510599237843)) (node (lf 16712114405) (lf 1004418177570586674) (lf 16712114405) (lf 16712114405))) (node (node (lf 1140973579) (lf 117660831105040) (lf 9003002003250161090620) (lf 1140973579)) (node (lf 66524816023593) (lf 1135001674298916908) (lf 66524816023593) (lf 66524816023593)) (node (lf 8191345281055680184474) (lf 9297996782744185028662) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 1062970465587028060) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550643867) (lf 837764092583575587) (lf 12550643867) (lf 12550643867)) (node (lf 16980091037) (lf 954855490448588828) (lf 16980091037) (lf 16980091037)) (node (lf 1908965) (lf 117661972168790) (lf 1908965) (lf 1908965)) (node (lf 8657969249) (lf 134149814779916) (lf 8657969249) (lf 8657969249))) (node (node (lf 1384581) (lf 119859854573658) (lf 1384581) (lf 1384581)) (node (lf 15638143173) (lf 774711501327269928) (lf 15638143173) (lf 15638143173)) (node (lf 139104127639725) (lf 122607492284436) (lf 139104127639725) (lf 139104127639725)) (node (lf 3227955) (lf 101166210285606) (lf 3227955) (lf 3227955)))) (node (node (node (lf 22541129293831) (lf 3342701) (lf 127558113624156) (lf 22541129293831)) (node (lf 131403384971431) (lf 136353669906448) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426915254355) (lf 94564443078700) (lf 65426915254355) (lf 65426915254355)) (node (lf 16712130791) (lf 1004410481660166204) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 105563317338147) (lf 8117540278809540624454) (lf 1204243)) (node (lf 16711622825) (lf 100065759461430) (lf 16711622825) (lf 16711622825)) (node (lf 14832853149) (lf 8043645209526441345082) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245805) (lf 91268592222216) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 103914386186381) (lf 1135014320024813612) (lf 103914386186381) (lf 103914386186381)) (node (lf 11806492703664705568800) (lf 9297933718055750565916) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911015) (lf 1135026961187209306) (lf 16040911015) (lf 16040911015)) (node (lf 3178761) (lf 7453367388276404027404) (lf 3178761) (lf 3178761))) (node (node (lf 127005338427527) (lf 14228324368) (lf 127005338427527) (lf 127005338427527)) (node (lf 14698504331) (lf 819747497601056808) (lf 14698504331) (lf 14698504331)) (node (lf 16040911023) (lf 14966636582) (lf 16040911023) (lf 16040911023)) (node (lf 3473729) (lf 103365502009386) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2885787659) (lf 3449251) (lf 7969840217733447778360) (lf 2885787659)) (node (lf 16308986035) (lf 85772108152860) (lf 16308986035) (lf 16308986035)) (node (lf 9076798002144061571270) (lf 1116987273641852972) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445950943320) (lf 990899676537126980) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5838659603) (lf 878307490923020316) (lf 5838659603) (lf 5838659603)) (node (lf 9224227824150620029082) (lf 1135012669415194688) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471084095537184) (lf 981890277923471424) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9335178535360133824700) (lf 8117414143935113560072) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 516111) (lf 107214866874426) (lf 516111) (lf 516111)) (node (lf 178127595151426) (lf 9150422815860589019164) (lf 178127595151426) (lf 178127595151426)) (node (lf 16712016103) (lf 882780300131205128) (lf 16712016103) (lf 16712016103)) (node (lf 3178773) (lf 882798990016725012) (lf 3178773) (lf 3178773))) (node (node (lf 12416524425) (lf 1134992876326060048) (lf 12416524425) (lf 12416524425)) (node (lf 1941645) (lf 9150449844055423057960) (lf 1941645) (lf 1941645)) (node (lf 8255332435) (lf 14966734898) (lf 8255332435) (lf 8255332435)) (node (lf 3195211) (lf 118759201898546) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155653) (lf 3457359) (lf 103366441533496) (lf 155653)) (node (lf 32438747504683) (lf 116559507161104) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062970471896088716) (lf 1134999473396236328) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16443662547) (lf 13154902084) (lf 16443662547) (lf 16443662547))) (node (node (lf 5033517067) (lf 3375485) (lf 8560172056890246201400) (lf 5033517067)) (node (lf 12685090995) (lf 85772108431388) (lf 12685090995) (lf 12685090995)) (node (lf 1777753) (lf 954865387261345838) (lf 1777753) (lf 1777753)) (node (lf 136905775554777) (lf 1099000917779185732) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12282175639) (lf 107212853477404) (lf 12282175639) (lf 12282175639)) (node (lf 35738222026781) (lf 136349643374670) (lf 35738222026781) (lf 35738222026781)) (node (lf 942181) (lf 963886881375436864) (lf 942181) (lf 942181)) (node (lf 1007727) (lf 9002920909869565952008) (lf 1007727) (lf 1007727))) (node (node (lf 1319055) (lf 963877535526600768) (lf 1319055) (lf 1319055)) (node (lf 1745093) (lf 8043645193033766928412) (lf 1745093) (lf 1745093)) (node (lf 15638241449) (lf 1004421473286946824) (lf 15638241449) (lf 15638241449)) (node (lf 3326229) (lf 13153894420) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1089541) (lf 3359067) (lf 129754989428796) (lf 1089541)) (node (lf 129205167022219) (lf 116559909863440) (lf 129205167022219) (lf 129205167022219)) (node (lf 118211795902611) (lf 1116985074618597416) (lf 118211795902611) (lf 118211795902611)) (node (lf 1675407239156768868) (lf 15570821224) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 9887652997285959254020) (lf 107213658325008) (lf 7969885255928744820796) (lf 9887652997285959254020)) (node (lf 101717107859607) (lf 783720903363379244) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711884953) (lf 1135023666007867438) (lf 16711884953) (lf 16711884953)) (node (lf 9445854496202495295672) (lf 1004423677276291154) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 7969822190145161576584) (lf 107213658783784) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103916399599773) (lf 136349643374688) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990851) (lf 9298276011418640646208) (lf 1990851) (lf 1990851)) (node (lf 2023615) (lf 97865930522636) (lf 2023615) (lf 2023615))) (node (node (lf 4362346513) (lf 14227865635) (lf 4362346513) (lf 4362346513)) (node (lf 14564253893) (lf 1116978477548699676) (lf 14564253893) (lf 14564253893)) (node (lf 1941613) (lf 909804096918732812) (lf 1941613) (lf 1941613)) (node (lf 3244331) (lf 1062952873400696852) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4765048839) (lf 3260771) (lf 120959835799626) (lf 4765048839)) (node (lf 103915460059277) (lf 963875879145439248) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510599237829) (lf 837764095133827116) (lf 121510599237829) (lf 121510599237829)) (node (lf 16443547861) (lf 1004406083345154104) (lf 16443547861) (lf 16443547861))) (node (node (lf 3154239495) (lf 138551552344080) (lf 8707755023276515573828) (lf 3154239495)) (node (lf 12416639129) (lf 116559910731822) (lf 12416639129) (lf 12416639129)) (node (lf 68725987057755) (lf 100062001217590) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 630578715964833800) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 116561320181804) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 9150341751067296202780) (lf 516151) (lf 516151)) (node (lf 1876165) (lf 1135026967092887642) (lf 1876165) (lf 1876165)) (node (lf 17249018049) (lf 7231952416195958210572) (lf 17249018049) (lf 17249018049))) (node (node (lf 1368103) (lf 138551552344160) (lf 1368103) (lf 1368103)) (node (lf 1908873) (lf 6862972514117985091624) (lf 1908873) (lf 1908873)) (node (lf 16980484269) (lf 122608834625556) (lf 16980484269) (lf 16980484269)) (node (lf 3424567) (lf 127554489745446) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1188972292932182022) (lf 3482023) (lf 134156257230956) (lf 1188972292932182022)) (node (lf 8781505959233624260750) (lf 7516979216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426781003847) (lf 1135023665873649708) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781975) (lf 1004421476776607804) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 119859854901338) (lf 8560262138778398425162) (lf 14161207443)) (node (lf 136901614182553) (lf 116560716038202) (lf 136901614182553) (lf 136901614182553)) (node (lf 1135028616763703452) (lf 116560715579450) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224719037) (lf 103363220307976) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121508719763613) (lf 1116999921649516590) (lf 121508719763613) (lf 121508719763613)) (node (lf 1153027620231119008) (lf 9150368772665060474908) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1908841) (lf 1135043453861691504) (lf 1908841) (lf 1908841)) (node (lf 3326217) (lf 7969885229540465754124) (lf 3326217) (lf 3326217))) (node (node (lf 1035927981531652230) (lf 136349643374608) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1941707) (lf 7896044225443127574568) (lf 1941707) (lf 1941707)) (node (lf 1657386792662171752) (lf 1004418176765280294) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3195205) (lf 127554758180906) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155659) (lf 3227987) (lf 115461069619256) (lf 155659)) (node (lf 58827831894059) (lf 1134999473395925008) (lf 58827831894059) (lf 58827831894059)) (node (lf 12322848423038629232654) (lf 1117009267095699496) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16846315731) (lf 13288333382) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624254603) (lf 3539325) (lf 8707755016679445807160) (lf 13624254603)) (node (lf 16443220147) (lf 783718704340123688) (lf 16443220147) (lf 16443220147)) (node (lf 189124053770326) (lf 864786792409727022) (lf 189124053770326) (lf 189124053770326)) (node (lf 141303956283609) (lf 990900776048754758) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12282159239) (lf 774711497837576227) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860061) (lf 14228324448) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 1117009268706312256) (lf 942187) (lf 942187)) (node (lf 115457138689183988937637950) (lf 8707908112678497615880) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269903) (lf 105560633008192) (lf 1269903) (lf 1269903)) (node (lf 56630687948871) (lf 9298023790048298139676) (lf 56630687948871) (lf 56630687948871)) (node (lf 8255283307) (lf 1062924286098661384) (lf 8255283307) (lf 8255283307)) (node (lf 3522845) (lf 14764703764) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3244381) (lf 115461874925636) (lf 1409392645)) (node (lf 1053944578930204810) (lf 864791188308672528) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 120410953375891) (lf 954858790057263148) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664576213) (lf 15839518828) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11610988683) (lf 107214597963792) (lf 7969939299124273365052) (lf 11610988683)) (node (lf 9076653869361651925142) (lf 94568201175084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 67626072694859) (lf 1116988373153349678) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255332411) (lf 1004423677678944344) (lf 8255332411) (lf 8255332411))) (node (node (lf 3959660571) (lf 1116985074618007587) (lf 3959660571) (lf 3959660571)) (node (lf 12953559197) (lf 1135043455740772472) (lf 12953559197) (lf 12953559197)) (node (lf 7852597349) (lf 136353669906510) (lf 7852597349) (lf 7852597349)) (node (lf 8658067577) (lf 108861046964236) (lf 8658067577) (lf 8658067577))) (node (node (lf 12953329821) (lf 136353670520952) (lf 12953329821) (lf 12953329821)) (node (lf 1908935) (lf 6420241649148895789096) (lf 1908935) (lf 1908935)) (node (lf 68727060930661) (lf 1004423672578670604) (lf 68727060930661) (lf 68727060930661)) (node (lf 3457325) (lf 990902974870536212) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355786375) (lf 3211625) (lf 127557442535506) (lf 13355786375)) (node (lf 1062952877763674252) (lf 1116998268757737488) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9003002018649834406084) (lf 864785691690139692) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147479) (lf 1004418177973239864) (lf 8121147479) (lf 8121147479))) (node (node (lf 9346855575561) (lf 107213659242536) (lf 8560262135479863541828) (lf 9346855575561)) (node (lf 136902151184567) (lf 1116988375301029934) (lf 136902151184567) (lf 136902151184567)) (node (lf 1567320846489067610) (lf 1117009268035223606) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727329366077) (lf 7231754255613330292744) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51129237069845) (lf 107213927219244) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564855) (lf 774704903049543708) (lf 1564855) (lf 1564855)) (node (lf 7449927751) (lf 136353669906544) (lf 7449927751) (lf 7449927751)) (node (lf 3195139) (lf 7305757406889440149516) (lf 3195139) (lf 3195139))) (node (node (lf 100617059377319) (lf 85772107743248) (lf 100617059377319) (lf 100617059377319)) (node (lf 58829979639883) (lf 783718700582027304) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211047) (lf 122610042732564) (lf 7584211047) (lf 7584211047)) (node (lf 3391803) (lf 8707691956389057855526) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11342520455) (lf 3195253) (lf 7453367409167124955186) (lf 11342520455)) (node (lf 11289668611578869858322) (lf 1135043453861691408) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 103367511432038939215151174) (lf 9298122878036193493036) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 1099000917242314812) (lf 2039929) (lf 2039929))) (node (node (lf 1243008891726479364) (lf 13087473776) (lf 8707836095766389784658) (lf 1243008891726479364)) (node (lf 67623924883483) (lf 105563317452864) (lf 67623924883483) (lf 67623924883483)) (node (lf 778327) (lf 9298122885732774887482) (lf 778327) (lf 778327)) (node (lf 139104664527037) (lf 120955406614536) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8117414157133615939724) (lf 107214598438966) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 614467) (lf 954863187030097948) (lf 614467) (lf 614467)) (node (lf 62129454227497) (lf 122604673466376) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260685) (lf 8707854071681992327180) (lf 3260685) (lf 3260685))) (node (node (lf 57727112241161) (lf 783712100156669968) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906611403) (lf 9297996775047603634216) (lf 15906611403) (lf 15906611403)) (node (lf 1990771) (lf 12819185706) (lf 1990771) (lf 1990771)) (node (lf 3342661) (lf 7969840210036866383914) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 129754720993336) (lf 1204357)) (node (lf 96218878664843) (lf 864785690750451728) (lf 96218878664843) (lf 96218878664843)) (node (lf 1728595) (lf 9150548923247225389096) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 14966997074) (lf 2007157) (lf 2007157))) (node (node (lf 13624500363) (lf 3473791) (lf 7305793462074738245692) (lf 13624500363)) (node (lf 2007225) (lf 92369177919528) (lf 2007225) (lf 2007225)) (node (lf 136903762043093) (lf 95663954706478) (lf 136903762043093) (lf 136903762043093)) (node (lf 141303956185305) (lf 1062958370959122502) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 119307280507017) (lf 864783491928686632) (lf 119307280507017) (lf 119307280507017)) (node (lf 68723570745373) (lf 117657945636950) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925349) (lf 981890279399964736) (lf 1925349) (lf 1925349)) (node (lf 2105567) (lf 801717702841499660) (lf 2105567) (lf 2105567))) (node (node (lf 1564823) (lf 14228676686) (lf 1564823) (lf 1564823)) (node (lf 12027664488512300269574) (lf 981901277469032476) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040960235) (lf 9395757068) (lf 16040960235) (lf 16040960235)) (node (lf 3490079) (lf 882803388063301652) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122437) (lf 3408225) (lf 129755526299716) (lf 1122437)) (node (lf 59927477723179) (lf 1135007169977434128) (lf 59927477723179) (lf 59927477723179)) (node (lf 8929188018558074372242) (lf 6863008545114027376684) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028053) (lf 1004403883919212594) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 11611119757) (lf 107215269134352) (lf 9002983988851651575868) (lf 11611119757)) (node (lf 35737953558569) (lf 94568201322540) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733439131) (lf 9298276001523035996206) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599003) (lf 1062972122102333528) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 1134999473396146216) (lf 6107389979) (lf 6107389979)) (node (lf 139101174472861) (lf 6862945485923151052828) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852564549) (lf 7516979278) (lf 7852564549) (lf 7852564549)) (node (lf 8658034801) (lf 120955675049996) (lf 8658034801) (lf 8658034801))) (node (node (lf 352291) (lf 1117010368419266646) (lf 352291) (lf 352291)) (node (lf 1777861) (lf 774711500119310376) (lf 1777861) (lf 1777861)) (node (lf 13429734148749317144620) (lf 105014769303572) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3522863) (lf 1098997064119549972) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 127557845188696) (lf 13356032135)) (node (lf 11142328850567594852390) (lf 117661971955728) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1098999269854716100) (lf 864785693971841068) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 7986798647) (lf 1062950674377728056) (lf 7986798647) (lf 7986798647))) (node (node (lf 1224996691971784716) (lf 107214061895726) (lf 9003056050843736145988) (lf 1224996691971784716)) (node (lf 12953526425) (lf 100065759313974) (lf 12953526425) (lf 12953526425)) (node (lf 139103053766869) (lf 9298276005921082507318) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792889672658419772) (lf 846751500763037704) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569869) (lf 1116999921515298860) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601592) (lf 774704904257503260) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638257863) (lf 1117010363385905238) (lf 15638257863) (lf 15638257863)) (node (lf 3318163) (lf 8707709956493916209164) (lf 3318163) (lf 3318163))) (node (node (lf 127005875314855) (lf 100065759117328) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175328513094792527882) (lf 7084369471799921393704) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449927727) (lf 129749620613140) (lf 7449927727) (lf 7449927727)) (node (lf 3375425) (lf 8707908129171172032550) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11342651529) (lf 3342709) (lf 8707836078174203740210) (lf 11342651529)) (node (lf 12282388627) (lf 819740904289386524) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 94565516967980) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528306077753) (lf 1004413780731969604) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 151734483853316) (lf 756690503801831452) (lf 9003074076237361938520) (lf 151734483853316)) (node (lf 102816351084699) (lf 105563317600320) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555800609) (lf 9298276008120105762874) (lf 53332555800609) (lf 53332555800609)) (node (lf 9445872513900345131196) (lf 8707664918298619166728) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 221207) (lf 116561320296506) (lf 221207) (lf 221207)) (node (lf 1663171) (lf 954865386053386268) (lf 1663171) (lf 1663171)) (node (lf 13282196222757368004648) (lf 1004400582565707784) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3457297) (lf 972868784883023892) (lf 3457297) (lf 3457297))) (node (node (lf 15637749927) (lf 981870486713761808) (lf 15637749927) (lf 15637749927)) (node (lf 1613965) (lf 8043645199630836695080) (lf 1613965) (lf 1613965)) (node (lf 7852679219) (lf 1062972119015325738) (lf 7852679219) (lf 7852679219)) (node (lf 3260743) (lf 103366038880306) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597575) (lf 3227993) (lf 111063291478076) (lf 1597575)) (node (lf 129204227498123) (lf 94565516541968) (lf 129204227498123) (lf 129204227498123)) (node (lf 12470512451469747699730) (lf 9298140890235679752232) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724936103172250681444) (lf 14967046232) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 15944059559941) (lf 14228676643) (lf 8117450201319434911804) (lf 15944059559941)) (node (lf 31339772796967) (lf 92369178066984) (lf 31339772796967) (lf 31339772796967)) (node (lf 136903762043033) (lf 981901278676992046) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445854497302812360888) (lf 990902975072010314) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 828750302635278472) (lf 116559507382312) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 139101174472891) (lf 119856968892506) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990887) (lf 1116998268757999680) (lf 1990887) (lf 1990887)) (node (lf 2056415) (lf 91268860657676) (lf 2056415) (lf 2056415))) (node (node (lf 1318945) (lf 136352529055822) (lf 1318945) (lf 1318945)) (node (lf 14430036103) (lf 1135023664799907868) (lf 14430036103) (lf 14430036103)) (node (lf 16040943787) (lf 1004400582834143244) (lf 16040943787) (lf 16040943787)) (node (lf 3227943) (lf 891816085010481172) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 120959567364166) (lf 1006706695)) (node (lf 11068532865973856059404) (lf 1116994970222805008) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 134704738771155) (lf 819749697698054188) (lf 134704738771155) (lf 134704738771155)) (node (lf 16712114389) (lf 1004421476105519154) (lf 16712114389) (lf 16712114389))) (node (node (lf 1140973575) (lf 119859854393360) (lf 8707908141265799938108) (lf 1140973575)) (node (lf 1405189058732695606) (lf 819750799894036526) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 9224371956933029675162) (lf 864791189248278582) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 1062977068226936936) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698127515) (lf 837764093187670060) (lf 14698127515) (lf 14698127515)) (node (lf 139100905906333) (lf 7895963154052764991516) (lf 139100905906333) (lf 139100905906333)) (node (lf 16443613413) (lf 1135024768069632086) (lf 16443613413) (lf 16443613413)) (node (lf 8657969217) (lf 6936777489418304241676) (lf 8657969217) (lf 8657969217))) (node (node (lf 1876137) (lf 1135026965952036954) (lf 1876137) (lf 1876137)) (node (lf 14564237449) (lf 774711502401011752) (lf 14564237449) (lf 14564237449)) (node (lf 15906726061) (lf 122607894986772) (lf 15906726061) (lf 15906726061)) (node (lf 3277107) (lf 103365233573926) (lf 3277107) (lf 3277107)))) (node (node (node (lf 22541129293829) (lf 3285391) (lf 129757136912476) (lf 22541129293829)) (node (lf 855780147877691534) (lf 138552693194768) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106587159) (lf 963886880033259564) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130775) (lf 891816086688284732) (lf 16712130775) (lf 16712130775))) (node (node (lf 1543675923) (lf 107215269855296) (lf 8560262136579375169606) (lf 1543675923)) (node (lf 16711622809) (lf 100065759592502) (lf 16711622809) (lf 16711622809)) (node (lf 16980353237) (lf 864793389479493690) (lf 16980353237) (lf 16980353237)) (node (lf 139105067245757) (lf 8707610875103090622472) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121506572230797) (lf 878307492130979886) (lf 121506572230797) (lf 121506572230797)) (node (lf 869299194305118368) (lf 783712102304301084) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577781959) (lf 9298276025712291807322) (lf 16577781959) (lf 16577781959)) (node (lf 3211529) (lf 7969876222341210996748) (lf 3211529) (lf 3211529))) (node (node (lf 819750800968704134) (lf 117657945423888) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 15772246155) (lf 819747498674798632) (lf 15772246155) (lf 15772246155)) (node (lf 131407344877742) (lf 1004400584578973734) (lf 131407344877742) (lf 131407344877742)) (node (lf 3506497) (lf 107763548586026) (lf 3506497) (lf 3506497)))) (node (node (node (lf 5033271307) (lf 3473785) (lf 8117414170323392626744) (lf 5033271307)) (node (lf 102816619585683) (lf 116558702772252) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191327264458147414166) (lf 1135001672419770412) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445950943288) (lf 1044942878508122180) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838659591) (lf 107212853329948) (lf 5838659591) (lf 5838659591)) (node (lf 9224227824150619963546) (lf 14228324430) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12987084341976450695200) (lf 105559559356480) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872510601273245884) (lf 8707709954294892953608) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 778255) (lf 105558351282211) (lf 778255) (lf 778255)) (node (lf 178125514752004) (lf 9297996768450533867548) (lf 178125514752004) (lf 178125514752004)) (node (lf 136904835915945) (lf 1004410478170505224) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195157) (lf 909820588183601172) (lf 3195157) (lf 3195157))) (node (node (lf 15637881001) (lf 774711497837576208) (lf 15637881001) (lf 15637881001)) (node (lf 15906611397) (lf 9298023796645367906344) (lf 15906611397) (lf 15906611397)) (node (lf 8255332403) (lf 12819300408) (lf 8255332403) (lf 8255332403)) (node (lf 3244363) (lf 120958225186866) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 286725) (lf 3490127) (lf 107764488110136) (lf 286725)) (node (lf 25841543503883) (lf 92365419511824) (lf 25841543503883) (lf 25841543503883)) (node (lf 61028197556295) (lf 981901278274338856) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 13154115652) (lf 16443662515) (lf 16443662515))) (node (node (lf 9597722763) (lf 3391869) (lf 8707746009480191049784) (lf 9597722763)) (node (lf 1515699) (lf 1116978479696379932) (lf 1515699) (lf 1515699)) (node (lf 66526963769431) (lf 9150422825756193669166) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775456473) (lf 909835982755938374) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14429659287) (lf 107212853608476) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311931) (lf 138548666662990) (lf 68723839311931) (lf 68723839311931)) (node (lf 827427) (lf 981901279884951616) (lf 827427) (lf 827427)) (node (lf 1007711) (lf 8117540244724680163336) (lf 1007711) (lf 1007711))) (node (node (lf 1564833) (lf 981891934036115520) (lf 1564833) (lf 1564833)) (node (lf 1876165) (lf 864776896805077020) (lf 1876165) (lf 1876165)) (node (lf 16712016041) (lf 990866691188293640) (lf 16712016041) (lf 16712016041)) (node (lf 3391773) (lf 13288128532) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3391835) (lf 134153036005436) (lf 872488965)) (node (lf 837765199746654346) (lf 95663954444304) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 120410819158163) (lf 1134999473396514856) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028083) (lf 15570108511) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9887652997286160605188) (lf 94562496643088) (lf 9002902924058358759484) (lf 9887652997286160605188)) (node (lf 135801968418983) (lf 819749700382408748) (lf 135801968418983) (lf 135801968418983)) (node (lf 1117012018962530456) (lf 963865985285799982) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 2056315) (lf 1062972121699680338) (lf 2056315) (lf 2056315))) (node (node (lf 972878685320454280) (lf 92366493253667) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 139100906021037) (lf 138548666663008) (lf 139100906021037) (lf 139100906021037)) (node (lf 1089999768121016514) (lf 119860995244110) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1958111) (lf 101164465455116) (lf 1958111) (lf 1958111))) (node (node (lf 6509830161) (lf 14227865667) (lf 6509830161) (lf 6509830161)) (node (lf 15637995717) (lf 1134992876326617116) (lf 15637995717) (lf 15637995717)) (node (lf 68727060930667) (lf 1004418175020449804) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309867) (lf 909834881834975252) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 127556905664586) (lf 9597689991)) (node (lf 12684992653) (lf 981890277923356688) (lf 12684992653) (lf 12684992653)) (node (lf 134705007239381) (lf 837764096207568940) (lf 134705007239381) (lf 134705007239381)) (node (lf 9298276040563618513108) (lf 882806688410271800) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5301985295) (lf 107212853936156) (lf 7969903274725300846660) (lf 5301985295)) (node (lf 16711622839) (lf 963865987970154542) (lf 16711622839) (lf 16711622839)) (node (lf 53332555816989) (lf 1116992771199713334) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732019293) (lf 76974940848136) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14698373275) (lf 963877534184423468) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 9297915703657241051164) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 14227996768) (lf 1892455) (lf 1892455)) (node (lf 141304157634752) (lf 8117396131735627300876) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 30239724216359) (lf 136352529055856) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638143113) (lf 7084333443002902364200) (lf 15638143113) (lf 15638143113)) (node (lf 1135037413930598572) (lf 111057050353684) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3178809) (lf 129753513033766) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1188972292932182020) (lf 3506545) (lf 7231970451485188653106) (lf 1188972292932182020)) (node (lf 1466419) (lf 136347495694352) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 963864884700430380) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781943) (lf 1004423675799896124) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 13087473760) (lf 8707854105766852788298) (lf 14161240211)) (node (lf 9150449853405433495704) (lf 102264782716986) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1826911) (lf 116560715710522) (lf 1826911) (lf 1826911)) (node (lf 141304224653533) (lf 107761266884616) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 846764701413228684) (lf 878307492667850806) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1597507) (lf 9297942725255005323292) (lf 1597507) (lf 1597507)) (node (lf 66528037642343) (lf 122609640030271) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178765) (lf 8117477196528920117260) (lf 3178765) (lf 3178765))) (node (node (lf 1384489) (lf 138548666662928) (lf 1384489) (lf 1384489)) (node (lf 1663117) (lf 837761896110571560) (lf 1663117) (lf 1663117)) (node (lf 1657395039200723052) (lf 1004421475300212774) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3227973) (lf 129753781469226) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277139) (lf 118759604551736) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 783720896249823248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12322920488879339945998) (lf 1135023665605214248) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315699) (lf 14966898758) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476787339) (lf 3359103) (lf 8117513249515194957880) (lf 11476787339)) (node (lf 2007219) (lf 819747501359153192) (lf 2007219) (lf 2007219)) (node (lf 1549304248956297302) (lf 864786793483468846) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 136905641238745) (lf 1004423676470984774) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14429642887) (lf 774711499381112872) (lf 14429642887) (lf 14429642887)) (node (lf 35738221912093) (lf 14228324464) (lf 35738221912093) (lf 35738221912093)) (node (lf 942115) (lf 1135023667215827008) (lf 942115) (lf 942115)) (node (lf 2105595) (lf 9003056017858387312648) (lf 2105595) (lf 2105595))) (node (node (lf 1564827) (lf 107215269527616) (lf 1564827) (lf 1564827)) (node (lf 47834057990151) (lf 116558702166044) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742795) (lf 1062972116733624328) (lf 7315742795) (lf 7315742795)) (node (lf 3359007) (lf 15570108436) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630618117) (lf 3277149) (lf 118760409858116) (lf 4630618117)) (node (lf 1053944579064422538) (lf 116560446799888) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133605092909203) (lf 783720899605282860) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980549875) (lf 16376127604) (lf 16980549875) (lf 16980549875))) (node (node (lf 95118293049477) (lf 107214866432016) (lf 8117540273311982485564) (lf 95118293049477)) (node (lf 9076653869361651826838) (lf 116559776514092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 1135002771931267118) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 1044953867785797695) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 1116985074618228776) (lf 6107144219) (lf 6107144219)) (node (lf 16980123837) (lf 6346436651858344083484) (lf 16980123837) (lf 16980123837)) (node (lf 7047258181) (lf 138552693194830) (lf 7047258181) (lf 7047258181)) (node (lf 8658067569) (lf 111060070252556) (lf 8658067569) (lf 8658067569))) (node (node (lf 12953329817) (lf 138552693776508) (lf 12953329817) (lf 12953329817)) (node (lf 1630345) (lf 6715389554328785485864) (lf 1630345) (lf 1630345)) (node (lf 62129722662957) (lf 1062926485121916940) (lf 62129722662957) (lf 62129722662957)) (node (lf 3506477) (lf 990907372917112852) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 129756465823826) (lf 11208351879)) (node (lf 1433647) (lf 1135012667535654928) (lf 1433647) (lf 1433647)) (node (lf 990910679573217476) (lf 954868685662060588) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8121147447) (lf 972882535221231672) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143082815497) (lf 94568200896547) (lf 8707836088069808390212) (lf 18143082815497)) (node (lf 101717107875993) (lf 1135002773810544686) (lf 101717107875993) (lf 101717107875993)) (node (lf 1567305453124927516) (lf 1135023666544738358) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 68727329235005) (lf 8117197971152999383048) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537050976269) (lf 94565516541987) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564847) (lf 954857689471877148) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 138552693194864) (lf 6912794663) (lf 6912794663)) (node (lf 3219847) (lf 7748479264659274694668) (lf 3219847) (lf 3219847))) (node (node (lf 96218610196615) (lf 92369177608208) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033081278475) (lf 9150368779262130241576) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211023) (lf 120952655151124) (lf 7584211023) (lf 7584211023)) (node (lf 3506491) (lf 7231970444888118886438) (lf 3506491) (lf 3506491)))) (node (node (node (lf 92919001325701) (lf 3228021) (lf 8117450195821876772914) (lf 92919001325701)) (node (lf 11289920813158002606098) (lf 756690509506084892) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 103367511432038939215151126) (lf 981879283209945132) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440295513) (lf 891820484734795844) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 151734483853330) (lf 136352529318008) (lf 8560280160873489334360) (lf 151734483853330)) (node (lf 94902964506261946789871642) (lf 116561118691392) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778319) (lf 9298140900131284402234) (lf 778319) (lf 778319)) (node (lf 139104664395965) (lf 127552476479496) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 990895282651873420) (lf 1116999922186387510) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 680003) (lf 819740900531290140) (lf 680003) (lf 680003)) (node (lf 66528037642281) (lf 1004393985495842824) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293453) (lf 9003001976861882023948) (lf 3293453) (lf 3293453))) (node (node (lf 57728185999369) (lf 837755296490422288) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832722061) (lf 864783492666884136) (lf 14832722061) (lf 14832722061)) (node (lf 7986913395) (lf 1004410480452206634) (lf 7986913395) (lf 7986913395)) (node (lf 3162439) (lf 7969885246033140170794) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 134152767569976) (lf 1597573)) (node (lf 129204361732267) (lf 94563234840592) (lf 129204361732267) (lf 129204361732267)) (node (lf 63227757748243) (lf 9298122875837170237480) (lf 63227757748243) (lf 63227757748243)) (node (lf 68727597867123) (lf 14496235583) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 7453367414664683094076) (lf 7453250302387237781643)) (node (lf 2007229) (lf 116559508078632) (lf 2007229) (lf 2007229)) (node (lf 119311441764505) (lf 1116988373153202222) (lf 119311441764505) (lf 119311441764505)) (node (lf 141303956185273) (lf 1099000917913403462) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101715631349897) (lf 878307491728326696) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953559227) (lf 1117010365533585494) (lf 12953559227) (lf 12953559227)) (node (lf 1990885) (lf 9150566950839874437184) (lf 1990885) (lf 1990885)) (node (lf 2105535) (lf 882782497342128140) (lf 2105535) (lf 2105535))) (node (node (lf 1826967) (lf 119859854393422) (lf 1826967) (lf 1826967)) (node (lf 12027736546106338197510) (lf 116558702313500) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846266603) (lf 12818939916) (lf 16846266603) (lf 16846266603)) (node (lf 3522847) (lf 909824986230177812) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1155205) (lf 3440993) (lf 134153572876356) (lf 1155205)) (node (lf 59926403964941) (lf 864793387331960848) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929206032956583854226) (lf 7084369473998944649260) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980582645) (lf 1004410480989077554) (lf 16980582645) (lf 16980582645))) (node (node (lf 774704907278172292) (lf 13086867472) (lf 8560280145480326545468) (lf 774704907278172292)) (node (lf 66524816023607) (lf 94568201453612) (lf 66524816023607) (lf 66524816023607)) (node (lf 120410684874907) (lf 7084387493895012302902) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 1099000919121363032) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361555) (lf 1135014319756378152) (lf 10537361555) (lf 10537361555)) (node (lf 12684992669) (lf 7084306414808068325404) (lf 12684992669) (lf 12684992669)) (node (lf 15906709733) (lf 138546787385422) (lf 15906709733) (lf 15906709733)) (node (lf 8658034785) (lf 127552744914956) (lf 8658034785) (lf 8658034785))) (node (node (lf 417827) (lf 1135024766928781398) (lf 417827) (lf 417827)) (node (lf 1908933) (lf 954857690277183528) (lf 1908933) (lf 1908933)) (node (lf 13429788191944845590572) (lf 1564692) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3162419) (lf 1044956066809085972) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7305658333200028598407) (lf 3260781) (lf 129756868477016) (lf 7305658333200028598407)) (node (lf 11142328850567594852366) (lf 14227865616) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 9150449846254446313516) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 1099000916973879352) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224996691971784712) (lf 107214598766646) (lf 9003074065242245660740) (lf 1224996691971784712)) (node (lf 16711688377) (lf 116560447602742) (lf 16711688377) (lf 16711688377)) (node (lf 121510733455517) (lf 864793388271534138) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672658288700) (lf 990866690986377224) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280084) (lf 1135001672419213347) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788228421268288241696) (lf 774704905331245084) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257831) (lf 119854284406874) (lf 15638257831) (lf 15638257831)) (node (lf 3326211) (lf 9002857861673805905932) (lf 3326211) (lf 3326211))) (node (node (lf 100617059360903) (lf 102264782405648) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328519691862294538) (lf 819747496393097256) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449731119) (lf 134155384815636) (lf 7449731119) (lf 7449731119)) (node (lf 3408193) (lf 97867943788586) (lf 3408193) (lf 3408193)))) (node (node (node (lf 756688309476966532) (lf 3252619) (lf 8707854092572713254962) (lf 756688309476966532)) (node (lf 16308953267) (lf 837755302798901276) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164807) (lf 1116987273641721900) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528305946681) (lf 1004418178778546244) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1237015) (lf 878296495806578716) (lf 9003074085033454960744) (lf 1237015)) (node (lf 7010609527555859234970) (lf 105563317731392) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12987084341976450695256) (lf 116561118085184) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 9445872513900345000124) (lf 8707691939896383438856) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 221199) (lf 963877535123947578) (lf 221199) (lf 221199)) (node (lf 1728707) (lf 837755299040804892) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044840) (lf 1004403881100640264) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3490065) (lf 11408850964) (lf 3490065) (lf 3490065))) (node (node (lf 128105521160359) (lf 85768349646864) (lf 128105521160359) (lf 128105521160359)) (node (lf 1941725) (lf 864783493874843688) (lf 1941725) (lf 1941725)) (node (lf 7986896979) (lf 1099000916034355242) (lf 7986896979) (lf 7986896979)) (node (lf 3293511) (lf 107764085456946) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204363) (lf 3277145) (lf 118759872987196) (lf 1204363)) (node (lf 102816082649227) (lf 1116987273641295888) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668770955282) (lf 92366493712424) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1675407239156768882) (lf 14765514844) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 24740957921293) (lf 13087146019) (lf 8560172059089269456956) (lf 24740957921293)) (node (lf 93696104730989123407855638) (lf 92369178198056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885013) (lf 116559910273070) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302812229816) (lf 1044946171204460618) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 972865490711134344) (lf 116561320149032) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12685107373) (lf 1117012564556841050) (lf 12685107373) (lf 12685107373)) (node (lf 1892547) (lf 1135012667535917120) (lf 1892547) (lf 1892547)) (node (lf 2056383) (lf 7231871351402665394188) (lf 2056383) (lf 2056383))) (node (node (lf 2214830097) (lf 138551552344142) (lf 2214830097) (lf 2214830097)) (node (lf 15503777927) (lf 981870488190664732) (lf 15503777927) (lf 15503777927)) (node (lf 16846250155) (lf 882782499154460684) (lf 16846250155) (lf 16846250155)) (node (lf 3309863) (lf 945859281344233492) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1543577607) (lf 3539297) (lf 129755660517446) (lf 1543577607)) (node (lf 12684992683) (lf 1135009369000722448) (lf 12684992683) (lf 12684992683)) (node (lf 121510330785989) (lf 9150404810258172526636) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664461525) (lf 1044940128856637490) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3154255887) (lf 13087014928) (lf 9003056046445689634876) (lf 3154255887)) (node (lf 1405189058262908968) (lf 837765198403551278) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 9224371956933029609626) (lf 954868686333149238) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 1062977062656868447) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 878304193461829676) (lf 12550627475) (lf 12550627475)) (node (lf 9298023808194401632412) (lf 8043537106642709839900) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1941733) (lf 119860995293274) (lf 1941733) (lf 1941733)) (node (lf 8657838145) (lf 7231925394598193938444) (lf 8657838145) (lf 8657838145))) (node (node (lf 1417349) (lf 13087146080) (lf 1417349) (lf 1417349)) (node (lf 15637979273) (lf 9150359772062875484200) (lf 15637979273) (lf 15637979273)) (node (lf 16980484325) (lf 107758515421204) (lf 16980484325) (lf 16980484325)) (node (lf 3309875) (lf 107763280150566) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1188959098322862084) (lf 3375473) (lf 134155183489116) (lf 1188959098322862084)) (node (lf 1071961176664260774) (lf 1135024762163740688) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254343) (lf 116559776055340) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130743) (lf 1004411581171810364) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422724115) (lf 13087473742) (lf 8707836089169320017990) (lf 3422724115)) (node (lf 106115288604825) (lf 1116992773347541046) (lf 106115288604825) (lf 106115288604825)) (node (lf 14832803997) (lf 864793390553235514) (lf 14832803997) (lf 14832803997)) (node (lf 139105067180253) (lf 93467615510536) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121508719730843) (lf 107214061289518) (lf 121508719730843) (lf 121508719730843)) (node (lf 1153027620231151800) (lf 954858788983521308) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781927) (lf 136347495825504) (lf 16577781927) (lf 16577781927)) (node (lf 3227913) (lf 8117450174931155845132) (lf 3227913) (lf 3227913))) (node (node (lf 1035927981531660455) (lf 119856968712208) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1053962173196812426) (lf 9297978760649094119464) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 70926084186217) (lf 1004403883113906214) (lf 70926084186217) (lf 70926084186217)) (node (lf 3522881) (lf 108863060230186) (lf 3522881) (lf 3522881)))) (node (node (node (lf 5033287691) (lf 3539321) (lf 8560136028093227171896) (lf 5033287691)) (node (lf 133602945163411) (lf 963856092365504540) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798002144061571222) (lf 9298276000423524368428) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950812216) (lf 1044942872669577284) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5838921751) (lf 116561320050716) (lf 5838921751) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 117657945423950) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450662432) (lf 105560633098304) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056891) (lf 9002857859474782650376) (lf 1056891) (lf 1056891))) (node (node (lf 86441664369572614215221262) (lf 105558351306816) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459221259480481796) (lf 864776895597117468) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638257833) (lf 1004411577682149384) (lf 15638257833) (lf 15638257833)) (node (lf 3227925) (lf 11945787412) (lf 3227925) (lf 3227925))) (node (node (lf 15637749897) (lf 819747494782369808) (lf 15637749897) (lf 15637749897)) (node (lf 14832672909) (lf 116559507472424) (lf 14832672909) (lf 14832672909)) (node (lf 7718199347) (lf 14966784056) (lf 7718199347) (lf 7718199347)) (node (lf 3260747) (lf 127555295051826) (lf 3260747) (lf 3260747)))))))
set_option maxRecDepth 524288 in
private def p33590 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x126c90e51fd8a7e47f28f2c37723c9469e0d691a6a28b13cc8a2514d869a4532130c1dd03c6156c13052498f3a078c2ab83c8a48f09740658076a48b00c41c0524381e649063d28380a47f0384907478390621e0c07847c590f61f1291ed13104dd48ee10982f6a47304ec0b352378c420e0491ac7eb10e548ce06f920ea46306b41b1522f835e0d8a916d1ad10e51a9602586a4a45701542b083a0a453032c064802287030da41c05227802e14640e152258a3e00740f05223869a197c08282aca44313a439f84faa43f3e34810814f1e6910d61bb8434a43b041c903521b806a479c90cc5130385485e2ab91910022078a90ac12d02ad484e0d1883f02ae1e363f0878ca40306a49004f758d6e0be227fc4e909fd3c867ba8fd1029e3c8277dc34d020a0aa276bc83710f321ec43c4ecf9d9e2a4c15b8a8e9d9f0ae415d8ad29d973b2c767815302aa3b12767ced7029e3b3a76ac5570b113b2e76a8ecb02a23bea01cc5450071484638887190de5483e1b4803101e21e941c044358c2210d2906c37706e21142905d1dd17162dec1818b58a41304e40548166a40f13cc332839b090110d60748434a40b2be457483031571480e1828ae8a40313a439f84fb22da44128ffc3750b42149a8eed1dd18ae0c1462451fd806e092c0e151fb8a3e00740f142fb86960bea8fcc181031604728fbc035009601da8fac59100f6144410788490f531f4c3d451f38312065c08e51f195be2a8415a8af8a3df477c0d5818b02d547b600b801d00ed47ae00d8076a3d313cc25351e78096078a8f2c4f109e610c28f1c55f0ab61ca28f0c21305f109be0db826ea3bf06ac08e51dd86120c3c6704ce9973633a41828d0ca3b71adc17d51d98e860d828ebc377086947562a480430aea018c8e9c84f0ec720c43b151d18aae077a89ac349035e0cbc1b047b1a26a1ec28e7c0bf04b10bf61a582fca39b0d2c35b82fca39704ec0b651c98b4202541164263869e098a8e3c349035a0d72791cf231e5208d479c51c58a5e15d28e1c25f2383176c2ec8526a37f116424651bd836a01ec1084383846e0e0a8ddc3a1079146e638c870f0d4546de39786d6a36b041c23f437f805e0dfa8d9c1810316047a8d8c1b5010a08421c1c5330b220da40da807b005e08443d183828fd720c43f551af8302062c09251ad90621e0a8d5c36902a24524884d1650f4b1fb43c2c7d30f0900e601c81c28f3b158488447758e861be207cc1a70e7613a42e88347017e0ba44198839112221943c787b1111e1dd443191a904b2035406b85e70bd2080c2a5804100f6009c2c8852b04221e9c3d2883110ee1d4c421879d001e14440e580f90ca605fc38681290d4e0bf28d4c5d1068e02fc12b51a7866a1d0c1b143598e620d040d4831106b146963998356a34713a439d84fca3430da41bfc53306fd44b6298912ca33f17d406f80f104de4676093877aa3371ac43a08728a3331a2434b87288f6f0214107412791021eda091c1230306049a8cbc0e908710a7e1a2829ea32b00ac1bf805f23271d743f251918a76070a8b4c34122d1463e015837e80a30dcc02883a085470a8c884518d8046443c13f82aca31714ec8c4c241230f00dc0e151858faa460e44887b0a30320d43c3c8890f0d45fe0d7917d820e04928bdc73b09d2173c20891798bd21ace89a88028d631acc358852686cb0d241b251778a721a442c45175825e12c28b9c5d10bd145c62e881c704b145be27481a922d213f48b6c7dd107720f441d516b868a0ad48b4c1a906b5459e1a281c70ba209640bc82a082e3127c2bd869a82df05bc0c08170a2bb14448ae85b6a2cb037c07951638a9e01141cc475d91061d72352c05507911a8635287110d41458636585b6a2bf1d2c3f1515d90a62204420515b8d96188a8acc58f0b69455e2c882370b6945560d58120a2a70dfc2db91518fce215643b885482b7056c05b514f82c202da8a5c6cd0c451e8e8a587a28ea31d444388622a29b19a408882ac8ff31fe48a5c8810fc5452629a80310705451e07080f2a28b19a4088847ea287068c0bf84fb0f1e2244419514186de17cc070841e8f0321743c0479182fe209c4448790a27f1fe44408766a27b1a0c3458728a27706140c182630e420aba34ac08b016d1a1e34386950e510a962ab81f7054a44e602981e28eab163c2db474f8a5a1d743b1874f0eaa21b442786210a1615d23d0c6bf05f1001e00380050f4144c63db888110d51e662ba91310f311bf61a782608df71bec38786fc8f4317d413747598eb21e823fbc8310fed44de38685e9111e44d6448885e8fdf22043fc474b8e961fba899c7ef22632204425512f91021e8a896c6cd0b6d44ae083819a8f931d643e4480f8ea2203a894c549072d449e2ba884d8e9e213230dc5750a16186a3dec7510f791fc63a787f0a24b0e8c796512390021e9a890c72f0bd11e6e441879a84bb0d3c12e48018eaa200288fc8810f311f1e3cc88810f8d44763dd911b90ee1e9288cc54b0ae9445e06c91159072444e4328774a223042c0878022a21f04340848022a21b040c080802286c70d241b1510b817e035a884c05503c5441e18d81ad06c544161a0835894ab296c52b848714a9440e0d59101820a049287fc185031a05b287ec7170e1e04ec17d437d86d20df287dc239046a3c8a87cc1a906ad) (ReplayFast.packedGroup 6 0x8dc2f353118e26098a987c7dd107613fa97bc13b25ed4c364008794a61700bc05253098d7e0bf2983c421097a1c6423f530584061694126530386261ccc8825301833e4bf42dac30d0b694bfe05f80d4a5fb132c39884fca45f1d0c91752fb84261c3c38982fd031a4b1a97cc83910c6444c4199183017e17448b9889703da035a97bc21325eb4b1c979c71b05f94bc635582f2a5df166c114512b89e644aa976c8710fad4bae10282f28ed302942ba884d0ed14ba693c85e6a5cf169420252e5816205a2932c73b24ca492a96fc09f25bd4b1639e92c4a5c7097413185d904594b8688a84fea5bf02fc10280d523524b768c18772a5b7064c08e52d9842e168a96bd10f055d4b5626592cea5a71b0426052d1835e0b7c1b252cf8346027c9259291107205dc88980d48b6b1aac096834309961cc40d184e9106620d43e5878710e20bcc178815702b21b6436b916f00f616442fa80df0b6a214c89781271082083c13786550baa2112966c10505594a262e79288a597441494d80d485031aec09f828105fd4b262e892c4a58f084c37e52c5a5424b0e93e85e6a583051c25f52bf826a1abc17952bd826a12c295dc1850326047a95cc105055d4ade02581e0a56b499427e52b38aae0782958d29b220947d63bb878b23ea0342957c5cf081d4ab609784c925571aa425852a98fa6222a953c6ed08a94a460d19290a54b06ac0b45297a52e103a951c1470d8212fa2f5c721090117962f587010bc94a860d0929f8e7a441294ec0c1220a035c94dc7770fb94a6639f9104a52f0f2c20252958b7e18fc379529387960e2c2055291a4964a3e8c08158a51b20ec3d9528b8e7e44148b684fca51303042075287a4f217a2942c8630bd14a0e91a837aa50348d4312527f8d6a12fa93ec7df10d149ee02287490fc549e693984fea4ef173c2f4527589fa49ce41d8866a4e3200c3b9526f8bae0962936c0d724d748ec2f452698d5212ba933c4fb24cb1b64931c87110694986925925fa22a035a3d4c7a90f2d497680a8fd9200e0e0c793525b835a0d9292cc0470092066a92bc7530f29495629b8588a4a706bc1b25117a22e492a928c17f1091493e06a85e724771de443451f582ee05628f8c01900ed478629a9236a39f14dc76a51c38156008a441c6a9110546ae06080d6a34b1cc426584faa33f3b1c77882371dbd465679b9061046e3f928c7c031246d463643185e6a2eb1f4441f516f8dae14c436c40f9869603e28b5c1b523e945961a6918ca28713a48a1515386d2454a30dc52d0c3545861a791c2a2b706dc8cf514f86d2465289dc02901e144a6298915aa21714c48b050f9868245ba44cc34b2475225e1a391ce912b0d3c8f048939d9e47c2448c341234922261b4918e910f00c48d547b78b261eda441c4eb22e922060c3913a90f70dac89448778e7e45aa432c033229d20f6018916482e3196c0b8426d836e09b21adc34106b5095e1a38256842306d4108420f836a083a418c1a5221513f627484fc87270dac1c9439986d60e62150c3450541072e0d981ca839306cc0e44259868e0962129c34704a50f561b683d484ab0d1c12a4271836e09c2414c34121f10d5e1a0835686ab0d041aa47e180620df21bdc36906f510761b7841c872b0dac1ca439786d60e5a20cc36f0831106e1b7841a896313ac258440f89de103a3c7c7e10f1d1f7e3f087de8fa31f843e847b58fc21ed23bcc7e10ef105fe41e817e8f1720f43c54807907a201a3e9c83d10511dde41e8776801f1f4c00747718fa61dc23b2c7d30ec91f063e987c08ea720c43a94821906220823b7c8310edd2046418881090c72194431480590ca20123d6c8650f59205643d881490e3222444348279112209a3e6c8890f99211644888448eaf22443ab482591222092401c89110051f2e44887ca8f8722443e1485d90ba21c2417c85d105d207e42e881e905b21dc41647fd90ee1ff23b5c8770ed5206e441881a90832204420474991021d22405c88110151c3644a870c911f22643864849912e1c32423c8930e192116447870c8a232114288484390861442420c8410a211e5e42485108f2b211c288417f8f2a05fa3c9c79302fd1e3e3cb817e8eaf1e3c0bf400f8eae003a3a9c753001d1d363a6800e8e931d2400742ef86860bba178c34305e10bce1a182f2895f13ac257446d89da11b2237c4ed08dd11c62768470881b13bc206441389de104a205c4ef08151046277841087a70db41e943d786da0f5a1e8c36d07a1107e1b7841e89f713a427d44f789d213da27cc4e909f148860d49220a43707cc90d521783ea485a7bac34b1ee949360f991f6a3b30d248ec51b589e646d28edc34b23b544d616a913485471584151524b834e468a8b4c73f22d146c62c991b0a32f18448cb514986d245228b1c36b22c51e861a587a084bf0d3c12f4265869e099225cc4f109710f7e1ba83de85570d3415542af869a0aba158c34d056110c61bb843085ff0d2c17f42f986960be217bc34b05ed10e61bb843888670ddc219448389e6120a240c4f3090111fe279847e85530d3415442ad869a0ab2883c34b220d0e861b983a0886f0ddc21b447b89e611ea23ec4f308f90d7e1a4835e86c30d241b0435d86920d72260c4f1098112f627884bc897713c425d44bf89e212fa915c3732455488e1689222a43b)) (q (ReplayFast.packedGroup 6 0x81e6db8d89036606540c3834d069e04746b8804101e2500c3bd93ff0e922a9c1038abca8034fd429a8e04a7eb0a3c71752198fd645228a5c5f3229539f602080629c7f19d43104e0b80fa12ac1eb4df3803e0a0a6ecc07d07a936266ec942f1b1237cc6b880271b2d37ce6c49219005638fc6ec4d899be6362473e93f51c4a38ac6ec942f03ce500442787631c1650a46b84e0b9bb2506470554019bb207c40f394191c0a382c2a4852b0aea37f433c83b51c314fd66c494209be736246f953e1a7ea1e9c3b793f69be748646ec8df3069e0d341a581df0a36077400c822f27c239f4a00942187e63812a00c187032a1c5c1a687250692093414b8291023a1a749f9c8931bf948661fa8e049b133764a178d891b6d3b064448ebd8fda1d94a144d899bb20de473e8d891d7a35c444487e3024e38941a5834f069a079c0ef851b03ba0064117942103de37f46f68df9052a0a4406f8e2f1c0217d49f94ebd9ae237641bc8e7d1b12506444487ed0eca018c0218e0a9d2318148eb4e7d869a37641a781f523a10186015838123260182734c7f70f29394e0f7802b0fda1d940314df3869a0d3c0ee80111be538fea178d709be70d341a7921903bd3626a188e7d0a6a14cc7608ebd052a36246f98dd1848650026c4d4311cfa14d476094191d2250bc6c4802b0a0a394c6c481950696061c1a68349051e0a5c71f8e691ba2047417580df15c62b4413882b50f7e1d8ca1454318a5e3812a17c1f327c150b69ee87b1112d50ae15a8ccca8430d2c1a6834f03ba077c00d9420a853010c031542780f60282a12c5a1012a08baa11c5911081508628e8282a81f14b4a07541f901e1fd2a0ec52d0ce647523a6c7f10e99506e4ea82b713b1503e2fa940ea8330d341a794178ac201540f254158a920e4aa09c0850b260f5aa08c07d0149503e3398620a81b1814323540b86960d34a04c0e90c220a0aa03d11d04e150163da888ea8070d2c1a7834915c62b041028aaaa7df0d2c1a793eea8030d2c1a792eea7fb17d406f93fd27ff0adc9fc53fb8bea037c9fd93fd84de1e0c3df53fb85724fe6078922d0c414fde03d80a4a7eb0bac2c891bca7e70bac13853f18fd60e029f7c08b044d4fb62a493eb80860e629f4c5ff01c610729f3c3bd0d454f962fa8620a7c70b7409053e1869a0d3c9efc04b03b94f762e885e6a7b70d0c3558844a7b31cf49ebc1a52595183e21784828c17183c30553d58d561b629e9c62d0c7e47029b0c56526c20f2298cc0c726314f46083811e881f069c060840f09fd4f3e0d7835ca79b010401580632797464c1be53c9828e1b0425e53738e624dca9e3d29b06b54f1609693c38d560bc28e6c32723994f0639884c509f94efe1988362a77b069c99753bb870a114a150c65701fe0a82883c26325c61c4c88353b9899605629dbc4cb181d4ed6887802304ea0ab29d9c4c91a954ec60d1812f098e4a3e94784faa75f110426053ada75a424433b90f6a75b19cc33c90929e33054c0aa8f1898e74eb463984c716b54eb626284cb16a549de2b79276a757173c42253a98222120a9d3c4c515114e9635492b4a747193433f53a1826e059a9cfc0e701ca066a9cec48714fd4e6e210847aa7330b5408e539782760c840b35395869604ec0cd5393827a0f6425f5391965a131458f53698e7616c435484c50db14d1e0e68264a64b02c40b752bd81fe4da23e6c7cd0fad4a669a383808f5b0ca499247ab83524a62380c6af257908f61028303047a1eac3d691830fb6095c3809104a71f06948d4873d23061f541ad52c1a6ce051c96082fca64f2114993538d8182067c9c5d2fd2713445406a538784260bf297dc73b034e4bea9c2c0cb03ae098a3c9c79301a94e0e01980b6a703108423f537f8082072a9bec427089d4dee35486d8a6f34be407c440f881e20164028838a6ef04442405375820e12029b9c4fb24c61b5a9b8c0c1017e325a9b7c43908a54ad639892b4a6db48a4131536b86ee0dd425d52e5840a46a28e1c4df0316040c08092a525ca470a9b4c657053d4d9e1ed8145097d4d9604f924ea6c703fc32b9250a6c3016406b535585920d94388871326a946362d887312496499441c870523194d76020935ca6bf07bc2f4535d8a96495a9adc3430f961d5c17880f704ce0ab29acc18d097d4d5e2508122a6a7073412f825d0e424d4a8bfc07522fd4c36208840f0a924c341eb5355839a098c9a9c193055d4d461e18ee4a69f10848a2534d82620bc297ac31925e94d2e3b887eca693084402087530f4d4d1e2ba9345909a1f929a1c1c50aca08029a0c6bf04360bf298bc34b262d496692c8076a67f498c27d533d861e4cc20bfc7d3025e1aa40bf845d095d4cee0828120a67306a494552c18456089c2d092c0a66f14541155335902a20da999c82710694cc688281590f161f72997c0c101a94bee2e780c1249d4bd697d821306c606040c292f4a58f1c6c963532d830a0d8a978c12d25e14cae09b813900454ca60e28200a5e30c34978416d827a05b23c9d1130f254c9e42f85e6a64b04ec8e653138ba202fc40488030ef21ed442f9312a647174405f88331072460c8898863262746a498980d4a6431c4438c86f8a63f1dc442d531da5f2492a98dc6610e514c662eb840ea62f1aec17d860b8c161ca298ac5d704ad472e0d691caa627) (q (ReplayFast.packedGroup 6 0x47342278e891611473627984f1232f181421c518f9c1214bca4d4ec19afe3a2622c8e14960f2c1c1da8e089cbf51a45cb4b07960e14bc71cd23f1b71383e2978ec0960f2c1c70a4811895620447054deb81be17d491e940e9bd3084c8e6469389e61a4c08d84a69bcb00a4a144de382ce1bd42724ddd8e2a13cc39191f30d3a129a6c9c565079135fe2798e0f2456376a6b7c3f507912c7e27994a8960f10f48f2454781c203c22a2c127036e2104138858b28710ea61c28450874b15242a583a91bce53246dc85490a960ea46f383a50a0215141d58de28a8b13cc9159233087f0a1c71c43a98a92152c6ee8deb075252ac6f28db8875336e42a4854b1bba37ac33984850e46159438a869b074a151c2a283a9160e10fc5884b0789e22c7c5928de925962c1a1d4c1970312047c16c82c50752479c6f145459cbe0dc42a4854b1bba37ac33985010a16188443991ad074a151c393871d0e4635fc30980e1227603c46b7802d0a8a07ec6c98527231247f41f585a29cbf0a1c1d24de58ce61404285918e9bbf1d743be4ddd852a0e92224c7e710aa16ca1d2cdb90a9615246ef83a51bce19e439185650e2a1a8c0cb84f3031213c409088ef0892038406f8d7f232e38e49158ddc8893065c0c483a5024215242a58de71bbe1c8c2b287150d4619e45888501241e0e14a5543a5874a0a3c2244d7f89e637949158e88889336e42a585491bbe37ac33a87150e46159434e8d7f1ade07bc279802923e6129c224800b0e9e018a6bfc54b0a92377c280850b296635fc72f8deb0cea0ef491b94aa9cbf0a3c1d24d7f80620ef4a5543a58a9615242a381970e460ab4a5983a51bc6397c01494c71afd397e2a5854929660e946f181970e460ab42a38e5f298f07cc8f34e5fa96615242a58ddf074a38e406f8e5f089315242a585010a16483c07894ab235a11244398e3f1bd5397e2a585491bbe52cc6b781ef298e0e9438e871503221c8c2b291e90d3a2a5c14b863703720bec72f8b13155e0c2c57254c9876a52aa1d2c54b0a0213cc9158ddd074a037c90794aaa98f065c39182ad0a92152c2a391f30762378c03a91e69adf13cc6bf922b1add377e2798e4b2456377a6c9c4f31b25531636285c6a987022c1155117834e445aa11c1b50a56508a6adcd5b1751530607185ff285d52fe11994bd82aa0292a5dc44123c947169a291c499df0bac3678cee9ab7356c2638d60a9732e6c04f8a5aa96f166c11654b583521cfc1ad916d244152ce279854b0a9236cc9158dc49caf395c33a86731ca1395e75b86791cad52c63fc8380a95f03040d394ada5c2035aa55c4f30a961524a54cde1245639c2747d22b07913a2e3b180629bcf13cc6f3922b1d1537ae2798deb24563a5a6f4c4f30a9615246f4922b1d1d529e2cd85c6a8f751ec1be54a5846e4fdc9a591a0908f19ec43c8846a9473b5c34054a18be64782a4fc7f9234120362c7880d101e1ff43f483d700064682a4ec53306f5526e06d920ea933110c8f254978ea21fa2a4ac0df01e12e5604c8189032213c40a8816909562e52a49c52108715246299920ea91f13c45ce8d45098e352a2d0c53322a5119e2788095812a16841ef440985260482203c46708ca10242039250a91b006405b548b90f21a0236ad2ed0da952162789484a91313cc278946aa90f03c49c8d22d0c454b2e0c4819109e22c7c2638a87067605aa590c1d50a4d2c1e2788a81031206442629391160e1cdc0b4816b01320c0419689e715f6069c06092ca95032a04a438b1b09962c82a43c4c709922c9aa42cb0b161a131c53e54838a6a483aa40c0e128871f84a2187eca62b031c98a53f1805e4fc2a3fc1a328fb51bc27e547b8f4a03b2a3cc48b28ef206c3f2525781c217cc92b54758e7a173c0d29473a50a0d6aa38c73b249651be93985e8a50b4a143ed4da7a5da1b5a6cec4f309e2036c07080df1b4e36743088438909f4fc442751e58c0a4792a36c78501e551ae1bb91969b27368c9158d92a8d32e74a33c4c517295196360814705f9518e189830d15c5001e29a886b10e6049c3f58007070117f62fe86ab04e151860d782e306c94e9e19191da95032a049d38a82a8bf0b3c157519d81be17d4078919d04e115ce9a28572a8bb14bca2dc67903d615d2a1cc2e904592046286841e8edb1e043b647bfa87220443df5459829e451aa2bc6b5097115c63398570a8ab01f40505453827a1302a28c07d2899513e2a48043072d51362c783d4a297452c0a78873235a451aa25c591046e46f2a24c6b70de9511e2a5937ea88b15242ba48139026510e3c280f0a8831c6438886410de94ea633493a8a87f08640a182f6a87b1cfc27e543b84e220f41868622a6630684998543981c617fc20f5437801a09c273ec7631cf950d62c885b6a8671f7c43f4cef99de33c42638b7ca86314141c0542f84e21f043cb54218e720d6aa0cc5152803148432353ff8956107a3acc7590fd94fd6285826ea4331d243bd51dd90aa44b26f8d21910b216da103d3f50516081ca00940b1c0a36dc7098e01229648644394207851e38bc70282071c5536d612093ee840f50046cb8dd128160a2c14382071b6a37c401880e101e21e043f49148840f37f4700824b23fa0da430a834b0e2e1c941a48db71c2600c42f980e1040e07fc34e8e250cea4774310922d01e5) (ReplayFast.packedGroup 6 0x17062e085268da721c436955d78b8a1be2aeac5c50ee9574e19985c509ba1dd2ae8c4932289528e39b864d090e528a0b0c161036110de0748436ab430cacad055ab84e656ac17d55238c9e0adca91541ba8362792ae7c731299d17762ca85dc9463193451855cd89a610e422855cb94f20adc53a533f89964cfaae4c31f04e650fa1abc73906ad571e5c38cdd061a347aae2cb291646121c58a55c38e6e1ce468d55238e72548aae0cadd056e2bdaadfc1a9034629e2adecd2317120c3466f4d19971a131c68c5563aae6558aad3c6072b4d33463278cd0ab7714cc03055b98b8a1bd2043c089010e066aadbc59d045554ee939953aab6b126c9ba55b3a21a0472ad8c49b22f947be0d582d923de05ac0378069265556be24380ff228556b62438b08ab57062c15655a986ee0dc422655a7aae21142a96c3772a595696009822aab47134c25c55a185a60d7a8a1c4c7025e450a8bac4d327912f2e2628bca85df068c096953d22ea0bbaa80c0370d290c861909500ab3f121c56c550184f65402ac8c0752b21567616c8122aad30b14ab4559b834e13faaccc2ad055604340f0559783020d8aacac3ab0905564e31e869eab230b649ab558f88860f22a60c1b7298156361c28454ab1716542e3558982760c84ac3c27305f5561626f816e910b4f6c355830d110a1b5aac1c5510b11560628e85210bb9558624b9560aaff09ec17d557d96ae0c4c63e557baae6149aabbc2c32aed55e60e78056aaef0734abb54f5852253d2abbc277055555d61fb86f6aae70ddc1b9847aaae30ddc3088526a6ab127c35142c985924d540e68880aadf0b4c197835eaadb234c293494d929a149aab5c277055955a613b92ccaacf1abc09a84aeaacb1844228555f8926557aab1d1110901558621191b4aabf108c8a2555d827a05a2aadc1a313e1556626c84beaaaf041c24b9380aa871204aa1847aaaab0f2c98c533fa67e4f52aa9c31316a9554609e84db097d553e39b84feaa9b09cc8a6554b82220ac2aa4c2d524a5551e07f846ea427484c27e554589960c4ca875543821610daaa0c273274d54fe25f84b90282475aa9ec73b09fd54ee39d84f6aa73044415752979076201c27b84ff098605cc94b489183420c4c4484827904e1f5aa9bd2cb16b148c6196923080a348ac028825caa6b353468582b7199554ce15c8cc2aa632fe415b8bdcaa5f0c5c116415b8112056aa96c425004554ae26c86f2aa531b143115527828e0bfaa92c05503c1544e0649512aa470d5ca198680aa43134c210844caa3f012c02482b0a91b0044a46551d956a121c55847598eb253a2a8dc7630f4d1fde3cf87f722c5546601585a0aa2f0adc55355158b221682a89c08b04b9544626f8454aa1f48848b68828aa1b00bca85c54b29d9542633a90f4aa0f007c05b54a3a94613faa2fc1cd28bd522e3278680814f20dc327948a8147029c00180a2aa0b464c44455039dae13faa80c13b05f5178641c88630bc1486690c80f2a9ff00c4a7ec5f523c153ee2fa80df04e153e62b98380a9ef2ff418a8b36a7e34fc442c54f5850e0beaa79c0f3001a02925cac0df172953c65e08b2f06262ecaa77c36303020beaa60c36f298153b62979298a9d714bc90753e184724f828b5c23722d545962929164a9b71984a6d4e3f8a5a38faa5fc07b297d452e298914aa74b13149d2542d8ba250b29dcc1a327714cee162933aa5831b0496051c38306470a964c73d259152ce2a894b2a957068ca5554a9834e52a2a74c52f248951762a5945ca8b300b4a2c54e7805e0e023aac5330ea94f8e25193e2a767131c9d95399835e4e6297bc32525ed4a5626e9294a9cb069497f52d5862a4b52945c1a7251545c61a39170841f08dc10754e3861e4a82a23c1ed288d517e082945e8c1f198430753c5861a4f129c9c4db27254c0e0d09302a5fb068c97e437f86d20dfa3dbc1b50f6d459e15c864f22cd20a639f8828a99b00d4a6651358e8644d2a70c52f1111083e03d8591041d537e29a8380a9bb4b8c11354db8a4a4444011839d09014dde3349376a9b315442a98728a9af132c93253bf835a4efa14fc64f053d535619294d384265192a68c08b010e1bf2a67c4fd100a1042a66c1ff2321532e87290ef095643aaa63c6b9298d53260c5818302d1531e09e842b09b612f2a59c5950a6e149a142c28502d552ae26384fa91c7238c2934da9890e36a2a54c0bf2712492a99ec1a30e7e4cf287cc73f21f152662d8872f0bcd51a606085cf08215186045822ca8731c4c38d86f2a7ff1d0434d52cb8e8a518291ec6b704e60c8c17d818b055148de0d68360a3cb127c756c63d0d413a962e794709d13068c0ab4e67834e4f026d6c2b7164936a639b93a2972b17d41374b07960e3a24a4c91e51b5a36a475183f1070a36e47568b9507c23a6a6d6ce89293248dc6d683f11d4936b66bf8e8908b20fc46dc8e8923ca48dc2798189032236b40b4923d029e0a5c733523d870a2e4a91bc4c323ca3a245838189032205a41dc81970312047c1c29484a3cb0fd474451cd81c24ffa744ce891b713b0622c93e89d133a24704852f160e3b049198e3c9d833824583852f291248fc7514e899c1235fc297803107021f8c3a583a51d120e64005920e9d133a24a5d8ec09d132c1c0cb81891d12463e14a81209d132c1c6bf84f3231e)))) (q (q (ReplayFast.packedGroup 6 0x4ddca929538ade3197c156427584ea0aa2b77d32b02cd5bb603a8122add700b40a780a4add3216c8964df38a4237cab73c1a513c15af631b96bcadcb0ad4b71c1c71f755956b2a8f1302a63ca2b70c37b246a38fa137c54b053a07ac2ba884b223e049c0e5800b04dd5b7e121962cadbb06d403d8748adb7027c8a7476d8eda03c2b6cc45927d9584ea7392352c255b5e2f9841ea6e7132c0d19372a2db5a2c8b69604adab197423d56d38c7218a4293528f83464a3ab68c6050886191ab67c4d926cd5b060a296c0ad9b041cb65c1ab023d5b2614b92ed851e0bea21bc43722990d5e36b92ed06ad5b1e0a386c105f50b8e17181af06c15b16a19867cad8714e432356b186ea14f4b5856c18282008ab5fc2dd02455af63a096bb85ba1a7aad1c3d92b454b4e0a392d2ad73136425c46b98d721af429356b78aa6198429356b5806e02da001c4ef09d6000ab59d6a902a21ffc41784cead63166429354b1805e52c4b5456af903621b2b56c4ef09d613a4699482bad5620ac2664d3189de13b42748d3080071fcc3a587fd0fc60f4c0018380ad5313bc27596a8899b13ac27486cb09995aae27784eb0b1e0f42a0ac4ef09da5052b54c07d07a520ae3f7882aabbb0dc41c395dcad4f1d2c9f6413180860e52040d12f010208440988748ad4b17fc13756a38cf215e2b50c74306bd0f5e2c783d69ca70104729569f893a019a99ad53d266a11c2b4ec4cb06264a2a3d4c1b50f515a6e1a6865f0e515a6619d86faad2f199424046098c1a182439456958cc21ca43068482ad27180c3008728a747069439c93a306b55a460cf8315013e0562b47c31122094d960cf9364a4df031c9374e5186263a22727ce511c9e066a987c73f03524c3c1ad45c18cb6196429345bb8b76170292dc74505ae496ab46c5cf0bcd4f1e0d293c701ad5a262bd9688ad171cecacd56898b021ac2b43c7410de55a162b78735017e45cc3d89170ad071cd4acd8837107221e4431867b2d031c242f440678cba1202032c06700020192b3fc535107a17d49c8567d8aba1ca2b3dd1b302d159e680a86cb202d59de01192290096098aabcc0692af159d61ba83710809465e22a9197089d59ce0d29104ace30cdc0b7540589de0d1c2eb940504b159be2e38404acdb4f1c06a52b1820a0472068c1a525620342a00c53d2802171ab35c605086159a695880d8accf15bca3a56658a26146c2e356638b2e171ab30c2d706bd597e197965d8c86596e26e86faacb302d40b7565786721bea961cb071c5103d639e92c306a903be07a800501dd51fe39d947e966b0c1c59a565582a205547c1564186e65902b29c2b515b559465bf8cd7061a340aae3cb3717fa0c345f04ba9860e2ea2678ccf12b8d593e39d87311a4559365c38d1f0992344ab25cd571ac213245d15649984613245a0564780520e028a5c02d2295570e39a95c2aadf1d0cab7556b8cc655aaabbc6632aed591601594deaad3198cab443218d760c82a9cc6692a7154962b095248c1f042c30753938d7a4e4a203c4ef080d05fe275817ea85f06dca1751bbabde46eab05d60b2a79590e15d8b10aa3b547455c56418ab2149a8a8d15106f558feaff86770cf2418ab1ec0352c5958ee9408f12ac73044c0cd4437a28a09dc21b56379a122e042638d06ac6b012cb0b5633905a1f9ab18cb6d038e2d7a940c53500624a02b17c02f29f958b629f81c2ac570aec5924bd9856e2f62660ccc1056a0aec66956298426576ab13cf7705d63dfa3d4c5930f521eda93ac73b24ea179a9f0c14f27c1587e5e9830516652a66550848715314a1eb0f96049eeb09cc7ba45e18e76178427e4fd59dc6404c0f68fba9e1b06a49434baf97662efc15b8bae9dbb3f5478681eb1db93f560f781e91fa9337629d958296ef2ddc66e5625ac3e4a7a660cd1d05723302b11cbf717b60adc61056218ce653f2b0fd27d2c01587601791e0ac3757d462a5281a5020e02b0cc1d705cd30de15d82b9186d585e2ad81e0ac2b2174b09c5f30c455826182960897cf2fdc5a0830517cd51f639d947cac230adc56a425b84b656dab07c03123c13f0602180411f8158363088436abdb0c3cae54cdd99ba2e1a87dcfdb046e40927f3c23321f63f9aadfd5ed2b7d582e39d946ea50b1cf494292a099bb33741848c52ac1304b49985517aa2e2ae2ae5d5cb150d56feadf8af4ac0f4e7c21955f5abea2d5c1818b789b5b36b456d48178fa2205a744c12f098e3a22b02c73d06b533463268cd0ac073cdc33a8f3aac031cf42f35273a4e61792affd00f20aa19d482c52e98e764ba2afec1a92be71cfc27f916d0f552ddeaf98b7706062d52afdc6370d3957e631b869e8bc71cf42f195f7a4fa4a7aafac30f060a311aaf9c30f060a3112ad6d5ad16192c8616181112a7255ac59055f1861e0c14554446d8c9a11b2af7c37306e20f22af6d5bf03422a0a678ccf1060e0c4c5bb4cf199e20c145d355eb81d21142abdc6a9025e13242574b7baaf60c1c1898b7aaaf72eac1828cf4aac3558424b957aabd31cdc24395031b51579e4f78a4eabcb062c0c980972219578e97887cf10764bf2af0c5b525f9577e02281caa6b74d6c41949ef93de27c41868a36abbb481c29348518f0a21424f7c307062627ba9d1d4332745576e18f82fc970b13145c255d9835213faaeac3332ba9) (ReplayFast.packedGroup 6 0x22d44c785ef122e364c03a88dc9b2726042e780c106e20dcc4c481a701ae444c3bb883910ce5a2c2f484851b2545ae18693d48bdf237445a97831326263c4c080c1049e0dc41b98989034e17bc4c393c1098a5e1c41c8ea522264d822f7c1a70b9e0dc41ba85ef2efe23ec9c684cb01324b9c93a45ef86ee0dd496989710d56069c39785cf09de0d9c26184db09fa49d475288fb106620d42d68569271a0c34af193db10e245ac2f791b6af075e0c4c788b503ce26041b8837311ba2624bc383c90aca5bdc75284c32b52260abc3c4a113055e0e4c788b51302173c06080592f06264c4c481a70e76035c88987771072219cb45924b0bd21214261856f13062644ad4c6352b515ae61ba83770d6a5ae2bc1c059131e2604bc18988af0b25c435492d3130d5e0e06081a701ae444c41c924b1cce4bf426189872efe23eabc0c18b030605aabbfc13d26d546d68da88feaefb173c4ca51b5a36a05babbcc1a9060e4e928dad779027625d44d491b5130622e439f80992ef602d44a2830327ad46d6bbc88b92ef626a409e89a313561cec0d3809906ee0fec06a9113014e20e417193c109fe26b44d78485090e4c848da89a0aef703044ca5779aee62382bbbd16d11715dd694588b8aee706ac0b5577184e65bc2bb7c96927522682bb6c0b512890b36166835eaed706b4196816aaabb06acaae46e789ba114a36fc6e70dbe1ca2bb4c63b0d4148e61929238aecf5d3c0e152b58996068c95a5765865659822cbc5950b2e1ca2bb1c2d5279d5d2eba58362aec3170c2de8526aebf2fec5f5830718515d763888364aeb74704293859b0df956f65cc8d0b1a8e55146a74cf38e1e184a5d4d5bd16f32ea45bc831319e52ea61828ba8aeb3061438986fcaeaf109422746338e421c4c35146278c4e18cc29357558662471aad0c7112b415426a8490f0aea70a441264a9995322a72a24c743289115ce1bd854b0ae548be199922eaea3137422a574f85aa5d22b9bc59b2e6d5d3629a9232aabf0dcc1cd955f0a4d5d2e0c28262ae930cac9e75747865a471a217c035037201da085c3730736042c217574583e6070a217c47f085e149aae6d5cd08a95d0e50182b713fd2f6e5fb82b717b55d0612094c29f6b3ed414b8fa0ae7f093ca92573d8062037ca21573ba1e60a5c8585739814e2bbaa1bc2eb286e0842b9bd4b70452023c1314403880605aab9ac29708a95cce3ce914d2455490e0189242ae6306bc99d572fa1e243cc36690b0893b041c32e849d08fd4cce0979332ae5b068c26384fcaa9f069caa7572b868a193c4245729820a44e2137c5f504dd490692080ee9fcf0c047f38f22aa9719a4aa551c5a38a5382b93d0651e7608dc7f45725835e4ac2b91c295051e4532a2dc54b28b55c860209720882f010c1b7874b0e92105c9f656f5adea48aab90c1e900c55c7e8e98574ae3b150c0e1571b894a5bb2b34c1a5061e027cb34571985be4f3ab8ac305254152f6096830d02b10b8e3a282e2a667068c26391a3266612ba9dcc07d29794c6e279931aa2eb0b040f14655884245d2329c7cb09961aac09692f1061a4f6c9ea916f2772194c32a916aa7f317cc07093f88283050421384ba82e73f647f982eb2009036618f94d281a7034c0b980d8ad031cd43ec87db10f2218cb408680ae1b061c0ca811eabaf062c17d559b8e6604bc2649330a7b303049ec42778cc609dc15844b189fa4ccc25840a7961e029c557832b2bae2c44960c7452cc1029e4ed80a714fa08c404f959b158a2c3496a94a916264b7c960559b93b6029c53e959b16264b54586559b961a575c5888745014e29f41a488e12e1a130c2638b0b09e21ad4acd86f30c66189c8e087290cba17041ec953eab37029c53e89db013e1694acd570d93b6029c53e809f033e468c41c9113277a2bf2aebc9db161e2c34b8c8a970ade5c5458789db2bae2abc0538a7d161a4b545898743013e130c2638b0b2b361ad42d2970ca2f703048bd52c195ca130c263831d25822c2ab8cc9db161e575c55780a714fa2c3496a956f162556be39b95aeae2f07a40f68680abaf2c3cb8b8b130e860cac0dc8a97014e29f44ed856f161a5c5426184c716161ad4aeb5717961a2c3c0538a7d099606e454b89db0ade5c567528afcaaff1aecabf57138d6e1dd2b88c3332d415c3eb329254ab9f0b041ae40a7814e496c588559ba5f62bf2053d1a71626029c557959b15ca0c2c196866d035a0d741698b0f152e16c4812856f2cca4954811559b865a06b41ae82d3152e04ec19680a7155e469c58981ad161e16c42b7923121fa2c3414284c313b649ce939924a814f276c58681ad06622c3c8d38b13277e0d7438887132e220b4cb8782b3034e2a5c2b794a316121cb414d95cf090a029cacd55cfae2602e40c68193090205ac57e838b0986173cae757138dfa098c10a879d2ac61204057818b02cd5c460d6833106ba0b4c0d68331161e2b141ae8a972d0a5c3e1608ad6ae1b0cbc37c570b857645a2b84c1c7017e174444b92dd01ad5c1e1609538ae0b18dc35057038ba25c0639d946f2d154c8e39d93232d154b7e0cf92dead4b58349d4563581c65a922c1c7212c6a0aba2bec57d0b06149ab7fd517155543de299852f0a6a43dab7ec52f0a6a43cab7dc2bb15ed5be628d85150b115bde28f85190b115bd68a2879cade7)) (q (ReplayFast.packedGroup 6 0x5fc4c085d71092116c2318791095d11a6097889f130a068c274801d12ba0d1c27d9143106620942578469108a22be2e8898e915b00744ae80bf116917be4c184d326d606040c593e311b90a16bc789bd1215091648f89ab0ade26b200ec5ef048a00744578285098622b492d832d1182237c47688ef0b9e471c47382d3117a233247bc735118b03042e7856f24d9230619682d5238d22f62b79470915f469c89a88c6915b231c47e890b120e173c456974f11ed22b6a4c88671076492c4824289834e49d200ec5ef048a0a2400e42c98b0e57ba00ec2c9050a0074060974f11bd007607f82c925ea0a140cf84c3003a5d3c47888d711b21aac186812d06560b041af88e711da1c449ad924a914706bc16581052eba0ab200ec0ff25ea0074096974f11b103fe27484ef1331007600e883f2e9e03fa166d2fd138503fe47892fd11cd00761a2829b25ea067c292801d0a32148c28f837306ee1f443c780f701fe0b340f188a32e9e236447192f10906080c454c72104bd228e47892e7136d0b3629285190a46147c1b983772e9e238cad0848285930a140cf85250a32148c28f837306ee0b344a1895b09de030445182c912720d144a692fd106622a43ab88d301ee03fc96889470e22120a454c37506ee04bc096894b25a624fa451c285059a256c26185250a32148c28f894d1222250c060819f06e20dcc97e88392226234c4a98ea50ade4d842528954859b0a1404f814b0042005c05b819f0986146429185c7059a3ce42d8899f01820354889883924962712166c09f133627249c689be851317bc144956f244d0a262f7922f048a1374b9c4285917e230414288a3034622dc26185cf0e7613f441a883b10e20a244618745059a22a446288af115a0c04b3048ad86ee0dd496988bd26d222b2462c73b09860c2432988ad918a137445c46538b624f52166c745116e13bc1b9837725ea22bc1a186531092192419582cd06c622b40c18657090622ea329c37506ee1a9c35586af118a22f43a183332b2e1302144c289115e0d0c39d84c3050a228c0d188b709fa20d44388787107620cc2e784ef049e0d9c4b988a5059222b4329864f118a212426c86af11790a2639d84c3050a228c0d188b709fa20ec2e784ef051225cc45282c92e5622b24b9c56f28fd0a261bb837525a622f435482891189211e0c08360851344d44504285916e13bc261837506ee0a14456834524b6230c39b864f1182173c1448833108a1a9ca2988bd0d52138c46242898e6e13dc450848725ce22ea142c1ad051109162f78245050a25cc45c4285908e5bdc1428eaf11420b7c091484791862304423856f114a43f4142c285117143f6af78eaf80ea2282423c8c3108e22e24cbc32f2d41211e4608735116e173c277837106ee22fc142844d0c2a211c45d92e71141211e1ba8377090e1934a658eaf108e265c45e428589422282122c5ef050a09124ddc9bb13861cec4e349bb8e6a1cdc4df493791be5a3447648f9a22a4ef244fc4952f050a163c481ad003a147c14281e305130cb4ae74285851206b40108523050a0d941ae87130636227a142c2890042441c0c681ad0a4648c419682850e2643f444fc22d04bd1e260d682d3065a0d72144c1ad06620d7416980b5277e1c4c0d6833106ba007428f90ff126d09162f78021002e0a2404c80b725ea227c0dc824511f21e244dd89aea2eb1d14bb249bb803a147c3a195d52e220ccc1b1871b030a24de8ba826291f317bc1448021002e02dc122889f033e026447c89372cde03044dd80d5222620e49808643137b26f44e2530186e20ddc22684852d1627142e283330df526ee4df84c7137524de2f782890132008400b80b7113e06e412288f912e60fec49b833312f7190c37d4937adee24dc4e489cb0ade416a4b9c49f12070dc41bb863d089923e697a8789af1e1e22122d797048a25ea3c4c19f0f1252f44bc938d12e51e260cf87890f0e444c41a92fd265e266244fc021002e0a2405b974f118d0a2628c85232cea0a2444f890b0b8e23f427785a506e64bd447c89070b9e1cbc2f3886710be20ec40393db28d2192448281a71cce4ba427e8903090a117cbc6939b1201265e35384b8913f0a24b3a85a50a32148c2e392f50656227a4bdc37506ee4dac25c818d0e361bf244fc231033e5e5c44f897b138a25e4bc7830d204125eebc88973133e265c18693a4913f0d9c4e4889f12f64c044df579786ea0ddc9b584b903025e563878362af23173c93a84cb137b131c4de566f9332131c4cb4289865e59d42e2966f0e860d8c0c2979105121bdabc8c0210a461c6c35b822d0df90a26b50979505125e42bcac74306c60614b50801d0042147c8ba92e2af270dd41bb9456ae33173c974566f86e20dd4b3784052f261714195971911e15e4e28c85232cea55bc2e357918e860c74acb91daacdf1464291837106ea1b140dc966eaf1f5e3c26484cb13715e3e48284c512055e3647f84cb13515e2e3a4875b00c55e26109824caf0f041c23e57838cba55ca4b3c37306ee193c3268967275226126c9d77f130d245e11c93bc8bdf17bc4c78981116a364c02c89172f06161caf7849f13055e0e4c4873b034e173c060837106e6264446e92e7130a121c27f88392226218c2f4978726c14b9e1b98377020e126c23e4d93931e364c39d89889b27) (q (ReplayFast.packedGroup 6 0xb8cbba817e918b26b447082e302fe0c14189830f12ea26bc4a286b70e8218dcadc48bf86e20dcc1bb909908b2425245bc37306ee3d3422c8f4e914b05fc17188e690c300740bf82e312c91ee626e87b88f9b12141b98377071e4ea446b47b9890a1e6e1c788e08eab13744db4407834204bc0ab43d58d521ccc36b438f86e60ddcbc342cd8f9a4f12104c09f2661008632f82aa802f005c0508231299a489c0fd80210d4257fc16641c9803a2582010c0a10462005c91381fb201e0284118922703ce005ca66837303922304104829d004258d486e87b90f3611a2104c017014208c491381f31f850086430852f0a960a7401041c986ee412a010c1b3014208c491381e70042148c1b383730bfe58d43dc87bd0f36144423481c90412093c1158fee859b48344d640a186e202848174245805a4ff2050c8b7059a1d540178381071e028400b8245299a090c1ea82cd0eaa01f401783770fc61fb48978771209641647f091b1014a0c34b09438f8142005c12294cd048609240ff83d5059a1d541b3837306ee42d485690a51fda17cc0da859329ce1f8c89788410f6e153c12792251fa109161ea80a1071e101c350920d128a06e412482452161101e1c78755059a005c0fd829123da101c16291fa880f01f4017836706e60ddc85690a51f423f4492280e1036649ea1eac2970c2a0b343aa807d005e026400b836706e60ddc147838f1f6a42b4852906901c249140db87e30fda049c3a487852c6a0114079829b1e4207cc8fd438f859a1d5403e838f0ee21fb4a73438f8eaa5bac7c5427181c60bac138911d23610b363aa802f00fa229429785070a060d9c1b983772dfa43ac86e828f071e41ca050c75500fa00bc1b3837306ee028428185070a6a14cc87a90df21da0a3c1c790748143415c2c7875500fa00bc00b8059070216843f187ed0fce1d2c3f7877110aa0f541eb80a1014a4564354812f033e1cbc203922723da1cbc0cf80c101ae444c41c87db2d164c0c0bf832b05c6249446282cc880f005c1b9837703e640ec8258e171f86101c8b14755802e0f143aa47a98a6a14c4867475591ba22fc9138f33048e47f43d4837106ea0ddc86690e521d643c4b9796fd21e61d54b0a885691bb146445f8f3323121ea41ba83770c2a0a3c45290e521d65cec7f88fb320e6038417591b10bfe501a452c3c5002d227609d82f68f533ccc4308519117e0d9c1b9837506ee47f48c487a9114a0a54143920d113a40ec825904320ae3f847c58ffb0b1e0214018838e914b403c7e181eb124a246449588a511f25a2a3d4c519231214bc1b3837306ea0ddc912824f2076412c8218fe10a921ea42f985ff20b223061478ffa917f06e400b8075117b149428c85230a3e55b245bc375208522be3b387ef1c1522ae4d197932efe5e344d7487790aa1d521c7c0e306fa1f8c3f7880b0e920f541c793e890c30dc481747ad8e8a0d7a256c1f503c5119613982ab05521c64aeb4061ad4e1f8a00bc371002e0dcc1ba83c900c2079c2328eeb205e40ec821804300565bdc3369227046212b480781e91f864894127805f0eb61d9489787ed0f6e3f84b6f90570a662222256c37720960dc4817829529424162232c06103ce0dcc1b883c90aca0dd41bb8e171c36412c81d96f70f5a26fc473899925ce4b2c2e789b302fe1194a3a873d095a44dc15989b90d4e46bc26047ad86e60dc41e4856510c223b43d688de90c3069c1b98371079201840f396f7259605fc39f95d9107e1f7c43b96050566048a256c37506ee0d048259043095a44da3c8d15f0701018645780612b3a23b2030c37306e20f244578587137615940308861003a22ac4af879112c521861b988af20763bac0218371205e0f242c389bb0aca22f443088b7117e56ec2e781a925d122f64ce89c30b9e3c32430c06106e622bc81d8eeb00860dc481783c90aca22f44cc8861056e51d245ec02b2d0614d445ad50500c521864cc896312d651d40e682b311024404473406186e622bc81d8eeb00860dc481783c90b0e26ec2b285d10bd2218443c88bd1186018445a85350cf522f62b285d10bd2217c8c1837520860ddc8258e1b1c2e149428c85230a3e5c0c8d489c303722534102897925a626e425691370c921934ab989b2916b19243269573117522be1b983710792159449288a512561eb448c48ad8e321c3c34f489f8e8257e243bd16905661eacb7b892b10ee25b4476865f259a440cb5e827316f11eb639d8791ad16173ca3744698a9e577a231c29702dd05fe4c4817f132611a4bc9898708c6026400e898f12ba22d405f80210a46069ca5480d5098e1dcc47d9183016a46a41158941040a1e42231c98908d2118a3c8c7ad12e1118e45a81a7003a25744c785d102fe264c1b883772cea1694974848508c6260c2268635132111a60bf899309ba260a0bfc469131205fc47d84c3098a364a234c98302fe23ec26f84690b4a2624398801d12ba59d404c88b5017e17be0d3938909f911a64c789890bde130c23445ef931205fc47d977f130e1314234c01d12ba174414488b482ff2624234817f13221cb44b3801d12ba0d1c1ba837709d2068c265846309f620cc41d884927b65e12234c01d115e2572231c487130a4b9c46e417f915a00744ae8347131213a439881a30996260c44f89850bde261c09786a908d2) (ReplayFast.packedGroup 6 0x3fe07f80e3132a1b4c28f872d0dce258400e82450b9e038c4d54245861a1cb4355812d0686223c442878d0fbe1f4430c815901fa224412293c48dcf1aac1a183570bae212441d84fb1351192eb5c864a8da7147c071837306ee1b4a325c0e31356038c32589a28ca3159c2b5915c8c97038c4d489bb0c961942369c64d0c9e5dba328c0e31171192e35784eb0686147c07183572d1620cc328864d0c9519461ab968b106613ac28f80e306e60ddc4d093a912d2193c325d77d108917f689994448a4719449f6451f81c626b228cc73106224884931937a86e31d0c96840e381c6190c1b883770dcd107639b94aa8723069c991406180c253821b3c1a724bd038e1c784a101c50a1627684eb1361038e07188e681fb0c3490a40e391e20a1407188ef06ce239407e88a086cf0dc41bb84d308a503f61ab84cb0e62068c27d88350f0e20cc41286a9025e220cb4884af0a32027404d80fd1ca23a2400e88d506ce0c3446c436791a6226c1b3831f26f223b207ec89b06ae132c39881a309f620d4438814b06ce03840a780f10eaa1b648b7877b0efe185c2c7880b10821d2442a841d0c9603f41c8933522b1146626583570e624ec4189801d11aa52a4476428581c60dc41bb8285118d04ce0999268850b137c22940e391e2185428c828501c60074463837506ee0c4c28f40e381c6146414285fd0c2a148c1bb837509721cc41ab86d28bfb1cc430a83570d4e17f49b587550da7239446388d52956068c0a7883922264bfc45045fd83021c3c35386150eaa17f40bf8313118d17f6180829506c1148e1ba83770a3f1d5435386a90972239228cc61509be5dfc291873106ae149445e851909f6069c45045198e6220d4438977f11ca1aa428c86d6851b04ecbb540e3850a038c146851e8a4b02d4b38451faefe147c291c4c511c9147e1ab8fa3065a48040bf428d851a1466185831102fe5dac09d88d8889b1b4c41a428d8a4a1464291851f2ada0c04b2c428586ae111c00b40e38c2a0ddc2268301051a1e6c1428faf1f32038c3aa86a90f7e17f23aac3570ea91e6e1ab837506ee12e43538755a6e6231a226c44d1f46132c463444d889a0a147c6444d86ea0ddc96988d9061a231a1c7c01706af0dc41bb848506ae11341c7844f11c11136242875511ba11344d447558f362182226c8b706ae12141b88377090e113422789ac889b222c242844d11ba23fa226c75506ae1134180891905c605fc18288bb0e8222ac4ba86370d6e1bda45dc48511ba26ba226c35706ee0dc4242844f089a131c45d81a30eaa12144d782c90e62247c4d597752e5a22e400e92f912c122ee45b875506ae12141b9837711560b2448f82dd113e44d432f817f12d20ad48478459211522ae1ab84852b511136455875506ae12141b8837506ee11344d184b905ba22b2455c8b70eaa0d5c24288dd134622ac9b581810316102446b48b786ae12141b88377089e2682445c3570f36052c8da833b0f360d5c4d4814b236a0c04bbf89a3135e131435489ab1116499445c488b86e20dd42d285b12eda1012430c9a111f626a23dcc5cf2c491e6e1ab848506e20ddc227475591ce0d5c24288e1118a240c24388ee86af0fe41ab42718bfe09c21abc4850a4a1464291851f111622dc3cd87b910c2121c471835712021d5436288bb06265d8c0bf435791162184243866d0f721e6c45b84c309c2135c1ab89b70d5226c2430c79b116e222c242890711de5644498920d051e0a5409188c310c22414484890b8356059c451c18b024121860d3805902fe218445189c72e1225ba482c88b120e1e6c242920d0c86272c2618904920f1e6c24288dc920b0c4c99c48c58a4a1464291851f11c51ee61b9848506ee11f41c788b70306062c0b387b9118d1e6e4458485118a23ec3cd89a091f7121c4d648c5918a2382164c07505912316242978313421214b5f82dd116e0b8c0bf866d1116130c1e293390d42231431b8907135d22de4458485052e0a4490688e1071e048c4d08487135a22961e286a0911712144d489391352137c48284d31372244449f89b30986121445288b7111623744e148bfa8ee0df2445c8bf005e04bc4e2872d111522964d48911138a134c4dc86a909be241449f89b309da242c29285190a46147c18a894d0372249445289c30c9a1cb44df88fb0ade44da452c313114924fe242838f11cd24e61b88377052e1142495c2e52e352466180831305c605fa488c4dd1351242e1a08347003a258a47ec73d0bd123ee2e789988f9b1cec2e788fa8f730dcc242957306ea0ddc23e818b0e3213043e683450c920e3cbc187b911f923ee47d884891fb239c47788e511be03fc47887370d5223f22f0c5cf0bc123f6b9688ed275620ca45dc4d31366130c47e89b086af26dc4d98731090a149428c85230a3e26d447181ab02ce48340c5813b0c2a04844bb82b305aa22ec0bf81a7060e0d5a46bc90b11ad241e47089070d8a23fc48889ac920f23fc0d589069223121424388e7138a06ac0b3818b027604844bc82d5060e05fa485c4871351241e47082e302fe0c441838945247225d246ec37106ee18f4228488b86fa1fb43c286a9090a483446e86150dae222c07887d301c212ba47ec73706e20ddc22889b70d52185436b888b11f720ecb9648dd86e60ddc7ce84591f3d235e4d689a911c2))))) (q (q (q (ReplayFast.packedGroup 6 0x27164e2814b01e600c44df8e84938b13cc27880db01c210cc75449bd937a0a444db49c380d6008a4dfc4c3032206241fa8168937b06240cb871509e61c8c090869f137725b470e49b9890e35424dbc4c3031206440b549b5a8d638524d9c0411afd26c60cb81890d1e1a4409049af8e2a06241b249ad835258924d5c041008635fa4d4c5f30bea268e73b94891c6d268626e86352421267ea318a77060e29e2084c1cd2aee06ec0de81091206251a45bc6572a8d1b9e16086e72b560ab438788b6933b16e42df85c09337004c00c809100ee045cb1c49998066496231dc63b0c56149a4cad52526ed264e582848715fd22be2c988af277126462fa85310d9a1644311886b225e049ca1b45fda7da07bc2fe498f8a6a1b2ca4b91a0931319cc1bd861b8fd21f9442e884d0c35261e12b870525d519be3ed88630e5e1744b4e93dd0cde17a24c2c09f2715260e35a952a93031d9c9fb4979834e03524bbc73b0bd11de60d380bf0e761744404880326261ed43bc885f2352096406b80d527ba17a402080270b2214ac0f685b71d1621623b4c42108f919be2d685b10ba2069c05f873b09d20d1c3ee87d510761ddc8c1968b09fa035c06a91a904b21b1c01381ed00f6152c422866f0ed125d63c3969092e70f2c4b8c385080925be478811e92db56b4588496b8b0215ec2934969828e1b0418f958692cf027c9eb4965926e05a2235d58904e623ec2354963835647e40b34891861e4ce22ddc3230b76086ca208526904f04bc9348827112125860d3926092bf000400580f092bb39a41cb441f81c2107a4adc5570aaa015c01149558d6a1bd24a9c7210e261a723fbc7f708d115e62ab85390d1644f4b49859f0a4d15de2bc85010aed253601480628ab31564b3e4017802e5d6a313c0170c4d252e00b97608b77005c2dd4947802e4db22bec0170af9251600b96d28d73005c35c4943802e5ada4a0c0172d8124fe00b96ee9273005cb3b4937802e4caa498c0172d11170600b85c0924b005c96b491f802e579248cc0171641245e00b95b29223005c8f74909802e52ca483c01727a5241600b93b49207005c8e04901802e470a47fc01722c123f600b919a8d63005c35848fb802e443a478c0172219183600b91108047005c0114527802e149a259c60d096610e23d8c7b122e523be2b7968091db037c2fa942e9187068c46148bd8a2e22f2473c1a506b50f5618983d48ca70c2c329475585761d52472c5d111f9238e189959a91c306a48b648df819655e246ec2c72ee1236639f95d891af1ad4aac42cb85965c9246ac1a92dcd09d60d296048213042413a48d38e7e593a466c3231ee9231e00b9228918b068c90948c38e624cfa45ec51d2b4d22ee159963e9173198c8b2446b8e320ac2209c4ef10064f6c3ab846b082522de0c1836082db02d40d6816c91571c4c99648a1820e5a7a44dc25d0e2606141b2488b8e76173c93593bc910b58cc1bd488386765dca430c0c1278d211e26593388fa306a493a47cf857615bc00e47b9834a1ee23dfc5cf2c011e6e26f958c87ab13241ea46538e5e194a3c6c2f703025e5417c47558ade1252373c7190e220c5c42382fa8da71cdca45468d8aae07e48f34685806214d49fd465b802e127c31a87192d124ffa325c2fb05ee167ca6144958352173c00e441d892a019a1c7c6850d1a1ca21abc7210e261a6a1aac65b0ac50b263998da706a905feb2a921e81c7068c0d0819f149102866048b3b17e25514607401d8e7a51ca00bc64b06ae0b240bf81a9003a0284071849f002d0b261a88357003a0284071849f094a5ce200ec38f01c6127c45c838f01c6127c164801d083a0d5c325839112c1192e1c780e3093e26a2164c38f01c6129416488e6802f107400b83572eed10761c780e3093e26aa164c01706ae4c3a00bc01701c6107425282c8883b0d5c47388a1034e23b439d968b1072444c43181b911a60e4446a801d11be24dc48b95f2802f10741ab80e3094a005a20ec357119a239c45088ed2d16069c39d883910c6237c20e85cf26bd175e3a095fa8a3f161c100441d818252b21b9c83125ba225a194c71b0ded072632f82ae81ff1cc427d40e386e60724271814b06e603fc0718975065246d20e4c3732d72072428f80e306ae268c47f841d135107261b996b90a3e038c419883f23061f7c36985d70392268c45c88ff11c226a4bbd95af12d2192c0bf970b123e0c8c162923d1eea07140e6820304a62582325c1af05961d0c18e83608baf038c2eb864a8da703fc07189748c97038c47045d7a5ce26821bbc02b11690dd618b93ce86e7038c4ca80e313520d5c28f89af06ee0dd407f897525a6268c262828509d61cb441986a90da6072442285cf135507261a0834703910a1639b84f6848b1c6437b40ff848a03fc07188fe848b038c4d482452efe192c07f851f01c60d5c8da89a3098a0a144b48373065a05fa122c4c30a3e192c39686ab0686038c1ab84db050a1b4c4d4896909d209121b9c307056e543a122c9950dce1f7442485d712c200741838244850b147c325872d0d560d0c071835706e60ddc9d482850da626a44d18135132a1b9c3e787dd1092175c4b0801d060e20a415d82f30566247c10193528dcf20ec27b464b8c96038c4d74245856e20a207fc0e30c9626bc0a580e32f1a038c07f81a31351) (ReplayFast.packedGroup 6 0x37ba6b4c37d1bea1fb40a78785227635a2701d4831cb537de7368df71bad36c614881891b620a1c29d871506c60f047014ebd9cb637046d08e83229639da701c19703121c8c08f82e71daa0ac26d8c2910e3a064414382fb052a1594159818905ba0b5c7a68dbb1d7a059c6d88e029d7b1c9c8c591fd000e388c38e83ef0b4619b44b585ed1d793d360038e2307fe001c71181890322059c1fe80071c461c7438a84f10dea3c861c284e49b6336ec3368db10a0a3c841c087e910ba3d3472192331bad3d36282899f0c493c8674285f51c6d36c66dd866d1b6237046d0814f14f22a0c53d8495150936c68f08e431bae36c4786c0df1d87053c6fa4df79c863b0c6d893e11bed3af670491e11c653abe1b4836b1ce11d663ac84689d17001c1f88e229d1319b494c4693800e388c22386929ca338a424289ab074a065c27981891b72047c4a695ad2e3d38d60038e23088e112c73c4dfb8d9a16824dfc007137e388a6f0ce291ae63824020852f2c8e369e8c9894c9b2327844ee848713c926fe22389be9b1f19e4a764d758d4a078a4e5c29706c126de14e84ad851e38da003c9b7070a382400380311b71001e2568e290a5e0e043f2884d06f236e46c789cb1aea001ca2e8da71b2249026d3c9b70986113ca448e3c9b23052c4db84f10942190c5404007800e0a3c71a4d75895a36e46d38e28939712b4714852f1396001c4db84c327765634a448d75076236449198e349b231f9442687e3223e0e940f585750cea390c74b829d08d135d62568e29000e35dc6c88d750cea09ba6c7c4ad1b7226dc26192c3277656342508de0939736e46fd89cb291212b47148007136e0e146c78e491c6a369e29792329b1f26dc1c28dfb139652240148059095a38a44d987610eca1e043f694951b4d26ce0f7802900c637944d949cb800e12b44db8d8f1c9a272c1c28e769bf712b47148007082a363c96181ed136e0e146fd93cd1c9137ee25684151b1e26dc1c289cb1c1120463f7880b10213786a4484f309e2510c06d80df0872390c2f68535229249043f4814b10ba54a45404dbb9b7600c40158d6c9b7737040148d7c895b0f042564c0782a637d22b8c1e927990e8627983a0895b301c4db8385000e130c0cb84f303121c8c2788dfb29120ab40909197003639446dd8e370ae20a742568de09cd7377c6f24dbb89e626dc1c284c309e2465c06d8dfb291239ac7348dba9cd7394427989b7070a130c27891970036036c0038189032e04843918dfb29120ab46038e69095a36cc14e857189e62b6c2b8959f15bd12b62ab84ac9cd300c4a214e5189e626dc1c284c309e2465c06d958d1cf237346fa8153052e3992716c02b1d7a46826fdc9b7070a130c2274c07800e37fa1d0c5550741271e22c8ddd283e4fa22b8c007136e1c543919592800f26dc14a8385000e26dc261845483ef0e942b84007936e127c4e381c5000e4b0c0fb85391da9001e4db84c327765224250849f070a1c540c48e5105220d8c173829b180e0fec7198e091bf638b42fa80072251301e4db8385180d39460f889c69c83524c1ef4b3f898a2cfa70bc37b00624422705c031248137d6018947a9bbb11648b14d9b87ae0034b6b44679cea119c6f74d8f936e130c9dd4cef8c46143489649c7852a33bc4e38c079c6636e44db84c308a652246cd8e09110e37ea4e3c9c703fa1c9c0fd82951b7233bc6ed81b31b1e00a42618723136e11541d58563052226dc2618cef0e4e0fec1f3803708a6522438e8189032205ac0dc81bd0d2a168c29385ed180e38cc4c78e08980f1c5438e84c30de6301c7614d8f936e130c22994891c520e946dc8d911afa35d42968369006253a444385f50fc61fa46b4898f108221746c7858b0c4614fc12594c499df0e144db49f593f627d426289f6938f0a543918197050e0ac44e389b719de127c25082e69b4f35d4a708e3699df130cac689b6980f1c740c882fb09e239ac7208cef1be92c862508454938f1c540c4829106c526de4e38295138e301c96189b71c5237fc0f58b2100ea47ca6c9c57f0a4d26ee25389ba9a730aeca154c07878a301c8f989b6980f0a544e349b7936e5212590c9b709e22c825bccb971726121c5cd4b21967630242638c0695ff16e43178526939738a496189c99ca653824e3c7150e3a130c4e389c90de5271e4db89c7291d27262d289b709861c7438a84f1138e523c37b830113922e5c5c78b990b9e26b4197963693931c7438a84c3136e271ca4786f70602169427889c9098e068c6938d410b9e5894b1b873b09e213cc69c89cb10ce20ec27f848716164b2c6a149cb89e2349c2e7873b0bcd272638e8715098626dc4e3948f0dee16946a38d290b9e0c0419792c51a11271e4db84f1138e519c5cb49c789e2132c2648d3e938b00fcbc549bd8182173c2d8924e936f26dc14b89bc937f065c0c4868f23d20f1c08e49bd9b7226f44db89bf006200a44e589c51af926fe4df89bd136e052c4e489c713970ef41dd82911bb9272629a9240938f052c27984f1138e1e04079914701b610cc73b49c7938a35f44df89bd136e0cb419d84c3032206240b4809906021fd442b83e707f60f041d58e751d0638a4738858f0a561b2ca278a5d1a1e4f642d949c5878626f24dfc9bd138a1e043f489c7137e0df474249c7806200a474283bd1b21)) (q (ReplayFast.packedGroup 6 0x1c5439184450922208c40d878510da187cb5d8485000e065c279818909e235546ac84591b82048415982d501de209c68e444587623a140c88673078a38a21c6c3fd16020ff41d884851d0a26a40c880071c461c5439184f1078a0ebc714869b1ce214b433989c1071a35641e683e31ce90e361b5862110d621cc4208821071a12221fec3b1090a064438a872307fa0f1434d43fd83220f141d88e85135238a429686730c4221b442681f7088a2c141d88e851c5219cc4f2819100b2001c1fe444587623a142968673074a26a43108873235a21ac3a58445090a06440038e23032e062427884511b82048420a895f05660b541d789a31d5e39c41f181b721f2210443d8e75079a345a222c3b1090a3a144d4819100b2001c38a84f30e460fb4714869b0a5a19cc3108d491a5a21b44268a5503ee0ff606089608763001c7118e8b07620fe46d043b1876218f40c883c5076238d41fe8e8b032e1c8c71492c3038a0a5472482af0cf226dc56f43fd800e388c1d88447032e06248c743ed878a06421d8ce8b076239e40038e23297639dc0c884f307da0ecc738845907fa26c458443ed9d1639e40cb84f303120fb438a8723052a1a8a1fece8b076239e40cb84f303120fb68c7896c87633a2c1f68db9005a0ec21f6c07d00f6119a1d8c0071c4652ec7458e7701c206441d88e7107da4b0c02286931c9238a40f581b306de1d4c3cf89b708d10fb61e38190845f5ce4589830715c9066628b8588832308bc6ff844b0a8e001c7118199089611146b983fd07da06442708e291b7207bc4d98aa10eca19d43f694e11d0913861e0844b9c3a112c0c886771c65112e391822f0e2a064434f8d7307fa0fb40cb84f3031213c458b8aa103d238741b28d7f112611644da82ac87fb0ff41e0844b07da06e41178723032e0ff40fa82af0e2a064434f96ff0332141c0038e231c3a19dc57c8b2509c24ce22a3c49f0331141e0c88e3287fb06640c8822f000e388c7148db90a0e395c33a844508760ff2283cdb903221c8c11787150d3a112c0dc81e707da06640038e23032e35cc0148af91572141c2708e6d05160ab47218adf01be0a740788e6b1afd13861878311150e13845964507845e36e46b980291c52079c29691d5265235fa256c5f5053a2e548988e3e889708bc4d743fd9d0a3aa407094ea87db08bc8f94199845e065c0c48199023a13cc4dd419983221c8c11787150d3a0f0434f4191845e1c740cc819709e606240c883fd1c52112c1f696c9052e04744df8e451c9e25b4b9c8ae50c6e0c1c58943ed895a112c1fe8e29000e388ca5d822f032e0624391828f023a26fc1568e3d1b0a373475180291d1639e41f6829d15ad12b622583fd1c52150c0038e23045e065c2798189032213c4242812512da0a5c31b84e502ce02d42c391868897001c71194bb089612b46b68d7d0a8e360a256c0071c46112c6dd94bb045e12b47268e49290236f2256c0071c4652ec70a80071c46112c6dd84ad0ae208bc0038e23088e112c6dd84ad09e60fb43b085470eb61d946d9874b0fda48ac1c08dc50a0211649f543ed86de001c7118dcd1bce0384907804301e2141c28285010a661dec75a874b10161d241f68397083e0f3c74d47618312065c0038e23088e048425684f30a8e36cc9158dc5285211643b0863d162d1d8638a84f303120aec4e58af08a8f038473444ad800e388c2258dc11c6a151c3bd877d10161d74b908b1f1d8212b21fec22f1b720ff40038e230ec20fc472447619b722c1c42881ed135600a40038e232976018c3ad911f288e0a743b0828f1c751d8658381ed1b7226ac01480630ec21e042a34851845e36e41fe80071c460fc46be43fd8312065c08e8b07074a001c71194bb09e600c429788511af235dc1fe81eb1d12129a6bcc52f0312065c08e83a50aca13cc0f68e511af2129c33691c49af306640cb8189032227247274851960e001c71194bb088e0ff44d594e103da369a3a7c76512990ff60188d771b063614a2e88510a8d08be11781e703fa36e40f88ddb07fa0de46f043fd852a382411781fd1b720ff40f380071c461d3c1ff8d9c8e9f38cc7148d7313563874339874f129935a6abf8526845f0a547418d791ad208bc6cec291000e388c6ce844508763af47424d799d0635a46bc8295052236760038e230e3a1c540c4819109e2378a6bccdb11c5214bc6dc8d791b3a483a6bccdb11b7238a46b4822f000e388c21d8291006235e4a7087ed0f0a1dc46f7814f01e6003407096eb04723a9a6f7c0310a8e39826bccd791b0651643d294e8845f08bc6b4c00707ee388a117c2911b621c54391822f0e4f0a5434d422f852a3a0c0c4819102ce396c6dd8197023e36c46dc80071c461c7438a84f309e21bd427287272b9a147411747279c5213cc06d8e6515320f241c58d7f03da35e46b48d7c845f1c740c88e5b000e388c2788e830312059c38a86f509ca1144a4482fb1b76065c08f8db11b7238a42798f212b9a17b42908f4d045e37dc6f780df1c6d08be00c872703321c540c4822f06c658641314e379c6e38f4339960e9e9b13cc8dd4f2189e6006c8dd4e659cca35a473c4e83800e0fe47114e5b800e388c38e8715052a0a4472d83fd800e0ff47114e5b8312064427886f507ea059c7904e0381be37d26f7ce031ad238dc6d08e8327c2) (q (ReplayFast.packedGroup 6 0x338e289851d0c8d2e361ce802296fb23c40904b7399c62df45b9830b17193b06b158af4822319a408882af050e552a75ed0c121423e94ba6906a9d6f3f4c77e81ed21792f7e5ef8bfd056e30a275ad0231dca07b47de4eaf9fb2405411a90049d533c9c80a823920093a9e7f390fb1e453a8e8198fff2e9a3e3a259c4b308a12df6181831116f93a6e4cf8a889d2f3cac1198fdc99c70c3c18a830919c535f66be94dc9d1737b411a8e2a9d133cdc11c906083cb5a5c0f24e859fba3cac11b90349d0714bc2959034922f0b640dd89169cf33f6480a82371e4d39de6ed82ac9ceb376c9664e71852239c20adc03323e2056a152c193054a098a432c3ad26ed056e432815a9ce353340914e6d9bb60ac2735c3c1024538262348e089ccb168c29349ab93565c3a307d4db0216183a730c6bf0d7625aa4d5c9ab24a9396e22f91769caf14ec8c34e518e6a1a02727c7370e5a3582726c451014d336e0978cda9ab711a427084508f3f16c43cf4b9f9ab6132c2628b9e9c971c84389869e9c931554b4b4e458e4a065424042ff8d760bfa71ec7191c79390e2e0869a970b132c5c24e3f8a8e171a71ec5a31bb538ee360952682b700cc0ad85968c171d14305404f809e077271ccddb03ed006e00c801a9c6f022c9c14e3589365b32233c74108cd38ce16292cc9c530fb40f14e2383ee0fb46ed81e29c3b0b6441e401b8022006a70ad31b0cca149a40bc817116d14662628518945f290c52d82b7145d383e1fb84549c1313842294dff97363524aa28d5092a7189c4a945fd8cea17f26fbc49f0d4137be8e484049bcf4eb4a844de5887e475a6f1c4dd080937866a48d5109962e6a6edc6670cc6149a6ebc6b91283250425f4ad98c9e2b626e6c3f908a937161fc84529b835cdc12f4dbd878656326ddc0eb118d1b8637086e903ed36e6ba08515230d36ce3588d66864317644818321045936c65c4830919bd36766ce8db1217e19dc8584db18cea19e485a4da78356059a6d1d39101e535f609d8d7c9b430d741af818526213676840907f0ce641ea137c67504dd366e1d680569b0b27e451d8a65118629aa6a1c2fd0d7e350a6c1cd670e32175a6bfc6b71acd35f6045864b044d35e604480b69aef0dac1b690a29ae706340c281669adb14fca5349bba812503414c444b9376171a153c1c51b12112c15385470a4d35a629387190e42168a6b3c6371aab1d0437a42218442350e0de8d688037006c49c4d17831a06140b54bf38e321c3c34e4b1f8056383a584cbfb090e2fca583c16302ba066a52ac49326dd272e4e58311061e2e724e5cd0f062a2e023a7d64724861fb4005874e938353dc1878311168d26fe0d5912a90a3591433988510fc926ee2e083a48c3719cc30d9644936f15244dac52f29f115c608b8113010d023e0478570822b045408c819a926f24dc0cd49b38d961b4481349b18b9e4a124d7c8f122a912f64a084bc93571b8422f44b98d7212e23b7c02d235a1dbca7949a9ab822ca24d1d2a30505251680f8f3320b2415c8a5904a88371fbc40583d7001a106a421c81f091106464a281908a9f40ec7e1854f1085266ea1396dd0ecd266614e915a92bf1ae425f480f9b1206cc7158e111c3e38bc4078e12902303840a8802d10221dec07948fd8be64732421d0572096410c7e1905320b206cc407c5310b1e0db425585f3108614443fe880f1b351db6016876d28a9050e0a1886d827e008a428c84d0aed20f60c292da90475194b064821894618f4b5f94cd0d41206e16291de8dcf09cc18b86e68f4b1084ad1479f825e1cbc18a84c926f64aa49344781843e050c97986fc8ec354c415d953280a7125c9a7404f80a6013c0cd472987e24282391c1ef1bc91c76296911884df14b41374715806a5c7236fc83d0f4a537a351c6b7063a1bda349c49f08a91a1e0d6813b0636059a305c65d09321a8a304c3af078612022f8c0c1034e444c431936112ed001e00392588b2f001c4cc4579800e15e22acc0070ab115c6003899a871f001c1c74547800e165a283c0070dbd13ce003868689e3001cb0344e7800e5a52043c007010d1386003860888d3001cb494467800e5a6a22fc00729b1112e003860a888b001c9ca443f800e4e7a1fec007262d0fb600391e28763001c8cc43a5800e23f21d0c007227907de00387288337001c0cd41978356532409041918b821a7a0c4c0070db61b8c2dc91e30a4d001e0fb81890322065c1e28e290a5e001c71c8ea2800f07dc0cb8dcd0312001c71194bb29123adcba68e3c83ef06441e28e29074a0e8422f84590312001c7118db929d21fb43f28785109a07dca5d92c3052a517472641f7831236e40188e29090a1c54391869b03ee3aa4a4494951c8507de0c48379006214bc24284e709e219ccb0781f70be217b41d884511ace34b46a48d430f9a49021d8c18909e613c4a4d8438874b001c71183a507620fe46d143b1875e06421d2c3ed03220ebc7148d7f031214bc01783810fca2134a2e8e4b0fd2217414a8e97281e10fa0fcc04b03f24aca1d0c18903220f1471483a50a5e0dec3f187ed0fd21d2c3c2881f22c60e642468b0712be19cc6eb438da6760a0a0c4ce8b031239e40cbc3c3032106261d88e85135206441fe838d00d6062473883a11c5214b433986212d5e12420c4c38d07fa0ec42428e851352) (ReplayFast.packedGroup 6 0xa3c145858b21ba1e3482b4399a02a3c9c8079007202640240178533070215243f1874b10f60e6422b8d91153257142ef856f10c22be26fdc049078a031c45287151e9a37ec4498fb505520a2c7534dfb9476405479390071cf23f648b08c57214a0e0c1458305200926ee83d8aaa818f22948b68291052a0a1c11880c70cda26ec1df91591e1a37ec29886cd226621cc3124dfb9e7240d47c88dfb200126ee45280c70cda45b4118828705220ee414a915913763c347419164a2db0ee41e28291018e22941e183af0e2a0d5c01a81c30a2e1c54879911100ee24e40248f4d00ce3a9cae68aae8d371c64387869aa27b44f4a12512b87e2414a063c3b9018d3e8e8798077008e5372063c291018e0a1c14a83c3046222947d183c513763a0c8958f0d0ce6459689988730c4a4f943669000a2671fac1bd8f2b1f0a1dbe0a7876e9e1b3cec7c990031e1a40da895d0270ce645627d1d01f1e6640bc7fd90591f1637ee0a786de8f1b407c799902f20b200bc6fd40c79f460b0414888a5006a1c548c882872436070c4dd851500b243cc8888077008e44cc1158ea70f1a44ac5458ab7155e130c26e856f018e287c9b88960a26744cc9714fa387863e8c14888a5050e00d40e1851505ce265438a834d22ca023c11551659d4e5474876513dad8e02527d1c2e7006a0a1c7d15099a03e08e47994fa3a22243cc03b89390e42547a0ccc51d03313c8654b90992e7122be9f286210be63fe2452c3c3115e2294315963d1e4222bc452862b1f4658f43199165249a44f28b2d63d009a10ba452c8af1f4622928b0cf27202e401cb178ff2a2b340648138f8329fe3fd2721c7411c85451e07494090432008a7d1c295078a0ebc1e183f3115e0b1cb1e866d06ae00d492682490486491c1aa894b0bda3e8c1fb8dbd0a4a05fcb188b3aa27b0d544a54f218af6252a5bacb75173a0c1c5c04d85830e059a64bc5170b8d26ee89e9022915f3c848a3963d06560d740c1818106be1c3c388899721e600d429f924d085e35b4492804d05fa0f1464b89bb0906129c4b6904b203e3e2c7998fe107ee0f940169053115e410a64bd63d085e01348888f21228e0cac1af8713249a00d44a3835d03060674388872b0b4a01642b183c307e618244a585ed0c6228ec6c28c9720b241543e6902e992f57146c8937101ae1ddc433968d27ba325a6c2cf27202e58748034a3b917657fc8098673202d27e64fc8d85061a28ea8a3d1472c7a10bc02480352dbe0a1c14a8249249a444487983c507860fcc1f2915922b725b42c9513d9e6e3e3c0a7913ca2b3536c903894aa28f0a546dec3f71b79450e2b7913da0663ffc83186df1f1d44ee4818262a26f3cac0168f84a26724e4389871b29dd44c62b79012a25705bc0bf8b5716b215bc5974f21878a3c82891c1d90a4d3c861f98f20a23b4034793900b202220447c04f21a1e63c8401a96df2c7a14fc92682490b7a0fdc88c88931e4e401c80990051fb24044297802f07024d2ca5f51199bb62492888c01523d5443e1d78562a21b4ddc8a2955f28193c86b1e85bd0b863c82476d5250ac201423dbc7b72246504a2c9d0431f8640bc7f0905520b23e2c7fd901f06da164cb7e854b11d9259e0c18166831316fc0c442c3861e259a084c2c3021122be11988ae8dbf00c436f50a5805e529248cc669123122f629088bca14742946fe46bb8d76428a884c2412a01393e39a8e4e9b73068c8d247a5848236e235ec6bd0f4935b61218d6c8f0303243c0481b820a206a351c7430d45237e08188dea20313b49b147cd8a6a5b82287c4eb0f99105e2878416810306d404047d18b9e1f4287fc73524ed08261878208a1fb00d4bb350fb83de5a8a87ac1ab2cf5165e21e940c82bb058c0ae859691db0bac4764f2185ce376c17390f3006a49347908f4ea1e7004c8f84fb59f6a2a2a878c1ab241226ba876d01f20ae3fec82c89911fc143ae228829928125194a3550e5a812086cab84d399f8e40fc6ee904e997f34e465f82b91a19135e228845509ae10e286ed5cd12d9433647d82ac9d833b0454e50bf85762c126d6cdad15e92f666068bd917e142d619c8d669b67091c6d946278c4e1a7a858ca99152e558c23f839d2a5942966c481e91ae1428e13d82f8a1330ad456b508f97160ae45b54bed9f7a07ac8114b35966a571c189830517d92cd65a38b35166d2c6e13c82f6904f2c9c5418b1b1502209a845d4252afe47fa840c60d08fd12ce2598454889b1cc422684fc9c2b38540fb4fed9fda2aaa461c30d11853f9e7f38c529c87170472186db03ed3f4e7e98aaa818f31dc61d8c7918b630bc622864f0e5a031c0e386ab280941fe2658c7ea0f70ad4553507583420d6a839c2dd10413fc69878c769fdf205445b46f98e361be27f6cabb060e2aa27f3d55318f13f4e55d831314e13f468c1926e8dab1b548824c5d98c6317462f4c37986e315c15a8c3e90b71f0442d4fb595720aec55543ed838a077c6c483ec98bb121c62e4995932a552a7d9d3b716753ebe0c5809711f53e9639892669f473dcc7df960f1f913e7e0e3926e9f3b09cc719446988d2191a273c4e72d2e149a6ffcdff1a193e6625f84c10876475a5ebcbd7056e2fba7bacb4516660adc59b4f4f855e0a1c1584f4d8022006499b81c29e47144c28d95a503853c8647d88f105cd)))) (q (q (ReplayFast.packedGroup 6 0x18f4586461f8c3e2c32312c19f13c1187e30f8b2716461114541872f13c2027c0cf89bd1601187e44f87190c6e187cb4384dd1619187e44f86590b7225aa282c6250a0a187a3cfd5cd002a464223dc9a1152e11ec5508ddd08f62a7454f873b152e2a8c2d8879e9533377c077479f9b62200c42f968d152911ee4d08a971e2e37fc5508677153e2a5c54c970f154616c48328aa32df214e42c48943221a1554903847b2736224c0c5841508822a6cbb5879f14dd3c5e54b8dff13422a7c54b970f154616c477b8385210e4f347e68e3d8a763b526ffc64309ba56326eec64314751aceb4686b328d126866ee8a9f0b0237fc4d0889e9bff2a744e78aa325aa29bc2228a969bbb1a8431e8a969b630e141e489cf071651a454a4d7d8a9621024d0ca970b8216e44d040678f3a44e4033455f8992298223ed1450f3a11ec23e855f227135a62d885e4821f5bcc0ee952503be043cb4b4d5f8ba24ba2692cadd0b622b822f1c1a90b9e178a393cb3517521c9c2b7816499c32e5c684830519c9325eb02835b2b86357a603ce6105f105960b28ce1061a3492578d5c910da0bda51cc6370d3642d24d5c7772355259e2908c968dd31ba45ba8d0f061a3362393cb35175215bc5bd46e996ea0c4c1828cea80930ce402440a19bfe56f42b780a08b2712649bb454f8a6e15ec22544d78ba2173c5ae4363939631946278313169d066e39d872f1a95058e0b18f5f02a63c5a0b2cb7b1715058e0aa814f1f510586578848715f1057e0c5896682bb05940af819a809b1ad4ae940498b8a597200dc3c5003500eeb7c853713561ba42e3401b8786006c0ae8633007600cc02480b523ee01dc026835523721a841fd83e72212168c31d415d80760fec1fc8049016a0ee4159801b0cda026402c8291052a442434d958d0df60a1c8ac82f92e722c3c46a96050fba1ddc0698a5d060e28e20adc63d08a9012600d815b078601220add0f300764e0c1a48745035a056c1b140498036057401d90f3270601240b1801b02c20604336844500720a548fe82870d365a648ac82fb045d111631e879a8093006c024815d8e2a1a82024c01b00921c9438b8726809300ec01980770092011c8799383088a013400d8067222219b40cd815b02ba04f41fa83fb232e0a541439699045e456200dc3b9003513463908e3c88d740d47c890012e9a4192138cfff208e3f94138904c816f57d46d8961a8037006c01d803300ee012488890f308d65d1c05b832b06ba0d7c0c087110e1e0f0c1fc83e70c1212fc8cb843312da412c7c5902f203e414c0708c0688d700ec01980770092013488890f305220a548fe828708d608c40e08241078643b41fc83e708aa25b4a6d95632d2e35a2235c01b00760a441438295069200cc03b8047009601248799383220e35f4918815d0e220f0c1f3860908aa456a13bc34d27e5006e23583c3007600cc03b804b009a444400d8893201e37f47dd8f8120264024803854b06d653a43f187e90e9620bc6ee9163201a115c8fe901504ee091c12090051fb2508c2f691d7087243ac25484412022054c2684277807647f4019815b0e2a070c14c851709ad006e235803b006601dc0258049069a0aa4157953904ee1c8400d91fd0f4a0a3c26b81c10b25135e1e1803b006601dc025804d222243cc9c1815d09ae0f9c21a896d0a9d11ae01d803300ee0b9c024804b08d63d3c8fe81c104823da6390859387ce38f2235c3c3007600cc03b804d05ce4ddc024804b04ee0d3488890f32706056c23583e71f460a5414390dd0b253d367c19019204e1b7c7fa469d8e4a1c5c34e4331866205ba21fc45108aa10fc26984388a8f14f42a386db0b8d134636884d09e731cf44304f0d89a64df213fc27f05613a8e89b8031005e3c4a2f5c6dd0d35139e2f584e68def1d0437b4e39869a38e26fdd54312d933167b4814f1f61271ea358450937736dc49cd74d1bf12416af18be09183085c89148a58cbe24121ccc9bb15150e0e33392b680770f0c1dc803a818f2a7cb7d8b2880770f14063839900761d14350829706bd00ee063839900760e0c01a87210e260d941af90f3249a060c14b828b216228ec8b08575938e1a1201dc3af018e229482a8f33207640bc741802f0a920e043f187e5223e213401a9055201e493403b8fc3007607ac2ba81cb14760a744604383806a0ebc0638399114a01648799111249a01dc49c804907060cac0e0835f049a0d74388819d0302158c30489252162422c4b68d912b8a25c426184d31bf63a8c47b82b913263312751d37112c22c926fdd015200e404c8048fbb20160da4299837b0ad206cc2c787e30fd61e543a585ed1bba10e48064383806a01dc926911121e60ebc0638399132e229438a81c31e9a28ec28b838321ba558c388923106be0a2c34289c7177e30846128c2914164b5453749c783d6162a342cea320c5162e7dc8fbf1ee61a147e4438394764054793900722c23f6473c828b214a0e0c63f830d20090e662c588a5018e0f143908633006a0ebc02c8077249a00ec0248f4f11260e623c6d5652b99162e1d783c5018e43cc8888035249a01dc49c80490b164794350862b00ce07248eb828f1e42403c8048fbb201a271c7f9458b806a01dc024803b249a444487983af078a031c45280591bf608c40e0839911264ddc154956b2232) (ReplayFast.packedGroup 6 0x3f8401c902f23fa3ccc7c58233045514563418e4b0a290e9601c80251cae0e9228ac59b0a9d119601c80251dd6403c2328515239e41540f7858b201e407c8fe8f33046658b429f8fe10026529ca5b8f8b132e1adc0a788932b1229ba28aceeb201e14541d28e5720aa07bc2c5c2972bfe2a8228ad057203e08d411c8fe11e66462c8c4851528c20f2435292492a9a48aa232c465004a3f0c8178eeb201e272482a44658b160094775900f1f8607a470c81992e1e495448489970aa6224c28382af07f65324232458b804a3bac8078fc3205e415c29983a51cae11ec82a45799bb60aba23dce53111111965508a9d139e29bc54a954f013e23e21d2cf8b1e6640bc82b82390457407c14b828b20b25d347fd4111a612149a033c28b200900ee228845509a651aa012c47b00ce00941158111007625b45878039051e5c8c43e8893132e50042c5403b8456009401c971d051e00441d280212e4600ea1d2c06702223c821cdc31106062baa088c22b004a044401c971d051e5c8c008803b0556199c8dd403b80760f22088c22b052e2bfcac2822b004a11ec23280670c7a190c2ce858b04561914012847b0c620444033863d0c86119401c971d00220e941e4839b0a4e16742d286bd0bc62a0415c867924e627521d2c59d074a377c76e422b804a1a84033847b0456072605381c8845708acba38579004a1a840888a3b0bc72cb45948a8725aa27922bcc997045700e422a84dd09be08ac01c8455098615e414c8273004a1a840888b731b3a4ce457c457984560094350806708f6224c23280390bc6029c14c80390d42224c22894090c3e5d1c2bc461f8a7e35b4b3182fd03020d722f1c2992ea23934a04960d09b21a8a2c5c3a51db915e62ce83a5275a3adc5438315165911963ce802500720f22115c02500ce11ec1158039051615d2115c02500720a2c115825b8f3a0f22115d14d1d1d00ee2b091ba804b019c088847b0aca00ec01296f9033208ac29c8ed50b12154c14b91911cae0a3c00982ab1126096c3218ea70b3a08b4b638687074a2a042c543a58b62178a12dc96d2d8639240c191d88457395c12d80252df200ec033847b2322004c1d28ea7045a08ac2328da111250e968c8801300720a2c2bc83a52a5e224a2f1cd2505722cb22cecb2905722b722c5d27313ca0ae44ea45798a760a2c225cddb0555096e0128e3c8393590c57740259cae00ec033811108f6428c22580392322004c00a80251d4e096c2ce84671d4e19b414c81c904e63c843c6845708d722fc2464467a06a406411c8f2a8393537411681930a420724141425b9d4e464400a80130072187c2ab921704b6197c2bc88ad053256ac8e48405075a130c2c9878d2e7208bc99c444b8076019c23d803923220a5c1458015089611ac233858b03d23b9c7798ed32e9a3b82233c2970072392c4569191004a0a2c90b8467229a178c32ccb0f0b622c4a2f1c66d0f3e11142f6833f05d2178c8f08f932e7a400a2f1d0371f0a46747fb459f801639a22cec68b0c56167c1d0845f0b3a18ea2cfc59f12d5112e3a2869f0cb219743cf91d71c990e968cf81e90b150df6acc91d080770fec29b847b214600ec01c837d2df20664b8792551daa560c4d085530aaa141c1f29191002a0a6486e84552a72268caa1437d807214dc01d85a50aca019c088847b214619b4341857b1c96112c2cd83a506fa5ce458983110bc50df68c880250a421e7c22b848d103e1fa41be8e9720310e9672588ad074a119c32e90eb1e413d16015805e8077044423d83b7214600ec3418565060216941fb84550bc75ce458785e315f9019e7d1806715ff150c8c3406780ce3e6c7af80391e8a3ec429785332121019e8fe8fa308f63d7c7cd971d00220fcc29e83c900ce3d1c4b6940107362bfa7d4c5b90a4d3d1e29e86431ada59942e383f72b0a46ec35e8a811fd641f41198f4680cf5c7400886372cca46ecb9180671fa93e8e7af8f9b00723ea47dc86a11b9a3e8a7dccf4521ee3ec67c090051e4e053c7054fa980720fdc22a86a11f4728ec5884f9b9ebe3e6c7d180391cae0a3c7a28f812e7a3fca7d1cf9b0a7211ec85186832df233744d0970e8d0714e4341868b0c6e38fa7a2cf4520f208e48434f9b9ebe395c01c8f811e4e40148039017029e14d47054f5f80720a5c1458f499f02401c80b8ef7ae9a3fca760c5390b1137762d88b2c9b6325ac573c59d0b3e0e822c9c59300cd187e6b38719113d09960c68264822311ec30f81111dee36c47608b23164a15bc15c8adb0dce2b9c4cb8ddd164e4eb4185829721793c5e26e864308a93bde088861f08f636c401c962d00222c9415c8adb14765c8c4b686431bbf59948dd4db1822211ec591861f22622c9243ec96d079245343ce46198fd219cc42141118c3e11ec29d85891daa154c0888615051e0aac30c8b250cfb0ae456d46198aca2c8c5928adb0e6a193c33e887d10c643fc58041118c3e00e429d8ed5232200540cc847b0c322c9415c8adb0222437230cc61f007214ec2c485551daa395c6d88b251bbe37745938fcd21263d247cd908d1dee421c02286192db6382a6efd7511619377659185b1164d36c630f81992df211ec851970f24aa14dc48485530aaa268401c9191002a0f9470790dd240e550c0c588d69343190c36d86e31c2a25b230fc61f0d42)) (q (ReplayFast.packedGroup 6 0x4dda7a6c3f301410bfe47f825d031a0bfa707c015050536f6ba7801a81430a5405083f70a4a0fec02c82b31b7a383cba782491d6b05fc7d84e0f814238260fd801a9b4f0b6c7d74d618d0a1c9c07a4cd5842a2b1a476cb0f19aa2bba140c8ff05022b1a220c441281922ae1828c828d230974455825e81430fec0504331959223b456640a18662028414a83c11c1d0cc634882d701421a446b08537239e560c1fb82430492097c19882c1153135861698690885310a412d469181420f046b082dd0d21358e73082fa8d2309240508d610d2217142de8243050e358c336896b180e17b475185e3204e478480c4d61852a02846b0853707ee560c8e78da7049259c422a82c5153236ee95d82629b4f3584050925507ca154c8e782e704863d3c0df89a29ac70fdcb2c4d6183fa028269ec6db1cb5335646a92868a0f5c342838455153305fc69e49959532018a050c0a106562652578c49f079126561fd80a105aa2652214c8ff08522b1e463825c91f323e46b14995814245d41698295050e26541fb965902fe2a1a4cfd74d1e5526561fb9659133e05fc4ca499facb205fc53742718ade09c24cad143150924e66148c2109962d12476c487158d22a649c8e2e8143090c050489d815202bc011469b815202bc0d5896e81430fec0504473829e3c72050c24901410146476805084ff11cc91540a184fe028424282b309c317141fb967102fe56f44f98b9711c22e02028c8ff0a3a014213fc2950492028424282b3094209fcac295bf0b4a0fdc0bf8cd5150509fe0dc80a1093e1284173834d037e0a1c124853f090a1694159827f03b2075c57883f70b8a56144a587471c121724adf817f1ac2267c7a640f59d46409c811901f203258847fa40a1852a41f412485c5014219b434d835701e910ae7698ee71dc21b7c77940f5850e0be475186e9204e4064a7e8ff4814341f407a82491b4e1714050814b050e22741178f4c81430acc0dc828705ce26544b680a120a9108e9038423129503d61248da70b8a41f407a835787ee05ba07ac29501e9096e12e818d032636ea07ac2490a7e06e414381bf01ea0d5c163825b04bd03d61a785a505661d1c17385bd04fe075c0ec852715e20f248dd96f50856138437485c901e909fe454827e81eb3fac75a8d0901ea351a75acae52e725de45854da78b8a46cc1248da720fa06e48d98287058a0bdc1e4879d0dd23ad483d507d852a383a83dcc0f181228145f8969d167541e646386fc84ff23fc12e819304fe231a6abc5cf0ba2594426b83131931344e0e2942c94c3132c2648d571a2634cc3dc8a60a09b07748e886a4a09717444244cd5a61e2e2465cc4d725d12dc672787310e763592194c7130651091638882448c1b2dc466a830d19710c1e04b860c85930c1c164445f88be4952805cb99170227cc3dc8b8e856323ec1584f6b829e3daa7f5cd0f1a9e34bc3dc8a5c9ac3358468f92e91a4535869878d609f733ee4b024fb39f6630227f3c1c50f3a3624240871109cd3f662b79172897704f425d4d61a50e3582132c6bb05ee240c1324fcd834e4be27dcd27d0bc93ec65c08b9913e63ce45c74faf85ba006a7d1c7190e421c9470a47d19bc234346a48d4d0fa234b2411c823281134f65cd8b9916da2d7c4f99685167526e669e89b91a953e6e15d8a869eeb09cc7ce871905f1377e6ef89629ebf2e5c04f8a5689831ae42604f47894a009245ac02b008222d265fcedd1ee92f6665f8bd89dbb423c15d82b516e12e9e5d38fe69d6f4c0c5f74e9b949e132c4f84ba7974e347c18a8b86974f0c441878ba6930b069c4c24e979a12332415b8d488c8b4e4ca63852687fb1cdca8187370cf504461fe8645022138f66ef8e3c9ca7314c63b82b7187538f619b89629bff376c95c4c399872318c15b8c4e9bbf02bc0548d9d91e2477a088c3fd0221356600a9506986f02c405588f09343268461b8a789a4b32941028cea8f3f1e7c4e746d58e661b5261bc31115112ebe5dd930f17652dee81390250d96408259fcfbd03d23b92500cf911eee08dc7894277869209da461ca0713d228344618a0095433c9c7ec82332009272650189e9062628324d8c09f2b95268e0c98fae93430c541878afa8f471e8c8d84943834e068c4e648f98992356245fc4cb167d112629984492341222637892a690fb2c64593848716590e6e1cd8afb06162b8a31fc62d0c7e149a0e4c1c9152d1e7e4ec82bb13c91e3685f8aec8d17086caed468391e2256a322c21b0a4d187eb0682988bc7267c74d8afb060a2baa0b2cb7b02c916d661b8bae8b3716e473b458b820e4ddcb4b81e28a9f26c46004515830e0654092447bae86282a232c1ef1d11009609180248457197cad540258456009423286a10c7a2aba232c22b004a2a2c01c83c9156e27441c58ab90ade2ad48bd8aac874b16d46dc422b845600941d2803907ee056c55743a584560094b878dff155d08ae72b83b70456159401283a487bf3bac0f48fc2874b2ad455b8aad0e76173c2f4929710cd08ae2b28025074a00e4557815b0986009411543a58aca0094a8e8aaf2df2395c8c8853b002616244a1855527362abc1ef8971098608ae55a8ab7155a3a944e84025804a1194336822b0d4200e4775900f20aa07bc817852f238a11ec2a48fc3051e5ccc81d422b804a119470c83a50a2a) (q (ReplayFast.packedGroup 6 0x69c4ec4329a092417c2559050860f138c37b41df852a077c16e81df07f60fdc349829122c509c60968a9884c32e2c5c384871705096e08d801a83bf077c138826106521b8c12d83072e1a34f212dc2710652096c02c86eb0dda0acc32183fb02de3ad2183c271065209840ef83c90dc61b6c29e862f2e1a0c1a194c1df04e20fdc13082c5065214dc92a91cf078a560c1fd85531b765c3487a86e10a0d0ca6028963d04c20b140ef83c90f3a09c41fb805107f646cc44192bb058a58b414382910026476c122832925c6141a130c27104b6077c00d82e7069a098429e86db0dc618bc22f83c9060f15647d44271852a0144b1e80512e1e077c1e4838b04b60fdc1fd82710b4a563487a87d11c9e2eac4e5900b052205fa138c29504c30a441ab425b85220a5416a835683bf0fec15980512c5a0a448a183f7264a128416a910682e7584457641398e421bf2028c24900a10286035896e80a31714028409781d6060409040519e9a028404b862b0b7a14f431d81bf0372092c147824300a2077c0b9834f11fe076c1308139094a44320efc3e51bb505ce0dc80971e9a028431585bd12d618ec0b984a52d7e18cc9ef83af06a905ce125805102730fdc8b1409787e606e4050805119c6495429e940d0c8e06fc125828f04863d3413880970272096cb998d7516ea0f24ab4842e82731aec33181df1d4605cc09c86e911da407c80c9023200a3ef42a58d8e82e7006c4498172812f09c412180a10a7a0144323860103725034125828f1e9a1694baa835d22b6379c0c1866307ee11fc1f2809684e30c1c12180a10a7a014432386bb0372338c92a940d04960a3c11883f707ca59c41cf8b3502ca09c45d4439f94c240820b9cfd502e62f8a183c0a10a7a01443238601281a3d349e7835d094e060caca405183720fdc1f283fb070a111c05086310c7a3d3429e8243037e113c183839f2116240c37e907900a2443488883c8873f0f941fd8447037e090c1c283f70142113c18385bd0a7a3d341478ddb02de18c44a5863d073e006c6f383c500d6170c0bf8cbf20261c9c802439f837e0284147824302de111c31e8f4d0b4a048c1cf8553012e56fc449817f2159025e09181bf012d0e7e09183c9073e15742e1891f1126108a48fc123012f0d7c1ae872b0302060c0c28097145a44ca223c3fb0142111c0b784a1090a16948994441888203aa260cce3281a1302050c5c5014121b67c18e0b203104e60d581388b870bdca1f886c89c32a0c9ce8a868847178c80240a1a2da108c2de85c309c20e1425080a1053200ec90e90ea89c30fcc8b683fb09c2108c05093cf0b4a048c48583c514761f42270c3c3037245b42118d6d07ca0fec24280a1279e16946ef81bf123e04740ce907b0fa22e8415d84e0a2db45b424f8c6ea2db3d341fb81b923fa45b435083c52d7e458a8b6c3f7037247f4252916382de448e0bf8a7ca21b06140c98120a203594c57a41918b82127c9aa857b032129862d283e509722982856d101150942a685790ad1ea242a44088fa0a203135c9438a78a1fb161c35049bd8e5e26f2875cfa32ac11c760f5871c888b127c22248a5858e22924c8c2351321379e87e801a9a870c6c8e5468b8d7e1a2a692c7332d1d330618e94488be3173c2f844138686104a5f6c73b26f1183e28b860e92bb0dac4ae4321864256da110c2211a852a661a2910091db2fb480246a39982588a30fc2b31bcd04e60b393a112c604e4846435787f60fcc30f91430036108c012835707ee23b48b1853f2c5a1a8c89182c10022492412f8a9898df0fdcac6442384860fcc05088ed2286187c8ad83f72b1a0a642118e4c91db450c30f83f70b4a563454b8aef2c8623b2351d62d1ada004c3514b75a39e1a9248ccc1b098e3082411cc7918de13245aa4423886a5bcc4114307860e108a30fc3f305a70fdc8a189190372458c5ba896d05a614fcb50835d06be171cb31818103061c442cc847f097e187a5bad01f20b2414c36782d32d420d74b328d6d18ca06046a1915b1a4a3f8248cd1630b4a246415988ec9233458c8a183f721d645b429f896d0b4a0fec476910d02fe2464aa6900b0b722dd28b6d01f20b2414c81785351f1645960a98e0aa2c70fdc8a1958ca2c33b8c9e68fba9d1f3a3c1004bab98c228643598c5891db2c3c47685cf15f92e8667b8d0b2e32342247cc8f9174a2eac2628ba0a2b70d7cbac835ca2b3173c64a5143a1d612142d283f707f644ce0bf9132942f5c6450b5139928613fa89bcd5f2e3230aa899ca8312862a14b8c8a7a860f062c0c983069bb7376c85f513181d218448485107890a0fdc88351238652562a886c17f2b95441e0bf8b97261e2e02875c3fb06ad4376b328967002d37d67c9900301be3e4c6fa903691f323e426584c71ab91a8e35194b6a17f268c15649898a5a262285acaab261e2ad2858cd0d261e3522852c6752501424e16792b08e3b19d438e46638a3a198cacc5091918e423e48186fc924b4e140eb87211249423603889c29f471c447d14a2da1620cc4516817f038e29d2845ced5033223fa83ec1a72ab52db65b68b9b056e2e02516c3312b8a50b46c849fb85760ae451649efabce27bc51f830513f53fe65958a8506262bda7f5c305173129868058a611fd53ec65a08b45090e2cf27d7c5f30bea3fe27a7c3a3076a) (ReplayFast.packedGroup 6 0x139e72284e69fa726847e94fab828e1b04aed4fa98c6a5a1a386c3450e5a193c3864d938b0a364a70ac20100491ac606f8ff28b7f16fc3588e1492cb06ac4b24fa581ae48ec4bb46398c7216046fb4861834e4b844304fa193de33c44b08ba881a31cf40684f5189be345a7a6c53d00a2171a733d1b90c66168a732d45b23a65c82279c1ef0cf247521d8c4f3076200926f8c6a9098a3e925f1c18d030a05a2153d14d054e54e25cfcb9f2c95157e265855e83cb505c0f24b7b87f21bea4d9cb7b13662f8a086c10d05510e6e1cd8fec9b8340847fe82eb1fc536167de8ee500823b9481290191b0714cc1bb4d3d9daa5be42254c1195462f4e59682b915c12e366c4834b069a0d246fc8e01053a587c5ea4799a41638021aac3550a4d1ab60f68799288d09ae356826b26992d6e366898896b3054c92149c381de48b49f2415d85ba2d5209bc52b23a9044e0d5807100d6044c0ae8964811306ac0b5816f2366022409b803313852d5625281230356048403888f116ae12944958b550cba1a825abc33724112d5625283c52d7d2d4e0d584a505ba048461b939696a31294480480994ae4ce45214145828e05144044b4f8782407a5a6cbd31f552d2e217964c95d32ba415d8ae2935b173c4d64b49a58e2252310c5f30c412cbe0288a718c6e30446c14a398bb628e2480c9012d9527ae1fb824c91731b348524883829e1072163c2c72de11dae0e081bf042a22e4460459f8b3e220a2b8c57121e5029603d911b0ed62154a2580a5061a50d24a9c3c10049251e355830d2569025604a8404886f121421b896c91ab4a348d448898372006a2b1c563110f1ac47324861873e0352169d56305a62e32404c02303a60a0a38ac8d506b51bc60c78d848bb724c46b3433d867a02d472045c98372224a2cad63307010a065f986f284cb05bc662841c8487090c6e0853f2b16240c317871b0e2655d429f82431b82562c48185db07f6099414083f30522097441e853f0b2a0a2c22586f1065e0c04481862f0b92169417f87151112392ca9a839f2c4a5ce238ac53f0b2a112c38a851f093e3c8238ac8930782080217fd0111f023c9c8038ff3110e405a140c62f0b2a0a4419d832f0b920a02132c53f04863704481958b0c5e0cec19782910bb616542e4822d002658b41328281a99a254c1f983c3060216944448a3b201634349628d4c84cb0a442e4820107e6159419d832f060216941e088892016048cb9c9285161d090e29f824305160c8c6b682fe84870a040dd8035048614fc01287152285090e29f82870486099238ac83d23f255fc89d42818a7e58b414089032b1618bc13d83231be20a62140c53f0502251c09f8d3d274e35b232ec715004910765a7841d16b2218432e8b4b14e2202459789eb20252cbe20e8b5916ae29c42b78f50901329c44308809078a048a4f5c2bb1ea1107620e8b49165e161c43088091d592186159841d8cba2d2c5ab873d13d610744308b4c969319745a58a7120e60aec5ac465d94e254dc4048a7116920b7c5aa865d22fe2d425a4cb2f083a27ac5ab8b55034e23dc5a6441d96aa29c45a7880900b210745a8865d2d7e2d62404c4a114e119762438f4c883b2d5c5a7841d16b219743348b49101229c424b805927a12026538849713d606bc5a58b55056e09d43ee87db100e2d344f585f1a8d20e2c1c285f08cbb2d3c5388497020e01644f59375169a0e2ca3488090fbe047c09181af056609d45a5441d969e29c424b810713d610747d0865d07162d6c9c08b4d16a62d5ca3488031066399c5aa4fa194e21974b5e4f4d96ae3d345ac89eb034e3e845978ed716993e865389591169d3d46ac88b2e9e9b29c48398b4e9b4717d406f8da29e8b43f478cc01b00493b5e39d927921fd3ad687e80249aab0d241a68892982324c46aa47bd8b220842166c2cd26051be6afb88e48c4f1d044ce85b90c4d1b6639986d88b671c4c37c45118a621eec3de812710aa144443585b3167b159c30e455d967a2d046118c110842157259ecb3d0996131c60b842118392cf659e8b47084222fa728c3cb251103968eb80e50241090e1218df10072077a720c4e302dd37c614a82d905b60d5a4cac0291329377e1f981de920b2cdc4828bfc9b1f138c37d4cf38e2233ca662cd8f1e3233126c7cfa11ea205448574d5188020ffc37d4d3d803e09e4a5b4d199fe2315a671d57d18a931ce46b966512bd26ce36789b320c92f8e82e86cd20bd2f4e0a78f629757009c0168ed2974314c429590629717152c0e54b858e261c6c37a4b8398ba313ca5a8c5e96eb0404090438385520e0c966491992322d1256cced71ca126ee4dd8e2e95330a745e94a6180fa0f5a518d6a5229928b66878ccf056e3542409c8132281272e62082b918fd252e35a953e89073e8c24147a1a1ee1e8486a853121a51e86295852d21ad1aee3d086ba923f14c46f848ff892e041c090488380564f2c7a24823898e4cf23e8c4d307b61012049c0e70125151e38c870f0a8d024e04984b71c811aee35d85268cc731cc411463ba06a419480086df1f2118063278a308b7b40dc7ee8ff7132240d22aec4c9099630621cfc8d5073e2bd22acca4714921314527450797722eec2628bc0888f0a44753442f970a3462211c64d15b10b4e00f84252101077e0ef82db05b20a5414882d2873f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc482f44b587ea0a446ef829509861bec368838502de2e72158c287052a400c00980f51bbe00141488eff1e220ac4781838507ea0fc437d8ecb1e1605bc3688b9c85633c3c29580df248a1fb43b88b591e160fe41f18ed105623c1411c807d2615125629685a8810b08d417580850f7911de23b8153029e3db223bcf5502a242e2224c1b7285e0c248ae400f81be06dc3e0800f172a010c14d879d212910fe815858f28da5ba2158c14f1e750a96835814f1e85096eb3f8da300523b9a08fcddf000a0a1c14a825b029e1bd408f8f671eda3d04296836d0b1e06dc2fa85110c4653ec437830923b9096e148902083fb07f40a981511ea507f67b590b6823f053c08f414981c2204a049c02d0125004e1d681fd1bbe0a4414382950026096c16b83c10a7616242a99189230e08c405680372ac60fd41fc86fb08aa052212dc1fd0a76004c8c380b52312377c0028291050e0a5412d86990bb6301c1fa83f908aa1ba423b425b850e03d40fe853b002600dc8c380ad046246246ef800505220a542c48ed50aa60ac417395b507824aec34180db089235441ff8385029343b44d989b880270edc009411f9eda1b347b7411780fa4862049c02900623b32009c0130d320b7416b80931bbe00141488287052a176c6b18477022e2dcc12d4117aa2208ba009c11f03fa14ecb7c8ddf000a0a441438295022e070c009822d1d4e096a08fc1fd0a763b5466e85892df2024c148828705ee0f040a48f23087e047c1528e6c887f03d46dd41499bbe0a1c1488005052a045a08fcddf03fa0a441438093000a0a5417382fb0e1e0bdc29d85891daa337408b974b1e45045e118825a812707f46ef82910126004c048824d2321024e0c7818d031606042b282950566047c16e86990d12024c2408521087e045a08fc18f031a062c0c0853b03fa03d46ef800505220a540cc85890782481c08f843f1bca25b44a24093831614ec6ef800505220a1c14a82b305ae0b742e086990d2e139c049896b031e15946ad8117961e2bf4b9c84951619024e0c7818d030214ec38d8b850aa2149c30995810126039c20284b509e254440a488951fa611da07ac1fb022e07046f380f4889339a42b840f581ea0ee408b8ddf000a0a4414382950891170e79c8d2c8ae70684a10444984620fe412dc4770ae6053c3b78df50c76216443985d881eb07ec00d806b052a001412d83b908aa045c29282911bbe1bec0e08035050e11248c48405078a44f410986e901e9112629297530b8602b422486fb0dd239a480c46f582a6053c7b745d98d9a14c467745bd8a6a037c2fa943a8b5319cc4e145718b7a406223bd0271fea5d3480c444981b6008a08bc1fb00360a4414a811707f211dc0fd8039000a0a1c04484490ae25ad2224c8a91c09045e14a8287052207ec01a803908925334002801b04b601ac08b893f083a03d40a785739e76267c79244499bbe0a54a6681fb00721e840028291050e006c233811b01ea382c734814f01be3c92190c14f1c01022e2978572800b377c7c885a9052a3e4c22486cd064200142988623246a0dfa002c5a90642022c00282951f2614c41f18f1b250644a22d4c08b07c23e12190c2951f260a1c2fa808b06420f847ca43218a1a0c8414a8f930a6211243668287000a17d478a93f10b6d022e14a8f9308921b34190808b0bea3e247c9858f0a621762045c2871efd00161fc83e7052a3e4c22486cd064214c42d28291050e1bec2d482410116256437a85090a1a163c7cb8fad07ea3e9c311898f000a21aa37ac2951f26112436683210a620a1c2db88590fd61bd42fa875107ea3e523a8c2951f2614c41bd46f586420a547c9853108921b342ecc5b70ea2215a2d4c3e7052a3e4c22486cd064214c41fa85a90bea26443118f7d1ef621dc43745a9852a3e4c22486cd064214c41438f951ef215168a8943488ef07ec12d4005800a1512224c2911f050c861488f8304620c8401c82951f261b3411c82871efe3c4c7c281b70bea395c8c38f8f1fe2112412d8ed2889300ac23b898f1f1a0fbc2248f8886430a547c986cd047216a41188291050e079c0f881fd037a07ec7bf8ed31f1e3c4c7b981b70bea022c2a59109064217647c283ff1a2e537413186df8276192a2ecc02b08ee26d22d4c2910b173e0c11a8f7688ef0da429885a929c21f8c3f4884110ba2cf2224c58f08910a8e76c8ef51e221b7c7804259a3061f0c8b342438ba20962030cee3200e402403090128217126c15187210bb24dd41ce8243037e0704b20810b0c1e409466a424385461c6c3898721093606ac0d781850302197401c847704ba090c884858b004a0a4414382dd29ea1bd466e8d608b17060c304447789360a8c3909375073a1c6c38981871c520b1483c42a3893606140c182630dfa11f47f3803920fa004401a858b2492009415184771c6541f601c849b0306481c8c88d75058a4ddc83cc3af00493f9e24d92070382085c7f395690a4d41768868262a04b1474ab481e29fe30e1c7c2852925063e2c294853f1f2219cc9f285051efe1b341458f829fdb037c2fa94869b6747f46d9460f8a42183a58dc02b2e41197614a865c863b0c74b89413f827e2c6a312c1a30c4907760f1851d0a26423c0ee4e45835241f24fcc6c513f12fb60d38bec992f45a464b4dfb890a37ea6d9cdb3230d) (ReplayFast.packedGroup 6 0x21604280051bf9021604280d11c4a047c71781170cee0eec70c411781a238940b18117069a0d240ca8085077e061c159811d037236241a58adf240a0a74700828b1bf1058e08f80d11c4a0acc04287170e4a0eec34f411f81a2389408f868f010a0acc6c481c5069a0efc14790a30a2a37e414e851f151d047e0688e25056602146c4834b069a0d241df828f077614546fc8277053a2b4c56881b9052e545c1818e00822f0acc0428195030e0efc08e8d5481a303446fc828f01a237e46db940b1c2636242a580851c5e14b433a862110e646b41458e0128b2365c1ff83eb0802203a068cd89053a03446c481eb0aca0acc0b140d18aca0acc04281950e2e061c1a68725077a4f9c70c81210cf22b7a042cd890696061c0c7834d069202140028dfd023e081c6cb8df91b6a0a746db8ded01a212b471782971c020bac65b81b9186a3a2c187831116d232ec375816a81a306dc02c811f1b2e36d46f68d89000a37f41038df9053a02140f5834d069e0d2408b8bd5178627fc175825101a22f720dbc11f1b1200146fe82071bf20a7404281eb0aca058e0e28195030e0d34100811d151d047e6c480051bfa06dc717828f02c6026404281eb030e063c14b816704b6047a0dbce05005e00146fe80850a5e3624427871c82c708c40db8099000a37f46c4834b030e063c1a68349051e0a5c6fc81671c02058c14e8b6b06062da20dbcdb7013200146fe80850aca36241a58187031e0d24717869d0cea12b46fc828b02ce1e6208fc099030e063c0db4085810a047c1a58187031e0d3c7128e011bda08f497793ef1c56365c11c81b684b706e45c6423d84b6001411e8005032a061c851811d1b1235c40208e011c0a0d2c1a485e30b8a360c715423d832a061c12d823d024207fc00d425b816a1bc211ece01047a058c8848d96847b37f46db834f06965094708834d0692374488481ff1c56365c65f84e70d1e38ba042c11f010a389471580511c0200146fe81950e3e0d2c0c3834d0692533408e9403073657c41a9825b047a5bfc20e8637060d08f66c482511c5638041a58187031e08cc11e8d97080629da12dc34b069e2a941818abe836f059c20e8163864236da042c005023e36dc7008dfd010a37e4a058207051e384c8a58e2e810b080c2d28e011d1638142998d8906960d34175829d01be30d41368b59049a1eec70f911b07de0214708411f8516381414b89ba822f36241a5834d03d62a6207ac55706f903ce39e90748027080c126400f8a662d62002c005001e0ac407980f50026377c14a90f7248a1fa442e82872e9a1f9c42a85d9047245947fe83f91e4903d614880050562003cba682871fe903ce6ef8295001e0de414882871d7a004c6ef8295001e43dc00292450fd221743f687850fc6049c1588291050e16f47058153054a0fe483b400f8562004c07a8ddf000a0a441438295001e045c07987a121423c0483886cf02a6058a079c2911bbe0a5400784c30df60ac4002838501e61b3c08f41638052368a079c3f5000a045c1488ddf01ea3bf4014828720d6037c00990bd0562003c261847701e646b4439940f076a42ca08bc2911bbe0a5400784c30df60ac400280f5050e14c43658117070a06dc1fa816f173a054476581631e7906de1c282b10d960a446ef829509861bec002811f82a62e741fa816e822f0a1c00280f50562003c2988291022e054c365825b1fed045e36585311df2058c833400f801e0fd481883f9001f004c0028291022e003c0fe811f07e2427a08fc0050522004c0fe814f07e23d82007c117056203d40028291050e14b4151800f029e1b3408f83f11d963d040b1c0291fd9047e15882a30d9a00140a7852d050e058c79f81b701be17d41f18f5b06da163c22485110a9615245ca8f1f1eb20a6c25a400f822e0a8c07a80050522047c049909d1e960ac4143829120ce17d400280df036e03d477c852d07c6425c1b6858f00fa4d747e781f1001e21d43cb940f0a92426c1d59094823f0f841f8811e8547377c002829108ee1ca414880051bbe11dc1f88b4c822f0ac407a8ddf000a0a44143829505460e1421f83a307c20fc437d816f092a3db4784907721ce438401681b701be045a24ac6cd173910fe14883f120410a8e158801301ea377c0028291050e0a543d080930546419c850909f213a12540db80df0bea426c1f183ab212e35dc84a858f0a9251b43cb42a3800a03d40498ddf052a004c3d082b1050e0a8c79f8f630d9a368a151c00501ea024c15880131bbe0a1c14a843f21a60a8c8689071036e037c1f190c906da01f4a368875281e433c1d590c50086486221fc0050562139c11c8ddf052a004c3d080f501261b3414384f107c641b406f843e89e3368c83744e78472163c03e912d263e5baa158c295056240dc14a8291204e0a5400282872006037c2738ec31e75139e14a82b1206e0fe46ef829500260ac43d0905f000a0a1c14a900301be0a445ac9026896b07c43ce42b19bbe0a5425a82b107ea3dc2158c2911bbe0a5425a90c1000a0ac401482872006037c0db814f07460f8487190e9022f0dac08b44b5800a0a5425a84e707ea0fc437a44e787ea0a4414a84b5000a3d5c0a883f1217512d600282b100520a1c14a900301be06dc14884b507ea3d5c1d183e1214e42ac6bb81178086045a25ac4b5052a)) (q (ReplayFast.packedGroup 6 0x11643e2900d054210d41134275944a04949658c8b034a05b40288ca1094a15941e283ad076e09d4a3a801d1dc6405480490070b9a016c02e83970a661e4213ac125056a320432f922322063e74b5e826716be32141668ca4844f488c640416d993e04940b68ca50e8209dc65084a5144a324c113827d0e3224ac5e483ed0075089e3a08565078a15ec2c389311d4a089c012838d09861774a1c416d99421cec51284e9024a09dc6408345185a4b542d88b5f16a632143558c930b9e1acc993838b0c92195cada8c9a824b328c650873502da322c13a8c2d087e0acc15d82b7158a2f246408075020a206c64f8b5f061e57f422f8485024910fe5628ca102da322c13a8c2d193e328c51288e1090e326c39a844d0ade2f2421f845f944a06ac5af82c30182324a21fc07505b256c213acc931942327c13a8ac502da322c6518755179201d421f90f90893130c292443f856638f213acca102da322c512843f19462b1413a8bc90ade1122226ca25194205b46458449a8ea324a13acca102da10fc651873505b201d46458a2504ea1f74403883b16be11246528c9f11c2492cb968485098632748d7927f1ca2324a224ca252d3a327a21fc16d1916328c15d829e880f0ce4ab48f750b763e720b6c16d15890a7e0dc8bc882db327c16a8ca1053e44d46528407065610fc26184cb098a2d7c0b68c9c887f328c5e4856f144a3a94649440799422894616974725aa2d7a14fca25034e06bc651807505be56c464d84872d1620dc41a8839102a1f144388863226a5d3c6528c2d1ad2526496a85b10ace15ac38285cb16be206c8ef832d23f205ac64080f7098622dc2268653298219d414f44038aca00ea200c023085a12f21ffc31f2f110fae2d8927481e7090c8c280f2877f5bfc1dec9b128350ec620e81a1033e28521d0c2db0bad021604285be82270214089438f810a117a1c6c0851cb50df60428b0686db021471f4355810a151a1a9c0850dc10d3e0428e42869b0214234404f810a013a1a5c085137d001e0428006811f02140474349810a0e3a043c085010d0c8604283a083ef02140fb4307825e208a181c0851c450be609d96c885ef39a484e42eb9a82353c68588e317310b4631582a285630214573862b0af90a8e0428db08533397c9d98d45099634fa148c4cb03464bf48c094bc850f010c1bb427d8c6e12949ff4189810a062213bc277299a488c16884a5051e1a8213bc92b05a23d1a11ec4a50245089e04283b0843f099c30a826c827f18bc3208526823302140d58936822b1284b76410b820a4552064c01504fa4332048c6cb1fd900ee002803a808f0a8c7c7403b808e079c13b801b00761294319905c807709dc1e1803b0532079c13b801b006a5c7414b88ed0a86379c1478047221a0be412e913b221218c4175403b84ee0ee4113827703ce006c02380590562024408c8881021628ec01d8bd90479024613b803503ce006c0238091158e0f0c5ba4091827e23b413b803503ce006c023806b044e024447883c302410246042801b2a26024410f80c9042a24fc08a8a3b2415089e0f3827700364f3cba78039027d011e14c829103ce09dc02382f700360014143813f279e23b401a81c30a2e1a8451d8227241606ac5ba838c844f079c0028287008e09dc01a962d038604fc17b830314761a8400d93cf04e63734113430394761a840f3827700364f3c476890b24160ba4139830304060c1c7448ea9054607ac2398edc860f16d46188c57143e4e3c63d43039d4e16d492e42f7800a0a1c1584047800a011c143813f85160ac2023c27707860a1c0028a3b0d42011c18181e704ee006c01a83af279e0ac40e08273044e115422889eb0432439447896970075011e18181e704ee00d4002828723fa1e9415880ad07f226cc37d808503ce006c9e78273027e008c023830708aa0bdc08a4307994a343cb728cce85ef125c17b430380a2079c13b801b000a4f3c476828707861a8451d82f902ca596c67442f9806a43c2143c1e704ee006c01a80050a860a5cb8e974f050e0be418183af11da0164183829100a233c44f781a717521cec6ab832106923e8406b84c30eee101443387a50bd21c9c3198e6706a90d2606080bf16ba22acb284321a84a0f9c126430783ce09dc00d83c321e10c0e13b83af03ce09dc00d80352e3a00142a1974f051e0a1c321863700a20a5c47682eb07ce0c0a175c1e704ee006c77d8bd905d50c0e3d283f90b664c842b142f985f209dc14385430e321c6c35f910f0a4d0be60f38277003600d418196c8850f079c13b801b000a0a3c14b88ed006a5c74ba786030c6218bc17c82872afe0c0e0358142850f006cba786e900d60a1a17cc7a505f202d437442f7828e51ac6e242eba026401c7938f811fe614bc0a78e16856315d47a442a5893610d2151cff11f250a661dc827685230f0c13b4287835624fa13bc28704ee07bc0f48fc4850f3b6c77781eb04ef00147ea426d800a0a6212dc1f51da90946034811c82b31324354812f03421f743eb878b0fa621c42038159255612bc36c80e10b621db211eca5b045335342e18d0c844f2f646068ccd2dc6328a103c347209506de10982f7031a2d220cac54b0d59063e1e28d9a830f07d472b417396222b5c15b973882c702fc4bc411f8cea3e4a08bc173160903461148df3044d) (q (ReplayFast.packedGroup 6 0x81e103833d048a2bfc1ca4207848a081c37586ed07f605ba103c2450c860cea0b0c16115e900060008206896b0004386449580024942247c00127b5122e0008792891300043ab447780021e3a239c001111d10fe00088488843000442244198dca1b740fb43a1879602644b843939f02401c7018ff286770014271833b264209141c9828f2f020ab21c9c0050742091431b8393029605cc80390150a66382c7c043e990c2030457643a187ea0e521c9c33b09c62442122c4e32d320e4c19d8911048a0d5c1d089310ded0f4e0d581692992063403491f8802f14fc00b43d1928a3e2a1c9c393072b0cec7204393867647f46c74119820a04620bec6bd1f4504c609e976a800710f47484001826200042788e06800310fc1f48297000600047588e631b960e4c239400189ce00040be8476872714bc8b2417d82fa14bc1f4829700020eac6e191651cb905f621f83e71ba63a7c018817d09123afa098c3ad0725000e1c983ad1c4e000c098803109da13a4a3c844c872700047064131800210fc09884f10992125427684e90ffe207c2478679000a391a001c43f00061332098c3f51cdd000eb5684210002370c1d784bb1b9213b4274848b09d613b440c881f10161fa4a1884188003000471394150a1200042788e7f0a225052000c4f1000212543fd87f10969000621f83e702fa00043a587e302621fcc3fe84ef09d6000c28183d0826352747504001887e0f9c27784eb09da04c41ca83930012000428083810fc61fbc1e983c51b01145619787748a231fcc3fe8495887e0fec1f384951d0114263f9874b0ffa1f8c284817d1baa5aac6e383e7087d142627784eb248a140c29983d102fa10fc1f38ea089e30fd421f44e787f210fa25ad415096a39fa266c3f51b7d11ce1fc8eaa887f13ac27484ef1a6613bc274843f09a634a221fcd31087e0de427784e9084234a4249844e86930d54ac58349280110fe6cc8473087e13bc27584e91a66136caae8b00887f36fc27784e917220fa430a814f0e0e1c0c0a884ef09d239ec72c86ef1a6e1b5c44687df07ee3a0421f930318b60cac67e447387e211cc23183e8897b44fca0844739b320fc423984bd02a2388225ec4ef09d22e42239c47307c2371cb5487fb0fe204c41d18dc288e711cc1dc8d6a88e70fc41f083b908e512d609883c51af51136297838087d311341f4817d096a36bc71883f107c236ac4158da4896b0fd42264495ad5639ca23bc3ab1d19113623b84cd089a00ac2738e310a12125427884bd07ce0eac25a44bd82fa38c474684bd1d2914260be8e311b9e12f46ea44cd88ee0fa40be84cd1c61113623b83e902fa38c422684cd9b3e3a0473d882b07ce39ca226c51108ee11346e7817d08ee3aec01884890a1111360be8e31099a00c425e8d8d0a2a38c401884bd02fa11341e18eb2899b05f42668dd48a2b0f1475f44cd9c6214d426645119c6214d423b83e902fa36bc6d584cd910a1332284c3e71d3912f629a84bc89e304c48af914889cf38c429a83e902fa36bc6d584bd8b2a133225dc02b006235aa25ac17d1d66372c74c80310911125627684e928f25912244d49f2d5511de1f483f91b31117e24b9786884313bc27484211a6110fe2d8809f14c90fa60be83e9087e3a0401784771d2a122475983c108be3afa244c17d1c621134a6f8ebf0fc60f143a584b4887f05f471884ed07460edc1dc8e951d7e363429685fd000a39521f4ce3109de13b4274843f07460edc1da83b91c3612543398489103220743a587ef105a5054a2884cd07d1125627784ed1d26362c02183950fea1fcc41787fd28a2133424a43e99d0e0fa4746449587e20f8474e443f892a0f0421f44959c6214c425d823109de13b425e8e7f005e11dc8d094b11d261f8c3f38e9f0e9621541c985092216125225ec45f1c0d12ee25d84bd076a381a25ec4bb02fa38c425e8eb31d020e8c1db8e951d7e505429686730e96212ca2281e7007112f625d84ef09da12f42648e07076e0ee47498d8b00860e543f987fd28a20f8474f44c987460eb473f44bd897612f41d18e06897b38c425d8e1b0ce613bc27684e9097a39bc24488190fde51441f08e86897b386c33984ed09d2505442187f4897712ec22fc4771c6200bc0be84bd08be3a5225ec535296200bc8d087e30fd21d2c41794151d0e0f8c2668e8c897711dc017817d09760f041e18e931d7e362c8d0915f026112ee1bc843e896b04c46c6443f89de13ac2748d33087e34c223bce310a6a52c4017817d075a0eaca6f84770fd23afc74f882f099a12561f18eb888ef38c429a94b1005e05f4a6f844d0fd23acc74c882f099a0f8c755417d80a2169438584ef09d605f438184e907ca0fdc6998d351a62294c62d9365172212ec210c4211a51113627684e9089911ce27584e91b025acc6c344698a6a537c8f087e50a16449a22fd4df22be5052226c61929bd10fea908d28826313bc276813087db200c41284110e0a12ba1c6c071135d0a7e4ce85d684fb129475a40a1802200640504275834a59b2034c06f00d204620b3d1b303560cdc34d8166824b0494562416d820e4552092c12505ba05b2113c3ad007505b60b6829f194204949658c8b0e7a12940f3827500761a840e29525021e089c15a8c81051e488a113cc9b144a04949658c8b034a0d6c804900f0fb2) (ReplayFast.packedGroup 6 0x2dc63d82b3090e43e49d184c30c2a16fe250958c816f125c63a907318f612840908c69090e315480780b7056e06ac99d8c3c892f0c04bb1412198c20e1463a8c61156e125c09097510c8604821d2d5570d7a5484332863e82432adc63e81210986132c262841d18c216fc6384121824231841d28c5519c64ce21d2cab7035e23fc16a8ab682432adc09082b321f20b5462a4121956e06ac083849b0241050e4a8894f074a050a13ec58723c9050e18b8c46816f315405b8ce30566050caa08c3d056a0adc55b8bbd18f601d431b827c82870acc55b8143235e128463046eb8a7e0db2372cb291bba2ae2370c2bb0ade1f3c1ad87092d891b7625080a08b57301475b8b388a2f225c9a48256899b132c1d2809f29790b9e5ef8b3306262f52089c99d242101a61738bf700ea0b9c5fb8e1d05ce2fdc0898c3700d10cee0d5833a86df079c26642e785ce057468e8113040e0dbc1e08d1f18a6346c1fd856f0b6241821b7c2071a3e0b9c629815d1a3a044c0d58d1b07f615bc2d880ab016241841e2896e85cf02d4089cd0909be0dbc17384a1035605a40c6811321e90dbe26f84a1032d0b9eac28d0885a7224c173900e82db54741698aae81cb0284261860703564cec0a580052dda048c0b68039038617c4b16865d2436145cbb480e52e8e081c3d08bd91f02403c5c18e0b01de26e48449083210a421c7e5877b0b560dbc2f981b31af902860d580a10c0e259400286b28c0f01c40b386068db7271c136404f809e00ea2dfc13d0b7d1b6616a97548c3f4eb430f900e8ce73b347688ec90ce63b12356c2391105049e06f829d024d199e8198f85206e3efc2568ff6880f101c7ce406985b201a2330c011124918e639a8fd884a3040c128460f8cc2183a303c0050d59165639e85948bb300142ec45f1800a13b2251c4a32d7d096e29d825a810b16e404240a5846a02922aec55d1f6514861a88c9683af00140eb42818e820a02230c339165d0e0e0828382832318e40c8432784e60aa20f1c4a1003505f628e81e30a42181c73a40f9ac063c9a009cc2100263092065c98525fa05dc4ba8834802703e461480cb168a004c1f58bbe8027032c5a280f9185224e40be8beb064e309450586ab025a0c3494894d701321694af1832b00250c9e07c80cb0db105f606580f90db20c64496892f019603e449c823102fa2f3c505869f184905f607c80cb25ea1b6207cc5f117f605f42308bbf01960c9c07c94d3123243e410988cd11260acc6f4818b0302050c08e40f982fa11845df8c2514160c9c0658b45125e24b45e780f92496130c48c92a307ce05fa2f8ca0b02fa11845df83270d6e3094497892d25ea2f3c07c924b09865752230c17d184a032c5a284610986246495183cb1806282c04f92890a3f49c49de446182fa30940658b4514164b3c448830117f644d460686430a3d05f60be8c0c88330014b88417d81962d145f58049177e0c240be8bfb0be2282a0becbeb1416300c61280cb168a01245df92df179e027c3a184dd0cce246435a9295025a0d0c0d180c125f64ef424585a50ee6444c3ba86f3100620e448394692d161064230817d1829199e0658b45177e0c2461292cf141517c6afe87ab090a1f743ed8807184a17c46014111822211260a191ae880f199c20340cb984a11245fd80cb177e081c61483110b6226b46014449984a1b6c50581a701962efc2248099137a300a224ca0b0892130c2628131183511260d680cb177e4634185939717d5032e50581b717f6081c36e8bcf0196112499c46dd836e2fec0d48c25040e30a4337929f060202d4ac28c0c836f0014baa40cb86025d7c0db92f704f2032c44e8d728db7081c61446d998522fec5a28c212d3a282a1f5c3150346132c2d883eb0e0a4ad2367c9032c2d1ace05589ae8c4314bc31046ad837600d4012469f81f2492a314c6290545097632d84dd1f5107760ee825c8d3b369c75641f78e8226740fb469b8e8226744c14205a3061f2c102469995420a5c73c8aa10d320fcc14582fe8d330fdc73c469787e20f22347c7390e6a3152344d01f200a19e4811468389a242fa1a7c051069e171a329c6532c8900ce091890b006626ba340c4570ae110d622b84348ce719d4a7f46538fda1d9458d463b8cea11a2310d45b268a11320a1c06b00e2050a30cce4501c62e1a309c30f2009075e0eb876a8bfb00d4ba245db9fe6405ca7f90068bb307d427645c38e721a04a1988e68b830f841e445bf820e125c98345bd894a43f22ddd4c923bd16a699c8ac90df22c8a2cac7390e6635922becf8320325cf47fa455f938253c2131c83d04c511ee23d89fb0abd049e88f812727ea4dfa211c42315be195c58b4575834e3e922b8d5cd23ad158e18988468477027c11d91f50f5d157e5058a4d056a28ca2a3c7b508e5147e1ab8cc08a230b044cb434d864635fa153c54306990756a9c81d5054d1426832867520c1140e19b824c8a03440454e42ab83aa0aaa102c12d040a261a278c4872d1513be0c088a283f300140fc804b0ed61bf2276d4cd004913ae5a18b3913d22d04274c1a72e31139e556809f14f513360ee803a899354ec4bb40c9816202ac064802288831104136436986d20dac86144bb93ea157c53184c714d112e61ec84b880d301a48ef4395a22a5a2a19dcc370241091636d86e3071d)))) (q (q (ReplayFast.packedGroup 6 0x2e6452c81b90242027c6a381291a160c1c6a081690c6e161c34d85d6825304a40d0cd4700de2e6452c81b9019604820b4c1b902d205ae0378b99024229640658d4682d335340378b9914b206e4090809f1a9e2c3c89a8d0b061e1ce4b3987dd0eee08146a34129aade353a05bcd47107601bc0d08b9881570d4498795fd0566028418080b680df118452c8b0f1a8e069c09484c30e6213f4419883510721f2c438911300de342c36c812109b605a46a0868719ce0c2c9ea92bf046e0812037cb0f00de05746a6406f94b22c3c6a381a70252130c39884fd107e1f7c6928c612e16077c16c8337015601ba0b4cd47040e353c39881290986296404c8c3706fa02e42f7412994b2351c0d3816b1a16081c6a78129013230dc1a59773027a35049e088392226034c16a805923bd04a61048d4702d6342c1038d4f0e620a3467386ab0db204841858a59034e06acaae81691a8204a426293a5096216941e5803908090d2e0b5832d1a1508260b58d0b05be02ac1e9416b9a8e1cfc0d58a59040e08246a08d2b027a5574060816b01320c049eb42099a9e29640d393c1107e1f7c1ac852518c102ce133826c8163081c5cc8a59226a342c6a3873f098613646a0812f0412318405884a506c902c652c82071732067c89a8d0b1a8e1cfc26184fd107e1f7c26c8d41025e08246308d4d2e161382038c0b114b201c4b658b9909960b0c6a78c610b8a02cc20242c994b234ac060921d020e0f2c1ec840d26320e2c09288a109021c447d1834b00e25b2c1e48b9907ca1614164434baf0e10b425b810709021c6438888a107b6487420088c700d6237c1a583c917320f94164cec10996260c6a7418ba43a041c1c483870c8a1ae45cc93670802132c164839d1a9e0f6404240b18e7e351a042c4d9243a235c0c581810d6a12043888721010a4c8420486f2815702ac05886b30786367228ac6b50a29139e2c382e10c1511861038d4e840b4ef469540b7840a02dc5874205840a2c3a05bd135016e101c6738d0b03be166415d84611a9902de68581df04ee02dc6a682070576184c5cc4205a26a342c52c81a5037209dc05b8d4d0e72081c5cc84e7061e339c88287d50212049405f82048b33081c7f5900489cf1b9c68588cd2a820c8c0a582c5080e296405b809f061e3ca471b91f889c306e40ef44cd8dfe1c142f4447993d2281c2658a0c84a3492c41c9113034e46ac0f78ea480df06ac128896300de24fa227c2031f550d960288339147109960e2840283cb129416e863708c23ad20d6c10101d501b66ef806c80e700ec009406d80a201b4b76963d024501b60d6835d052e31bc0288f1903ca01cc0369747132e06b41b289672cca1d14388853f0b8e16641fb8dd705320ebc6fd9052835b01440d78f1903ca01cc0d681830302265c23c838507ee5634227853d0c0a5994a5396b112be0a5c3d6835f0e22133400f8d5904ca2a047f18f3504664082132c16d04c913361c28609232d11e60d780a683cb55bc02883f30a7e0fdca538123014e5634227813f079238547478055052e5c8c23c915b03c90b8e0028024857f1e14077413f87f60a5c2bf8587078204fcac8805107ee15fc2c385a50a7204fc3218f4d294e0afc1328b4f1e6608cc7f042bf82de161c2b282bf02421074a8e86250d7a2ad433185e115590afe2b282bf05c6027c27384e115062a1475286bd15010afe15f82e393c6279c4f083eb13990afe15f8a851656032c59142bf857e2a0c5938b010c4a26f215fd27311162a0435e8992827f0144a0085b9027d00ce0d592090065087e14e81cb0f8e0afa057ca791f3629ba003c18d030a443400340a9815e02a445241df9816077c54f82d505c5077e1718c1f03be004c10f8a9f035e121c47f8c12843f087c15982e3153e06bc60f85bf184e189c6dc88350f0e28240d38929124e13345f4831706b9087e1718a9f035e307c2df8c270c4e36e441a8787106e21e43e281df002628240d38929124e133416a8be911fe1b9c18b8c1317ba36a410f92bc85c7189c2df8c2705c62fe2313cb4309be1b7454f41df8c4e2fe48ba81de8c4f077c3138b430c6b137c29246278b7e309c171c563183d097618c82e283bf16fc0908a09183e309c06584451685032e26580ca82e318d43a0849f04ba05c41c281df0c4d16fe26e8a9f0c8616fa0d0c1a1098e50f20b9c4c306024ce2050c173014230e20b9c1b917b10286a9a817317b20acc05084e3890a5bb2050c2b302e628bc11880a11d2e19945b68bd92bfa0c04188891109c628b2332c73d061e59a4afe8059090a048a050cd0d187228bc74b8cf70b9e1994050809f145a081c5c04665a77a222c889867910725a2a050cc390b6205cc51781a725aa0a249748b8109861214050463f8b9e1cec20742a78e361c3c153461f87064f7a24ac12d0d561252307c1b91b79003692287ed0ee2053cb75800d24850a9625082a4892f187c350801285930e2430795dc85431744b1241438d560b22090cab7016f318405b82d50242208463d4121816e06bc16a8c75226a31f40908c69090e0d741968143083902de63a80b718aa0a842619338854331d405b82a10942045432e958c854331543d587d90f8a28740d3812118d20acc16282d905ba30f45de8c7b0542121c0e284032a4502de63a8a1d024231a424b8c5520e6) (ReplayFast.packedGroup 6 0x297452f84090356293c53481a90e7211840918293085911865278a6903521ce41d7810714d21da425d84fc881329a45368447090e297c0838a4f03521ce420b883f081210b621684fc888f293c5348a6d0e72105c43f8a350802193c180950f0cfe1854216c4c32b1a297220bca3508020c043ef8417149e20a4534441793ce06bc5348a35080229b416a8417201e121c52e88ff14bd105e4f3840d89422972200ca6d13ce0ae4506959114b90ff60d289f687bf41fc63b42ad855a307445f8c1887b7408c0f78ee487b314ec2c443d5adf23b542bc43d38382096c2bc43d1a75e12fa1cecf81200e40547f9839181be52421c3ca3b070e176c7c043878cce0e4401883871f250e4601d83911f1e3f1483189991ffd0e461c886210c763f221c8cf8b1f863fec256905880e728ec35080728227115c8dd40f584b6044c07a40878362021a1c4c9fd176a13a45dd43879ee63e3c1378f7e86fb17dc2fd842086d71ab40a89338826704cc3b343698a56009c7324195832a0ae415d8cbc86b331dc15d8c52846f400479282371fad0d4e22a80a086a3280c99c8a068697186c2d8885083f317642ab81f50a7600d400d8007256e012c3469025120607e21a0c02b08d10c9e1c28b10849301446c9853704921622116c311054107360e681b9020a517c70e83270e4208b49a3433fa8d24a1404e85ad23a90c2e94d91aa860f416c8188eed005640f44db903085e3377c4cb42eb85ba129416dc3b902450b5e327843e85a70c8476042c98c5a259a163d5f70bc90b0e34c83fb202900860108d3c855f06e428042ad8952592445f84c7168d0a366af971919110a0e15091592c4909ee39e868f18ad04ce2c7854906d614ac420804306d61fbc3a4841702660f5a12fc2ad1cee0b1c99094188493154c2a883532cc908969448805249507f605f89608367377c223418f83fa3eda0b6c64306ae596a068c2131c75007e002835d030a060c0c0835f0e1e4b0412d8da104da007c13c82fd04f60344b7c82250376063c01140d18a76364c7918526803f09b4960825b000a0d7c388835d03060abc6d080d12582096c002835f0e220d740c182af04da5024b5093cf003e0a0c4b3816d07ea0f04726416d9d4e0f0423f951d07a1007e960825b000a0d7c388835d03060abc13681b3037650248e393cf003e35641ab8ea7078205b41e841b38a76066470781c280f3226c12f4045878a0f040028123078a01e402283c1000a161c012829700a20b441264079878a0f040028079008a161c05a802480f300141e083c5008a161c012857b0a72090414b8db3051e45d435d85e3203d01161e08005201e096c1e083c507be0edc1d680050aca011412482d3027e0a348174045878a0edc1d6800507820da429c828f1a7a0aa40dd88fb00f240bc81d8fc31dd63fec7c58045036600ac06f978a851b0f7c81d90571f863bac0228d8284930a5c1af835d0302067438789972e8e0f7c81d8fc3051e407c30a82fb1ff60a7430687f70c9a0ff456d4245890e0e42104c6b52d9d081612296648343174405f8574832b331c15a8d00831706940d48a1a82d714cc006408d811a5ad20b4c0c10287173c8bc92ae8253174439a85e88227197c8e840b3961a0574055c0851a1201bc0558a5719c204a405580851a1201bc52b8ce102263d7c62f809902862e5c0558ce5010a342403797150faa1f2c0598d4b260a4bc20a1cb97015633940428d0900de5c543ea87cb0166352c9e292f10fba1aac3eb8871100e338439e8143098613948b5916f0952169c037873d0682295c4d289a702d5050e0378a57010a34240558ce519c202cc19f8169172e5c543ea87cb1a964bc49e287dd0d561f5c43888070e7a06941a089a5134e050c30a83d50daa16b42d3816b9a52173c9ec80c1250a108403d85f92619050eb8a87d50f964f1413386ab0fae21c43ee878b0e7a06940a1960901fa46dc8b79011013a4ff20a1c249028505a616e8b0c828706e4b3c8c09056a2c349118cc881670214684806f0156339452b8b972e2a1f543e58ce10166317c7af8129a7b234a2059c637025a0ce42e28d670d4e02cc17841138f7234a2055cb0d16a62e5c252806f010a342439e8a570156049416e8449016e58a462f82c3018234a205bce61237102ae0558b0c8163065444b40ab9a121cf45a98b9714ae02fc1618c5f094a0c7c16e8449268255fc4b586a123724bb2042c35125965ce2038c0c11a5d01be0388d4f161e05acba7806f173201c46a78d47099602c46a6812903be021415c90f91a15021658780711a9e0214055823102d502aeba78c60810b332c0588d4d00e2353c396806f1732342c04280ab2c120bac673896902d502ae0388d4f010a01bc5cc8d0b062604a40ef80b11a9a0aec66582c50e5a29640cf809f18c202ac673831f200902ae98187d710e21f543e587dd0f160c4c35582cd02864bc407e916b22de2e5442d9156810b01bc5cc84cb1a8d01c60588b0f226a342c6a6806f173204a40ef82bb0ae61f744038a591a8e02dc05590f91a82121424384c30d6a34ec0839367031634ac16480c1010a01c41ce8400816302c468582d702d202c46858d4714b201bc5cc80cb22ea3182058cd4700de2e6405885631a9d02c658786370162129408996bc82d3265c6a7412982d20b6c0d08d4f00de)) (q (ReplayFast.packedGroup 6 0x250463981410972073c0c0814500060d7406784610526250c2658cb8819f027ca1684d708562d8406792e8819701440088ddf002e01b41e080ab2b220f0c1d583f707ca0fec2429747070a079c090830703ee2e7c9518469013e2a1200bc0ab002256440289665002a377c2d28747002e177406581610a7e0484a5381d513520b0a0b0c0ab0196124c0288ddf07f614fc1fb85c7294e1af40be869920220584331417d802e0144b3285dd002a1d1c6ef8011019602ac249853f03aa0fdc1fd95910b4a36b408b941b25f60efc0b0c4630f35032e00b80ab002256440288385002a16940be81990a7e529c0b08197019505861cf951d10fa05841168330833305f405580112b2201441c28015024257146b681979fc20fec1fb8f3304665cd480f417d802a1d1c0be8197090a02ac008959100a20e144b39665002a079c6ef83fb07820f941fb83c3075614fc0dd86eb04020c1cb31866b03a625045cf9585060257f4591419782fa02ac008959115ed05f6242801701560044ac8839f002a377c2d2817d051a0f041e18d1d191a29241008e4f1a2505f6065801701560044ac8839f00a216941fd83f702fa357cb8c95fd062232620bec283060205bc5d340cb802e02ac0089591073e01442d28121226e2ad200bc0111bbe014405580151ada4d4c3a3838512ce599429f81bb0dd64244335849307ee5d5a00ac0110156377c13e4011815601446ef80150592005c8f280cb002a014405582c92cca5ac429e94a7002e377c2d283fb07ee0a5c32e971d08c61214250843d02fe0044275911d007602bc8ad81e08197005432180aa802f0d5448482d30642081200ac0510156377c00a84ed0942127c1ab81992df2092200ac0510156377c6fb803923fa58f401284a109260d5c145817d00760fdc22982ff0756005406581f6802b58b400a80110a7e59944b3966307ca078421c9359002d032e4cb80cb1f6905f602891fd1bbe02ac6fb801301f258f401284a106ae0a2c01c83f727760bfc0ef80ab1bbe0144b1e802509261284242962d002a14fc2d283890196259c6b685c7087238ec9c988c3013e13aa065c207132e02bc04f879e815702ac1d5806f02fa02ac24280510b4a065c06587190e1e1baa0cbca1918be13a462c40cb82fa065c1fb83e501560f0c1e083fb00de066c1f984851bbe16940fb80cb1a963d7c6948d492aa216ec2e7968d1a7e129c43186a9146212d466440cb87ee01bc6ef85a5039a032c0d381a32e7216ec4f940cb8b4a01bc0e683e51bbe5c646978cf707d62e3caa891c70196349a0e6c1a92bfa5c641888d2e832f01440be83f707ca02ac1e0806f032e259c2428ddf0b4a129424c808501662fcc1cf953f2e32349c6978c590a3233da0cbc53d069105f60e6819707e605f405585a507f60f041e183ab03ee027c5328a530b9e0bc40718a49061e58920fbcddf1e4e3cac79b8ec71e5a07bc58f41cd832e16e40be8207015601446ef85a513ee2e8c1788b87034a1cf41e083c3172203042e7968d0f72493c943885f06022ddc1199183053e46a45d28b610f9e0adc3c08b41150607345b74197840e065c1788e45015612142d2806f2e322e3a0cbc1a31bbe05f405584850b4a01bcb8c8197031229443328cf6832f02ac24285a5034601bcb8c8afc83131d0c929417d80a205f405584850242286c103841d0b4a068c50b417d840e014420e8121015612142d2819f02fa014462f417dae323162065c3011be102ae0cb83f300a20fec6ef85a500de02ac0be81e721fa032c2b283ad078a1794433883b031201b40fb8c4f083a0ec462f82c702aa468a0fbc5e510d21f7c433883b1ebe52e439d8e4509fe121c0fb8b8117263ee49bb8b6c83ef538c04f8a4283133cac79d8f2d1d8e14d414340cb9476296c5cd8d4918c6032c04f8f2b1e663cdc4c48f3a82fb377cb1e80248157014429f8ddf06aa02aca0086e303ee079c78c8025071e01ac01d817d031107de02880ab28021bb4036806f032e0fec1fb8ddf03ee5bb489141f79e3228145f88c09176e199459d40ab80a20d540cb83f30a7e0fdc6ef808501560a8478c802504ee0f14319834f0a3635d401d81f720f50a86042835500de377c2d2813f0c6607dc1b1900b0542132c52e8d0f0f7234ba150c2972041065e1fd83f708c6377c1fb805107f6065c103806d073e01bc29f85a51e8a0d5c1808be321ba04941508aee88d316944fc8a6a88c31184b328ddf14ce11a451d925514ae56444f0446994ae12844f0446187e60fdc230849f14ad118622a8a56888f55fc3458526885b180c35f852685d70bac1e4441780a2093203ec05903be441499c95fd0fba1f6c26184850eee201c43184170b9e1efc03e89770b4a11e45068565293228144fe8385016a101494983c8882f121459c8bff12022a5203ed3390986173c9de92890f7e026401383cb0b4a01f44b88c0e80fb01f42629499097a0f5a185c1df061627a45a08b39166e234c94e430b882e2ff45068c0506164a8220bc41714062fbc5fb80c10996258220bd2a10ac61f7460089ab140d102633b848c823f047c7c04401868e02fc23b42938526105c43f8a35080229b453489e70812121c52e8a5f05aa06bc47f440d835e0b7c03a917c88131b4c535856f141a0b7c206900e8527279c2068a6914da105c41f8447090e) (q (ReplayFast.packedGroup 6 0x25c056824b00aa090411880ef1f261b340cf40ef8462092c1238241012e02b41fc805501de14342c88fdd1fd23f8c018c031131d03be4d9805501de40dc299803122a503be02a8531123e40c40a985b710b246b407740ad8496015412382411fb616447c18071046202b40f18ee500520e1480c83f900aa26cc2d040ad87ea3734038409780e20904123824b0462150c14a828f0c7a18c405a80ad01e203d402c83b90036423425080db1e1a443404b806d211e10941c1829f197e1a8c16488d325fa5cb427f8d5d090e354a07ac24100e200dc318863d051e0a542a180f50852422c848908f2e6606340c980eb087a563a007c00f202103d612580550462091c1208071016a02b407880370c7a0a3c14a8543070a046c07a8f69219903d6b9980f507ce0fe40898d6f001e1284449411b806e01c41478385015a0a5408d88fb0551046e12580550462091c1208071016a03c431e828f052a0f9c1fc8113001e224c65f86a30246132c1e0803b17bd003e8028f811fe6401c06f800e81e30a3c14a835d06be4f3c0c0870f07ce01541e8838507f22a04089407187ce02d41fa80f1049601540388241006e091c118809907f202b408d86c5032e4c840cf81f102a640c47f180312a2907c60378b9713e62e3c11680c10716032c2428286833f3e147bb85330a89046e14781130da20a645ce946502a6589c6754113a0623f8c6e090451f1a00c43d191a081e30fd41258055048e09047ed85911f0608c480c85330062468405a87e30fce1fbc42a85b70d8a03c481082990952504c1f3901c81e313941f784a928264072063c1b9018d01c6123824b16f6092c123807101ab0fe44d9407180de066c05a80f10482091c04c8b9d14ba352c0cf807101aa17bc88982990fb6519467597152ec6343a038c07114b903c6125824716f60fe44d98b1281d31a440f8915a81cf369c3504055800a03c4778901500aa415c07381ef07824182073c05520ae3e440788ef100520ed481a82e50fda1d94a148063207e01047e383c120c23a0c91f827f209d01560788ef1202a01547e381e9008212140739061040219e42a58497043e0a92073c0f11de23e4480a802900aa3f1cb9087650fda0b5c07383a7207d0156073903f202a03a41d68f91206a03c4778856100aa121401490610cf2044c23540e981ce0e8c81f40e7871603c42428f911de240540739061023640d416b82d32e7a1fa40f381e92002207c7e3855704b619b42c991bf209e1844074828f0ae1046e07383b720c1039e1c584851f2203c477890150052159427981ef285250742948e830eb641943a593ed2db2115c827860508863a44b3583f10b82039c25f894b23721302078c3b901e207ec82b81ff206903c603a80f103f2415c08d83c7094a405400982f10a1107e61e280f100ea0bc42428005092d03c600281fb01e23e4482b83b9206a1f843f4881f0fc61d2c80a973d20020ecc17881f920ca34e420480e90c221a02078d0151f220ee481a81fb20ae01ac03a803120c200ec741844d0cf20bc43f687e920ca1e1440f93f908124094078904f08ae036c2b841fb877240d47c883c720c23a0c0fd906505e30bc41dc903485e33e44147973d200107fe7c880310036382480a81f303fe3f1c3109060854b0a3c80041fba2921f9442682a5003607ec0f990150e3a3f1a152d74d200248fc152904e85cb40d47c8803107824184741838085af1f8481a42d3a06a00aca1487650fda1f847c842c988f620e441f91130fbe46ac0ca85aa858f0ce40cb410d825a336a03bc10d00ed0b0e7da80250543121485a40bd817a035a14fc283202a52447c04293818217ba13bc63704ed01a657a8069170d09f6172827c851b01b4aae839e85070a0c8034287aac62de2141c3b91dc5050616e91e48257050487a40818102260405f812a85030104052412b825a04ac28b426b8ba202fc39d81a728d2533c2658778814b164403d802700c65e2c3ad875f225e2104052826b0f7909f631b85bc84ef000c0cb9687126217aa124c0b512e108ee32d8fa884675c04a9e870915b108b628f9468840b18dc3a0952a83ef29f45868b0b2e72131c94541e1832e129424f8485060202ccafe973883ab18dc3a086f312620a020cbc005032d025e080809683a72fb427e41cf87b640120e6c075122d06ee18f844683330b541ba4197800629c20bec49b081905862a096d0803300643304159862605620a2c19f0475050661b96ca81f30d1416b40cf8346067c50d40cb872a25e2036c0e300d902ae0f7867280db39141fe8618802b0214627401186ce5a2a001c0ab070a02ac001864301560044ac880111bbe000c00a835701560fdc22a83c107f614fc362832303760a2c17f806d1e5603e4b1d8f3a80db000c10380112ade01441fd80151bbe0efc08492ef0b360f944d140179dce3bcc3e68eee8007032c028801700da12146ef974701560044ac885a5000610743128ab52e322ab2001cddf0022014400b806d078202acac883c3040206ec29f83ab07ee0f94ba383852cca079c067800303a6375c54040cfa07a416c8188b1f1dd9000e00b80ab002256446ef9747150201440088ddf002e01b429f80ab092600544b396650cd60db439583c1070a0fec1d59591078607dc0658201038a598c2e381bb07ee0f9424297470b4a) (ReplayFast.packedGroup 6 0x42cb988047010e0a2c8a68685011637ac06f920f206d022e7fb8f25241e52e406d95cc810f3a8c14d823108ce3aa4753826d1c160e04101826704e659543f6920b0f92409c0a282bd25020b3451e4061807a01841dc8005052e0a2c8178a3b20b23feca7f8f8a80c33ccc01e800300aa41542958eeb000a403c0f78297012e28ec82c902f238a0dfc28587e90fca217442685770b62187201ed099010d00be0018ea8802f00f424282310006005c00d94cd249a0ee470481e7147600bc7939007202654347dd402f80c200bc81b90331f7e0a2c1378ff6805f01540178f371e763c744c485b1011500be02a8ba1005e0dfc08d90632a163f2208dc7e5109a1fa442e805527ca046c1458ffe823715dc2d8898880c3119c0308f2920463ef4017862080c3015411c8e8916b63cea00bc4850462018400285f103ea0edc01e8017022f3e4c7698f851f02194c7b94061807a1214118807f05c6005c01e800300aa079c7c98ed31f1e0d2c7c2403d802e3c4c001805504720a5c7c140178006046c01e8485001e0154030809f022604bc00b8116825f003ca8886588237046c01e800f011a000c02a8113052e561208dc087001e196202fc2310cba079c09f94cd03ea015411c805e82272a242d88a8480bf0a5c1db8d84807b121400782310006001478c8113077200c401e8ea70236017c79882b102c1046e2428003000a044c0188f29077200f41188055001e007c4d08117ab0a1962089c485000600147938055001e08c40898f3b0cee3d143724113800601547958533051e48cc792408d801e027c030808780060152030c9e70b62278a00bc0050061003e0078005002e00c614b83b7012d005e007801700c2000c00281d5132e081c37d862f006205fc75495cb07c20ed47a7894b12da10c408b90a880630fd4007c005000601840078231006237bc001811300c2081c19186b726420d340bf8ea92b56572a018cea7052e0a2c08d400f802e01840018055040e08c401886370c8218bc0028aff051e0a5c884808d132e003c99085b3110e0aac050403180c2000c37d8231040e005c6ac805500620a2cb5a808d041210cc04390511f260ca481b9049200617fc406841e810f005c11882071ab200c400180612d6a0824219808d0df60a2c02a806f0b5e1b147d7862310d621cc40587eb06f640c48158f8511fa40b2018c08700c2000c37d832f0462081c00b921100aa001414596b5229a0824097889f06a6550c8088f81200e405c2f68030825f453424c80a11e91021e03080030df60cbc10382312d6a04bc23a8086825f001403080030df60a2c8a69439040e08c4b5a94d1282e0eb41c3411b940208dc742974d2e4d005e030811b000a04bc00180610786190c1c2805507560f0400b8ba11de6405c820903720c6010c0f78376802f25ec32180171f02401c09bc28b1ded005e02a853107820eac11882071ab20f0c36296b5041229542f6862310e61d8c3f5837b20523e148198723002d04be001806112f60c8c3218231025e25c41c283c3078247248cf919503665c9c742802b0d3207bc31d412f80c2046e321958c80c31374001820707f2044c26c811b032e00147548061022e3ca480f84370779045e0018055040e08e479984372bda2bba030c3f109b2081c11883f90986000c02a83c307560f042538a3100c226a46d6941b022e0efc74485df0525018622b8a3100c226a46d695cb259e506a08dc30109b2081c08984c303ee2022089c005132d02963ea87cb0fba1ddc41894e5014a4b22088c281048503d639d972d1072218c88988330f96460c41f812f098e069c2e880bf0802090c8d4816303fa4be49ee9471007e152c29580a4815300640548503042e08540eb81c1037e4462077c4df0491019e0338ff281db01647c08e69050501f60ef8b5500fa03b40778277032e5c1426183010aca0d449458ea517dd03be5aa80ef09863ecc078c38502b503be03e8bfd16aa2d1c07681df141a19945e08933126a1cec03684fd26720c0459a8bed089202dc9c38bd081db077c5fb8b411846065cb8283010aca153a03ecb5500da077c39786c5000603b44798b4111ea27a402a85b1083a01f41808b350da2112405b81d3270e2cc203ecb37168201b403e830a81db2d5403681df0cda03b42b18a0317de4bf441c88632226132c39785cf01824e3475294cf23565a3404e813681db2d5403686c50cda077c5038bf706264a8407687dd0b9e4f643dc8807067e0c2a076cb390ac63002070c3010abe044459a40838c7a5732032cf2b07e23cd201ecec700523ccc79b803d000a0fcc79380550cf207bc29591d5224900f67998ec71b2a3cac01e80051e4d00f6014844d0fca21343f4881f0fda1d94297867903de43ec248894d00ca1d3c39d81a3007a00fc245814d0bdd01fe002809680bf0fc41f083b501e23cd479784ab1b2a03bc01483f300aa3ccc02f817f052e052479d405f895600a407080ed0ef61dfc3be87ef083620b43ae83d708ba133c004808300fe13d4245805e81e303d41da80f081eb0ed40778029076e00141f9805520b614ac829901109e60e8c81e40f181de00a4070881102a203b43bd874b076e410c82396d9074640e2077c3b91dda3b1c4088ee8815b418c3669022812f0ed43508a3b05b60c9a038c097009201c204bc1b907ea))))) (q (q (q (ReplayFast.packedGroup 6 0xf633e8a9c8053007c0dc83c3000e0a5414b802b0cda01c42a180590036379c0198cbf2caa1a8c336847b0ec225840608028805f0a3c003402b800e0a3c00f860f000e00ac14b8035003e01c42a1829507720f0c001801b006613bc01783832446041477d9569118239dc96688990d060f7484681ad007a0f8c990403d81b6191c0b28f83084e110447c82f6805f001c01583c3052a007c00d84ef052e01ac01a80710a860ee4001802f0d1a35d482690250a36156c44c803d0142190c323874706061b0c78687d1004500f600f800707860a5400d84ef052e0ee48268899006618f416386e90af900de834973d213500be1e18007003e00ac00d8295052e01c4001802f0c5601f401d82a3049900be0158013078a00ea015c1b9003f001c1e1801f0cba01d4a668295001e2ae48f28aae803f001c2a183c30bfa0a3ca6682950772000c1d7865d03ce007c807902f1f86415481d8f8b1ff60a743ac401f80aa0e7433c90331f1e0e447ff4007803e001ca668005078628ea00fc007006a00ac0e1851307860014a6686a10026007c1dc800300b2003c78c803b00aa048450f8b211aea5ca48aa804709865cc420e8c5718ee0dac88b402b8786001c00294cd0d4201640f9800f0242287c0158c772ade31fc3c4841d07be4bf40fe883318621f2c03c8da104060c5c9788c4880570f0c0038005299a1a84007801f077231dc78b8c57143e0f0c63f969d2a22107200fc3c3000e0014a6686a1001e318a003c01f000a06e401583c30c1e00d4003801b078a28ec52d801300de01ac00180591a9234b411482510142130c08c96571bc100ae1e183c501cd00a60ca8bd6803f007c11f826d11120ee41e188bd2bd6114422a801f047e00d403a806b211a451c047821d042a5cc408296f30b06070425980830db638e426a8746803f007c1458005078600bc92681f3009600ac8868028805f0f0c1dc83c5070d00ae92681f30c3d00a637e81dd0e424b3200fc071082d005e090800f803e005c00780051f02405c8038137005200dc00f800f000a405c7c08017200e14d4118800301163aba014c00f003e005c0029007005e007c0078005202e04dc7c0401780fe0fd41dd8016803f003c1188005052e0a3c0018ea91d5e00dc34a814b07ea0e4a007c003001e0f0c01e801f05160a5c1fa802b00aa017c81b8ff71dce14c40148061012240c2030c3f90079017e01e801f05160a5c1fa802b00aa017c342800b03de021a02fc2311cae079c005402b852e01547698f851f263dfc01585f5131e0fe47c6400f856600f400f829707ea0a2c02a823100be003c78c81e700c2061ca668f450dca01cc005811680e740bc33b9036801714cc907800b01be0ddc770406180be003c159801f052e015411888bb0d421b9202fc2b3007a007c14b83f5051608c4091910d1ce201d41c3921b0c3e0cec96691090271007e01e8055056608c402f801f00c2025c45d86a100e64f3c19d910d2dda523488480130b160dbc7ba920b204e406406a928080e70184159801f00be1a8402a88bb0462003c3724061803e0acc02a803d00be00dc118971d2dda003c03086890dca479432c406184620acc00f803d006e5c7402a805f2dda08d4030803d006e08c4b8e82b300be02342a185fd2dda003c118828f0a8601cc1cd89a10a3a04ec17c864b016e0a9c7a8913a811b015411a82310566007c01e80372e3a017cb76800f051e150c70a806100e60e6c4d081d10dbd018600782b304621eb48e386e522123f8433c8fe4803f0acc02a803d00be00dc11885f1030e14eca6681e72dda15fc007801f051e018403991c71b4235e4089864b06120c54575407384620e6c4d0842d05f101867c18fbd1dca3fd402081270eb6253200fc23100aa017c159803d0be25bb400785870dca007c1fa8061203e19dc8134061801e04bc4d0405f878200f401b80550462017c11a83c300c2079c01c8aff174201cc0468eef1dce22e4779408d846207bc8198fe501171a540a58e0a80e73b4c0f78f8e80c30f0c02a805f046a0eac01e803704620fd40308695029601cc7698f871c5a3e12039c03d07ea01cc773902900862652039c0550a66382a030cfdd1dbe38b47ef405f875600f402a901b0786408c2958ee507b6010c1fa8377203100f602a8017007a017c1d5806080bf015401e805f002e01cc045823907863b1a045c07326a2005a039c01700aa010c039808d0116408a046c0730086005c02a8e89011714ac1bb83b508cd01ce02c846507b501867968239203500f602f8061007a0a5c045403d807a0164046403d85160154159805f1f1e0a5c08f8073007a3e4a046c0611da5022e039808b0516021a045c07300aa0acc04b80930516022c79b8f3b015618ea045c37f0fda0afc04f859e810f3b84ba68ef280e701545d082b3012e3b9c8198f2b206e009c14586751fee4f9443991ad292a3e12030c3c3002d017e1e08016807b14c400b803d10e61fac1bf838100563b1a01ec53127ca141445785b10d9601bc21d8ffc8063127c03740178462018400294cd0062048c00b805f1e6500c61188061299a001409180171e6600f482c8f8b1756000c01887a9205e02349204061800a01cc0308123002d01ce03080170462016401a83b9000a01d4001806b0cba01cc0e186a114761e8490d90250536) (ReplayFast.packedGroup 6 0x2aac57692af09965c64a3483cb0f6e298475295e30ff62b8c3f880d125464b4c9f684d30869041606c8053149627c474d8a410b9e51fc2b28a43000a479207ec0bb095203644698043001e052c06980fd073e22cc4588a4b142a293ca6a8a3706861aac0518a410ece13fc2e797190e961fbc419960b084216b42d38a61100615a44208523081503f60a580270952234c57b8aed01db069c2e7840f2e3212f453040d382ba014a05dc0d911a603b4a578cff01b202ec07680fd11a652bcb4588392226034c04c84db2aba2bb207ec8d3295e2dfa076c0bb00a6003c50a89f1027a02d426d92a500363bac073c49f148502ee06c80bb149e36e441c886302963a6c52580531482173c4bb85651486127c269869d1e0d0376132926e8177036446994af1a06038c02980d911a613fc41c911301ae02fca578043001e322446994af12fe132c27f88392226034c04e80d7017605e40bb800910c620dc40a814b19fe25f462680e1118a039cb059273099a1c242e585cd0b5a4dcc92b846f19f2126406e861506f2548467b40e7a95e1594576814119ed038618094d32ca10376a5784cb19ee127c1c284d3219503660298af50166035625183c50281014e06a8d0901aa343406a8a4300a6010c2b780d901aa003c06e8b8101ce343c26580e081cf03540d38053008615bc39d80e7090a33dc47b8ea502d201642619637079646cc93f40e7834e3b5c67b40dd8ade313c05a833d1a1e0374070cea519ed037626184c52aba341a06dc2b3001e206c71e85b481b35ce406ac0530006010c04880d50ade570c57a808715da222c75281690132130c4b940d581222be2061c3cb0491017e02f8ea528d246ac2b2838b00b21a5a05ec38509420e9205bc16911160f2c04c8de28123001c250809081271aa4abd91b7082a18541d4405395ee01bc250805300b20246002812280a7348468d80531a2201bc57b80891496121caa7883710f20acc6d48615102a12841628cc3116e10541d44089894201f6003812280a701bc57b84a11a42570c68d8107000a00cc8aa8761171219a40298f9d19fe043452580c100a64ddc8a28d1507161054b9684c707da20ca027c14701b225a402740778b0225ac48192d880872fdc048804301122ff42658093166d010e0ef8a0300860f2c1128bee808701dc59b8003012202d40218bf080ef01f403b814b01122cd203ec0770602000c048807d005502ae066848901ba271203bc09100ee024e31a8bf080ef024403b8003005601f41018905011302440248bf080fb080c048823100fa19b448989151406077c1098bc7011e1a7c2428b0909862a4c5f880890caa2cdc07a8bf48123003c5d94077863e077c501807d0e6a244c48a8be106720cdc5fe8b370d56251c26592fd025a16b441988350f9621c45f793c30dae08942fa807680fb2a4c00984a505ba01f2047c8d52d15023655a89d12d1620ec4e896ff024209ec08480831549010e26f8970807f5e2c01f80432669022e3fc8dd8810f021c04589e7011e276a045c9e313b2023404589df139a0564981408793b6003c4e88091010e279c4f089e3001e274404892f513a617441a383190116277c354808d13c61cec4e6972d266620cc20a842101264b044f240938c9e19344ea95d113b902464eb808f13ce003c04689cd13a2278c04f89e0811f003c02489d08117022c4f0808f0122279c04989e3011a273404f89d706321b040a382fd04064bf4419918312d227540dc89e313a617444e781c704a9027e97e883510e220cc3e584cb0d560c349e291b704ce1854195826c812702344e6856313b1023e04789e7012301244ed408f93c202344e6856313b202344e692fd106a1e1c41987cb0996250c12792f513ae0a444a395e301fa4f1410787a7005a037c3c1408d801e274419b80b52b0a276a045c00f13a1021e35b95d280c31cec2e880bf02c609d406587770cf2219c4bb4001834e17443e7873b249652a4030928b21f220cc41c883b00e60c1415b918310c60002041c5d10f66219c44b85e9038a1594040c007040101fe05a955c80f3492c41a88710f0e20cc3e581a70e7652f48b580fd2bc64f1404e80df041e1e0c3d340778b4e018439d87970f2a1d944008077271a17bc05d944c80ef492c41c8863222620cc40181a7013a3764a3490ff285246aa035c32500d501ce2e88833107220fc8c1911310c61f7c44b883111ca179c1b4835a80b7065c01783350839002602d80bc80031cec2e888e51abe15ac33880010b1a16dc429912f223e01cc108800901862e2c121407384ae095406281ca80d7084c01540618ace1734a3f405f81821cec11283a10bdd012e31b8982806f1cf42e88373112e07bc3d84035912e010403d8027010100ce0038ee2805f0ccc0cb402b80e2093200fc5d1099651c2003c007003e00bc14a8f810d6203b2014cf81200a3c9c0a78392803f007c03880070a860a541dc83c3000600ac336802f03720a5c0148d3d229a00d4035803309de5cc41c18efb020a55a49668e75113207640eb86cf0e2213441ee908d035a0f8c12f9321084e012c67890231f0619e401b404b8cda012c15d842f00be19e40c7826080bf3314877856f1711012e0258cc5166e0384afe404b8cda19e42438b091f62408c1828be4806b00d49268076808f2b744ea81a11579)) (q (ReplayFast.packedGroup 6 0x45d41638015047e09b41338b1300de16b40618b1315ca08bc166886c80ef08f41db8629093e1a4c1d48f4509a608fc24f8629115a15ec2c3858100060edc13686db117a43948ff80772de5030e17a81ba81770cac767401f810e005c55a8aa5003e107205ace4f0b2a2dc468e40938b3a077a045c121156a2ae476b8aac80d72aa41868aba80cb31dc0d38a1e80bf010c00a800f024209ec02f87150fb6218c5458ab921fe2ab202fc043001e048413d801503160d6c0028007024612145d788ef1a31010e02980430391014e02182b30356036c1e1838d16ae0392021c2b3001e010c25081ab0c0e4cec5be8b570b69010e00786351f69005606c8065090a022c05d81a700be00540378d0f098a4f0441988391006444c0218b81034e33dca348ea523560e2c2b280592e721a5c095404381b202ec02980650116017c00a806f034e343c9e08833104a200c242957b082a01ac68296d50716010a035c0d901760194045805f002a01bc0d38d0f278220cc412957b10061164021d46919ed005602f806f00be014c0078043002a341c03f97388087017c0458d0f01b202ec02f808b11a60194021800f00d620e488988331006069c97c84851702132c68381a719ee46ac94494691d4a01641e587b707161594af1869725463362035d2fd1701017e06880c301b202ec0d3808b00ca12140298003012601ac68a924b106620e4401911300be33ea035c0530116030c068806b012705745a5406b81b202ec0d3808b11a60194242800309fa20cc41c8803222601ac691805f1a0501ae06c80bb034e022c46984fd1072444c06880c300ca12140298003001e024c67f806b2355024e35481a709fa20e4889883510e220cc4128803070a017c62680d3079603bc5bf9333082a127405a809281a74ab43808b7f16a6335a068c0c301b202ec0d3808b00ca12140018afb15e62bdc262924b106620e4401911300be2bb2066c38b0aca2bc2061c05300ca134c24280f08177019424280530176291c52184d301e102ee05d89f10116293c06c84c5001e28545258053000605741cf93c11066290c401882509be030c07040bb81b2022c52780e3278220cc40186a911a6292c9998415107613140328485008629042e7947f0176291423e84028177116422d841102f610fa05ac3010c7a1b6a051c3450cae10fa045c053001e0b1c0b88c4e80cb0194029800f01160b1c50a408b80ca014c103806d01b2003c04580a30176131c27c88392226035c02c80b503ca2aaa05ac0b500c902ee0b88b808147014c032800f014502d61638052814703041638c4c8117014c0328003001e18dc3a08983058e3142032c0bb00ca2bcc02980d5014501ae02c84a280cb028c06c88d300a601ac0328cff295e01642518af680cb028c029849f014601ac06c88d300ca01b405d842f09f620e488988331006000c02f808b016a0364469806500da02ec21784fb1072444c021806b001203443f9874b0ffa1f8c02180d911a6019403680bb085e13ec41c8863019a414c00183f107f20f8c1bd90c7219e5144a4e8f5c81a30e5c43d854d0991022e05a806500da036446980bb085e13ec03580a31066200c001946901a2034c86d90df07e20fe42d383e321863d9486c808b2939034e24f805281a3028c029849f01b20194036806b11a602ec21784fb1066200ca3480b5104a2dfcabd84152dea089c02140b581b2019405d842f00d6340c75285650146014c0a08afa8147019406c80bb085e014cb9c84e5094a414a035ca4300ca27c406c88d300da02ec21784fb106620945238a4f2af61054029849f0c7a0ea2032c0bb01b2234c0018043001e03440698a4f148e156427b88331072460c401882510c603340708a410b9e0f344bb856901ba039c50a80b5104a22c4459814b00d628dc1a1956706fa1e5c3b880a300c9037602180dd1445039e069800f142a02d400180d911a6034452780bb148e156427b88331006209407083cb06f2101426f8a4281c34aac0bb92af1481034e069805302ba2bea069c0bb01b2014c06984c501c1034e02980bb01a603860ae8af281a7034406c88d301b2010c029800f01a603040ae8aec81a75a2c41988251006069c0a580110bde01740ae88db15da18fcb8c8ea528d20f3c099941081a303644698053149633fca57805915ee2d4403740cd8ada16b42f2407f89b601fa05dc053001e02ec06680d1142a27c405a80e71e65034606c80bb11a60fa406c80cd0176034c5c480cb01822dfa066c0bb01b203346918a4f0196030468140cd81c602ec06c88d3008636e4066938d01a233fc97c8c8881a3036405d80cd271a132c007814b11a6313407085ef02ee4a3a066c14b020902ee05d80d911a6033407680e301fa036402180cd021603b46dc8833230602ec469800f01a2262c4c681212bc2323c67f8cdf089e4c52068c04301b236e426580e325f2322456080d11d49042e4698d23149e32447e6968a81db02ec066809901b2234c07689f109b60a3407eca4b1446174406c804309fe582c41981ed1fa22902076c0530176033401384a901b2010c00780ed1712057457b40ed91a6069c27f92f901da3222066c0cd0176014c25280592d7d034602984a5008607bc16e900e819b03f4036824f017612a406c88d3001e13fc4198803020a033453c8afb15ee) (q (ReplayFast.packedGroup 6 0xd650c82d9017e09ec01f8c5318ee394c61d80f30c9e4d0c2e1402d804e005c007801b005a01d401a814b125606ac71a90932b220b6462e8a19016a00fc0348e53008d00fe01f968a808f238462f403f9076020a01ac027001e1074016959114323194627969d18bd00b6007801513fa2f04017802d083900be0ae805e805b5a745dd4027803600bc01a81df001e2eec545890d121e27f40d392cb002644d45e08027005a107426181310a0d00d60088371002200bc00d800f002e021c3a18003156a233c46880351572016c02580f5156500d604380170d8a2ad43bc873b11a2233c3a18003005a130c103841d01ea2acc557820913060e14556826b016e4a241c585650796515c6f1843d270635ba008c02f003600440438017006a003c55a8abb119e234455c80c3004e107401684c3098a04c4559402d8ba20a2402394a8804f132c016830d004d00d600d802f00220b842738035001e0c043a2866d002e021c5588ab51576233c46880c3005a107418d8aa90d5600fc2628aaf15664e4c0c8403f8e76174414481fd249651f42d688331076460c05180b0805b1cec05f834709964bf401381fd005a17ba01ac745005e005c00d8087017e0d1c1b09237033a003c20e8ab51576233c468873b09961a7c8d1802703fa17bc035802d906604b404e809b01562312008d2cb005e005c01780bd005a0b7c00784e30021009e2e880bf051207f4a54924b0b4e009c41991830486095c02091bd2a36018a008c2e9003600bc01a80bf034e5a2c065808f0022357c4198591237a009c8c187a71cfa090a01ac0350942286201ac2df2dd900b600d85d102fa00bc1a380bd0e7600b401a800f18da255c63f89591442193424380bf034e13c4065808f002220cc1058027084200fc17680fb091100d667a8c4b147e0914676402d803600bc05e873b0ba205f41a3802d001e24ec621893d1426312424384f1017e069c065864d1066357c21086c7008d00b600d800f01aa01d40be82df005a107408a91df23f200d42618c37254900d662e86ab0e76174401a81a700ca284407c883b050900d68ef80f70e76174407f8833107e460c24780c5017e032c04781fd080202640da820d006a04d42dd84db129103163008a1e805b1cec03a82df2dda04b418684cb03460d1c2428db9251e20cc41a883f0f961e1c9e292f102ae037c016939901ee122420080c5114e266a06ac075035e424a05ec00f2b22317a017d74f005d01360ef924b09e23ecc2ae8c1708be30141c5826a808f02fc2e8924b28e207f4419852b0ace460c3e58111235100be00d81b9153a00bc54b88cb1192077c0438231009a2a6c07a820714dd00be19581b903be2a7400d8aa3010e232c4648231005e29bc97e809f17da2a42017c635152d006e023801b017a00ba05cc0b9221a20f42428059002102f6ac88124808f006c01781b9001e2a9200dc1e7003500f60f3803d0572011a03fc4d90a29006e03f80bd2e9e01fc05e8419005e006c03f80bd036e29cc5648003065600ac8ba8acb00aa2b3c002835f06ba1c3c0c08183030a037406a856f099601fc04f947f0b9e320a06ec1bf0382016410d821905f655fc13c828f0a4e256c0e780ad0d9a07bc80b401b817a01fc195801a81ab32c45b28c87013e32d200dc07f017a5d3c06a80bd00363b945398ed3029e01c476340d580fe06dc05e40c3834e021a05ec00f005e02f4618800f02421cd42b78a0f000630bc61580c111163a940a1809909860f2c4b88124817b003c03f92cb154901fe06a8125001e01fc507863513d901fe001805500fe00bc0078015024a02f40b880c301aa0374070844516b9038606686d104a243e206ecc330c6a2d9a06ac0c3017a04940b880150ac6035456740cd8f564a2c9ec87dd098602644038e5112e1030e05e812502e20e1400a807f001e30bc5138caf034a18d45b093030fba1f6c3bb880710c632548d594690186016406640bd80fe005401780bd144e32b42b782bb28ea325205ec0bd159a01fc01780150eaa2b0a05ec125002a003c05e8a2b186218d45b2969d009232d205ec125094200540d4838500fe1cf401782bb21f21b84261861508a901fe00a800f005e32ac090807f19625c2c3ee883b1596049431a8b630e7e28a40d284ff0ac65cb42438cb3195202f4653407f802a32ac565815d16c6158c6598171024900be5e6802f17a203740248124805f038400a802f151a03742b18b31008601fc5e590f881c3049400180e12cbe2f42070c0dd01c22cc40ef809f178a066454640e1824a18d406e402f81ba00bc09240dd801e2eb2017c0dd005e1b64546402f81ba00bc5e881df1662027c5e2825d151903760078015175a03745e885630c6a2cc206ec003032e05cc11d40db8ba20edc2b28adb28e2058c2618099080a555456a40bb80aa003c1db85652b8a364419885d1017e034c12b82030b2200ac06c86390e6a02ec42f8ee324ba401ca8c8423091d036605f917115bd034e2e8918310be04a44bb8b248187173c8904077878a08f42c3858100060edc2b28077018645d4163802b002a0c0419b95bf07820a5c4568e4b01a21a4c1d481bf09a6130c1fc83e3082a16a499c85a3104e44c46ed82ae81a3021c0598b132d3a29f2061c58712a501de2c3895305a201dc11e8587000601542bd8581076e) (ReplayFast.packedGroup 6 0x1c03881b90026073c00e83f102dd007604381b9002a01c4028802b04060b1c2f18ff9012608ac00e82af271d00ee1da800d000a0a5c3504037801a00dc003823c806f0b74006c00d00a600dc0dc8013002a0074b15403780a6003415981b9002a00b415d803b038a001c9ab806f14b600dc0164053801a0acc029804d00a20acc03885c9018e07040df808f0372024c281802b00260054057879f2b7e0c0419c828b05761e34574873d254204b48a68683165a173c06087d5162e0f2c2094053801a0acc02881b90086014c02d84850786019c015805f037e23c408e80a1011e01aa033c2b3107a0054180833920f60ad415d81c1047e378404d92012ad2334a02dc00d056601f2029c00d05660222026c08100a5003600281b9002a01440388f2700aa404c295804d04623e040068297200a053c02d8e0b200d016e0388f270462014402a800d052e40140dc801307e259c402d400d801a3e02014c05100e23c9c02a82311f02003414b828f070a00a2006d0130a56405c04b90072e9a0034033404d8372001c0028e3d013e12842428015261e013204fc00500f900261278008807b093c01e4017849e005a008c24f002100b6127802c8003093c000409d849e02ea00ec24f003900d61278034803703a400d409ba11e006a04cc2630035006600c801a81270ffc00d408f83ae006a041d15b003501fe6d0801a80f7088400d40738212006a036d45f003501ae440801a80d3088c00d406583b6006a031c1d10035018610b801a80bf085400d405d8dfa006a02dcf81029e021c5438a852cce29ea026c015009a302202ccb230ade2c92023c121008e313a026c06f00da148447790b0806314e403b8ed4803f1cec98e401d800a00540438017803600242e880c3002602fc00b801d2c0a00cc0f687d52306090a00bc0bf0ba200dc0f481eb0ae90026004801700622ca200bc0091652007c8ba8016803f00245948015002e007c5428445161d007e2b183651655002600d80c300261cdc00f8017009a121427f8833107e460c3ef970b002a0024581926f1f3e0714b838adc8013021c0618737090a13fc41c9113017e035c02e8979001223a44758833230620dc43c881500062c54326971724de225c12987050ba6175403d805b03de19ec30a805f0be601641da83c10f41017e326846d08de0e5c07d874c80b7193447488eb01861cdc27f8833104a20dc40a80032bd2528c30a852d00b2185c2f98b2b08de1d0c199965712aa05d426184af163901663ca895d0ea603ec238404d803e19b400d8013000a0134ae296f3021e024cb718adc809b00140438013003602fc00f80c32a9e403c41988392306444c06b81e924de2c0a00fc059009a004c2b7801b0ba219b400180c30c72582ca3e87cf10ce217c26180150eee460c043831d2352058c10180991a862a04a328655063221f4007801e80b3004c00d85d101861f3cb9c404d8186006c2e880130ade18e4b0587cf10ce217c24380150eee201c8c18259009a029a029c03b0025013600d8087034201640b180990ba2225c0e280c328fa130cb0584850006013456880db25ca2a9c195967112f6408c53a830d15c10136261800305825c1c012832b2ce225ec53f84cb1631012603b91e4808302a400d4027858e078478c4013953a077c024804114de003c545802725ea2a4404f8aa306860134009800300fe144454d8a8f0d5e193c2878a94808301240db8040809b012400791751515012600a8087153a0124180804d032e2a8cb4e8a6f088a2a5a026ca97001e2a2c00a8a9d010e0134551969d0c6a29ba026c049060205b2024ca9d03be021c00a8003152e033454a4041801e2a2a01ac1e722ea00eca92801b002a0b1c00391e5016601bc0cd81a9006a010424288d925f2021a020c007006a4794163807107920fc4b3880d0806b1294175402d8002009c0ef8015005a014c01a804111c218d46044041a61e281a01ac485000e059a016c035005a009c0098015003601040248a0d0ac627a2024c48700da077c00a873d00c201cc92584c3055a15749e48b352ce619bc0268b468083009c0368035005a00040288055002600540ef800f0036281c611892112462d041898040806b00b40008051004e01540ef80150e7a006c2e88013068e00d450380bf00920c0459a802b0406095c9c787b5056e0b9c7ce864908e61b246114049804e0054000805100aa00b400d8035140e077c39e85d12ce61f548c18897184616b402484a118110126024902f000e22d47754049870a3ecc8954035802a57f40ef8301139200ac101808e805b009c000800f003601241038a0500da014402a81df002a1cf40098035005a016c03080731236247459d924b02aa010202dc20700da015400a81df1242248c5a0804106022f9c015840704062f6c9c74041817e1cf437c96730cf214ac2b3938f01e64f1c02080a4805b00b419c901e805b081c180802b040600b201ac20700a2121419c802b04062814016c1df002a1cf4047938f23521a8c8c184070faa2f9cb394001804e003c00d8017005a1b141038003083a00d400a890d121e27f45dd80f517721ad45da8205002600040308155019a2eda01ac02d04fa00d4025c48505b25bb201ad591004e005c0078075005a081c20e801b006a006c0078017059e09ec62f803f1431)))) (q (q (ReplayFast.packedGroup 5 0xfe0048a1e807b002461f403b8012256201bc00912ad00d60048aa88067002455d403180122eea015c009187500a60048c448047002455a40218012310a00ec00918cd0006004800b03ce000403984a509420024007848514320284023400b800a002c1db81e7003a401c00381f522c1007600e80210016002400796ff0aca2ad401188652a39008e004800f13a20484b8085cf1559007603b800b83ce008400e80090006001c0078aaf00aa0e140119007051e002c7c0401d801202040e2800f0242007413d89d12dfe01cc2e888972306217c0148ab50012003c09085d1007e19e42f440298012003c55c40218052003c0104029801212140078121011a007600780490039008e04b9013202e401c51d800706823b8a010c009054100760048aae801b001c1654009801a0f140dc8005003a00340048539078201dc0288ec100620cacba7804506ba01fc009818307aa3924038809c80130074006800500ee014419581b904da5be41ec81c1037e096c2aa8021002600a4b88835d005601fc59f8183030a00241e98057228e021c5e98483004500a60068005003a0cac03883b700a208c40194021ae9e007600e83c500190076014800d000a01dc1db80510372070412d801d051e00842e4839c803b00a40dc8013002a0034002807704b601c4028801d046209b401a85c9008602bc59f82bb04e6480a01ac3b700673e0402a90071e4e05ac8024029803a0014006807700a24d5c0dc81c104b60054b7c8cdd07b237fc2aa802b0132080c02a80a1076e00cc8038fc10a66453c9c7806e803b06e414b800d000a01dcb7c83b70382096c145844b1cd617247a4400d801a0014baa801d001a5d3c053401d800e06e4006832b000a0d7c39580510056080cba4804d038a00748f280132e7e0e141e48009090a174412a87b3230620ec42f913900b245ca011c72f004607ac0f4803d01a60362011c5d1068e50b444b86c90846151a004c0091645007600291e5001a0cacb88807f01060d7402f80610302060c00381b9038206fc047879d003a0a3c318852700ca008c07581610b2e0f2200ec005000e0034195974f0372004c0e7807f0106023cb8891e500a201540148c110d9a02b40f78ef2801b01c4029803b02de130c006801d090a06e400a8037002600148f2804d00a200ac0598035296a023c790403b801a00140298007006e06e400981cf00e24794028802b00760b1c0d885e3009e139404a401d800a014c00380370372004c0e7800d009a00ec02886a5079246e4924973f00820072029c00d060200148f281b9052e005435084852bfa02ca01dc3b5001a00ec00280372372) (ReplayFast.packedGroup 4 0x144cb80330002001400a835d0302009400d807f0406018c03d8001001e0014ba3801700f90096000800503ce265c0084019800200140248084802f008caf18034802b003c000801303ce0cb403e832f062e008c01a8011099601e2009c00f0101002e040872f0086010401e86ab04e1002624281a70116004a000c0090002001c002802480130004005800900020f0c002800b23f200540078089090a020403e80170032009cb0288ef00ed009e000800f00fa006400a808d057601c401f95fd005e550403040198002003c00a805f00625a74afe930f00b60c140389541008d005e252800b800a0f0c0008485001e00540438023002e4c3cafe809300ce0c04013865f0032002c03580c902be2372005c001001e0054011806f2bf90006000800b05b2048c03a800a805f0114b4e804c80130024017408b8012022a049c0090585023e00480ce811b00241ac40898012062a041c0091e310206004812080fb002420e407780123462039c009139501c600485b4804b0024012406f80123f4a035c0090735019e00483988073002401c406580124722030c0092415017e00489fc80b700245e040598012286202bc0091869014e0048c4a80a3002463c404f80123102026c00918fd011e0048bb0808b002462b404380123122020c00918d5)) (q (ReplayFast.packedGroup 3 0x4b2c1a380bf0ba2001c006811d01ee041c00580110996007c0164011801e023c0148cd1092900260008013001e001416a974700fa4f3c18b83012a921c4c388800300aa0624965800900da012c04f801100a200ec01b804d00a6013c05c968b025a0174419883904061f2c43182ef05e609a42c6865109990046000800f000a5524388800900da0b54ba3807d279e0c5c38981af090a001c0e6828b052e06f470e8099023a01740318107040601a42938cf3082a004497e95e3106e015c7f780208023003c014802b003a205c97840098002079c00282d503120042002c00f000a006400a80830012008a00ac00f0002) (q (ReplayFast.packedGroup 2 0x14404f8013001e000496582d50312013402d856f090a08cc00680728007001404f80010012001416a93cf062e5524389870f2e8e06bc0c480030016001c01c883d013204748fc805d020e04040818065221240942028f9909421392005c0010026003c004800505aa5d1c03e808f279e0c5caa4872b035e) (ReplayFast.packedGroup 1 0xf0002000c04880588007021c000c00f0002001416a81892e8e01f404780090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33590 : (runProg 6 (evenMask 217) (s33590,get4 s33590 0) p33590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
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
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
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
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h24 h42 h74 h82 h88 h90 h100 h102 h104
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s33590 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3668,(R (R Z7499 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R Z1021 u88 88),(R Z4772 u72 72),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u102 Z1969 102),(R (R Z5288 u103 103) u112 112),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2940 113),(R (R Z6358 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3866,Z7642,(R u1 Z211 1)⟩,⟨Z1280,(R Z4916 u12 12),Z1280,Z1280⟩,⟨Z2240,(R Z5436 u42 42),Z2240,Z2240⟩,⟨Z3096,Z6563,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z539 79),Z4168,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1500,(R (R (R Z5032 u12 12) u103 103) u112 112),Z1500,Z1500⟩,⟨(R u49 Z2509 49),(R Z5730 u103 103),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3234 63),Z6846,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4524 u103 103),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5141 u42 42),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u100 Z2687 100),Z5999,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3417,(R (R (R Z7083 u24 24) u74 74) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3730,(R (R Z7518 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z1064,(R Z4798 u72 72),Z1064,Z1064⟩,⟨Z2110,(R Z5308 u112 112),Z2110,Z2110⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R Z6387 u24 24) u88 88),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z3976 u12 12) u72 72),Z7695,(R Z270 u38 38)⟩,⟨Z1366,(R Z4935 u12 12),Z1366,Z1366⟩,⟨(R u100 Z2283 100),(R (R Z5491 u42 42) u120 120),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3121,Z6623,Z3121,Z3121⟩⟩,⟨⟨(R Z614 u74 74),(R Z4237 u112 112),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u90 Z1532 90),(R Z5050 u12 12),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2534 113),(R Z5750 u120 120),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3257 127),Z6927,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4652 u42 42),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1817 u103 103),Z5185,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2745 113),Z6064,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3506,(R Z7123 u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R (R Z7538 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R u82 Z1108 82),(R (R Z4851 u72 72) u103 103),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2168,Z5351,Z2168,Z2168⟩,⟨(R u90 Z3009 90),Z6444,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4040 u72 72) u120 120),Z7732,(R u15 Z309 15)⟩,⟨(R u90 Z1421 90),(R Z4955 u12 12),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2347,(R Z5604 u112 112),Z2347,Z2347⟩,⟨(R u127 Z3166 127),Z6706,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4272,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5069 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2575 113),(R (R Z5844 u42 42) u120 120),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3291 127),Z6967,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z4713 u112 112),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z5207,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z2797,(R Z6132 u74 74),Z2797,Z2797⟩,⟨Z3561,(R (R Z7311 u24 24) u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3828,(R (R Z7564 u24 24) u88 88),(R Z164 u36 36)⟩,⟨(R Z1179 u88 88),(R (R Z4894 u72 72) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2198,(R (R Z5400 u42 42) u120 120),Z2198,Z2198⟩,⟨(R u127 Z3056 127),Z6512,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4096 u12 12) u42 42),Z7792,(R u1 Z415 1)⟩,⟨Z1438,(R Z4990 u12 12),Z1438,Z1438⟩,⟨Z2393,Z5661,Z2393,Z2393⟩,⟨Z3212,(R (R Z6793 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨Z711,(R Z4344 u42 42),Z711,Z711⟩,⟨Z1655,(R Z5098 u112 112),Z1655,Z1655⟩,⟨(R u113 Z2636 113),(R (R Z5870 u112 112) u120 120),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3355,Z6998,Z3355,Z3355⟩⟩,⟨⟨(R Z966 u81 81),(R (R (R Z4747 u12 12) u72 72) u112 112),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5247,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2880 u40 40),Z6256,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3620,(R (R Z7406 u24 24) u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3688,(R (R Z7503 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z1027,(R (R Z4781 u72 72) u120 120),Z1027,Z1027⟩,⟨Z1990,(R (R Z5294 u42 42) u112 112),Z1990,Z1990⟩,⟨(R u113 Z2952 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3875,Z7651,(R u65 Z225 65)⟩,⟨(R u90 Z1318 90),(R Z4920 u12 12),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5456 u103 103),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3106,Z6580,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z550 79),Z4184,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1508,(R (R Z5036 u12 12) u42 42),Z1508,Z1508⟩,⟨(R u49 Z2514 49),(R (R Z5734 u42 42) u112 112),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3241 63),Z6879,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4540 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5145 u120 120),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R Z2695 u120 120),Z6018,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3455,(R (R (R Z7087 u24 24) u74 74) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,(R (R Z7522 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R Z1071 u81 81),(R (R Z4810 u72 72) u120 120),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2119,Z5312,Z2119,Z2119⟩,⟨Z2994,(R (R Z6392 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨Z281,(R Z3988 u72 72),Z7707,Z281⟩,⟨Z1388,(R Z4940 u12 12),Z1388,Z1388⟩,⟨Z2295,(R Z5500 u120 120),Z2295,Z2295⟩,⟨(R u63 Z3127 63),Z6672,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z618,(R Z4243 u120 120),Z618,Z618⟩,⟨Z1536,(R (R Z5054 u12 12) u120 120),Z1536,Z1536⟩,⟨Z2541,(R (R (R Z5819 u42 42) u103 103) u112 112),Z2541,Z2541⟩,⟨(R u127 Z3263 127),(R (R Z6948 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4660 u42 42) u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1848 100),(R Z5191 u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2757,Z6084,Z2757,Z2757⟩,⟨Z3525,(R Z7133 u74 74),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R (R Z7545 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u82 Z1120 82),(R (R Z4855 u72 72) u112 112),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2176,Z5361,Z2176,Z2176⟩,⟨Z3018,Z6456,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z340 79),(R Z4053 u12 12),Z7746,(R u79 Z340 79)⟩,⟨Z1425,(R (R Z4962 u12 12) u112 112),Z1425,Z1425⟩,⟨Z2358,(R (R Z5634 u42 42) u112 112),Z2358,Z2358⟩,⟨Z3186,Z6718,Z3186,Z3186⟩⟩,⟨⟨Z669,Z4295,Z669,Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5075,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2597 49),(R (R Z5848 u42 42) u112 112),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3317,Z6980,Z3317,Z3317⟩⟩,⟨⟨Z939,(R Z4728 u120 120),Z939,Z939⟩,⟨(R u100 Z1868 100),(R Z5215 u42 42),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2806,(R Z6147 u74 74),Z2806,Z2806⟩,⟨Z3587,(R (R Z7319 u24 24) u88 88),Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z175,Z3832,Z7583,Z175⟩,⟨Z1248,(R (R Z4900 u72 72) u112 112),Z1248,Z1248⟩,⟨Z2205,(R Z5405 u120 120),Z2205,Z2205⟩,⟨(R u127 Z3063 127),Z6522,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4109 u12 12) u120 120),Z7817,(R u65 Z452 65)⟩,⟨Z1447,(R Z5000 u12 12),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5691 u42 42),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3218,(R (R Z6798 u24 24) u88 88),Z3218,Z3218⟩⟩,⟨⟨(R Z719 u74 74),(R Z4444 u42 42),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5115,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2654,Z5956,Z2654,Z2654⟩,⟨Z3373,Z7027,Z3373,Z3373⟩⟩,⟨⟨Z978,(R Z4751 u72 72),Z978,Z978⟩,⟨(R u102 Z1955 102),(R Z5255 u120 120),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6280,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3637,(R (R Z7410 u24 24) u88 88),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3704,(R (R Z7508 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z1048,(R Z4786 u72 72),Z1048,Z1048⟩,⟨(R Z2002 u40 40),(R Z5299 u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2958 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3881,Z7685,(R u65 Z237 65)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z4925 u12 12),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),Z5463,(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨Z3112,Z6590,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z557 79),Z4192,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1515,(R (R Z5040 u12 12) u42 42),Z1515,Z1515⟩,⟨(R u49 Z2524 49),(R Z5740 u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3249 127),Z6883,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4548,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1785,(R (R Z5168 u103 103) u112 112),Z1785,Z1785⟩,⟨(R u49 Z2707 49),Z6028,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3462,(R (R (R Z7093 u24 24) u74 74) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R (R Z7527 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z1076,(R Z4832 u72 72),Z1076,Z1076⟩,⟨Z2130,Z5325,Z2130,Z2130⟩,⟨(R u90 Z3001 90),(R (R Z6399 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4005 u72 72),Z7724,(R u102 Z291 102)⟩,⟨Z1393,(R Z4946 u12 12),Z1393,Z1393⟩,⟨Z2319,(R Z5506 u120 120),Z2319,Z2319⟩,⟨(R u127 Z3151 127),Z6679,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4248,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1540,Z5058,Z1540,Z1540⟩,⟨(R u49 Z2546 49),(R (R Z5824 u103 103) u112 112),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3267 63),(R (R Z6953 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z810 u72 72) u112 112),Z4676,(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R u100 Z1853 100),Z5196,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2768,Z6100,Z2768,Z2768⟩,⟨Z3536,(R Z7163 u74 74),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,(R (R Z7556 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1141,(R (R (R Z4876 u42 42) u72 72) u103 103),Z1141,Z1141⟩,⟨(R Z2186 u74 74),Z5368,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u63 Z3030 63),Z6476,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4059 u12 12),Z7764,(R Z374 u24 24)⟩,⟨Z1430,(R Z4979 u12 12),Z1430,Z1430⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5639 u112 112),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3197,Z6730,Z3197,Z3197⟩⟩,⟨⟨Z689,(R Z4303 u120 120),Z689,Z689⟩,⟨Z1606,Z5082,Z1606,Z1606⟩,⟨(R u113 Z2621 113),(R Z5852 u42 42),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3324,Z6987,Z3324,Z3324⟩⟩,⟨⟨Z950,(R (R Z4735 u12 12) u72 72),Z950,Z950⟩,⟨(R Z1892 u38 38),Z5221,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2815 63),(R Z6158 u74 74),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3596,Z7348,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3847,Z7595,(R u100 Z182 100)⟩,⟨(R Z1260 u26 26),(R Z4905 u12 12),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2214,(R Z5409 u120 120),Z2214,Z2214⟩,⟨Z3080,Z6536,Z3080,Z3080⟩⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),(R Z4120 u12 12),Z7846,(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨Z1470,(R Z5006 u12 12),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5704 u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3223,(R (R Z6804 u24 24) u88 88),Z3223,Z3223⟩⟩,⟨⟨(R Z723 u74 74),Z4472,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5125,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2668 u36 36),(R (R Z5974 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3380,Z7036,Z3380,Z3380⟩⟩,⟨⟨(R u82 Z998 82),(R Z4757 u72 72),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5261 u42 42),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u49 Z2917 49),Z6326,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3644,Z7480,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3725,(R (R Z7512 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z1057,(R (R Z4792 u42 42) u72 72),Z1057,Z1057⟩,⟨(R Z2104 u42 42),(R Z5303 u112 112),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2976,(R (R Z6382 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨Z247,Z3886,Z7691,Z247⟩,⟨(R u90 (R Z1337 u74 74) 90),(R Z4931 u12 12),(R u90 (R Z1337 u74 74) 90),(R u90 (R Z1337 u74 74) 90)⟩,⟨(R u100 Z2276 100),(R Z5487 u103 103),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3117,Z6611,Z3117,Z3117⟩⟩,⟨⟨Z609,(R Z4224 u103 103),Z609,Z609⟩,⟨Z1528,(R Z5046 u12 12),Z1528,Z1528⟩,⟨(R u113 Z2528 113),Z5746,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3253 127),(R Z6896 u74 74),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4636 u103 103) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1789 u36 36),(R (R Z5175 u42 42) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2732 113),(R (R Z6047 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3498,(R Z7103 u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3761,(R (R Z7531 u24 24) u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1096,(R (R Z4842 u42 42) u72 72),Z1096,Z1096⟩,⟨Z2135,(R Z5345 u42 42),Z2135,Z2135⟩,⟨Z3005,Z6416,Z3005,Z3005⟩⟩,⟨⟨Z300,(R (R Z4024 u42 42) u72 72),Z7728,Z300⟩,⟨Z1403,(R Z4950 u12 12),Z1403,Z1403⟩,⟨Z2342,Z5596,Z2342,Z2342⟩,⟨(R u127 Z3162 127),Z6691,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4264,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1544 90),(R Z5065 u103 103),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2569 113),(R Z5838 u42 42),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3271 63),(R (R Z6957 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u90 (R u82 Z901 82) 90),(R Z4696 u112 112),(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5203,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u102 Z2787 102),(R (R (R Z6116 u24 24) u74 74) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3555,(R (R Z7307 u24 24) u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z141,Z3816,(R (R Z7560 u24 24) u88 88),Z141⟩,⟨(R Z1154 u24 24),(R (R (R Z4886 u42 42) u72 72) u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2191,(R (R Z5390 u42 42) u103 103),Z2191,Z2191⟩,⟨(R u127 Z3045 127),Z6495,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4076 u12 12),Z7771,(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1434 90),(R Z4985 u12 12),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u102 Z2382 102),(R Z5656 u42 42),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3201,(R Z6746 u74 74),Z3201,Z3201⟩⟩,⟨⟨Z695,Z4311,Z695,Z695⟩,⟨(R Z1630 u24 24),Z5086,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2632 113),(R Z5864 u112 112),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3328,Z6992,Z3328,Z3328⟩⟩,⟨⟨Z961,(R (R Z4740 u12 12) u72 72),Z961,Z961⟩,⟨(R u102 Z1905 102),(R Z5240 u42 42),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2847 127),(R (R Z6238 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3616,(R (R Z7399 u24 24) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z194,Z3860,Z7633,Z194⟩,⟨(R u90 Z1267 90),(R Z4910 u12 12),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2230,(R Z5414 u112 112),Z2230,Z2230⟩,⟨Z3091,Z6552,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z524 15),Z4144,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1495,(R Z5010 u12 12),Z1495,Z1495⟩,⟨(R Z2476 u40 40),(R Z5726 u103 103),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3227,Z6829,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z735 15),(R Z4500 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1712,(R Z5135 u120 120),Z1712,Z1712⟩,⟨(R Z2673 u36 36),Z5988,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3399,(R Z7069 u74 74),Z3399,Z3399⟩⟩,⟨⟨Z1006,(R (R Z4765 u72 72) u120 120),Z1006,Z1006⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5265 u120 120),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u49 Z2927 49),(R (R Z6350 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3661,(R (R Z7495 u24 24) u88 88),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,(R (R Z7500 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z1023,(R Z4773 u72 72),Z1023,Z1023⟩,⟨(R u102 Z1970 102),(R Z5290 u103 103),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2943 113),(R (R Z6360 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3868,Z7646,(R u1 Z212 1)⟩,⟨(R Z1287 u81 81),(R (R Z4917 u12 12) u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2241,(R Z5446 u103 103),Z2241,Z2241⟩,⟨Z3099,Z6564,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z543 79),Z4172,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1502,(R (R (R Z5033 u12 12) u103 103) u120 120),Z1502,Z1502⟩,⟨(R u49 Z2510 49),(R Z5731 u103 103),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3235 63),Z6847,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4528 u42 42),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5142,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2688,Z6008,Z2688,Z2688⟩,⟨Z3418,(R (R (R Z7084 u24 24) u74 74) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3732,(R (R Z7519 u24 24) u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨Z1065,(R Z4802 u72 72),Z1065,Z1065⟩,⟨Z2112,(R Z5309 u112 112),Z2112,Z2112⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z6388 u24 24) u88 88),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R Z271 u38 38),(R Z3980 u72 72),Z7697,(R Z271 u38 38)⟩,⟨Z1369,(R Z4936 u12 12),Z1369,Z1369⟩,⟨Z2284,(R Z5492 u42 42),Z2284,Z2284⟩,⟨Z3122,Z6656,Z3122,Z3122⟩⟩,⟨⟨(R Z615 u74 74),(R Z4239 u112 112),(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R u90 Z1533 90),(R (R (R Z5051 u12 12) u112 112) u120 120),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2535 113),(R Z5751 u120 120),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3258 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4656 u42 42),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5187 u112 112) u120 120),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2750,Z6068,Z2750,Z2750⟩,⟨Z3517,(R Z7124 u74 74),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3769,(R (R Z7541 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R u82 Z1109 82),(R (R Z4852 u42 42) u72 72),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2170,Z5357,Z2170,Z2170⟩,⟨(R u90 Z3010 90),Z6448,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4044 u72 72),Z7736,(R u15 Z314 15)⟩,⟨(R u90 Z1422 90),(R (R Z4958 u12 12) u103 103),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2348,(R Z5605 u120 120),Z2348,Z2348⟩,⟨Z3175,Z6712,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z658 79),(R Z4284 u103 103),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5070 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z5845 u42 42),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3294 127),Z6969,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u82 (R Z913 u81 81) 82),(R Z4716 u112 112),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5209,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u102 Z2798 102),(R Z6135 u74 74),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3572,(R (R Z7315 u24 24) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3829,(R (R Z7565 u24 24) u88 88),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1180 u88 88),(R Z4897 u72 72),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2199,(R Z5401 u42 42),Z2199,Z2199⟩,⟨(R u127 Z3057 127),Z6515,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4100 u12 12),Z7796,(R u1 Z426 1)⟩,⟨Z1439,(R Z4991 u12 12),Z1439,Z1439⟩,⟨(R u102 Z2394 102),Z5662,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3214,(R (R Z6794 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨Z712,(R Z4356 u112 112),Z712,Z712⟩,⟨(R Z1656 u88 88),(R Z5099 u120 120),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2645,(R Z5871 u112 112),Z2645,Z2645⟩,⟨Z3357,Z6999,Z3357,Z3357⟩⟩,⟨⟨(R Z967 u81 81),(R (R (R Z4748 u12 12) u72 72) u120 120),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5251 u42 42),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R Z2881 u24 24),Z6260,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3632,(R (R Z7407 u24 24) u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3697,(R (R Z7504 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z1037,(R Z4782 u72 72),Z1037,Z1037⟩,⟨(R Z1998 u40 40),(R (R Z5295 u42 42) u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2953 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3878,Z7656,(R u65 Z226 65)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z4921 u12 12),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),(R Z5457 u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨Z3108,Z6584,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z551 79),Z4188,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1509,(R (R Z5037 u12 12) u42 42),Z1509,Z1509⟩,⟨(R u49 Z2515 49),(R (R Z5735 u42 42) u120 120),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3244 63),Z6880,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4541 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1765,Z5146,Z1765,Z1765⟩,⟨Z2700,Z6019,Z2700,Z2700⟩,⟨Z3456,(R (R (R Z7090 u24 24) u74 74) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3742,(R (R Z7523 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R Z1072 u81 81),(R Z4811 u72 72),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2121,(R Z5319 u103 103),Z2121,Z2121⟩,⟨(R u90 Z2995 90),(R (R Z6394 u24 24) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u102 Z282 102),(R Z3992 u72 72),Z7711,(R u102 Z282 102)⟩,⟨Z1389,(R Z4941 u12 12),Z1389,Z1389⟩,⟨Z2300,(R (R Z5503 u112 112) u120 120),Z2300,Z2300⟩,⟨(R u63 Z3128 63),Z6675,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4244 u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u90 Z1537 90),(R (R Z5055 u12 12) u120 120),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u49 Z2542 49),(R (R (R Z5820 u42 42) u103 103) u120 120),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3264,(R (R Z6949 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z4664 u42 42) u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5192,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2762,Z6087,Z2762,Z2762⟩,⟨Z3527,(R Z7135 u74 74),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3793,(R (R Z7552 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R u82 Z1121 82),(R (R Z4856 u72 72) u120 120),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2179,Z5362,Z2179,Z2179⟩,⟨(R u63 Z3023 63),Z6460,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4055 u12 12),Z7759,(R u79 Z343 79)⟩,⟨Z1426,(R (R Z4963 u12 12) u120 120),Z1426,Z1426⟩,⟨Z2364,(R (R Z5635 u42 42) u120 120),Z2364,Z2364⟩,⟨Z3194,Z6720,Z3194,Z3194⟩⟩,⟨⟨Z671,Z4296,Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5077,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),(R (R Z5849 u42 42) u112 112),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3318,Z6982,Z3318,Z3318⟩⟩,⟨⟨Z941,Z4732,Z941,Z941⟩,⟨Z1871,Z5217,Z1871,Z1871⟩,⟨(R u63 Z2808 63),(R Z6151 u74 74),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3589,Z7333,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3842,Z7586,(R u100 Z176 100)⟩,⟨Z1254,(R (R Z4902 u72 72) u120 120),Z1254,Z1254⟩,⟨Z2209,Z5406,Z2209,Z2209⟩,⟨Z3068,Z6528,Z3068,Z3068⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4111 u12 12) u120 120),Z7834,(R Z455 u74 74)⟩,⟨Z1452,(R Z5001 u12 12),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5692 u42 42),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3220,(R (R Z6801 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R Z720 u74 74),(R Z4456 u112 112),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5116,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2658,(R Z5959 u74 74),Z2658,Z2658⟩,⟨Z3375,Z7031,Z3375,Z3375⟩⟩,⟨⟨Z979,(R Z4752 u72 72),Z979,Z979⟩,⟨(R u102 Z1957 102),Z5256,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6292,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3639,Z7430,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,(R (R Z7509 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z1051,(R Z4787 u72 72),Z1051,Z1051⟩,⟨Z2003,(R Z5300 u120 120),Z2003,Z2003⟩,⟨Z2961,(R (R Z6378 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z238 65),Z3883,Z7687,(R u65 Z238 65)⟩,⟨(R u90 Z1327 90),(R Z4926 u12 12),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u100 Z2270 100),(R (R Z5481 u42 42) u103 103),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3113,Z6591,Z3113,Z3113⟩⟩,⟨⟨Z599,Z4209,Z599,Z599⟩,⟨Z1516,(R (R Z5041 u12 12) u42 42),Z1516,Z1516⟩,⟨(R u113 Z2525 113),(R Z5743 u112 112),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3250 127),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4552,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1786 u36 36),(R Z5172 u42 42),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2719 49),Z6040,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3464,(R (R (R Z7094 u24 24) u74 74) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R (R Z7528 u24 24) u88 88),(R u65 Z62 65)⟩,⟨Z1084,(R Z4836 u72 72),Z1084,Z1084⟩,⟨Z2131,Z5326,Z2131,Z2131⟩,⟨Z3002,(R (R Z6400 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u102 Z292 102),(R Z4007 u72 72),Z7725,(R u102 Z292 102)⟩,⟨Z1394,(R Z4947 u12 12),Z1394,Z1394⟩,⟨Z2327,(R Z5507 u120 120),Z2327,Z2327⟩,⟨(R u127 Z3152 127),Z6683,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4249,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1541,Z5060,Z1541,Z1541⟩,⟨(R u49 Z2547 49),(R (R Z5828 u103 103) u112 112),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3268 63),(R (R Z6954 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4680 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1854 100),Z5197,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2774 u38 38),(R Z6108 u74 74),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3542,(R Z7164 u74 74),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R (R Z7557 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R Z1150 u24 24),(R (R (R Z4879 u72 72) u103 103) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2187 u74 74),(R Z5369 u112 112),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u63 Z3031 63),Z6482,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4060 u12 12),Z7766,(R (R Z376 u24 24) u40 40)⟩,⟨(R u90 Z1431 90),(R Z4980 u12 12),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u102 Z2379 102),(R Z5648 u112 112),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3198,(R (R (R Z6734 u24 24) u74 74) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z690,(R Z4304 u120 120),Z690,Z690⟩,⟨Z1618,Z5083,Z1618,Z1618⟩,⟨(R u113 Z2622 113),Z5856,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3325,Z6989,Z3325,Z3325⟩⟩,⟨⟨Z951,(R (R Z4736 u12 12) u72 72),Z951,Z951⟩,⟨(R Z1893 u38 38),Z5235,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2821 63),(R Z6159 u74 74),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3613,Z7351,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3848,Z7624,(R u100 Z183 100)⟩,⟨(R u90 Z1262 90),(R Z4906 u12 12),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2217,Z5411,Z2217,Z2217⟩,⟨Z3085,Z6539,Z3085,Z3085⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4121,Z7847,(R (R Z484 u26 26) u42 42)⟩,⟨Z1471,(R Z5007 u12 12),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5706 u120 120),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3224,(R (R Z6805 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z728 15),(R Z4484 u103 103),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5127,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2670 u36 36),(R (R Z5976 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3392,(R (R (R Z7054 u24 24) u74 74) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u82 Z999 82),(R (R Z4761 u42 42) u72 72),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5262,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u49 Z2920 49),Z6338,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3645,(R (R Z7489 u24 24) u88 88),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3726,(R (R Z7513 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z1058,(R (R Z4795 u72 72) u112 112),Z1058,Z1058⟩,⟨(R Z2105 u42 42),Z5305,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2986 u42 42),(R (R Z6383 u24 24) u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z249,(R Z3898 u12 12),Z7692,Z249⟩,⟨Z1341,(R Z4932 u12 12),Z1341,Z1341⟩,⟨(R u100 Z2277 100),(R Z5488 u42 42),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3118,Z6612,Z3118,Z3118⟩⟩,⟨⟨Z611,(R Z4225 u42 42),Z611,Z611⟩,⟨Z1529,(R (R Z5047 u12 12) u112 112),Z1529,Z1529⟩,⟨(R u113 Z2530 113),(R (R Z5747 u112 112) u120 120),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3254 127),(R Z6897 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4640 u103 103) u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1799 100),(R Z5176 u42 42),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2733 113),(R (R Z6048 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3500,(R Z7116 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3762,(R (R Z7534 u24 24) u88 88),Z88⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z4846 u72 72) u120 120),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2163,(R Z5348 u112 112),Z2163,Z2163⟩,⟨(R u90 Z3006 90),Z6428,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4028 u72 72),Z7729,(R u15 Z302 15)⟩,⟨Z1412,(R Z4951 u12 12),Z1412,Z1412⟩,⟨Z2343,Z5597,Z2343,Z2343⟩,⟨(R u127 Z3163 127),Z6695,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4265,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1545 90),(R Z5066 u42 42),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z5840 u42 42) u120 120),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u63 Z3272 63),(R (R Z6958 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u90 (R u82 Z904 82) 90),(R Z4700 u120 120),(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨(R u100 Z1858 100),(R Z5204 u112 112),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2788,(R Z6120 u74 74),Z2788,Z2788⟩,⟨Z3557,(R (R Z7308 u24 24) u88 88),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z147,Z3817,(R (R Z7561 u24 24) u88 88),Z147⟩,⟨Z1168,(R (R Z4887 u42 42) u72 72),Z1168,Z1168⟩,⟨Z2192,(R (R Z5393 u103 103) u112 112),Z2192,Z2192⟩,⟨(R u127 Z3049 127),Z6496,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z406,(R Z4077 u12 12),Z7787,Z406⟩,⟨(R u90 Z1435 90),(R (R Z4987 u12 12) u112 112),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u102 Z2383 102),Z5658,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3208,(R (R Z6765 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z705,Z4312,Z705,Z705⟩,⟨(R Z1631 u24 24),Z5087,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2633 113),(R Z5867 u120 120),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3351,Z6993,Z3351,Z3351⟩⟩,⟨⟨Z962,(R (R (R Z4744 u12 12) u42 42) u72 72),Z962,Z962⟩,⟨(R u102 Z1906 102),(R Z5243 u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2850 127),(R (R Z6240 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3617,(R (R Z7400 u24 24) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3861,Z7638,(R u1 Z200 1)⟩,⟨(R u90 Z1268 90),(R (R Z4913 u12 12) u103 103),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2236,(R Z5415 u120 120),Z2236,Z2236⟩,⟨Z3092,Z6555,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z525 15),Z4148,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1496,(R Z5011 u12 12),Z1496,Z1496⟩,⟨Z2477,(R Z5727 u103 103),Z2477,Z2477⟩,⟨Z3228,Z6835,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z738 15),(R Z4504 u120 120),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5136,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u100 Z2681 100),Z5991,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3412,(R Z7072 u74 74),Z3412,Z3412⟩⟩,⟨⟨(R u82 Z1010 82),(R Z4767 u72 72),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5266,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u49 Z2929 49),(R (R Z6352 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3663,(R (R Z7496 u24 24) u88 88),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3684,(R (R Z7501 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z1025,(R (R Z4777 u42 42) u72 72),Z1025,Z1025⟩,⟨(R u102 Z1975 102),(R Z5291 u103 103),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2946 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3873,Z7649,(R u1 Z213 1)⟩,⟨(R u90 Z1315 90),(R (R Z4918 u12 12) u120 120),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2242,(R Z5447 u42 42),Z2242,Z2242⟩,⟨Z3100,Z6568,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z544 79),(R Z4176 u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1503,(R (R Z5034 u12 12) u103 103),Z1503,Z1503⟩,⟨(R u49 Z2511 49),(R Z5732 u42 42),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3238 63),Z6862,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4532,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 (R u100 Z1749 100) 102),Z5143,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R u100 Z2689 100),Z6012,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3420,(R (R (R Z7085 u24 24) u74 74) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R (R Z7520 u24 24) u88 88),Z35⟩,⟨Z1069,(R (R Z4806 u42 42) u72 72),Z1069,Z1069⟩,⟨Z2113,(R Z5310 u120 120),Z2113,Z2113⟩,⟨(R (R Z2991 u26 26) u42 42),(R (R Z6390 u24 24) u88 88),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R Z272 u38 38),(R Z3984 u72 72),Z7700,(R Z272 u38 38)⟩,⟨Z1375,(R Z4937 u12 12),Z1375,Z1375⟩,⟨(R u100 Z2288 100),(R Z5493 u42 42),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3123,Z6660,Z3123,Z3123⟩⟩,⟨⟨Z616,(R Z4240 u112 112),Z616,Z616⟩,⟨Z1534,(R (R Z5052 u12 12) u112 112),Z1534,Z1534⟩,⟨(R u113 Z2537 113),Z5752,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3259 127),(R (R Z6946 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4657 u42 42) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1846 100),(R Z5188 u112 112),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2753,Z6071,Z2753,Z2753⟩,⟨Z3521,(R Z7126 u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3771,(R (R Z7542 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z1110,(R Z4853 u72 72),Z1110,Z1110⟩,⟨Z2173,(R Z5359 u112 112),Z2173,Z2173⟩,⟨(R u90 Z3011 90),Z6452,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4048 u72 72),Z7739,(R u15 Z317 15)⟩,⟨(R u90 Z1423 90),(R (R Z4959 u12 12) u42 42),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2351,(R (R Z5628 u103 103) u112 112),Z2351,Z2351⟩,⟨Z3177,(R Z6713 u74 74),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z659 79),(R Z4288 u42 42),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5071,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z5846 u42 42),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 Z3297 127),Z6972,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z917,(R Z4720 u112 112),Z917,Z917⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5210,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u102 Z2799 102),(R Z6136 u74 74),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3575,(R (R Z7317 u24 24) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3830,(R (R Z7566 u24 24) u88 88),(R (R Z166 u12 12) u36 36)⟩,⟨Z1181,(R (R (R Z4898 u72 72) u112 112) u120 120),Z1181,Z1181⟩,⟨Z2203,(R Z5402 u42 42),Z2203,Z2203⟩,⟨(R u127 Z3061 127),Z6516,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4104 u12 12),Z7809,(R u65 Z447 65)⟩,⟨Z1440,(R (R Z4995 u12 12) u42 42),Z1440,Z1440⟩,⟨(R Z2397 u112 112),(R (R Z5689 u42 42) u112 112),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3216,(R (R Z6795 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨Z713,Z4364,Z713,Z713⟩,⟨(R Z1657 u88 88),Z5100,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2647,(R Z5872 u120 120),Z2647,Z2647⟩,⟨Z3359,Z7004,Z3359,Z3359⟩⟩,⟨⟨(R Z969 u81 81),(R (R Z4749 u12 12) u72 72),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5252,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6272,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3633,(R (R Z7408 u24 24) u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3701,(R (R Z7506 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z1038,(R Z4783 u72 72),Z1038,Z1038⟩,⟨(R Z1999 u40 40),(R Z5296 u42 42),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2955 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3879,Z7658,(R u65 Z227 65)⟩,⟨(R u90 Z1321 90),(R Z4922 u12 12),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),(R Z5460 u112 112),(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨Z3109,Z6587,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z555 79),Z4189,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1510,(R (R (R Z5038 u12 12) u42 42) u112 112),Z1510,Z1510⟩,⟨(R u49 Z2518 49),(R Z5736 u42 42),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3247 63),Z6881,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4543 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1782,Z5147,Z1782,Z1782⟩,⟨(R u49 Z2705 49),Z6023,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3458,(R (R (R Z7091 u24 24) u74 74) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3745,(R (R Z7525 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R Z1074 u81 81),(R Z4827 u72 72),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2122,(R Z5320 u42 42),Z2122,Z2122⟩,⟨Z2997,(R (R Z6396 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u102 Z283 102),(R Z4000 u72 72),Z7718,(R u102 Z283 102)⟩,⟨Z1390,(R (R Z4944 u12 12) u103 103),Z1390,Z1390⟩,⟨Z2312,(R Z5504 u112 112),Z2312,Z2312⟩,⟨(R u63 Z3137 63),Z6676,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4245,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1538 90),(R Z5056 u12 12),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2543 49),(R (R Z5821 u42 42) u103 103),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3265 63),(R (R Z6950 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4668 u42 42),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5193,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2764,Z6088,Z2764,Z2764⟩,⟨Z3531,(R Z7148 u74 74),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,(R (R Z7554 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R Z1126 u88 88),(R Z4857 u72 72),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2183,(R Z5365 u103 103),Z2183,Z2183⟩,⟨(R u63 Z3024 63),Z6472,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z354,(R Z4056 u12 12),Z7760,Z354⟩,⟨Z1427,(R Z4964 u12 12),Z1427,Z1427⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5636 u42 42),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3195,Z6721,Z3195,Z3195⟩⟩,⟨⟨Z678,(R Z4300 u112 112),Z678,Z678⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5080 u103 103),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2606 49),(R (R Z5850 u42 42) u120 120),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3319,Z6983,Z3319,Z3319⟩⟩,⟨⟨Z948,(R (R Z4733 u12 12) u72 72),Z948,Z948⟩,⟨Z1885,(R Z5218 u112 112),Z1885,Z1885⟩,⟨(R u63 Z2811 63),(R Z6152 u74 74),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3591,Z7341,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3843,Z7589,(R u100 Z177 100)⟩,⟨(R Z1256 u26 26),(R Z4903 u72 72),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2210,Z5407,Z2210,Z2210⟩,⟨Z3071,Z6532,Z3071,Z3071⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R (R Z4112 u12 12) u120 120),Z7835,(R (R Z481 u12 12) u42 42)⟩,⟨Z1467,(R (R Z5004 u12 12) u103 103),Z1467,Z1467⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5697,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3221,(R (R Z6802 u24 24) u88 88),Z3221,Z3221⟩⟩,⟨⟨Z721,(R Z4460 u120 120),Z721,Z721⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5120 u42 42),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2660,(R Z5960 u74 74),Z2660,Z2660⟩,⟨Z3376,Z7032,Z3376,Z3376⟩⟩,⟨⟨Z980,(R Z4753 u72 72),Z980,Z980⟩,⟨(R u102 Z1958 102),Z5257,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2912,(R (R Z6294 u24 24) u88 88),Z2912,Z2912⟩,⟨Z3641,Z7439,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R (R Z7510 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z1052,(R Z4788 u72 72),Z1052,Z1052⟩,⟨Z2083,Z5301,Z2083,Z2083⟩,⟨Z2965,(R (R Z6380 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z239 65),Z3884,Z7688,(R u65 Z239 65)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R Z4929 u12 12) u103 103),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2271,(R (R Z5484 u103 103) u112 112),Z2271,Z2271⟩,⟨Z3114,Z6595,Z3114,Z3114⟩⟩,⟨⟨Z600,Z4211,Z600,Z600⟩,⟨Z1520,(R (R Z5044 u12 12) u120 120),Z1520,Z1520⟩,⟨(R u113 Z2526 113),(R Z5744 u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3251 127),(R Z6888 u74 74),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4624 u42 42) u103 103),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1787 u36 36),(R Z5173 u42 42),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2727 113),(R (R Z6045 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3465,(R Z7097 u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3759,(R (R Z7529 u24 24) u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1085,(R Z4837 u72 72),Z1085,Z1085⟩,⟨Z2133,Z5340,Z2133,Z2133⟩,⟨Z3003,Z6404,Z3003,Z3003⟩⟩,⟨⟨(R u102 Z293 102),(R Z4008 u72 72),Z7726,(R u102 Z293 102)⟩,⟨Z1399,(R (R Z4948 u12 12) u112 112),Z1399,Z1399⟩,⟨Z2328,Z5508,Z2328,Z2328⟩,⟨(R u127 Z3153 127),Z6684,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4251,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1542,Z5061,Z1542,Z1542⟩,⟨(R u49 Z2549 49),(R (R (R Z5832 u103 103) u112 112) u120 120),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3269 63),(R (R Z6955 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4688,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5200 u103 103),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R Z2776 u38 38),(R Z6110 u74 74),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3543,(R Z7166 u74 74),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R (R Z7558 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R Z1151 u24 24),(R (R Z4883 u42 42) u72 72),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2188 u74 74),(R Z5370 u120 120),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u63 Z3036 63),Z6487,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4064 u12 12),Z7767,(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 Z1432 90),(R (R Z4983 u12 12) u103 103),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2380,Z5652,Z2380,Z2380⟩,⟨Z3199,(R Z6737 u74 74),Z3199,Z3199⟩⟩,⟨⟨Z691,Z4308,Z691,Z691⟩,⟨(R Z1628 u24 24),(R Z5084 u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2623 113),(R Z5858 u112 112),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3326,Z6990,Z3326,Z3326⟩⟩,⟨⟨Z952,(R (R Z4738 u12 12) u72 72),Z952,Z952⟩,⟨(R Z1894 u38 38),Z5236,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2824 63),(R Z6163 u74 74),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3614,Z7395,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3849,Z7625,(R u100 Z187 100)⟩,⟨(R u90 Z1264 90),(R Z4908 u12 12),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2224,(R (R Z5412 u112 112) u120 120),Z2224,Z2224⟩,⟨Z3086,Z6540,Z3086,Z3086⟩⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),Z4123,Z7848,(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨Z1490,(R (R Z5008 u12 12) u112 112),Z1490,Z1490⟩,⟨Z2467,Z5707,Z2467,Z2467⟩,⟨Z3225,Z6816,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z731 15),(R Z4488 u42 42),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5131 u42 42),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2671 u36 36),Z5980,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3395,(R Z7063 u74 74),Z3395,Z3395⟩⟩,⟨⟨(R u82 Z1000 82),(R Z4763 u72 72),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5263,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u49 Z2921 49),Z6344,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3647,(R (R Z7490 u24 24) u88 88),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3727,(R (R Z7514 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z1059,(R (R Z4796 u72 72) u120 120),Z1059,Z1059⟩,⟨(R Z2107 u42 42),Z5306,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2987 u26 26),(R (R Z6384 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z258,(R Z3946 u42 42),Z7693,Z258⟩,⟨Z1343,(R (R Z4933 u12 12) u112 112),Z1343,Z1343⟩,⟨Z2278,(R Z5489 u42 42),Z2278,Z2278⟩,⟨Z3119,Z6615,Z3119,Z3119⟩⟩,⟨⟨(R Z612 u74 74),(R Z4227 u42 42),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1530,(R (R Z5048 u12 12) u120 120),Z1530,Z1530⟩,⟨(R u113 Z2531 113),(R Z5748 u112 112),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3255 127),(R (R Z6918 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z758,(R Z4644 u103 103),Z758,Z758⟩,⟨(R u100 Z1800 100),(R Z5177 u42 42),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2739 113),Z6052,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3501,(R Z7119 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R (R Z7535 u24 24) u88 88),(R u1 Z89 1)⟩,⟨(R Z1100 u24 24),(R Z4847 u72 72),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2165,(R Z5349 u120 120),Z2165,Z2165⟩,⟨(R u90 Z3007 90),Z6432,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4032 u72 72),Z7730,(R u15 Z305 15)⟩,⟨(R (R Z1417 u12 12) u26 26),(R Z4953 u12 12),(R (R Z1417 u12 12) u26 26),(R (R Z1417 u12 12) u26 26)⟩,⟨Z2344,(R Z5600 u103 103),Z2344,Z2344⟩,⟨(R u127 Z3164 127),Z6702,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4267,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1546,Z5067,Z1546,Z1546⟩,⟨(R u113 Z2572 113),(R Z5842 u42 42),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3273 63),Z6960,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u90 (R u82 Z905 82) 90),Z4708,(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨(R u100 Z1859 100),(R Z5205 u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u102 Z2789 102),(R Z6124 u74 74),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3559,(R (R Z7309 u24 24) u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z153,Z3823,(R (R Z7562 u24 24) u88 88),Z153⟩,⟨(R Z1176 u88 88),(R (R Z4888 u42 42) u72 72),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2193,(R Z5397 u42 42),Z2193,Z2193⟩,⟨(R u127 Z3050 127),Z6499,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4080 u12 12),Z7788,(R u1 Z408 1)⟩,⟨(R u90 Z1436 90),(R (R Z4988 u12 12) u120 120),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u102 Z2391 102),(R Z5659 u112 112),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3210,Z6777,Z3210,Z3210⟩⟩,⟨⟨Z706,Z4328,Z706,Z706⟩,⟨(R Z1653 u88 88),(R Z5094 u103 103),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2634 113),Z5868,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3352,Z6996,Z3352,Z3352⟩⟩,⟨⟨(R Z964 u81 81),(R (R Z4745 u12 12) u72 72),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z1907 102),(R Z5244 u120 120),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6244,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3618,(R (R Z7401 u24 24) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3862,Z7639,(R u1 Z201 1)⟩,⟨Z1273,(R (R Z4914 u12 12) u42 42),Z1273,Z1273⟩,⟨Z2237,(R Z5416 u120 120),Z2237,Z2237⟩,⟨Z3093,Z6558,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z530 15),(R Z4160 u103 103),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1497,(R (R (R Z5029 u12 12) u42 42) u103 103),Z1497,Z1497⟩,⟨(R Z2478 u40 40),(R (R Z5728 u103 103) u112 112),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3229,Z6837,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z739 15),(R Z4521 u103 103),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5137,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2682,Z5992,Z2682,Z2682⟩,⟨Z3413,(R Z7074 u74 74),Z3413,Z3413⟩⟩,⟨⟨(R u82 Z1011 82),(R Z4768 u72 72),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u102 Z1967 102),Z5267,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2930 49),(R (R Z6354 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3665,(R (R Z7497 u24 24) u88 88),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3686,(R (R Z7502 u24 24) u88 88),(R u1 Z6 1)⟩,⟨Z1026,(R (R Z4780 u72 72) u112 112),Z1026,Z1026⟩,⟨Z1989,(R Z5293 u42 42),Z1989,Z1989⟩,⟨(R u113 Z2947 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3874,Z7650,(R u65 Z221 65)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z4919 u12 12),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2248,Z5452,Z2248,Z2248⟩,⟨Z3105,Z6571,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z545 79),(R Z4180 u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1504,(R (R Z5035 u12 12) u103 103),Z1504,Z1504⟩,⟨(R u49 Z2513 49),(R Z5733 u42 42),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u63 Z3239 63),Z6874,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4536,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5144 u112 112),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u100 Z2693 100),Z6015,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3452,(R (R (R Z7086 u24 24) u74 74) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R (R Z7521 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R Z1070 u81 81),(R (R Z4809 u72 72) u112 112),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2116,(R Z5311 u120 120),Z2116,Z2116⟩,⟨Z2992,(R (R Z6391 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R Z273 u38 38),(R Z3987 u72 72),Z7704,(R Z273 u38 38)⟩,⟨Z1382,(R Z4939 u12 12),Z1382,Z1382⟩,⟨(R Z2291 u112 112),(R Z5496 u120 120),(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨Z3124,Z6668,Z3124,Z3124⟩⟩,⟨⟨(R Z617 u74 74),(R Z4241 u120 120),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1535,(R (R Z5053 u12 12) u112 112),Z1535,Z1535⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z5818 u42 42) u103 103),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3260 127),(R (R Z6947 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4659 u42 42) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1847 100),(R Z5189 u112 112),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2755,Z6080,Z2755,Z2755⟩,⟨Z3524,(R Z7129 u74 74),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R (R Z7543 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R u82 Z1119 82),(R Z4854 u72 72),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2174,(R Z5360 u120 120),Z2174,Z2174⟩,⟨Z3012,Z6455,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z320 15),(R Z4052 u12 12),Z7743,(R u15 Z320 15)⟩,⟨(R u90 Z1424 90),(R Z4960 u12 12),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2352,(R Z5630 u103 103),Z2352,Z2352⟩,⟨Z3185,(R (R Z6717 u24 24) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z660 79),Z4292,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5072,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,(R (R (R Z5847 u42 42) u112 112) u120 120),Z2594,Z2594⟩,⟨(R (R Z3316 u112 112) u120 120),Z6978,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨Z922,(R Z4724 u120 120),Z922,Z922⟩,⟨(R u100 Z1864 100),Z5211,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2801 u120 120),(R Z6139 u74 74),(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3581,(R (R Z7318 u24 24) u88 88),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3831,Z7578,(R (R Z167 u12 12) u36 36)⟩,⟨Z1235,(R (R Z4899 u72 72) u112 112),Z1235,Z1235⟩,⟨Z2204,(R Z5404 u112 112),Z2204,Z2204⟩,⟨(R u127 Z3062 127),Z6520,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4108 u12 12) u112 112),Z7813,(R u65 Z450 65)⟩,⟨Z1445,(R (R Z4998 u12 12) u112 112),Z1445,Z1445⟩,⟨Z2401,(R (R Z5690 u42 42) u120 120),Z2401,Z2401⟩,⟨Z3217,(R (R Z6796 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨(R Z718 u74 74),Z4428,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1659,Z5101,Z1659,Z1659⟩,⟨Z2652,Z5930,Z2652,Z2652⟩,⟨Z3372,Z7012,Z3372,Z3372⟩⟩,⟨⟨Z970,(R (R Z4750 u12 12) u72 72),Z970,Z970⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5254 u112 112),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6276,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3635,(R (R Z7409 u24 24) u88 88),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3703,(R (R Z7507 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z1046,(R Z4784 u72 72),Z1046,Z1046⟩,⟨(R Z2001 u40 40),(R Z5297 u42 42),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2956 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,Z7674,(R u65 Z232 65)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z4924 u12 12),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5461 u120 120),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3111,Z6588,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z556 79),Z4191,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1514,(R (R (R Z5039 u12 12) u42 42) u120 120),Z1514,Z1514⟩,⟨(R u49 Z2522 49),(R Z5737 u42 42),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3248 127),Z6882,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4544 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1783,(R (R Z5165 u42 42) u103 103),Z1783,Z1783⟩,⟨(R u49 Z2706 49),Z6024,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3460,(R (R (R Z7092 u24 24) u74 74) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3746,(R (R Z7526 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R Z1075 u81 81),(R (R Z4831 u42 42) u72 72),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2125,(R Z5323 u112 112),Z2125,Z2125⟩,⟨(R u90 Z2998 90),(R (R Z6398 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z290,(R Z4004 u72 72),Z7723,Z290⟩,⟨Z1392,(R (R Z4945 u12 12) u42 42),Z1392,Z1392⟩,⟨Z2318,(R Z5505 u112 112),Z2318,Z2318⟩,⟨(R u63 Z3140 63),Z6677,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4247,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1539 90),Z5057,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2544 49),(R (R Z5822 u42 42) u103 103),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3266 63),(R (R Z6951 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z790 79),(R Z4672 u42 42),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5195,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2766,Z6095,Z2766,Z2766⟩,⟨Z3533,(R Z7159 u74 74),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R (R Z7555 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1129,(R Z4858 u72 72),Z1129,Z1129⟩,⟨(R Z2184 u74 74),(R Z5366 u42 42),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u63 Z3025 63),Z6474,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z364,(R Z4057 u12 12),Z7761,Z364⟩,⟨Z1428,(R Z4965 u12 12),Z1428,Z1428⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5637 u42 42),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3196,Z6727,Z3196,Z3196⟩⟩,⟨⟨Z688,(R Z4301 u120 120),Z688,Z688⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5081 u42 42),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),(R (R Z5851 u42 42) u120 120),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3320,Z6986,Z3320,Z3320⟩⟩,⟨⟨Z949,(R (R Z4734 u12 12) u72 72),Z949,Z949⟩,⟨Z1886,Z5220,Z1886,Z1886⟩,⟨(R u63 Z2814 63),(R Z6155 u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3595,Z7343,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z181,Z3845,Z7593,Z181⟩,⟨(R Z1259 u26 26),(R Z4904 u12 12),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2212,(R Z5408 u112 112),Z2212,Z2212⟩,⟨Z3079,Z6535,Z3079,Z3079⟩⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),(R Z4116 u12 12),Z7843,(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨Z1468,(R (R Z5005 u12 12) u42 42),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5701,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3222,(R (R Z6803 u24 24) u88 88),Z3222,Z3222⟩⟩,⟨⟨(R Z722 u74 74),Z4464,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5123 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2665,Z5968,Z2665,Z2665⟩,⟨Z3378,Z7033,Z3378,Z3378⟩⟩,⟨⟨Z990,(R Z4756 u72 72),Z990,Z990⟩,⟨(R u102 Z1959 102),(R Z5260 u103 103),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2914 49),Z6312,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3642,Z7456,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R (R Z7511 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z1053,(R (R Z4791 u72 72) u103 103),Z1053,Z1053⟩,⟨Z2099,Z5302,Z2099,Z2099⟩,⟨Z2966,(R (R Z6381 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨Z244,Z3885,Z7689,Z244⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z4930 u12 12) u42 42),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2272,(R Z5486 u103 103),Z2272,Z2272⟩,⟨Z3115,Z6600,Z3115,Z3115⟩⟩,⟨⟨Z608,Z4212,Z608,Z608⟩,⟨(R u90 Z1527 90),(R Z5045 u12 12),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2527 113),Z5745,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3252 127),(R Z6891 u74 74),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4632 u103 103),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1788 u36 36),(R (R Z5174 u42 42) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2731 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3467,(R Z7099 u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3760,(R (R Z7530 u24 24) u88 88),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1086,(R Z4838 u72 72),Z1086,Z1086⟩,⟨Z2134,Z5341,Z2134,Z2134⟩,⟨(R u90 Z3004 90),Z6412,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4020 u72 72) u103 103),Z7727,(R Z294 u72 72)⟩,⟨Z1401,(R (R Z4949 u12 12) u120 120),Z1401,Z1401⟩,⟨Z2339,Z5587,Z2339,Z2339⟩,⟨(R u127 Z3154 127),Z6688,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4252,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1543 90),Z5062,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2568 113),(R (R Z5834 u103 103) u112 112),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3270 63),(R (R Z6956 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4692,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5201 u42 42),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R Z2778 u38 38),(R (R (R Z6114 u24 24) u74 74) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3553,(R Z7167 u74 74),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z139,Z3814,(R (R Z7559 u24 24) u88 88),Z139⟩,⟨(R Z1153 u24 24),(R (R (R Z4885 u42 42) u72 72) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2189,Z5371,Z2189,Z2189⟩,⟨(R u63 Z3037 63),Z6492,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4072 u12 12),Z7768,(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 Z1433 90),(R (R Z4984 u12 12) u42 42),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2381,(R Z5655 u103 103),Z2381,Z2381⟩,⟨Z3200,(R Z6744 u74 74),Z3200,Z3200⟩⟩,⟨⟨Z694,Z4309,Z694,Z694⟩,⟨Z1629,(R Z5085 u120 120),Z1629,Z1629⟩,⟨(R u113 Z2624 113),(R (R Z5863 u112 112) u120 120),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3327,Z6991,Z3327,Z3327⟩⟩,⟨⟨Z960,(R (R Z4739 u12 12) u72 72),Z960,Z960⟩,⟨(R Z1896 u38 38),(R Z5239 u103 103),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2826 63),(R Z6168 u74 74),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3615,(R (R Z7398 u24 24) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3854,Z7628,(R Z188 u72 72)⟩,⟨(R u90 Z1265 90),(R Z4909 u12 12),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2229,(R Z5413 u112 112),Z2229,Z2229⟩,⟨Z3087,Z6548,Z3087,Z3087⟩⟩,⟨⟨Z512,Z4128,Z7852,Z512⟩,⟨Z1494,(R (R Z5009 u12 12) u120 120),Z1494,Z1494⟩,⟨(R Z2475 u40 40),(R (R Z5725 u42 42) u103 103),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3226,Z6827,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z732 15),Z4492,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5134 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2672 u36 36),Z5984,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3397,(R (R (R Z7068 u24 24) u74 74) u88 88),Z3397,Z3397⟩⟩,⟨⟨Z1005,(R (R Z4764 u72 72) u112 112),Z1005,Z1005⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5264 u112 112),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u49 Z2926 49),Z6348,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3649,(R (R Z7491 u24 24) u88 88),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3729,(R (R Z7517 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z1063,(R Z4797 u72 72),Z1063,Z1063⟩,⟨(R Z2108 u42 42),(R (R Z5307 u112 112) u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z6386 u24 24) u88 88),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z261,(R Z3962 u120 120),Z7694,Z261⟩,⟨Z1364,(R (R Z4934 u12 12) u120 120),Z1364,Z1364⟩,⟨(R u100 Z2282 100),(R (R Z5490 u42 42) u112 112),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3120,Z6619,Z3120,Z3120⟩⟩,⟨⟨(R Z613 u74 74),(R Z4228 u42 42),(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u90 Z1531 90),(R Z5049 u12 12),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2532 113),(R Z5749 u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3256 127),Z6922,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4648 u103 103),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1801 100),(R Z5184 u120 120),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2744 113),Z6063,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3505,(R Z7122 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,(R (R Z7537 u24 24) u88 88),(R u1 Z90 1)⟩,⟨(R u82 Z1107 82),(R Z4848 u72 72),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2167,Z5350,Z2167,Z2167⟩,⟨Z3008,Z6438,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4036 u72 72) u112 112),Z7731,(R u15 Z308 15)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z4954 u12 12),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2345,(R Z5601 u42 42),Z2345,Z2345⟩,⟨(R u127 Z3165 127),Z6703,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4268,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1550,Z5068,Z1550,Z1550⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z5843 u42 42) u112 112),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u63 Z3274 63),Z6961,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R Z4712 u112 112) u120 120),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u100 Z1860 100),Z5206,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u102 Z2796 102),(R Z6131 u74 74),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3560,(R (R Z7310 u24 24) u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3826,(R (R Z7563 u24 24) u88 88),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1177 u88 88),(R Z4893 u72 72),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2197,(R (R Z5399 u42 42) u112 112),Z2197,Z2197⟩,⟨(R u127 Z3051 127),Z6500,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4092 u12 12) u103 103),Z7789,(R u1 Z414 1)⟩,⟨Z1437,(R Z4989 u12 12),Z1437,Z1437⟩,⟨(R u102 Z2392 102),(R Z5660 u120 120),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3211,(R (R Z6779 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z707,(R Z4340 u103 103),Z707,Z707⟩,⟨(R Z1654 u88 88),(R Z5095 u42 42),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2635 113),(R (R Z5869 u112 112) u120 120),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3353,Z6997,Z3353,Z3353⟩⟩,⟨⟨(R Z965 u81 81),(R (R Z4746 u12 12) u72 72),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z1923 u103 103),Z5246,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2870,Z6248,Z2870,Z2870⟩,⟨Z3619,(R (R Z7402 u24 24) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3864,Z7640,(R u1 Z207 1)⟩,⟨Z1277,(R Z4915 u12 12),Z1277,Z1277⟩,⟨Z2238,Z5417,Z2238,Z2238⟩,⟨Z3094,Z6559,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z531 15),(R Z4164 u42 42),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1499,(R (R Z5030 u12 12) u103 103),Z1499,Z1499⟩,⟨(R Z2479 u40 40),(R (R Z5729 u103 103) u120 120),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3232 63),Z6838,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4523 u103 103),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5140 u103 103),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u100 Z2683 100),Z5996,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3415,(R (R (R Z7082 u24 24) u74 74) u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u82 Z1012 82),(R Z4771 u72 72),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u102 Z1968 102),(R (R Z5285 u42 42) u103 103),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2932 49),(R (R Z6356 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3666,(R (R Z7498 u24 24) u88 88),Z3666,Z3666⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33590 ok33590)
