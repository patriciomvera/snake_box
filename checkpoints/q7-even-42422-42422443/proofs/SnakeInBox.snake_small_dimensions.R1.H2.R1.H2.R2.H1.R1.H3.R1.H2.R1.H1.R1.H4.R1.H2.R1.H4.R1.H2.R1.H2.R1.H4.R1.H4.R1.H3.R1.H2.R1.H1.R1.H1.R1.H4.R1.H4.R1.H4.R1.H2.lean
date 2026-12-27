import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s26619 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837759151358033948) (lf 990907372917162066) (lf 57349)) (node (lf 62125695688749) (lf 1117010363385823272) (lf 62125695688749) (lf 62125695688749)) (node (lf 120410819158163) (lf 882810541734133802) (lf 120410819158163) (lf 120410819158163)) (node (lf 13724918087123332661300) (lf 801730896981262372) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 12013707411) (lf 864786796906020910) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813353) (lf 7822239238048180518958) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120967257) (lf 891820491177246788) (lf 8120967257) (lf 8120967257)) (node (lf 2105565) (lf 1044926379994775590) (lf 2105565) (lf 2105565))) (node (node (lf 846763051944411276) (lf 981890282822516800) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35737953509409) (lf 9150539929242110165056) (lf 35737953509409) (lf 35737953509409)) (node (lf 1925349) (lf 7231862344203410636812) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 882808885621522480) (lf 3359007) (lf 3359007))) (node (node (lf 57728186064937) (lf 8855274910680699322396) (lf 57728186064937) (lf 57728186064937)) (node (lf 981897982089117834) (lf 882810540257738772) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056427) (lf 828743699055116308) (lf 2056427) (lf 2056427)) (node (lf 3490127) (lf 909828285704781880) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4630814725) (lf 107213926793256) (lf 4630814725) (lf 4630814725)) (node (lf 133603213631667) (lf 837764092583641132) (lf 133603213631667) (lf 133603213631667)) (node (lf 46734814781461) (lf 108864469516336) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 8117369123332002562084) (lf 16577880279) (lf 16577880279))) (node (node (lf 14295408787) (lf 107214597963828) (lf 14295408787) (lf 14295408787)) (node (lf 67623924949035) (lf 8855392014166615818286) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810525) (lf 1044957722250641476) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 8560199068592405823526) (lf 2105583) (lf 2105583))) (node (node (lf 1564823) (lf 1008922875703066708) (lf 1564823) (lf 1564823)) (node (lf 680003) (lf 8265123247394833252438) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 846753699786522636) (lf 7852597349) (lf 7852597349)) (node (lf 3391789) (lf 936859778536783920) (lf 3391789) (lf 3391789))) (node (node (lf 102816082649227) (lf 1008900880973791272) (lf 102816082649227) (lf 102816082649227)) (node (lf 1495245659191148556) (lf 1004393987374891044) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 7449731119) (lf 9002812830075578630164) (lf 7449731119) (lf 7449731119)) (node (lf 3408225) (lf 7674737350748855124028) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7453250302387237781643) (lf 131952334995496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286629) (lf 9150422824656682041388) (lf 33538930286629) (lf 33538930286629)) (node (lf 134704470319253) (lf 1004406082942500914) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775554793) (lf 9002857874867945439268) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959660571) (lf 136350381572148) (lf 3959660571) (lf 3959660571)) (node (lf 1548349) (lf 963875879145439284) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 111063492919370) (lf 15101305045) (lf 15101305045)) (node (lf 8658034785) (lf 7231970447087142141994) (lf 8658034785) (lf 8658034785))) (node (node (lf 1351717) (lf 1117015865977405536) (lf 1351717) (lf 1351717)) (node (lf 5839052807) (lf 860277698176778252) (lf 5839052807) (lf 5839052807)) (node (lf 1892455) (lf 846753701665669132) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 828760193877082162) (lf 3424567) (lf 3424567))) (node (node (lf 26941055082509) (lf 105557411659816) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125265038) (lf 945860936114782244) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312605488242360368) (lf 909808494495481876) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3506545) (lf 7748542345840383574084) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1695887) (lf 954870334929666092) (lf 1695887) (lf 1695887)) (node (lf 65424633258023) (lf 8855392013067104190508) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 105015709204536) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056427) (lf 8560226089090658467876) (lf 2056427) (lf 2056427))) (node (node (lf 33537050976269) (lf 954870335869190202) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685107357) (lf 1080987063388209204) (lf 12685107357) (lf 12685107357)) (node (lf 106389051217826615441096736) (lf 122610311200856) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3187075) (lf 1044928579018358826) (lf 3187075) (lf 3187075))) (node (node (lf 88859811120685952419553314) (lf 7822194192156302082076) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7047094341) (lf 1004423672578670604) (lf 7047094341) (lf 7047094341)) (node (lf 8121098345) (lf 6125057704176870785044) (lf 8121098345) (lf 8121098345)) (node (lf 3547567) (lf 1044932977064869938) (lf 3547567) (lf 3547567))) (node (node (lf 1433647) (lf 963875879145439272) (lf 1433647) (lf 1433647)) (node (lf 16175079633) (lf 882796792805621798) (lf 16175079633) (lf 16175079633)) (node (lf 16577896691) (lf 6936723459416915230756) (lf 16577896691) (lf 16577896691)) (node (lf 3359103) (lf 936857580050448454) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 77978150488493595035746308) (lf 927848736091652124) (lf 1044956066809086040) (lf 77978150488493595035746308)) (node (lf 35737416605737) (lf 1117024657037197352) (lf 35737416605737) (lf 35737416605737)) (node (lf 8043744303020015894674) (lf 105014769680426) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114405) (lf 909817289648767012) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013756563) (lf 954858789453594670) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136297) (lf 7822257252446690033710) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825608357357961242) (lf 1004413780731969604) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2007229) (lf 8560090982201348735014) (lf 2007229) (lf 2007229))) (node (node (lf 990895282651824268) (lf 1080969474624847936) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 96718788228421268288241696) (lf 8855446067257749012544) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925351) (lf 738667310608580620) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 1044938474622779440) (lf 3178789) (lf 3178789))) (node (node (lf 32438613270539) (lf 8265105201110486532124) (lf 32438613270539) (lf 32438613270539)) (node (lf 5436432453) (lf 909832138022010900) (lf 5436432453) (lf 5436432453)) (node (lf 16846250187) (lf 81369766428692) (lf 16846250187) (lf 16846250187)) (node (lf 3342675) (lf 945857082723811384) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1138699) (lf 13086654504) (lf 1138699) (lf 1138699)) (node (lf 1089973376418857106) (lf 1008900880973856812) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133264076821) (lf 122609505796144) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577650871) (lf 7305739405685070168100) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 107215269134388) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648939) (lf 9150593962542034059310) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241869909) (lf 1004413780866187334) (lf 6241869909) (lf 6241869909)) (node (lf 2056431) (lf 8560280133385698639910) (lf 2056431) (lf 2056431))) (node (node (lf 999903581216882830) (lf 981902379597906006) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1728707) (lf 9150593984532266614870) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 76971719917580) (lf 7852564517) (lf 7852564517)) (node (lf 3440943) (lf 114355115524144) (lf 3440943) (lf 3440943))) (node (node (lf 8633913991695816810658) (lf 819750793317302312) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 100948774286038799349235726) (lf 860285396368900132) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175194287) (lf 828743701202665492) (lf 16175194287) (lf 16175194287)) (node (lf 3514795) (lf 7748542341442337062972) (lf 3514795) (lf 3514795)))) (node (node (node (lf 3020136461) (lf 783720904101576748) (lf 3020136461) (lf 3020136461)) (node (lf 64325255864357) (lf 8043645201829859950636) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 909832140035276850) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303956185273) (lf 882795692824231972) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537361547) (lf 878307492667850806) (lf 10537361547) (lf 10537361547)) (node (lf 33539064504365) (lf 963883575726948404) (lf 33539064504365) (lf 33539064504365)) (node (lf 1008927827197329564) (lf 1044946177043005514) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8657838145) (lf 846770194340085802) (lf 8657838145) (lf 8657838145))) (node (node (lf 88255274378863047984037892) (lf 85765396955164) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575865442498) (lf 105012756086796) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577798375) (lf 882782498684698636) (lf 16577798375) (lf 16577798375)) (node (lf 3391803) (lf 8560136024794692288562) (lf 3391803) (lf 3391803))) (node (node (lf 11068316686594672508940) (lf 123151745187880) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 6510223439) (lf 990896932388569124) (lf 6510223439) (lf 6510223439)) (node (lf 16175194345) (lf 945837291514511380) (lf 16175194345) (lf 16175194345)) (node (lf 3309941) (lf 8560226106682844512324) (lf 3309941) (lf 3309941)))) (node (node (node (lf 14026924173) (lf 981891932693938220) (lf 14026924173) (lf 14026924173)) (node (lf 101717107957927) (lf 9150548925446248644652) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951382) (lf 1099000916973879352) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315707) (lf 1044925280483475492) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127537679366701088780) (lf 981891933633462330) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 864795044787617948) (lf 7822284278442500816950) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123709958095056) (lf 134153237332056) (lf 123709958095056) (lf 123709958095056)) (node (lf 3326211) (lf 936846584397054000) (lf 3326211) (lf 3326211))) (node (node (lf 126455515504802) (lf 6862972507520915324956) (lf 126455515504802) (lf 126455515504802)) (node (lf 1477237858288402502) (lf 1099000914021089292) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 136905372803303) (lf 6789140490831622602772) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457353) (lf 8560136028093227171896) (lf 3457353) (lf 3457353))) (node (node (lf 91277957943850287122169870) (lf 1116998268757737512) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 47834460741651) (lf 945860936248999974) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577880275) (lf 747687704002871332) (lf 16577880275) (lf 16577880275)) (node (lf 3539327) (lf 936859779073704010) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1335443) (lf 1008895937198424092) (lf 1335443) (lf 1335443)) (node (lf 11215908654132681343016) (lf 7084333445201925619756) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1744981) (lf 1098983323848310826) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 1098968476816900132) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 981880387217866798) (lf 1220629) (lf 1220629)) (node (lf 66524816023593) (lf 7896071250339426730030) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733439131) (lf 107764958036036) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056891) (lf 7453331373773036159014) (lf 1056891) (lf 1056891))) (node (node (lf 221207) (lf 963883583041880142) (lf 221207) (lf 221207)) (node (lf 106115624304824) (lf 8265105228598277226574) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 765688905688498188) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 936856480001851440) (lf 3326245) (lf 3326245))) (node (node (lf 90067113590792198824411146) (lf 94561490010152) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5033730061) (lf 105013293285396) (lf 5033730061) (lf 5033730061)) (node (lf 1925293) (lf 6789203541226405904404) (lf 1925293) (lf 1925293)) (node (lf 3424599) (lf 1098979471933505592) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9597722763) (lf 107215269134376) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579221) (lf 7084369473998944649260) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327672045637) (lf 122610311200816) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528305946681) (lf 9002839860469435924516) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12282159251) (lf 116553870237748) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393259) (lf 954863182198259764) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555767837) (lf 122608834773062) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023647) (lf 909820588183650346) (lf 2023647) (lf 2023647))) (node (node (lf 303139) (lf 1117010368419266646) (lf 303139) (lf 303139)) (node (lf 14228693186) (lf 105013293342740) (lf 14228693186) (lf 14228693186)) (node (lf 15638241477) (lf 7231952416195958210572) (lf 15638241477) (lf 15638241477)) (node (lf 3227955) (lf 115454627168304) (lf 3227955) (lf 3227955))) (node (node (lf 1417261) (lf 954858784151683112) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 860290893927120932) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911023) (lf 7748479269057321205780) (lf 16040911023) (lf 16040911023)) (node (lf 3309923) (lf 1044938474623008828) (lf 3309923) (lf 3309923)))) (node (node (node (lf 95118293049483) (lf 819749701120606252) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325524299797) (lf 7822347323339725979692) (lf 64325524299797) (lf 64325524299797)) (node (lf 9003002017000365523092) (lf 990896933328093234) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1121531563521933496) (lf 7674737337554715590692) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14698111123) (lf 1008906383028650038) (lf 14698111123) (lf 14698111123)) (node (lf 35738221977629) (lf 963886874261880884) (lf 35738221977629) (lf 35738221977629)) (node (lf 778327) (lf 1004423677142073424) (lf 778327) (lf 778327)) (node (lf 2105537) (lf 7453367404769078444074) (lf 2105537) (lf 2105537))) (node (node (lf 15302172834) (lf 1008892084880736284) (lf 15302172834) (lf 15302172834)) (node (lf 1035945575865442498) (lf 1004410478438940684) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911015) (lf 8560181039900245147660) (lf 16040911015) (lf 16040911015)) (node (lf 3277117) (lf 7674728338052042227762) (lf 3277117) (lf 3277117))) (node (node (lf 103915460059277) (lf 954863182198259752) (lf 103915460059277) (lf 103915460059277)) (node (lf 62128917192783) (lf 1099000915631702052) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175145169) (lf 1044916484390453268) (lf 16175145169) (lf 16175145169)) (node (lf 3408249) (lf 990899676335767620) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1204243) (lf 1116987276527599660) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 819750793317351470) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401685) (lf 1004413780195098684) (lf 5973401685) (lf 5973401685)) (node (lf 2056437) (lf 9003056033251550101540) (lf 2056437) (lf 2056437))) (node (node (lf 103914386186389) (lf 1116994973108994106) (lf 103914386186389) (lf 103914386186389)) (node (lf 516151) (lf 7822284280641524072506) (lf 516151) (lf 516151)) (node (lf 843877) (lf 1099000919389798492) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 846777889042399280) (lf 3277077) (lf 3277077))) (node (node (lf 31338833174565) (lf 837755296490618908) (lf 31338833174565) (lf 31338833174565)) (node (lf 7181393995) (lf 860280997248581652) (lf 7181393995) (lf 7181393995)) (node (lf 131957033582820) (lf 7674584206371291693076) (lf 131957033582820) (lf 131957033582820)) (node (lf 3342667) (lf 7748515317645549535288) (lf 3342667) (lf 3342667))) (node (node (lf 131403384971431) (lf 1080977167783411752) (lf 131403384971431) (lf 131403384971431)) (node (lf 63228026216531) (lf 1004423674323501094) (lf 63228026216531) (lf 63228026216531)) (node (lf 16309182643) (lf 765702099828031524) (lf 16309182643) (lf 16309182643)) (node (lf 774708756574732316) (lf 9002956974950468698186) (lf 774708756574732316) (lf 774708756574732316))))) (node (node (node (node (lf 2483134469) (lf 1116999920441557020) (lf 2483134469) (lf 2483134469)) (node (lf 63225878470707) (lf 8264925065921484406828) (lf 63225878470707) (lf 63225878470707)) (node (lf 48933972369429) (lf 105015977410608) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130803) (lf 7305712384087305895972) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182981059645083369476) (lf 1080959579020197934) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 136352328261814) (lf 8855364992568851546158) (lf 136352328261814) (lf 136352328261814)) (node (lf 8191345281055680184474) (lf 990899676537126980) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007679) (lf 882796792335859750) (lf 1007679) (lf 1007679))) (node (node (lf 1269903) (lf 1117005970372755534) (lf 1269903) (lf 1269903)) (node (lf 1597507) (lf 8265105231896812109908) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 7674611223571009454092) (lf 1990819) (lf 1990819)) (node (lf 3162411) (lf 1098986069003108400) (lf 3162411) (lf 3162411))) (node (node (lf 102816082665643) (lf 927836086473162792) (lf 102816082665643) (lf 102816082665643)) (node (lf 6241689613) (lf 1004423673115541524) (lf 6241689613) (lf 6241689613)) (node (lf 131957100675244) (lf 7674647256766074994708) (lf 131957100675244) (lf 131957100675244)) (node (lf 3391835) (lf 882808886963765308) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11476787339) (lf 117660831105064) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299827) (lf 9150404810258172526636) (lf 64325524299827) (lf 64325524299827)) (node (lf 134705007206611) (lf 860288695843356722) (lf 134705007206611) (lf 134705007206611)) (node (lf 113643749955258445950812216) (lf 7674692301558441803812) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1515671) (lf 123156241842228) (lf 1515671) (lf 1515671)) (node (lf 9224227824150620029098) (lf 1008908577555300404) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890977949) (lf 1044957722384859206) (lf 123709890977949) (lf 123709890977949)) (node (lf 1827007) (lf 6789203553321033809962) (lf 1827007) (lf 1827007))) (node (node (lf 1351843) (lf 1117012567442522202) (lf 1351843) (lf 1351843)) (node (lf 5839118407) (lf 127556167467103) (lf 5839118407) (lf 5839118407)) (node (lf 1876133) (lf 8560117989505461846028) (lf 1876133) (lf 1876133)) (node (lf 3391797) (lf 134148203937840) (lf 3391797) (lf 3391797))) (node (node (lf 33538124898341) (lf 1080959575597105192) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405532717199) (lf 1004411579561197604) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856913457) (lf 882786896731209748) (lf 62129856913457) (lf 62129856913457)) (node (lf 3408241) (lf 7674737355146901635140) (lf 3408241) (lf 3408241)))) (node (node (node (lf 3154239499) (lf 878307491996762156) (lf 3154239499) (lf 3154239499)) (node (lf 93091568025198314593222676) (lf 9150512896649229615148) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106587159) (lf 1004406083345154104) (lf 48934106587159) (lf 48934106587159)) (node (lf 8255266875) (lf 7748542328248197529636) (lf 8255266875) (lf 8255266875))) (node (node (lf 8043618171440365453450) (lf 878307492936286266) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557187757) (lf 1080981565829988404) (lf 106115557187757) (lf 106115557187757)) (node (lf 1827031) (lf 1004423677276291154) (lf 1827031) (lf 1827031)) (node (lf 17248952545) (lf 891806190613872682) (lf 17248952545) (lf 17248952545))) (node (node (lf 30239321546759) (lf 774704901304713244) (lf 30239321546759) (lf 30239321546759)) (node (lf 5973352519) (lf 945860934504169484) (lf 5973352519) (lf 5973352519)) (node (lf 9076870068535266164902) (lf 9002920912068589207564) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440961) (lf 891810588660383794) (lf 3440961) (lf 3440961))) (node (node (lf 12684992677) (lf 864793387331960872) (lf 12684992677) (lf 12684992677)) (node (lf 7584096337) (lf 1004400584578973734) (lf 7584096337) (lf 7584096337)) (node (lf 8255348851) (lf 6272640672762163413028) (lf 8255348851) (lf 8255348851)) (node (lf 3187075) (lf 9003056050843736145988) (lf 3187075) (lf 3187075)))) (node (node (node (lf 5570207763) (lf 819750800632234030) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 1080959575597154350) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901719) (lf 990895278490615868) (lf 8120901719) (lf 8120901719)) (node (lf 16846135485) (lf 828753594659766310) (lf 16846135485) (lf 16846135485))) (node (node (lf 103914386137229) (lf 954868685058244672) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564855) (lf 8265069192104676802624) (lf 1564855) (lf 1564855)) (node (lf 942183) (lf 6272631652368769122316) (lf 942183) (lf 942183)) (node (lf 3440925) (lf 945857082320945200) (lf 3440925) (lf 3440925))) (node (node (lf 57728185999399) (lf 1116978477548339228) (lf 57728185999399) (lf 57728185999399)) (node (lf 99740291233317385788735498) (lf 1004403881905946644) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 747678905225494548) (lf 1925227) (lf 1925227)) (node (lf 3359055) (lf 9002893914660080746552) (lf 3359055) (lf 3359055))) (node (node (lf 1071961176664227982) (lf 1080980466318344232) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438020456222074355730) (lf 1099000915765919782) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306044981) (lf 7231889378995314442276) (lf 66528306044981) (lf 66528306044981)) (node (lf 89620667072540) (lf 8560280153176907939914) (lf 89620667072540) (lf 89620667072540)))))) (node (node (node (node (node (lf 155653) (lf 878304192388087836) (lf 1044950569250914386) (lf 155653)) (node (lf 35737416622121) (lf 1080983764853276712) (lf 35737416622121) (lf 35737416622121)) (node (lf 133605361377491) (lf 882798991828877354) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114419) (lf 828752495148138532) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161191059) (lf 878307492130979886) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136309) (lf 8855256906177794457646) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398278219) (lf 891820484734795844) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105533) (lf 1098969576328527910) (lf 2105533) (lf 2105533))) (node (node (lf 990878240020267148) (lf 981891934036115520) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 70922862534705) (lf 8265105220901695832128) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990885) (lf 7305649320498383061004) (lf 1990885) (lf 1990885)) (node (lf 3440927) (lf 909830483788398640) (lf 3440927) (lf 3440927))) (node (node (lf 10920940896786848227366) (lf 8855301932278463594524) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1053955576127045770) (lf 882786897200971796) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1925323) (lf 846758097833033748) (lf 1925323) (lf 1925323)) (node (lf 3539279) (lf 8117477220718175928376) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2617368583) (lf 95668450738216) (lf 2617368583) (lf 2617368583)) (node (lf 837769598262853778) (lf 864785690750517292) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327135158293) (lf 122608834625584) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 8560090981101837107236) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295474325) (lf 102265520603188) (lf 14295474325) (lf 14295474325)) (node (lf 94902964506261946789871642) (lf 9150539919346505515054) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 53332555817045) (lf 1098986074036666436) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105567) (lf 936839987864404006) (lf 2105567) (lf 2105567))) (node (node (lf 1826967) (lf 1008922877850550356) (lf 1826967) (lf 1826967)) (node (lf 1614019) (lf 8855419057754612645974) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 882782497342357516) (lf 7047258181) (lf 7047258181)) (node (lf 3457325) (lf 111056580591664) (lf 3457325) (lf 3457325))) (node (node (lf 129205167055019) (lf 1080958476085461032) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 860280998322323492) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 6936804515414115024916) (lf 16175194347) (lf 16175194347)) (node (lf 3440993) (lf 7748524327043827548220) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1155085) (lf 131954482479144) (lf 1155085) (lf 1155085)) (node (lf 33538930286613) (lf 7600923344060025405484) (lf 33538930286613) (lf 33538930286613)) (node (lf 134705007206597) (lf 882810542271004722) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775456441) (lf 7305793448880598712356) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107144219) (lf 136352529055796) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026805) (lf 1008911876090232884) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890928797) (lf 122609103208522) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658034753) (lf 7305757423382114566186) (lf 8658034753) (lf 8658034753))) (node (node (lf 29140078370853) (lf 1117024662070427760) (lf 29140078370853) (lf 29140078370853)) (node (lf 6912794631) (lf 1004392886252634124) (lf 6912794631) (lf 6912794631)) (node (lf 7047274567) (lf 8560136003903971360780) (lf 7047274567) (lf 7047274567)) (node (lf 3506487) (lf 8560118010396182773810) (lf 3506487) (lf 3506487))) (node (node (lf 33538393350157) (lf 116553870114856) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092016033906830) (lf 1004418176631062564) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323012656) (lf 8560199058696801173524) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3539313) (lf 909834882774548548) (lf 3539313) (lf 3539313)))) (node (node (node (lf 11745222795) (lf 963864889196724268) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855654) (lf 9150539918246993887276) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 122607895248952) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056411) (lf 9002947946860493013028) (lf 2056411) (lf 2056411))) (node (node (lf 51129237020685) (lf 963872585778118714) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953559213) (lf 1117015860944044084) (lf 12953559213) (lf 12953559213)) (node (lf 106390194929471084095537184) (lf 127556167467096) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3195139) (lf 828760191729549360) (lf 3195139) (lf 3195139))) (node (node (lf 88859811084653856798556166) (lf 8264916049926136627228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159877) (lf 1044940126306500620) (lf 7047159877) (lf 7047159877)) (node (lf 66528037642281) (lf 6272631656766815633428) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162439) (lf 1098976173398622258) (lf 3162439) (lf 3162439))) (node (node (lf 26941189349415) (lf 981890277923356712) (lf 26941189349415) (lf 26941189349415)) (node (lf 131956429430990) (lf 1004410480183771174) (lf 131956429430990) (lf 131956429430990)) (node (lf 16846332147) (lf 7231871364596804927524) (lf 16846332147) (lf 16846332147)) (node (lf 3383707) (lf 8560226107782356140102) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204363) (lf 954870333855924252) (lf 1099005860212703320) (lf 1204363)) (node (lf 62125695672361) (lf 783720896652492844) (lf 62125695672361) (lf 62125695672361)) (node (lf 8929188018558074372242) (lf 990896932791222314) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712114389) (lf 936838887815643172) (lf 16712114389) (lf 16712114389))) (node (node (lf 14161240211) (lf 954870335063883822) (lf 14161240211) (lf 14161240211)) (node (lf 35737953542185) (lf 8855274920576303972398) (lf 35737953542185) (lf 35737953542185)) (node (lf 104576584825608357357895706) (lf 1004417079266902084) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16443482301) (lf 9002812839971183280166) (lf 16443482301) (lf 16443482301))) (node (node (lf 270363) (lf 1080971125838446656) (lf 270363) (lf 270363)) (node (lf 96718788228421268288176160) (lf 9150593972437638709312) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990887) (lf 8117306059743079727116) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 1098981670956531760) (lf 3227941) (lf 3227941))) (node (node (lf 58827831877675) (lf 8855419025868775440412) (lf 58827831877675) (lf 58827831877675)) (node (lf 6241787979) (lf 1004413777510744084) (lf 6241787979) (lf 6241787979)) (node (lf 16846250155) (lf 990873288056373268) (lf 16846250155) (lf 16846250155)) (node (lf 3424597) (lf 9002956965054864048184) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2885787659) (lf 107214597963816) (lf 2885787659) (lf 2885787659)) (node (lf 8929061901273685835922) (lf 1080958476085526572) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327403610181) (lf 122609640030256) (lf 64327403610181) (lf 64327403610181)) (node (lf 2039929) (lf 828752497295687716) (lf 2039929) (lf 2039929))) (node (node (lf 1237139) (lf 113260637044788) (lf 1237139) (lf 1237139)) (node (lf 103916399648923) (lf 9150666020136072118318) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398294557) (lf 1004417079401119814) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056415) (lf 9003056034351061729318) (lf 2056415) (lf 2056415))) (node (node (lf 4362346525) (lf 1008923975214694486) (lf 4362346525) (lf 4362346525)) (node (lf 1613893) (lf 9150666042126304673878) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 990868890009862156) (lf 6778560549) (lf 6778560549)) (node (lf 3244337) (lf 990906273405468720) (lf 3244337) (lf 3244337))) (node (node (lf 8633859947400709554314) (lf 837765192095219752) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100949364644900102929465358) (lf 1004400584444756004) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 8560117993903508357140) (lf 16040943823) (lf 16040943823)) (node (lf 3539297) (lf 909830484728037436) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9887652997285959254020) (lf 878297596391964716) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 64325255864341) (lf 8265006130714777223212) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364932) (lf 945860937054306354) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153058410315284712) (lf 8560172045895129923620) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12550643867) (lf 927848737836482614) (lf 12550643867) (lf 12550643867)) (node (lf 33539064504349) (lf 1008919572671742004) (lf 33539064504349) (lf 33539064504349)) (node (lf 1826911) (lf 1099000918181838922) (lf 1826911) (lf 1826911)) (node (lf 2105593) (lf 8117414162626811232298) (lf 2105593) (lf 2105593))) (node (node (lf 88255274414891845003001860) (lf 819740897712603164) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117661570228418) (lf 860285394758287372) (lf 117661570228418) (lf 117661570228418)) (node (lf 15638257863) (lf 8560172032700990390284) (lf 15638257863) (lf 15638257863)) (node (lf 3440955) (lf 9002857882564526833714) (lf 3440955) (lf 3440955))) (node (node (lf 11068316686594672459788) (lf 131948911951912) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7583965263) (lf 1004423674189283364) (lf 7583965263) (lf 7583965263)) (node (lf 16175194321) (lf 8117513229723985657876) (lf 16175194321) (lf 16175194321)) (node (lf 3342709) (lf 945863679793578052) (lf 3342709) (lf 3342709)))) (node (node (node (lf 1712271) (lf 1008900885470511148) (lf 1712271) (lf 1712271)) (node (lf 101717107859607) (lf 8855446056262632734764) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553853078) (lf 882810542942093372) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250203) (lf 1098968476817227812) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280084) (lf 1008908582051905594) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564735) (lf 9150449851752004452406) (lf 1564735) (lf 1564735)) (node (lf 140752589668572) (lf 134148203995224) (lf 140752589668572) (lf 140752589668572)) (node (lf 3244301) (lf 97862440861744) (lf 3244301) (lf 3244301))) (node (node (lf 126456052375714) (lf 7084333436405832597532) (lf 126456052375714) (lf 126456052375714)) (node (lf 1663051) (lf 860277698713649172) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 6936714443421567451156) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490121) (lf 9002857885863061717048) (lf 3490121) (lf 3490121))) (node (node (lf 91277957943850287122137102) (lf 954876376337989672) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 63228026200147) (lf 1004418176765280294) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880243) (lf 8117315080136474017828) (lf 16577880243) (lf 16577880243)) (node (lf 95668450910254) (lf 8117504252211544850506) (lf 95668450910254) (lf 95668450910254))))) (node (node (node (node (lf 1597587) (lf 1008913529384468508) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 7600842279266732589100) (lf 1466419) (lf 1466419)) (node (lf 51133264076883) (lf 1099000916034355242) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147479) (lf 6789203550022498926628) (lf 8121147479) (lf 8121147479))) (node (node (lf 29139004465171) (lf 981891932828155950) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526455) (lf 8265006131814288850990) (lf 12953526455) (lf 12953526455)) (node (lf 138003407855819) (lf 107758515585092) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056887) (lf 8560136018197622521894) (lf 1056887) (lf 1056887))) (node (node (lf 188431) (lf 981897981551394894) (lf 188431) (lf 188431)) (node (lf 1153027620231151800) (lf 9150548944137946316878) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 6936741460621285212172) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 107758045659184) (lf 3162407) (lf 3162407))) (node (node (lf 90068884532267570048622626) (lf 819749693805658152) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 6241738765) (lf 122605479329812) (lf 6241738765) (lf 6241738765)) (node (lf 1974501) (lf 6936777493816350752788) (lf 1974501) (lf 1974501)) (node (lf 3473751) (lf 7305793462074738245692) (lf 3473751) (lf 3473751)))) (node (node (node (lf 10403029131) (lf 113262784528424) (lf 10403029131) (lf 10403029131)) (node (lf 64325255864371) (lf 7822239236948668891180) (lf 64325255864371) (lf 64325255864371)) (node (lf 51132995510293) (lf 127556167467056) (lf 51132995510293) (lf 51132995510293)) (node (lf 66527500640313) (lf 7231970443788607258660) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642899) (lf 116561319460916) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 1116992771199516724) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321693) (lf 1004423676470984774) (lf 6510321693) (lf 6510321693)) (node (lf 2023615) (lf 936842186350526506) (lf 2023615) (lf 2023615))) (node (node (lf 319523) (lf 1008926174237950042) (lf 319523) (lf 319523)) (node (lf 15302435010) (lf 105015977697340) (lf 15302435010) (lf 15302435010)) (node (lf 15638241445) (lf 7453313345080875483148) (lf 15638241445) (lf 15638241445)) (node (lf 3309875) (lf 990907372917112880) (lf 3309875) (lf 3309875))) (node (node (lf 26941055131685) (lf 963865983540641832) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405666967751) (lf 1004406082002976804) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040714415) (lf 846758099712180244) (lf 16040714415) (lf 16040714415)) (node (lf 3342691) (lf 1098981670956761148) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11611119757) (lf 837764099630121004) (lf 11611119757) (lf 11611119757)) (node (lf 64324987297813) (lf 8043708252224643252268) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653250196) (lf 1004423675128807474) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1153058410315186360) (lf 891802892078989348) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12550627467) (lf 1008913531129298998) (lf 12550627467) (lf 12550627467)) (node (lf 35738221912093) (lf 1080980466318344244) (lf 35738221912093) (lf 35738221912093)) (node (lf 778319) (lf 115461539430482) (lf 778319) (lf 778319)) (node (lf 17249018097) (lf 7674728333653995716650) (lf 17249018097) (lf 17249018097))) (node (node (lf 125355869642914) (lf 1080949679992406044) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436399685) (lf 1004411577950584844) (lf 5436399685) (lf 5436399685)) (node (lf 16577781959) (lf 7748542315054057996300) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 882803389405626418) (lf 3350935) (lf 3350935))) (node (node (lf 12684992683) (lf 963870381587218472) (lf 12684992683) (lf 12684992683)) (node (lf 794705) (lf 860280998456541222) (lf 794705) (lf 794705)) (node (lf 17248952529) (lf 1098959680724205588) (lf 17248952529) (lf 17248952529)) (node (lf 3424633) (lf 1044942872669519940) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1543675923) (lf 1116999921515298860) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 837765192095268910) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882133) (lf 105015977639996) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846332093) (lf 765703199339659302) (lf 16846332093) (lf 16846332093))) (node (node (lf 121506572230805) (lf 1116999922454822970) (lf 121506572230805) (lf 121506572230805)) (node (lf 516143) (lf 8855301948771138011194) (lf 516143) (lf 516143)) (node (lf 876645) (lf 1099005865245966440) (lf 876645) (lf 876645)) (node (lf 3293461) (lf 882806686598234160) (lf 3293461) (lf 3293461))) (node (node (lf 57727112241189) (lf 864776894657495068) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829979639883) (lf 105013292957716) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355080093924) (lf 738671708655091732) (lf 136355080093924) (lf 136355080093924)) (node (lf 3375437) (lf 882806687940509752) (lf 3375437) (lf 3375437))) (node (node (lf 855780147877691534) (lf 1117005965339246632) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102157552558725185994768402) (lf 1044940128051331110) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9224480056519836713138) (lf 6567806592340562624548) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 878296495806578716) (lf 990902974870650954) (lf 878296495806578716) (lf 878296495806578716))))) (node (node (node (node (lf 4630618117) (lf 94560953106467) (lf 4630618117) (lf 4630618117)) (node (lf 92487031301390908245950482) (lf 8855220876281263800364) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995625029) (lf 107764957872176) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130791) (lf 7674647265562168016932) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980840616371454885892) (lf 1080971124630487086) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1531963) (lf 9150512897748741242926) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 1004423676336767044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138689183988937637950) (lf 8560172046994641551398) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564827) (lf 963886881576763476) (lf 1564827) (lf 1564827)) (node (lf 565315) (lf 9150548947436481200212) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 765688908372852748) (lf 1597603) (lf 1597603)) (node (lf 3195179) (lf 936857579513495600) (lf 3195179) (lf 3195179))) (node (node (lf 96218878664843) (lf 954857684640038952) (lf 96218878664843) (lf 96218878664843)) (node (lf 1495245659191197764) (lf 1098983322371915796) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 1957999) (lf 7748434233061047418900) (lf 1957999) (lf 1957999)) (node (lf 3473755) (lf 8560172059089269456956) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11476885643) (lf 119859854393384) (lf 11476885643) (lf 11476885643)) (node (lf 29140480991253) (lf 7084387488397454164012) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330785941) (lf 1004403883919212594) (lf 121510330785941) (lf 121510330785941)) (node (lf 113643491687329514818043960) (lf 846766895805202468) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1515669) (lf 123158389325876) (lf 1515669) (lf 1515669)) (node (lf 9224227824150620029082) (lf 1080966172666970164) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853205) (lf 1099000917913403462) (lf 14832853205) (lf 14832853205)) (node (lf 9445859000902036996286) (lf 6936777505910978658346) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1368227) (lf 1080987066810892384) (lf 1368227) (lf 1368227)) (node (lf 6912860231) (lf 134153237332063) (lf 6912860231) (lf 6912860231)) (node (lf 16443547845) (lf 7231970430594467725324) (lf 16443547845) (lf 16443547845)) (node (lf 3424565) (lf 1044956066809086000) (lf 3424565) (lf 3424565))) (node (node (lf 24741897609229) (lf 1116988373152940072) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 909832139095752740) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 70926084153393) (lf 8117450179329202356244) (lf 70926084153393) (lf 70926084153393)) (node (lf 3441009) (lf 891820484265033796) (lf 3441009) (lf 3441009)))) (node (node (node (lf 5301985295) (lf 927836092177694764) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 7896161321232462676012) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 882810542673657912) (lf 48934106488855) (lf 48934106488855)) (node (lf 8255135803) (lf 909817290588504100) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 927843788759089210) (lf 1286173) (lf 1286173)) (node (lf 106115557187741) (lf 1117010363385823284) (lf 106115557187741) (lf 106115557187741)) (node (lf 1827023) (lf 1099000918718709842) (lf 1827023) (lf 1827023)) (node (lf 17248952513) (lf 909820589123387434) (lf 17248952513) (lf 17248952513))) (node (node (lf 56628540153895) (lf 6715389547731715719196) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047094343) (lf 105012756414476) (lf 7047094343) (lf 7047094343)) (node (lf 1908841) (lf 936825694213242892) (lf 1908841) (lf 1908841)) (node (lf 3473729) (lf 9002902918560800620594) (lf 3473729) (lf 3473729))) (node (node (lf 11611185293) (lf 1080966172666970152) (lf 11611185293) (lf 11611185293)) (node (lf 132506252353743) (lf 860288695038050342) (lf 132506252353743) (lf 132506252353743)) (node (lf 7852679251) (lf 747687701318516772) (lf 7852679251) (lf 7852679251)) (node (lf 3219847) (lf 909835982286176326) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5570453523) (lf 878301994572759086) (lf 5570453523) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 1116988373152989230) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 1004423675799896124) (lf 6510288981) (lf 6510288981)) (node (lf 2105589) (lf 846767993437683750) (lf 2105589) (lf 2105589))) (node (node (lf 121506572181645) (lf 954870336271843392) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564847) (lf 8855365002464456196160) (lf 1564847) (lf 1564847)) (node (lf 942187) (lf 738667307924226060) (lf 942187) (lf 942187)) (node (lf 3473693) (lf 101160975794224) (lf 3473693) (lf 3473693))) (node (node (lf 31339370061861) (lf 7084369465202851627036) (lf 31339370061861) (lf 31339370061861)) (node (lf 129207314800843) (lf 860290892853379092) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960491) (lf 6936723450620822208532) (lf 7449960491) (lf 7449960491)) (node (lf 3408207) (lf 7674737348549831868472) (lf 3408207) (lf 3408207))) (node (node (lf 8781505959233624260750) (lf 1117009263874179112) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410953392339) (lf 105014769352746) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528305913909) (lf 7305676355290286866468) (lf 66528305913909) (lf 66528305913909)) (node (lf 107212853116956) (lf 990906273405534288) (lf 107212853116956) (lf 107212853116956)))))) (node (node (node (node (node (lf 286725) (lf 864780749122306076) (lf 1098993765584666706) (lf 286725)) (node (lf 62125695688745) (lf 1080987063388209192) (lf 62125695688745) (lf 62125695688745)) (node (lf 120410953375891) (lf 1004410480452206634) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641320661) (lf 846766893926055972) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12013723795) (lf 927837191689322542) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558569) (lf 9150404811357684154414) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608357357961290) (lf 1004411581708681284) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17248788669) (lf 6789203551122010554406) (lf 17248788669) (lf 17248788669))) (node (node (lf 990895282651873428) (lf 1008911880586788928) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 96716463925156082222497824) (lf 8855401031261475225664) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876163) (lf 7453223273088327909388) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 936852081955274800) (lf 3490079) (lf 3490079))) (node (node (lf 1400875) (lf 9150449837458353291292) (lf 1400875) (lf 1400875)) (node (lf 1053962173196812426) (lf 1004410478975811604) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1925291) (lf 882786895388868628) (lf 1925291) (lf 1925291)) (node (lf 3162451) (lf 936849883469054008) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2617434119) (lf 107214061027368) (lf 2617434119) (lf 2617434119)) (node (lf 1089973376620322978) (lf 927836086473228332) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133264076869) (lf 111063492804656) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577781975) (lf 9002812838871671652388) (lf 16577781975) (lf 16577781975))) (node (node (lf 116558702747794) (lf 107214866432052) (lf 116558702747794) (lf 116558702747794)) (node (lf 94905178124558541550665754) (lf 8265105211006091182126) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321755) (lf 1098986069003329604) (lf 6510321755) (lf 6510321755)) (node (lf 2105535) (lf 8560226090190170095654) (lf 2105535) (lf 2105535))) (node (node (lf 1564815) (lf 1080980469741125716) (lf 1564815) (lf 1564815)) (node (lf 1630403) (lf 9150566962934502342742) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 909804095509233676) (lf 7047258149) (lf 7047258149)) (node (lf 3359023) (lf 990902974870536240) (lf 3359023) (lf 3359023))) (node (node (lf 129204361715851) (lf 1116987273641295912) (lf 129204361715851) (lf 129204361715851)) (node (lf 44535523139655) (lf 105014366699556) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194343) (lf 7231952420594004721684) (lf 16175194343) (lf 16175194343)) (node (lf 3473761) (lf 891816086218522684) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1946263563) (lf 136350381572136) (lf 1946263563) (lf 1946263563)) (node (lf 64325524332597) (lf 7822284272944942678060) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510330671253) (lf 1004410480989077554) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303956283625) (lf 7453367401470543560740) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6107389979) (lf 837769597188259894) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026797) (lf 1080969471201902644) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101304989) (lf 990902981514461258) (lf 15101304989) (lf 15101304989)) (node (lf 8657969249) (lf 7453331375972059414570) (lf 8657969249) (lf 8657969249))) (node (node (lf 88253503491431971867082756) (lf 774704900767809564) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821735768159698950) (lf 1004393985764278284) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274535) (lf 7305793435686459179020) (lf 7047274535) (lf 7047274535)) (node (lf 3522871) (lf 9002839868166017318962) (lf 3522871) (lf 3522871))) (node (node (lf 33538124849165) (lf 117653515960360) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712209) (lf 105014367027236) (lf 1712209) (lf 1712209)) (node (lf 111225898279995991730552880) (lf 936830092259754004) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3178869) (lf 8117477227315245695044) (lf 3178869) (lf 3178869)))) (node (node (node (lf 13892968591) (lf 963877534184423468) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407855638) (lf 8265105209906579554348) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 1044940129259290680) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056379) (lf 945846087607533604) (lf 2056379) (lf 2056379))) (node (node (lf 51131384569877) (lf 963877535123947578) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953559197) (lf 1117024657037197364) (lf 12953559197) (lf 12953559197)) (node (lf 106390194929471084095471648) (lf 127550328922200) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3285391) (lf 846774590507466800) (lf 3285391) (lf 3285391))) (node (node (lf 127005875364007) (lf 9150359765465805717532) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047159889) (lf 1044957718492545036) (lf 7047159889) (lf 7047159889)) (node (lf 7584161833) (lf 738671705970737172) (lf 7584161833) (lf 7584161833)) (node (lf 3375433) (lf 9003056040948131495986) (lf 3375433) (lf 3375433))) (node (node (lf 25841409253391) (lf 1008911876090232872) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 1004411579695415334) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 7453232293481722200100) (lf 16443662547) (lf 16443662547)) (node (lf 3408255) (lf 990900775847395398) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335435) (lf 963877533110681628) (lf 1335435) (lf 1335435)) (node (lf 62126769446957) (lf 6715398563727063498796) (lf 62126769446957) (lf 62126769446957)) (node (lf 8929206032956583854226) (lf 1004423674591936554) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443547861) (lf 90165859450916) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161436819) (lf 963865988708352046) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023605) (lf 7600923345159537033262) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733439179) (lf 945863686705791044) (lf 121510733439179) (lf 121510733439179)) (node (lf 1810621) (lf 8560118003799113007142) (lf 1810621) (lf 1810621))) (node (node (lf 270359) (lf 1116999922857476160) (lf 270359) (lf 270359)) (node (lf 96718788228421268019740704) (lf 9150666030031676768320) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892547) (lf 8560027917512914272268) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 891820483057057840) (lf 3260709) (lf 3260709))) (node (node (lf 32438747488267) (lf 9150666010240467468316) (lf 32438747488267) (lf 32438747488267)) (node (lf 5436432397) (lf 936853735786283028) (lf 5436432397) (lf 5436432397)) (node (lf 15772246187) (lf 1044916484390125588) (lf 15772246187) (lf 15772246187)) (node (lf 3359063) (lf 990893079266000952) (lf 3359063) (lf 3359063)))) (node (node (node (lf 5033271307) (lf 102265520603176) (lf 5033271307) (lf 5033271307)) (node (lf 33538930286643) (lf 1116987273641361452) (lf 33538930286643) (lf 33538930286643)) (node (lf 48933972254741) (lf 12818513968) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528306077785) (lf 8117396144929766834212) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1499287) (lf 113262784528436) (lf 1499287) (lf 1499287)) (node (lf 138001394393267) (lf 837769590141796404) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241869853) (lf 1004418178912763974) (lf 6241869853) (lf 6241869853)) (node (lf 2056383) (lf 846770192460939306) (lf 2056383) (lf 2056383))) (node (node (lf 6509830173) (lf 1008923977362178134) (lf 6509830173) (lf 6509830173)) (node (lf 696389) (lf 8855446081551400173658) (lf 696389) (lf 696389)) (node (lf 1908965) (lf 1044912086343614476) (lf 1908965) (lf 1908965)) (node (lf 3162419) (lf 1044949469739221040) (lf 3162419) (lf 3162419))) (node (node (lf 8633913990596238000266) (lf 864786790262095912) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100949364644900102929432590) (lf 860288694903832612) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943791) (lf 9002839851673342902292) (lf 16040943791) (lf 16040943791)) (node (lf 3162467) (lf 8560199080687033729084) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10537246859) (lf 94568939159596) (lf 10537246859) (lf 10537246859)) (node (lf 33538661720085) (lf 8855301941074556616748) (lf 33538661720085) (lf 33538661720085)) (node (lf 990909030104334484) (lf 105015306551346) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445854497302812360888) (lf 9002893903664964468772) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698127515) (lf 963877534855512118) (lf 14698127515) (lf 14698127515)) (node (lf 33539064438813) (lf 1080977167783411764) (lf 33539064438813) (lf 33539064438813)) (node (lf 794719) (lf 122609505861712) (lf 794719) (lf 794719)) (node (lf 2105585) (lf 8560136020396645777450) (lf 2105585) (lf 2105585))) (node (node (lf 88255274414894044026257412) (lf 864776894657396764) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 126457663250626) (lf 860290892316508172) (lf 126457663250626) (lf 126457663250626)) (node (lf 15638257831) (lf 7453376395475658784780) (lf 15638257831) (lf 15638257831)) (node (lf 3506491) (lf 7305793456577180106802) (lf 3506491) (lf 3506491))) (node (node (lf 103915460059301) (lf 136347495333928) (lf 103915460059301) (lf 103915460059301)) (node (lf 6510223439) (lf 1044940127917113380) (lf 6510223439) (lf 6510223439)) (node (lf 132507192074449) (lf 9002956945263654748180) (lf 132507192074449) (lf 132507192074449)) (node (lf 3252619) (lf 8117513256112264724548) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1712269) (lf 1008913530458210348) (lf 1712269) (lf 1712269)) (node (lf 135802102669479) (lf 9150593961442522431532) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 1004410481660166204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 8560280132286187012132) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280076) (lf 1008913531397734458) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 532543) (lf 9150539923744552026166) (lf 532543) (lf 532543)) (node (lf 1153045214564942032) (lf 134155384815704) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293453) (lf 1044932977064558640) (lf 3293453) (lf 3293453))) (node (node (lf 1035927981531652258) (lf 8855220867485170778140) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6107553867) (lf 1004392886789505044) (lf 6107553867) (lf 6107553867)) (node (lf 1117024664621465828) (lf 7231862348601457147924) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162443) (lf 7305793459875714990136) (lf 3162443) (lf 3162443))) (node (node (lf 91277957943849737030778894) (lf 963883575726948392) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 50033483997203) (lf 105014501244966) (lf 50033483997203) (lf 50033483997203)) (node (lf 16846315731) (lf 8560036937906308562980) (lf 16846315731) (lf 16846315731)) (node (lf 89620666974236) (lf 945866978328461386) (lf 89620666974236) (lf 89620666974236))))) (node (node (node (node (lf 106663500726410) (lf 1080953531236483100) (lf 106663500726410) (lf 106663500726410)) (node (lf 32439284441139) (lf 7822203208151649861676) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972369477) (lf 105015306240048) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147447) (lf 6936777502612443775012) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004465157) (lf 1008901984982138926) (lf 29139004465157) (lf 29139004465157)) (node (lf 16711622839) (lf 8855301942174068244526) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 122608700555332) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056879) (lf 7453367402570055188518) (lf 1056879) (lf 1056879))) (node (node (lf 86441664369572614215221262) (lf 1008919577168183374) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 140750441922748) (lf 8265123242996786741326) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925283) (lf 7231889365801174908940) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 990899676335603760) (lf 3211559) (lf 3211559))) (node (node (lf 90068884478223274941366282) (lf 837764092583575592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6241787973) (lf 990896931314827284) (lf 6241787973) (lf 6241787973)) (node (lf 1974445) (lf 7231925398996240449556) (lf 1974445) (lf 1974445)) (node (lf 3490135) (lf 7453367414664683094076) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11476770955) (lf 116559171977256) (lf 11476770955) (lf 11476770955)) (node (lf 33538661834789) (lf 8264961094718503436332) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327135043605) (lf 134153237332016) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950943320) (lf 7305757420083579682852) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14429905047) (lf 117660831105076) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109979) (lf 864793387331960884) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241820701) (lf 1044943978019749958) (lf 6241820701) (lf 6241820701)) (node (lf 1958111) (lf 93464394334250) (lf 1958111) (lf 1958111))) (node (node (lf 352291) (lf 1008926176385433690) (lf 352291) (lf 352291)) (node (lf 125358554259650) (lf 107764958093380) (lf 125358554259650) (lf 125358554259650)) (node (lf 2007269) (lf 828739303156154380) (lf 2007269) (lf 2007269)) (node (lf 3326259) (lf 1098993765584617520) (lf 3326259) (lf 3326259))) (node (node (lf 33538393350187) (lf 981880382318559272) (lf 33538393350187) (lf 33538393350187)) (node (lf 131405532717255) (lf 882810541331480612) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 9002857866071852417044) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3285391) (lf 9003002003250161090620) (lf 3285391) (lf 3285391)))) (node (node (node (lf 94568470126730) (lf 878304193461829676) (lf 94568470126730) (lf 94568470126730)) (node (lf 93091568025198314593337380) (lf 8265069181109560524844) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 1098983324385181746) (lf 1761367) (lf 1761367)) (node (lf 1153058410180968632) (lf 8560181053094384680996) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14698111115) (lf 1080963977066709046) (lf 14698111115) (lf 14698111115)) (node (lf 33538661785629) (lf 1117009263874179124) (lf 33538661785629) (lf 33538661785629)) (node (lf 1843423) (lf 122609640079442) (lf 1843423) (lf 1843423)) (node (lf 17249018081) (lf 882798991359115306) (lf 17249018081) (lf 17249018081))) (node (node (lf 1368103) (lf 1116978477548240924) (lf 1368103) (lf 1368103)) (node (lf 5973270597) (lf 909832137485139980) (lf 5973270597) (lf 5973270597)) (node (lf 16577781927) (lf 909804096448970764) (lf 16577781927) (lf 16577781927)) (node (lf 3375425) (lf 9002893911361545863218) (lf 3375425) (lf 3375425))) (node (node (lf 11611234445) (lf 1080963973643681832) (lf 11611234445) (lf 11611234445)) (node (lf 925777) (lf 105014500917286) (lf 925777) (lf 925777)) (node (lf 1153054011731804368) (lf 9003001981259928535060) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3449251) (lf 1098986069003272260) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1812111379) (lf 95668450787374) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 864786790262145070) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288983) (lf 122608163684412) (lf 6510288983) (lf 6510288983)) (node (lf 2056413) (lf 765703202024013862) (lf 2056413) (lf 2056413))) (node (node (lf 103914386186381) (lf 927847087293972544) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581247) (lf 8043735281518988918842) (lf 1581247) (lf 1581247)) (node (lf 942181) (lf 1099005860212703327) (lf 942181) (lf 942181)) (node (lf 3375389) (lf 909828284765110320) (lf 3375389) (lf 3375389))) (node (node (lf 31339370061863) (lf 954848888547082268) (lf 31339370061863) (lf 31339370061863)) (node (lf 50033081278475) (lf 860285395295158292) (lf 50033081278475) (lf 50033081278475)) (node (lf 136355549880550) (lf 8560027921910960783380) (lf 136355549880550) (lf 136355549880550)) (node (lf 3391821) (lf 8117450199120411656248) (lf 3391821) (lf 3391821))) (node (node (lf 1071961176664260774) (lf 963886874261880872) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438002440724053245970) (lf 1044957720237375526) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 6789167521225479897124) (lf 2007157) (lf 2007157)) (node (lf 783715955829489692) (lf 1044946171204403274) (lf 783715955829489692) (lf 783715955829489692))))) (node (node (node (node (lf 2483200005) (lf 94568939094056) (lf 2483200005) (lf 2483200005)) (node (lf 92487031319405306755432466) (lf 9150368781461153497132) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51132995624981) (lf 107758515421232) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130775) (lf 7748434241857140441124) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981059645553156100) (lf 1116988376039227438) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 33539064487979) (lf 8043735274921919152174) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029609626) (lf 1044942878508122180) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 8560181054193896308774) (lf 2105595) (lf 2105595))) (node (node (lf 1826971) (lf 981901277938794580) (lf 1826971) (lf 1826971)) (node (lf 581699) (lf 8265123246295321624660) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 8117333081340843999244) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244331) (lf 108857557303344) (lf 3244331) (lf 3244331))) (node (node (lf 102815948431499) (lf 963864884028997672) (lf 102815948431499) (lf 102815948431499)) (node (lf 12249052440094292082700) (lf 1099000914557960212) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7584211023) (lf 801722103438393364) (lf 7584211023) (lf 7584211023)) (node (lf 3318163) (lf 9002893916859104002108) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624369291) (lf 123156241842216) (lf 13624369291) (lf 13624369291)) (node (lf 64324987412517) (lf 7822257251347178405932) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470319301) (lf 860290894866645042) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445145505848) (lf 8117414159328276348964) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12349259924) (lf 131952334995508) (lf 12349259924) (lf 12349259924)) (node (lf 9224227824150619963546) (lf 1116994970222805044) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733455517) (lf 1004417079669555274) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105473) (lf 6936804527508742930474) (lf 2105473) (lf 2105473))) (node (node (lf 1400995) (lf 1080987068958376032) (lf 1400995) (lf 1400995)) (node (lf 5302181895) (lf 860268902083624972) (lf 5302181895) (lf 5302181895)) (node (lf 16443547813) (lf 7305757406889440149516) (lf 16443547813) (lf 16443547813)) (node (lf 3359031) (lf 1099005860212703280) (lf 3359031) (lf 3359031))) (node (node (lf 33538124898317) (lf 100059182432296) (lf 33538124898317) (lf 33538124898317)) (node (lf 8191291231262545068174) (lf 1004413778584485924) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129454063665) (lf 9002893894868871446548) (lf 62129454063665) (lf 62129454063665)) (node (lf 3457393) (lf 8560181070686570725444) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1171595) (lf 927848737165393964) (lf 1171595) (lf 1171595)) (node (lf 31339772796967) (lf 8043735273822407524396) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 891817741928415288) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13946292525157864652858) (lf 8560199067492894195748) (lf 13946292525157864652858) (lf 13946292525157864652858))) (node (node (lf 33537051025429) (lf 927848738104918074) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953559227) (lf 1080983764853276724) (lf 12953559227) (lf 12953559227)) (node (lf 1843297) (lf 120959097602136) (lf 1843297) (lf 1843297)) (node (lf 17248821441) (lf 936842186887659562) (lf 17248821441) (lf 17248821441))) (node (node (lf 30239724199943) (lf 6862963500321660567580) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047159879) (lf 122604942458892) (lf 7047159879) (lf 7047159879)) (node (lf 8121032807) (lf 990868890010189836) (lf 8121032807) (lf 8121032807)) (node (lf 3506497) (lf 936846584934170674) (lf 3506497) (lf 3506497))) (node (node (lf 12684992653) (lf 927847081589604392) (lf 12684992653) (lf 12684992653)) (node (lf 15101206735) (lf 1004403883113906214) (lf 15101206735) (lf 15101206735)) (node (lf 7852679219) (lf 6567788577942053109796) (lf 7852679219) (lf 7852679219)) (node (lf 3244411) (lf 8117477228414757322822) (lf 3244411) (lf 3244411)))) (node (node (node (lf 10134659219) (lf 837765199141748782) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 6863008546213539004462) (lf 1515577) (lf 1515577)) (node (lf 66526963769429) (lf 1098983325056270396) (lf 66526963769429) (lf 66526963769429)) (node (lf 17248985309) (lf 936839987327270950) (lf 17248985309) (lf 17248985309))) (node (node (lf 121508719730837) (lf 963875884313002048) (lf 121508719730837) (lf 121508719730837)) (node (lf 1581121) (lf 7896161332227578953792) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 6789140486433576091660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 1044936275599491120) (lf 3490077) (lf 3490077))) (node (node (lf 57727649128485) (lf 9150404801462079504412) (lf 57727649128485) (lf 57727649128485)) (node (lf 129206509461643) (lf 846758100181942292) (lf 129206509461643) (lf 129206509461643)) (node (lf 7181262891) (lf 6936741465019331723284) (lf 7181262891) (lf 7181262891)) (node (lf 3440975) (lf 891813887195267128) (lf 3440975) (lf 3440975))) (node (node (lf 26941189365801) (lf 1008923970718318632) (lf 26941189365801) (lf 26941189365801)) (node (lf 133605092925651) (lf 860285396771553322) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434528969722038816768052) (lf 7674611236765148987428) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 819744752848519196) (lf 1044949469739286608) (lf 819744752848519196) (lf 819744752848519196)))))) (node (node (node (node (node (lf 155655) (lf 878307490923020316) (lf 9003002015344788996178) (lf 155655)) (node (lf 62126769446959) (lf 1117015860944044072) (lf 62126769446959) (lf 62126769446959)) (node (lf 8929206034056162730178) (lf 1004411579963850794) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662549) (lf 882795691481890852) (lf 16443662549) (lf 16443662549))) (node (node (lf 14161207443) (lf 927848737299611694) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023607) (lf 7084387489496965791790) (lf 66524816023607) (lf 66524816023607)) (node (lf 104575551798932480008470554) (lf 909834889686761540) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2007261) (lf 6936777503711955402790) (lf 2007261) (lf 2007261))) (node (node (lf 990895282651873420) (lf 1008913531800387648) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 96718788228421268288241712) (lf 9150548936441364922432) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876131) (lf 7674584201973245181964) (lf 1876131) (lf 1876131)) (node (lf 3522847) (lf 103359999082544) (lf 3522847) (lf 3522847))) (node (node (lf 32438747504683) (lf 8043735265026314502172) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478159274122) (lf 1004411578487455764) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 936830091722620948) (lf 16040943787) (lf 16040943787)) (node (lf 3277139) (lf 8560226100085774745656) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4765048839) (lf 10939170856) (lf 4765048839) (lf 4765048839)) (node (lf 1089971177395601554) (lf 954857684640104492) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327672078421) (lf 114362027737136) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577781943) (lf 6936804524210208047140) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 105564055535668) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 8855446057362144362542) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555816989) (lf 1099000917779185732) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056439) (lf 1044926379995103270) (lf 2056439) (lf 2056439))) (node (node (lf 1826959) (lf 1117009268907638868) (lf 1826959) (lf 1826959)) (node (lf 1663171) (lf 8855446079352376918102) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 936825693676109836) (lf 7852564549) (lf 7852564549)) (node (lf 3408175) (lf 1044946171204288560) (lf 3408175) (lf 3408175))) (node (node (lf 6862972516324592599178) (lf 95661001654312) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100949364644900102929465414) (lf 122606552743972) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194319) (lf 7748461254658811691028) (lf 16175194319) (lf 16175194319)) (node (lf 3490145) (lf 8560181066288524214332) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1946263557) (lf 136352529055784) (lf 1946263557) (lf 1946263557)) (node (lf 31339638464533) (lf 7896071249239915102252) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206549) (lf 1004411580500721714) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905641238713) (lf 7674728330355460833316) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537361555) (lf 864791194952532022) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026781) (lf 1116998268757737524) (lf 35738222026781) (lf 35738222026781)) (node (lf 14832803997) (lf 1004423676739420234) (lf 14832803997) (lf 14832803997)) (node (lf 8657969217) (lf 7674692304856976687146) (lf 8657969217) (lf 8657969217))) (node (node (lf 88255274414894044227608610) (lf 783712100156768284) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 127008023109831) (lf 860280996711710732) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040927463) (lf 7453367388276404027404) (lf 16040927463) (lf 16040927463)) (node (lf 3359035) (lf 8117414167024857743410) (lf 3359035) (lf 3359035))) (node (node (lf 11068316686594672508964) (lf 119852807651368) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 663631) (lf 122606553071652) (lf 663631) (lf 663631)) (node (lf 13577380161131920359472) (lf 9002947938064399990804) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3277173) (lf 936856480538820676) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1171597) (lf 981879287706239020) (lf 1171597) (lf 1171597)) (node (lf 93696104730989123407757334) (lf 8855401020266358947884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 999917328870719638) (lf 1098983324787834936) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315739) (lf 990882084149723172) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569869) (lf 981886984287633466) (lf 51131384569869) (lf 51131384569869)) (node (lf 12684992669) (lf 7822257256844736544822) (lf 12684992669) (lf 12684992669)) (node (lf 106390194929471083827036192) (lf 127558314950744) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3293443) (lf 882803388063301680) (lf 3293443) (lf 3293443))) (node (node (lf 100067236438178) (lf 783712100559470620) (lf 100067236438178) (lf 100067236438178)) (node (lf 1477229061658427460) (lf 1098983321835044876) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 8121032745) (lf 6567779561946705330196) (lf 8121032745) (lf 8121032745)) (node (lf 3424585) (lf 846777890921480248) (lf 3424585) (lf 3424585))) (node (node (lf 61026049810471) (lf 1080969471201902632) (lf 61026049810471) (lf 61026049810471)) (node (lf 50033618231379) (lf 1004413778718703654) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 7674593222366639472676) (lf 16443662515) (lf 16443662515)) (node (lf 3506559) (lf 1044943972181147718) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597579) (lf 981891931620196380) (lf 1597579) (lf 1597579)) (node (lf 62126769446953) (lf 6862972516317008347180) (lf 62126769446953) (lf 62126769446953)) (node (lf 8929206034056095482002) (lf 1044940128319766570) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1117027414004498644) (lf 1044925280483147812) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 7748434236364146507923) (lf 963877534318641198) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279119913) (lf 7822284274044454305838) (lf 66524279119913) (lf 66524279119913)) (node (lf 138003542139091) (lf 1004418178778546244) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058959936684220) (lf 9002839861568947552294) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 270351) (lf 954876383787122766) (lf 270351) (lf 270351)) (node (lf 141300197728441) (lf 7896161339924160348238) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892515) (lf 8560036924712169029644) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 909834881834975280) (lf 3309861) (lf 3309861))) (node (node (lf 58827831894059) (lf 783720896249823272) (lf 58827831894059) (lf 58827831894059)) (node (lf 6241738821) (lf 1004418175557320724) (lf 6241738821) (lf 6241738821)) (node (lf 1974507) (lf 1098959680723877908) (lf 1974507) (lf 1974507)) (node (lf 3408215) (lf 1044936275599753272) (lf 3408215) (lf 3408215)))) (node (node (node (lf 5033517067) (lf 105564055535656) (lf 5033517067) (lf 5033517067)) (node (lf 31339638579237) (lf 6863008545114027376684) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610133) (lf 120959097602096) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528306077753) (lf 8560118002699601379364) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1761431) (lf 116559171977268) (lf 1761431) (lf 1761431)) (node (lf 103916399583387) (lf 864791188308672564) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321749) (lf 108858027212870) (lf 6510321749) (lf 6510321749)) (node (lf 2023663) (lf 882798990016774186) (lf 2023663) (lf 2023663))) (node (node (lf 6510092321) (lf 1080981571400237142) (lf 6510092321) (lf 6510092321)) (node (lf 125358554259650) (lf 9150593986731289870426) (lf 125358554259650) (lf 125358554259650)) (node (lf 16443580645) (lf 6936804511016068513804) (lf 16443580645) (lf 16443580645)) (node (lf 3195187) (lf 1098992666072973360) (lf 3195187) (lf 3195187))) (node (node (lf 8633913991695749628042) (lf 927837185984806952) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912858300615) (lf 1004403882979688484) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911055) (lf 7231970434992514236436) (lf 16040911055) (lf 16040911055)) (node (lf 3228003) (lf 936852082492309564) (lf 3228003) (lf 3228003)))) (node (node (node (lf 11610988683) (lf 107213926858796) (lf 11610988683) (lf 11610988683)) (node (lf 64325524299813) (lf 9150449846254446313516) (lf 64325524299813) (lf 64325524299813)) (node (lf 1098995421161226388) (lf 122607492595762) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153058410315284664) (lf 7453376408669798318116) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12550627475) (lf 981891933365026870) (lf 12550627475) (lf 12550627475)) (node (lf 35738221977645) (lf 1117005965339246644) (lf 35738221977645) (lf 35738221977645)) (node (lf 778331) (lf 990906280049344592) (lf 778331) (lf 778331)) (node (lf 2105569) (lf 9002857878166480322602) (lf 2105569) (lf 2105569))) (node (node (lf 11544076450) (lf 954848888546983964) (lf 11544076450) (lf 11544076450)) (node (lf 126458200121538) (lf 882810539720867852) (lf 126458200121538) (lf 126458200121538)) (node (lf 16040911047) (lf 891789697939456012) (lf 16040911047) (lf 16040911047)) (node (lf 3522875) (lf 7453367409167124955186) (lf 3522875) (lf 3522875))) (node (node (lf 11611234469) (lf 864791188308672552) (lf 11611234469) (lf 11611234469)) (node (lf 7583965263) (lf 1098983323445657636) (lf 7583965263) (lf 7583965263)) (node (lf 17248952553) (lf 990873288056700948) (lf 17248952553) (lf 17248952553)) (node (lf 3375481) (lf 9002956971651933814852) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13959807116) (lf 1080958479508570156) (lf 13959807116) (lf 13959807116)) (node (lf 100617327796375) (lf 9150666019036560490540) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348821) (lf 1004411581171810364) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846119099) (lf 9003001990056021557284) (lf 16846119099) (lf 16846119099))) (node (node (lf 86322065875085) (lf 1080966176089964602) (lf 86322065875085) (lf 86322065875085)) (node (lf 516155) (lf 8265105215404137693238) (lf 516155) (lf 516155)) (node (lf 140752589668560) (lf 1098999268176199772) (lf 140752589668560) (lf 140752589668560)) (node (lf 3178773) (lf 1098976173398310960) (lf 3178773) (lf 3178773))) (node (node (lf 26940786663461) (lf 819740897712701468) (lf 26940786663461) (lf 26940786663461)) (node (lf 7181295691) (lf 860278798225293332) (lf 7181295691) (lf 7181295691)) (node (lf 1117024664621465828) (lf 7305649324896429572116) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3260747) (lf 7453367412465659838520) (lf 3260747) (lf 3260747))) (node (node (lf 96218744414351) (lf 1008919572671741992) (lf 96218744414351) (lf 96218744414351)) (node (lf 63227623530515) (lf 122606687289382) (lf 63227623530515) (lf 63227623530515)) (node (lf 16846315699) (lf 9002758795676143108132) (lf 16846315699) (lf 16846315699)) (node (lf 107212853018652) (lf 8117513259410799607882) (lf 107212853018652) (lf 107212853018652))))) (node (node (node (node (lf 1409392645) (lf 1080971123422527516) (lf 1409392645) (lf 1409392645)) (node (lf 32439284424723) (lf 7895990184446622285868) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327403610195) (lf 105015708942384) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986667575) (lf 7231925407792333471780) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801187861) (lf 1008913530592428078) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711688377) (lf 9150449847353957941294) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675210) (lf 990899682979577924) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007727) (lf 7674728331454972461094) (lf 1007727) (lf 1007727))) (node (node (lf 1269911) (lf 1008919579315667022) (lf 1269911) (lf 1269911)) (node (lf 140750441922744) (lf 8855446074954330406990) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990851) (lf 7305676342096147333132) (lf 1990851) (lf 1990851)) (node (lf 3424553) (lf 1044942872669356080) (lf 3424553) (lf 3424553))) (node (node (lf 90068884532266470469812234) (lf 864785690750451752) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5436383245) (lf 990873288258060308) (lf 5436383245) (lf 5436383245)) (node (lf 1876141) (lf 7305712375291212873748) (lf 1876141) (lf 1876141)) (node (lf 3359067) (lf 7748515319844572790844) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13624254603) (lf 116561319460904) (lf 13624254603) (lf 13624254603)) (node (lf 33538661834773) (lf 8855256905078282829868) (lf 33538661834773) (lf 33538661834773)) (node (lf 102762974726248130400518164) (lf 134155384815664) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955258445950943288) (lf 7453331372673524531236) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1237141) (lf 119859854393396) (lf 1237141) (lf 1237141)) (node (lf 7010609527555859234970) (lf 954865381221548084) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101305051) (lf 1044943972181205062) (lf 15101305051) (lf 15101305051)) (node (lf 1958079) (lf 1044928579018031146) (lf 1958079) (lf 1958079))) (node (node (lf 417827) (lf 1080983768276009050) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 12818571352) (lf 1630279) (lf 1630279)) (node (lf 1876165) (lf 8117396131735627300876) (lf 1876165) (lf 1876165)) (node (lf 3375413) (lf 127550328864816) (lf 3375413) (lf 3375413))) (node (node (lf 26941055131661) (lf 1008901980485435432) (lf 26941055131661) (lf 26941055131661)) (node (lf 113813078204559) (lf 1004410480049553444) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 7748515297854340235284) (lf 1974385) (lf 1974385)) (node (lf 3375473) (lf 7453376426261984362564) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1171471) (lf 864785697394393132) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 8855364991469339918380) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106587207) (lf 1099000916571226162) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255332411) (lf 9002902910864219226148) (lf 8255332411) (lf 8255332411))) (node (node (lf 14698373275) (lf 864793393975787578) (lf 14698373275) (lf 14698373275)) (node (lf 11658617006051033448476) (lf 1008923970718318644) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1827035) (lf 990907373118521426) (lf 1827035) (lf 1827035)) (node (lf 17249018049) (lf 7674737340853250474026) (lf 17249018049) (lf 17249018049))) (node (node (lf 30239724216359) (lf 6420241642551826022428) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047012421) (lf 1004413776973873164) (lf 7047012421) (lf 7047012421)) (node (lf 15503777959) (lf 8560199054298754662412) (lf 15503777959) (lf 15503777959)) (node (lf 3408193) (lf 7674737345251296985138) (lf 3408193) (lf 3408193))) (node (node (lf 103915460010125) (lf 1116992771199516712) (lf 103915460010125) (lf 103915460010125)) (node (lf 7584096337) (lf 860285396503117862) (lf 7584096337) (lf 7584096337)) (node (lf 1990771) (lf 9003056024455457079316) (lf 1990771) (lf 1990771)) (node (lf 3539321) (lf 9003002007648207601732) (lf 3539321) (lf 3539321)))) (node (node (node (lf 3422724115) (lf 107214061076526) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 954858784151732270) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769431) (lf 990896933999181884) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056381) (lf 801731996492890150) (lf 2056381) (lf 2056381))) (node (node (lf 121508719730843) (lf 927848738507571264) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564859) (lf 8265105217603160948794) (lf 1564859) (lf 1564859)) (node (lf 876647) (lf 6125057699778824273932) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 936849882931986480) (lf 3391773) (lf 3391773))) (node (node (lf 57727649128487) (lf 1080949679992504348) (lf 57727649128487) (lf 57727649128487)) (node (lf 58829979607051) (lf 1004400583371014164) (lf 58829979607051) (lf 58829979607051)) (node (lf 136355549880548) (lf 9002749779680795328532) (lf 136355549880548) (lf 136355549880548)) (node (lf 3457357) (lf 8560172056890246201400) (lf 3457357) (lf 3457357))) (node (node (lf 1071961176664260750) (lf 1008922871206674472) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438020455122562727954) (lf 1098983323579875366) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528306159669) (lf 6936741473815424745508) (lf 66528306159669) (lf 66528306159669)) (node (lf 878297595318222876) (lf 1098989367538155594) (lf 878297595318222876) (lf 878297595318222876))))) (node (node (node (node (lf 4630683653) (lf 94562496643112) (lf 4630683653) (lf 4630683653)) (node (lf 102816619585683) (lf 819749693805723692) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135158341) (lf 122608700391472) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130743) (lf 801730899531415588) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312403) (lf 1116999921649516590) (lf 10537312403) (lf 10537312403)) (node (lf 32439015923739) (lf 8265096203806836424750) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956382669815962) (lf 1044942872669577284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 909818390100131878) (lf 2105591) (lf 2105591))) (node (node (lf 1237135) (lf 981901280086278228) (lf 1237135) (lf 1237135)) (node (lf 614467) (lf 9150666041026793046100) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 828739301008605196) (lf 1876069) (lf 1876069)) (node (lf 3326251) (lf 1044943972181000240) (lf 3326251) (lf 3326251))) (node (node (lf 129204227498123) (lf 981879282806915112) (lf 129204227498123) (lf 129204227498123)) (node (lf 1495245659191197708) (lf 860278799299035172) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 7584210991) (lf 8560090972305744085012) (lf 7584210991) (lf 7584210991)) (node (lf 3375457) (lf 7453376421863937851452) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13624500363) (lf 123158389325864) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412501) (lf 8264979109117012951084) (lf 64324987412501) (lf 64324987412501)) (node (lf 117112149942421) (lf 846774592856358962) (lf 117112149942421) (lf 117112149942421)) (node (lf 113643749955257345633878072) (lf 8560136017098110894116) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1269787) (lf 131954482479156) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 954868679756480564) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853149) (lf 1004418179181199434) (lf 14832853149) (lf 14832853149)) (node (lf 8658034801) (lf 9002839863767970807850) (lf 8658034801) (lf 8658034801))) (node (node (lf 1466531) (lf 1117015863829921888) (lf 1466531) (lf 1466531)) (node (lf 6912925767) (lf 1004384090159480844) (lf 6912925767) (lf 6912925767)) (node (lf 15369543845) (lf 7748479264659274694668) (lf 15369543845) (lf 15369543845)) (node (lf 3408183) (lf 6936804531906789441586) (lf 3408183) (lf 3408183))) (node (node (lf 33538393350181) (lf 102258474123304) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781650092566125297806) (lf 936853736860024868) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577380161132323209296) (lf 9002902902068126203924) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3482023) (lf 7674755369545411149892) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1433743) (lf 954857689941966892) (lf 1433743) (lf 1433743)) (node (lf 30239992635415) (lf 8265096202707324796972) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215052822) (lf 1004411580903374904) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056435) (lf 936838888352776228) (lf 2056435) (lf 2056435))) (node (node (lf 33537319477269) (lf 954865386523361338) (lf 33537319477269) (lf 33537319477269)) (node (lf 12685107373) (lf 1117012562409111604) (lf 12685107373) (lf 12685107373)) (node (lf 106390194929471084095537232) (lf 120952655151192) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3162371) (lf 8560226092389193351210) (lf 3162371) (lf 3162371))) (node (node (lf 56628540203047) (lf 7084324429206577840156) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973352517) (lf 990896930777956364) (lf 5973352517) (lf 5973352517)) (node (lf 8121032805) (lf 1044912086343942156) (lf 8121032805) (lf 8121032805)) (node (lf 3522881) (lf 9002947954557074407474) (lf 3522881) (lf 3522881))) (node (node (lf 846771849111306380) (lf 954868679756480552) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16174948559) (lf 882810541465698342) (lf 16174948559) (lf 16174948559)) (node (lf 7718199347) (lf 6789149506826970382372) (lf 7718199347) (lf 7718199347)) (node (lf 3416479) (lf 9002920943954426413126) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10403094675) (lf 878304193596047406) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558581) (lf 7084369475098456277038) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120901717) (lf 1099000917242314812) (lf 8120901717) (lf 8120901717)) (node (lf 17248985277) (lf 91265371078694) (lf 17248985277) (lf 17248985277))) (node (node (lf 121508719730829) (lf 963877535526600768) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738222010417) (lf 8855392024062220468288) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892581) (lf 6936714439023520940044) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 1098979471933243440) (lf 3522845) (lf 3522845))) (node (node (lf 57728185999397) (lf 7084387479601361141788) (lf 57728185999397) (lf 57728185999397)) (node (lf 1053962173398212802) (lf 1004406080929234964) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1958123) (lf 801722100888240148) (lf 1958123) (lf 1958123)) (node (lf 3457359) (lf 8560181064089500958776) (lf 3457359) (lf 3457359))) (node (node (lf 35737416622125) (lf 1080981565829988392) (lf 35737416622125) (lf 35737416622125)) (node (lf 118211795902611) (lf 860290894329774122) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724904574675183108148) (lf 8560054952304818077732) (lf 13724904574675183108148) (lf 13724904574675183108148)) (node (lf 878301993364799516) (lf 1098992666073038928) (lf 878301993364799516) (lf 878301993364799516)))))))
set_option maxRecDepth 524288 in
private def p26619 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xca420441678276059a1a7c325069d11b626c846c88d71364235446989b211a2139c2f904e509de17c8276845704fc1154225827e0892114c13f045106be09e81ae869b0c941a64349864a0d221a5c32506950e0e1938382870b0c9c1c2440d86521032232c4d908c9119e26c846686270bd418944eb89aa13aa24fc4d7093d126e26b849a8933135c24c449d89ae127280bc327202d13a626a84e889db13542764351864a0d42865c29521e5432629c90caa1830ca486050b3827a42ca28dc51b219143f629e8004a08f1364823505f827e417a81cc13b207107de2d485d482d7059c0b5855103ed43ee04180a4862f0bd405d83168de71e7437980988e2f1f5438b47958f521e523a0c7d50e8140d681a821aa1f3163c2c9851c86a3155c1a8406380c6005287bc505204143d62868168a1e70be430f80ad04ed43c626686c909c543be26084eaa1db43b420b842f085636da868c2c721a143b68768423083e36e2876cdc9086a3f2a875c663097e1a3a205c3290815434625890d0a1d30bec02f903ca13304ac16380c101d51e3e06a805d0251117636084d121c20f9c3cb87990fc61f7c3cf878f2132043422e50e78a5a15ca872c6c108fa12c480390e3825a1bfe3d580eb0ec21bfa868c12f21a14386062865b07ce122286fc6650571139e26684e6a1bb15342b950db8b4a168c28e50d985f202b413950d78f461f4e3ea87d2a00f133409684b109c53f5e2a6856e9f9f36f47ea84191f9d37566ea8fd70842401a205c5f1081543561948323089d014606480510201434e26c909f02d618942354f359e32363c2108f348817023420550d1899a1b24271906b0615433e48682c711e54336193858d0a39432e0ed9020a19314340b550c789aa1b3c27542bb85ee0aea38fc7530e3d4316041840ca18742fc0b550c189ae136420350bf8aaa154435d421b826e086a85ec665057542ee194840aa17302b413c42bd85ee0af285bc2f70cca0af285ac0cb020d42ce2c6803f035942c6029806e83f30bec0fc431185ea0c420a9c1390a7a054a0c8c13500560642857c1f5215b16c42d6851ca1571b7418b50a98d4e1a7432950a7815e11a2852c2f70bc6179c15c4197826a00bc0cb50a380f20074129842320824122850c79d0de5427e2ab9076a13b025c075509b8a5a153432f509988fa138a1dfc4d507ba01841df509785ea1b7418950958dba0c52849c05f00dd4246172908f8da20c52846c5dd085e01dc04c821b0e5a1bba845c65f0d961aea844c32509b613641a850878dba13ba324c6430c921aea842c02f03291cb63ec872ca1070234207426585e20992840c5332041419e1769066a0ff09a483b507d806e0e0283dc7550e4b1f8c39240e9899a1394074876d8f421bde3ef86f68cc31db43bc465f8cc2197c28e4169827605a283cc037070541de09d816aa0eb0bd418b50738186122a838c59f040a1712819c4db00ca40ca837c037070941b6266812f20ce1394835c75d0f4f1ea43d3506985e20a14833c12f0619419632d80c50549130e26a84c309d5418e26b82f70cde1aea830c60b0d1d417e2f8808d044d41762f0851d0c36183a82dc23f086a01dc04d50598a4a052a82bc03b0a1e143428481af20a3033c00a451f8a3e14b47c746558cca1aea328c6550d3e194228fc5371ee6147c28284ff20ae3e0401b8d35072e414282bc5371ee60e441c490568de305f40d981488dc3141427f834c8a3f14d47c885391c561b8428f85371ee51b9620880988dc3141c2828253047a36a47a080810029147e28f870d0dca1bc429c8e2b004214d47c885070a0a005403886e11b5210d404c46e180e21c243708785063614d47c8808101063d047c485dd083e0fd422a905a8a3f14e471580210262147c82c814aa0b7141427f8357069e3df282cc17d1df5415e69a905580da3e12828c35720a23e12829c70d0dca1f1c2ff50519efa0ebc1a6504f80f20262826c0b70251412e2e785c90d75412629482530299411e31480b508d1411604d870d20871ed437850418e1a1b943788098a07f190432286baa07b16a40fc503b8cc6126a277c4d509dd40de1939036a0731534135816aa06f163401f838280fb01fc03e8128a06b1cb43ec87c4a06716cc1df503185f607da7bac13f1ee940be26d83be8edb1f8c3db47638fb21db20a8c6e10ec5001609c815080030014000854502c51dde3df8776a04b0c8c81247198fb21c62816c0af02511e1e3728786a05714c481347db8ba215c2199c3230a7e0cca397c53f20411c5638a87db0e5d40a63ed8714a04f0c8c19950258a76112419a41f385f607ca811c7150fb61c6a389c7d90e251c763e6871ca04304e40a9501f8166005280ec0b10029406e0558014862b0bd418a50198cc6033424d4f838a5a1752185c2ed06152bae040822693af2bac146827f0516275a575cf8315d60a044f44f8385060a3c4e74af185922bc27bac0810bce089a7b7cf6f1eea0e447c14f6f87260e647b75017819203341c250158d461a8419283270785404e09d850d02d905260988148a01f404c80790151c8208bc7a55013a026091411682411c49404680882450482384280ac23304923852807d00f2027404c11c824f1c25404e71882351e894046701824f1dfd403e7138f3f047a3daa6e5c415084a372a806c12f0611) (q (ReplayFast.packedGroup 6 0x44ee337849ea273013c00a513788ea0ce430b91358152117a899c0ad04ed44b66838d190366349a885c59f040e442a88fc05f033240c2885d12b15ab44342e141cb81ae12720e4d10b15c6273416081c912f20b941738ac7145a082456a41c9a25a072436681cb22162b8c4e682c1025a12cc88f8ac70d924474272817b0f561d7c3b0511fa2162b8c259812d225a072416082e305ba28b455e8049018203b437a86f70e8e1e842728691223d44c61048203145a29ec897c05f216144b688583d315c5447e1538185030e447a085c10b054d449e1f09124a217442c0e491258db213ba88ac54d02d1442e1f081c8a15f13142764f3b8b4e01842ea8f83215e0f023dcc0cd09391c862ce83aa8b8f155c1a741c983921a8434e86bd15ca273416085c715c60f5c88586850da244545638979025e447417082e7061612943ad8adf0f7a03342e1849d0b3a167c8598acf14f6019481845c78d9e072657289cd0582442c0e4897905ca449456341c9939a2b94885856507aa0b040e48ac722561d6c3de85c083930b8c516804905c628b416e8abd05822734572910b0aca0f542e087b90e4207240c38a7b030a1edc3929127206216b42d985b10aea34b4346859920f23cec29b8f27071e3c5a2e0c5c70d2a1702895c12b22514456160812d0966139488e87a1158e1bdc88a51298d8e0c2a893c05700be29ec2cf818703d1071e09786c906161d5c39081c683970b040e582e5158e27341738a2d04124496887912395c62b5609786c906161d743d383d309ce447423d8475094a2b5456d8adf224313641fd9018a233017c818510f898a13aa391c6c90615072e4bc910f15c612cc0e546fb8eda03b20e5c979221e2b8c09682c122320f4c88e8ac705c60b745168abd0092030407686fb0e46072a88fca7b21df017c877511d8d920c2c88dd06b09c944664bc910f15c604b44e682c122162b941e99119145a082402481fd158e29ec16e805f0b522af481880c1030a03b437a86f70e8e1e84153869109c944664e6910b0b2a2b9288bc0ad0179445617182dd145a2af402480c101d9444e01b8054a223167419c83aca21f1a34275510d8ebe1f0a885c20f04162b1c1718a2ca2134404273510786720da2882c3c507c20f745728acf0aca16742e2510389ca44063d387c0a1df16a481850e18b6640c2869c20f07c22b92861c5a103d542e62a69076a15f152c2b94f35a1da3cd2855c1d7029d428e298832ea1370bd4855471f8e3e1c1a846c533000942163d7879ea0e7033456f47058dce1c12836c52d0add1ec608a87b0a0d3169c1e050618b4e175282dc2a70e9e1eaa82cc08d0be208a20b5c13b02d51176309845ca0930be485c500d85f642ba7e7c13b21851fa609b908c81d304b407447e78276434a3f2d0ed1f9d1f8e176906c8fc31354877478f89ae1e3a3efc4cf21c11f7609d909a8fb304c485147d58afa42123e6c4cf20e51f1e00e90488f7f04c482c47a98d9241a23cec01f20b51e0636590608de31494378414582620512186c2ed061907a617981e8832704d40c94195826a06521bcc31f06f1139626684e484cf0bc41334161826605820b1c13302c507ae17981ea84c70bc413141ed85e607b20a5c1310295051e0988146829b04c40a6421d826e08723b0c2ed20190c261768308860f0bb4183430585da0c121fac32107e90d1618e834487f30c841fc43f386420fca243c4cf090d122e267848a8757134c1d54485899e1212381c7610e051d7e3b0875e8e9f1d843a747458ec21d1208ac7a902291bf63d486fc8ed71ea43c047538f521daa004c75300111c463a987108e6b1d4c39a46e78f3a1b9a376c79d0dd91ef63df87bc8eff1efc3bf47698f7e1da2391c7bf0e451e2e3ea878a8e771f5439d47918faa1e423b3c7d50ecd1e663ef87988eeb1f7c3ba47498fbe1d2239cc7df0e711c863ef87208f5f1f8c3d746e98fc61ba23cbc7e30f2d1e363f1878c8ef31f8c3bc47478fc61d1a39ec7e30e791ed63da87c68ea31ed43a8465d8f9a1972395c7cd0e551bae3e686ea8f5b1f643d646df8fb21b7a3c2c7d90f091a6e3f4869a8f671f9434d47b18fce1a6a3d7c7e10d3519763ee865c89fb1ebc27e47ad8f5a13f2383c7b309f91c163d884fc822b1c1408a47038e0e0452380c70302291ba6380811480131ba400446e78dce0022371c6e300111b7e36f8008a1ff111419742a385de0a8a152c2ef05490a9e17782a68913133c244445f89a2117a1d4c4d307510e9e26983a6875b134c1d643f786420fda271c4cd09c5137e26684de89c313342704dcb885a372a878c12f21e1437e17b90dea077135c81d50a789b2429a866c13d219942f617b90bca18b0ca486250678d92419a0cbc57d032d41f6193907ca10717c4841506f864e41ba832c2ef20c941e61939078a07b0bec81e5019897e40620fac2fb03e907ee17d81fa829f04e40a743c389b60f0a0d3c13d034d06ae09e81aa835304f40d44335864e0cd224bc4d7092d0cc61918330865f0c8c1974387864e0e1a1c0c32707010dfe193837e95d704fc57543bd89b60ef21ddc4db07750f0626d83c084eb0be413a427985f209e213dc2f904f5101e1948406857f0bdc15f42b985ee0ae215bc2f7056d05b609d816c835b04f40d64223827e088a113c13f044d103e194840e8813) (ReplayFast.packedGroup 6 0x46a61018bd4a34b0bdc17c91a4a34f2fcc3238bf6a34b089469385030bce2dbc0028bf704a62e7a8d1c2f905f6059a834c3df20d107d609e813b03e946861f3836d09523fba2f5c5ef0bd5230e30a82150506098a031c01500c6230a8cfc01d0289467629d9026a3371b641f084eca33302bc275869f08d518d630984790c69465e1ee91958d4213ba8b3c05b22cd464e06b866f09354646365860b0c9d463e02e8014a31b1b54275518b894a0db41e48feaa313185c0548266a30f1d243d951818e221c1a8bec6d720e945ee09680c3094e45e637d84e28aef04b42bb50b3a16604f424f803b01a206b42898014a2eb02d423651738c2618e2043c08b010e04a28b7c2f7019604a28b6c0cb0579459634e86690cda3e0c28e515f83762e928a5ce051a4206ec7564adf81522b7a8a4cd27201d1c8e0c382c50cb6031439182a70e921d5a898c035224b16140d541e9a0f607a2891c1ab007200d4037511f85c245ba54dc3cd153544760978722a223032c85e50b58bce183a3a6c4c5216915de060865b094e0a9c3a680ec8aeb15d427f8576a20b032c8ba50e18152185c08a874304c9434e0508014a16f0fec2345051a0a203441114ae38b662b8a828d05f20a20892857c6dd09d541ce2c581aca0a317bc24d4f278efe1e9277cc21520c9349e0408222985302d42354ae580c607e2571c06503f12b7e30b8264958f452c3be4abd8e061e0a53dc0d1025128b624e89cd823240ba3a6c6fd0e99230e0cd90308f53046424e41c980ca4382073c3c509dd031e17b916480d3031c5728069078a0f4c77c40c787aa01a603480c701ce072456391311399072606381c922c629ec3d48ae4918304bc88e40c781ce01a40e488c3118230a46138f0514f628b48bc8ac7058a2af40658665057642dc063804d0b0a06ac02f8129010a0052063c0c700dd2b3e02e806e94f70724073805300d242c446188c1018f017406340e78392039c8478ac7159e0724073908f0b2a45ec57240e781ce3c9a4bcc0d320a1039e56f80e712f207248478ac7058e2af40348c271852230c460804f2036019c8af812881cf25e40e4908f158e0b1c55e80691a4e039c53d8ae315671b3c2774a7b80d219940e4908f158e230c46086c90fc627341428ab300de046402e8a7b05753c9e516897900d207248478f0505a62b1a77cd12515c52b7e03481c91e092b6e3c887a295ab1e643d047c3861603b437e875c89731b3c857406980d212e40e49163158e1f0c567ca2d04122732063c015018e027c08044b980d20f8457181c922c62b1c097806907c22b8c0e49163158e1b241ef88c311821f0c5168acf12f22b541628abd019642f433290b7206e12e40d089cd14f62acc14c905f050a127c77c87e322923bd253dc21f002912e60e48a2d00d20f845718acf12f22b541628abd019642dc53d84b9009a163c0d54ad580d20f8489144b980d20f8457186c920e613943cf877909712b3e25982d322391f0e2ca8068897301a41ef8acf00b645a48b984bf15bd072e06b90b680d345f456381cb00d2434c4e641cb95ca45f456386c700d2072c25c87790f6e44144e644b9a2fa2b1c0958979021e2b9403483dd159e167488883ad07562b6c19b836b06da02bc56f846b019a12e4353849c83972b948be8ac70d8e01a41ee8acf0b3a13540e488c31182072c53d82fb00be2b5451685c30f861b3c3af912905a60b144bc8abd098a032c85a866502520aec082804d22da1a3a56ac0692302072c53d8ae522fa2b1c363806907ba2b3c0e489cd0aca44143e1875f22520b1c55e911f033216c485b857501ae034c56f838106da3c9a0e5cae522fa2b1c363806907ba2b3c56a81cb2303443c4bc41cb80d20f74567805b15ca45f456386c70b3a44ac1638abd03961de43db85c295ab167456a517d80d2072484a406980d22b948bc917b958e083c4e65175833242da8afc0cf22711ea68ba8a2c80d32b8c034812f158e04b48be406995ca2b8c8c0897922f22b1c36287a9145a45ec0e488c311821f043e187a70ebe139439184a520e60b1456f804d00d22af426b80cd2032198c17b81290576407482f47a995ca2b8c8c0897922f22b1c36288c31182014c83984e50f561d7c8af8a7b05f6017c4e687a9156602b41f184db230b04a48c1c0c7019200528afc6c509ca1e943de915ea0e707248395181a2f22b1c36284b309ca44743d282c705a61ef455e8a2d0d8a460453d911f0b36170a8c0c6c522bf167c8af85c4a2ff033c094507389421294839517da12225e28bdd15f0b8145e60e4908ea2ef02bc2355175841627328b9c1c9216a041c55e80bf019a2b7c8b4914122e31e643bd516f819642da8b6d01d1ee934ae6958d23071e34928b5c6210d7545a61b691678b420eaa8b2c669057617ae2f586baa2c71b6c18a51618b4207a28afc565139945763ae87a709cd456e8ad839907263c3a8adcf1507223c92839d073020d456636f87090299455e06082c701d945562c281a8a2a714ec1974d1983823462816c4d92059454636d85d4a29f1da43d2514d813e00528a5c79108bd443e367910ea2230f748888acea293120c56f5109a212170a8a3c3fb214d072e33281caa28b07cc0fc85ad0359072e1d5836b06da2b7c25b81caa28712dc27551418cb60db4245513f80b60eb289ec3c509d9))) (q (q (ReplayFast.packedGroup 6 0xbdc17d815e805301dc18d896f16b22e8c014829d17522d1a014c31b0bae04cc17b82fb14e6057436f802923b12ea62eb813305ee0bec17a8219058e29d40afc15f02ba1c1c36f8579005206ba5d1c97516d710b45ad4b5985ee0bd45108a23058e256257ac1b1037245545a34a718f3a108c5388af4968306c40dc8be918012bd62118c43046a175c17b82fb23c6300414e91e514e52ab60f18c2c950b175c0a5814d02de06c40dc8be917f529fe0f18b7294e30bdc5388a8516ea08d455b829d14fd2a16295802105ee0bd41268ab7157e0b14163814d0e1e428404e4a7194e22dd42168c4c94e329c453f84350866478c6088687181529fe8f18b7094e308d414e82f705f22ab42eb89bf85f629cc0ab89be8faf1d7c3eb479d88462ea45a0879d14e22dac5d882370bae0bdc17d91e317460a7453f4a7188462ed453880bb175929fe8db8a728f3b108c5d48bb516820bdc17a879d16d61f2607c81dd05d11e765a08a7f0f3a1f243448bcf0bba08fc57a479da1421e743448bce8f3b0bdc17a879d150a036c1744af58a4e17fa542c1dd168129fe5428bc10822474c5e480ff0d162f3c21a90fb16d529c65a08a7f175229c45d8822d0bae097417c82f5155e0bfc5d24a719752175c12e82f705f20bec17a91d317921a2c07f8bcf05d208cc0e88a71236e2e8a542c415178925be17b82f905ea2ab455782c712dd29fe5d485d704ba2d045428527179e2bd41188a7f16d52bd68f18ba315ea0a743448bb095eb0bdc17c8aac950b2ea457a8b4116d62d6453fc5d704ba0bdc17c82fb05ea08b41198bb1179e03e417481d117462e940f18a7f15020a343058a8496b32dac2eb825d04fa1a943598bbf00f62f045ac8bcf17a62f125dfcb6b0bae09745df8c27179e47bc8d34c278bae097461351ef888e0e545e44bbf968201b45df51a785f22ac2613c5dd04361cb43e285fd0c622f125acc2f908822ac257ac09116b12a760b084f90435108e21191a7168246ac17b82f905f6088c6938225001614442f381af1746309c5e08bb516d6108417b86b905f60bd40ee82e901fe40645e48451236a2eec2418af5153a061c52e4c2785ee144417d81af17462f3c5e08bb516d610842eb8bb104a2309c8dbc1e31749309e17b82fb05ea29dc5398a7508a20b1c2638966971b1c4c0b144238426108c295852923912d6613e91b6884747bc01091ed2356309c5c68b59167a108c8df8b66971b2e3403691ab237e008409086a50d6611a422784ef23e633a4669842384a6108c0a551f3885a27d423a89f6971b01b45c6835f17211c7e296871e984f175c0b78b490bae05bc0368c2706be30b28f7d1ed169e47bc5c051f182de306a211c42300f241028f7cc1b042646ac64691ef03621f6410991c8a3df2fa460081b30fb247228f6c2f705f2349a0c7c15f031e1eb28e3c2f705f6471a8f5c41f0bf947a631785fca3cf30048f2c1e31835478e17b82fb0b0a471a8f0cb4f03763002391c1ff0e45477e2f290baa3b30bdc17d91d8a3bb03e402a51db805600b460091c5190d47660ef8585035d1c7e2e8856c832f15f438f8196a3af073c8aa45d7a346175a8eac2f705f2020411551d3884a2f12576c28515d941e62c19078a3a319348e7c62f00d147362f28083088242ea8e5c2f905ea2fb28e4c2f705f2328c8d48c42a38f00d40d751c585ee0bec8e1c58d007e06ba8e0c6df0e12052a8dfc2f705f246a28dcc521047e17748d746ad8d5a046c21e84430935338e8dc91bf19d218bc67151bf8c6618c467951b998c231943168c66a36b160c83751b3891a41ba8d8d041029946be316842f0bf946b629d8443065d46ae17b82f9011a17c41154be985ee0bec5f4515585ee0bec8aa51a98bce0892375c6eb0e154696297860e97ef03ec0524bf38c5a01a25f4c035034d1bce00e86f297bf1a94359865297af152c1a74bd38c9e18c40344b9f8bbe01ec1fa4b6f8d4a1acc32746f3a082052a2ebc2f705f21bcc5cf8bd317ae089482f8d27234a179c5f48b6f0bae2fdc0d887d897b705342fe8bd58f6a1c325e9c6f3173e46ac5ea45d785f20bec2eb8a7105ee2ab450f818722aa2f4a5eac2f90bae0bd455789bd05f62f52379d0fd234e2f5c1998bdf0bae2fdc5ed8b6f237e007c21a8bf30bba086c3798732a34f0bdc17c82250a0600125f9d1a5047e2f5a5edcbf705ee0be417a8d2723622f5c00282330a662f6c5f6d1af05312f568d48a708baf46cc8da8b9f23722fb405d8b6f17aa175c2928529234d2f56208842d085e2f7c8a98bf68baf46e405d8b6f237e46d45cf801d236618ac8d680992086428438687c90296175c5eb8bd517ee17742fe4bd5a37246d45cf91b30c8e2fcc0be8bd48baf0bdc17c82250bae179c2fe8bf6a37f0bdc17c807100ee088c5eb51b9a3661a94359864f17b646d45cf91b902f62f528dcd1b7235a46cc35286b30ca614bc8dc89c909d6111c19789c3065a2f7a8dec5e5218946e65f691ad237246ee23d89c2a373182c8d951b7824202f28dad0fd23661a94359908d0c9546ce8d682f905ea01a414c8bdb050e0a244e051b197ee0be417a80050a662fcc8d78069053218bc5ed51af8d4a1acc32551ad8d4a0be435982f5234a2f5c8d68b9f21fa2fdc1198bdb000a0a64299864aa35b46945eb91ab845e08ec5ed80bb16dd) (ReplayFast.packedGroup 6 0x323c62a8ca7063e176c3d6837106de294a695c0190a4a07040be8148991b0d8c6464c7d89aa136c1f18c7c99df06c40a74ce787c632f2661cb131716330c1c88b451779330e5d88b45176d32e65ba8bb8994316140d64c9788762d2a648c5450a862e865d083511771323664a8c358722330a5c5cc35171531f6021812700dd30d65b3839117092c4e5898c3498ef0d745ba8b8696272c4c1c98bbf19860d745ba8ca897cf136426d85450a862f9c1a88ca8957b2af41d54c5589b2136c2a2854317c60d446424c3d89b2136c5f783511961304605d8c6896a7136426d8bf906a232ea592c4d909ae2d4a589cc11177e331c5898bfd19352c4e5df8cf10d461ac421f8cd90c9633843168c3d09b2135c26d8b2506da2c4a29fc53f065d31460e08c30984f136426d85450a862fc41a88cb2982330d48128c11184e0e4c6084c4ba202170a608cc11198d30f622b8b75196530d65cc83931715309e1c88c9a98230e646444c0b8bce2ffe040822897fb0d8c6704be984d23dd25e9c4d709b641f25e7d0d70c79054e0eb8152978310f45a64bbf96ce32846738b7506aa32e25d8c53721fd10fe21f8b4a975311142644ba389ae136c01f858d070d2e6e2f382288d2b1a542724b7b89b2135c5a34b7589b2136c1a54b718246111405e4b6b80b645820f4c05b0b4207a25b3c537204d171688085c496cb196c8c38ef896bf04342734b538106103a573cae716c92d2e26c84d716952d362f290c09697020c2044b478652420a5a2c53900092d065a9835116892cf60ec814e9677135c26d8af58b060dfa573c4d909b60d5c1a58b529587456c6954ab9852e41d254ed0d70c712a2621e832e95031b4c32946558d9a195253fc29b035926fe2b885730b4e19224b7c54d20fd1d362a5834c8dc7071437147318c5615ca38ec24f038a053238ac663092d1c4e0dd87d88e0716142cc46e3849a0384822814c89eb160c1c142198a1205a20c9c58d0709063612785fe831740a4371415d815e119a0adc62922e9056627f83af06990396170874c81bf067406982b681bb01ec11a821d031a053204ec4f50299026e005805480b331dc11a8c5080531e74211802908220564010852b0316016404e8b4b167a2d3457a823b00ee053438790a116be026a04ec09d01ba08d411d8b7a81bb02742958021082203745bd8bb114e1037604e852b00421044542870f2142037403b809881bb175c17b82fb0e250276295802116ea30f41268a850e1e4284208809d01ca314421c904f1895016629580210822046c0ad819300b230f462a8a850e1e1c3485087b501ba25bc263810481bb037461e8b7508220bd406f80e5058e314430084c1189a120456140df813a2dd206ec5d705ee26fa02cc52b00420c6c20885d705ee0bac17d82f504322e6c63e8b3b00ee2a14384870f0e22428404d80db01ca037c06e896f19de097c38a8ab514e6057402c84c10e062ae43d583d30d92139238ac0db12de0a745d48c108433175c17b82fb04322dec389d1e316e20a7453f8a72843314ac01080770432410453842198bba14ac01090531509064e0ad852b00422d2c5a68af516ce05342ee9052813b104404e418b80520626344815f8d1a114a0adcae716ea094c62a4159805210443ce842318862d3c5c081590476175c3448ca30bba47c40af41599886175c5c0815900ee08ec00e8c6b02b62a1427984f523c630040dc829d233e08740ab87310e3a064a0adcc43170201dc11d801d082241020acc5d723e201dc11d801d042e328c0ac8c6b02b62d040a2415b80ee1044384870f0e5a428410d809b0bbe03946468439192d056600e823b00ee175c0c4818a80531e74014815902b6324210bc5290bba052c10d818d8e5a1c220c5c18b0e12052c27a84f104361c540b0418b8e261cb454e41899502479a0adcb4f0846310c5c0823b05f6056c0c68a768267062c0c48132831b2a0460091e50bad057e00e852920a6052a0adcb81085e10a4651868b192d0566014879d0846085c59e8b6b08462d2c0c68b4700ee08ec29580210636175c17b82f905f62ac455b8a770432055c0a587090e22057a099c13302b2056c382418d80ee08ec5b585d705ee0be417d8ab1156e063453b4217842e2e8c2198a889747085c5d1842d19ba10d4216868b19d12e8e5ca868b173610ac5c84a89884a2e423e1c12b0f85085e540821716e22a045fe823b15120bec17a8abf14ee289c0ff8bfa95132a045fe8077047614ac01081b123612a060e88be8842f085c3448b7518aa094c60a85d705f6078c53b42178d12085c5738a810d122b9c295802106362e8c0d98c34950301dc29580210636175c09982f705f617745d887c7029606c4540815902b6055c544818903161c125d8c0772081085e573852b00420c6c5d8821703662dca10bca810bae0bdc17d8a3d142a085c0c6c18d02b92b9e11e823b173505762958021063604cc0ab815d23812a0617b82f905f62b9c540818714652ec60d88ba3829a063c38440298f3a108c0148c6b169a00842958c3d16f608ec53887090636478c5ff818f086610d463b868718f9063e2eb813305ee0be417d8ab1156e29dc10c818e94e3175c0a5816f183100a63ce8423023629c45a78b4b167a0404010852b046a2bd40a687090e2200a25afc0e50d0e2d7a0afc5d70266)) (q (ReplayFast.packedGroup 6 0x94c7ad4be597ca3d941298d9e97cb08f411d8dd697bb175c0b9817118c92f568dd89c88a6743f4002853323952ec608e811b0bd608a25d0c4db00c204a25cfc4a709c51a6623b8698965313342688b2884af085412b4b8b85c6423a5a6c5ab0a392d2e354902e8fc71b243f14b418b3a0eb2592c03503592b86365864a95bb1e3c00a8a7b89ae29ea56cc6d715712b361f0806e94ff1064217842d194e2d346474733825a03b2372c12b22ad1a6636091728bfb1eac3af90668b7b094c11f8baa80e34674038457988ae2e7a038cb1300e1122624486990dd115162f2840e8a831f4c31c43d193d627dc1e889f8887f14240d4443d887a2eac1268c40887b08ec11b8bb286e70dcc5f743f180ee177481a91b884d309a483f850b0a810dce1ae807086a30d441b983f1194e10bc64a43f1886a10b4676437386e60d442088b4d191e10b466a437386a2108420c8c9486a31044198421789b2136c5d0407196ea01c465582170a1213fc26b84db00da2d041bf902719520e44642407196ea15146378c230b7a1a8c1e2855b0d6a17545f2843d042e142400190fd17721494038817d037e2d045c58ca906a22cfc126843e86a30c7c09884d909ae136c5a58beb06a22b3456c8add028e0dcc1f8918086a308d4120835117d22f722a2cb75184616f435183c50ab61ad42ea843d042e142426b90fd177205f42a2818d167e2d045a5868b17162fac6598ca90906280a2a2cb75087a2f9487e8bb90d460f142ad86b50baa308c10b850b0d72049c21f823b048e0d445ee82690a830894154816a887f16f426a84db159a0f345704071887a085c285855b0a4a0634038801d0dc610445a68beb083230f2038c4d909ae01c403c840f17d510f610b850d16a610fc5ba843c887f136426b85db0bba2fac8418350887b10f45dc813117ca2d4c29082170a1e143428585090006156c2fe8545031a2cfc2a08b41164a15e45c58beb19520c843d6857d180e00d400a80710102308c21f83508a8b10f45dc8b5304a600742908c2302fa052c38687b50a8917f629087c50bfa094c2a245fd8f8a1c245f28521042e142c27f855b167e15042bc814b0042321405d8bdd0c5e17f4208832e8af308f4124835117ba09a4575443d842e13fc00242178d461ac42ad9089042e0d4421e8bdd0af22ee457390fd16a6193412591ce8af3085c1a8843d17ba42242bc824917e515e610b8351087a2f7484486a30d62156c3728c850af22cfc39991d116a51cce35186b10a76112432990b48dcb42243728b4107222cec65446e5a112135c26d907d19520e240368caa8af3085c1a88b7b17d610f45ee801d02fe14940a5870f214230f403c84190131085e8448be502461ac4109821704ee41da21fcba319520c7c1098137006a10fc0e8872d026e1eb410e857914fd10fe01a8ba319520c7c355811d18de0aec0df81470e121eb42bc81d50359085e8448be520ee10fc10b8bb921fa2d4c11f90fd16a614845f285dd0e661cb43e28545a35e30f210bc43f00ee096c5f2852504760074611817d0296085c384870f16a61cb485087330bbe2fac3728b4c8a8728141e689f08a8305f4611443f8ab63242001c55b0a8215142a1908917aa2cfc0018351087e02ec5ee40038ab615042a2854321122f545738c8d000610f45ee8bb117e709045a9868918dd10f6844843c97ab15142a180030a822f945f98c8d000a43f42818b530496094411f8bdd17aa0d425f9c23b048e0d4483f8bdc887f000c2ad822f046210fa5eac6b5024e2f946378269044a0aa4818816c86a3136426d83509763000c2ad8249049610fa001c5430a8a000c61e473384b609a46238077043513e65ea814a887f2b9c646443da0fe2f92001c5450a86000c5f98b528007150c2a2800317d62d3421e8cac800732b421f80030a86151427c85410ab62dd45f2907720fe096c1998c47191a01ec10d873321422ec45f3c01d01312f6605d844c975303ec264443f8a8615142088ba916a62d3421f8beb082a31525d4c5430a8a156c20b8427085e2fac6138c97167d10fe20885430a8a2d345f58413235a309a001c5430a8a30f421f8beb0006104c20a8417184e31548d68b52800715142a1843f17d62f742ad8bd915ce32340bf8b3f031a2d0461e84f109f2135426b836318aa2f4c5f3902516a6317c3e287cb0f0a1c440a5800307ee120c61380fb175110fe2ad8bd9167e15142a18c3d087e32b61b18c5497b3048c04880bc86a3311c1a88bd897d7136426d8beb06a232b262fc4f109f247a25f9c5f50a86151435186b10ab62fca5eec4d909b6317c1a88bdc97e7192c5f98c3c9683136426d8b40992302ec59f4c8d89b2136c6484c7d806a06aa63bc68918f531c607c80a4983f307c11782411881307e62c823518752d2e2208b4a9763409459fcb3f177d2e2e26b84db006e0e1a59fcc7717252b9e8648ae696270d741ab8c9495cf2c4c0c68b3f15ce2ec45a84b13831a2c4c8648b3e96272c4c8648b6096272e2c1c78c1f204a2c4a60fcb3d0d561a8c3474b8b967643245ab4b13a1922d42529c4391699063659d8b131716330c5d8818d14a6307a0c6c18d18f9294e5d88c8d177d06365df8d2b0e1a1ed45d88525192e1a1c346859514a60e4465f8ccb18e2176c20f818c94a734ac38481c10a4a04c426b84db1912) (ReplayFast.packedGroup 6 0x80c4c84a419cc205bc7524a37934228ae1e489989437284c1e48a188f7705f40bb8de68f7312fc3dc46ff94c6290425880c10dfe138237dc0b504f514e6281850109fe1a8429c87bb149a2b6483a83150526286c8a285b500c245948cb909105ba1a345418a09140a254c4ed86c109020f4c02480c10df6272a50dc7bb0d4241d4149831515b2293429c852d0a6a140c28084ff145629bc4d18a3716ca16d450d816d00c2055c8b285671d5637b411e8e8896cb45143dd4a4d8f7629343dd86a10b3641d413e8d710416080456c8293228a26a44db89bb07b22d926b8c6a10f7641d413e859b15b20a4c8a283d51ae2081450e8a1916ca28326b8c9a1134a264c5b2c4811c452936526909485e30bc45b24d6fa1c613925f2ca0903fa2aaa533cbe51ade299c7384beb97d6398c6b8823f1c353b5e8d8820b0402269a399c76d0e6538a60db8d00950707f45538a7915062a2c4b68143042a12cc7104e238ac241a2533c23f04a6388a52bc3d923fd293634690ae8f7744c42d987bb0a6e14e427f86a1069a29345338a57041227c48f487e1078e27fc8ba89f894af1a848988a6709fe16cc1a687bb0a6e14e429689a314ae47a43f0920a94cf293427f91310b660d343dd852d0a6a1a842cd86af14ce08244f88a050a8604bc36491e913fe0ce423a84e70f461e7c3c88779226e0eb44ea81132282184c72b82950c99299e52684ff226216cc1a687bb0a72268c52b8a6b025e1b241e691e914ce0ce423a84e70f461d9c3c88369226e06042b3817d146e29bc14a8e28949b13fc89885b3069a1eec29b85390a5a1a8452689e715f647a45828339241e2c243f083c71dae2bfa907d1e9160a0ce423a8e5302fa3f9a905ca6114ce0cb419c8e4302fa3ef276bc32d1dae05f47214ac7958e0eb2883c4a906da3f1287dc1bf038634225f7cbef1cc11eee29685350d421abc32587bb041a44c42d9820f133213fc1a6859b21f61d4c8f4899c8f7744c42d987bb04162774296853509fe1a842cd86af069a47a44f0920b0ea70f3c35f856108f216fc3a99106a2eb0cb419c8e431f7207040368d448f7714b429a86a10d5e192c52183cf132e159427f834d0b3643ec35f85bf0f761d9c8f49175148e11e41b4520d865a0db47e14ed79f92392c03681c11a953b4e5f781b31dae0d5c7694bef97de391a905c64b1cad48261638944a40f127424b80d121751d862598760a2371b243b0d11b0ec1117e309845ea40b1b142734d758d8a137a6b7cbe51ae92fa65f48d6e8df704b425982d50df6139a8ffc56123fd480e168919ca3cf0ce45f45131a3ce472c8988a4d0406286a900c481079a46728ffc48120a52be61e78af8a3fb0acc09451fb87ba13ba829c6c520a6139a8fcc089025147de1689100a3eb035c067840ca3e702d413c4b8d8042052a3e0cb8d0e111d4e3a987c084cf1cf413351f19ba208ec7b051cf8112473a8f7c3e300dd47a63579176a3cf472c89889a2a28b1a8418a914520e9479603684eea30b406c8c250e5812e43928f1c74104c947068e08168a08b06040ba8dec9caf4114104820b1619358e11f8d62991b397c6468e689adf395c6b7823f1c31416682c827aa3b31b0486051d387fe00528e5d1cb041a080410589aca397472c4f381ff1371474657d83cd16111cfe39c873e8faf0c243eb863ca39f0aac11451cb841207f454a51c18b66301a8d3c6a10d5e194a8a2c05f234e45128dece6902ee37a26b0cdef1ac246ee11f8ddca36f0f7484351b19322081450551af852e15d2811d02302c5451635b86b503e602e48a28128a34f1aa435a86a105263d6a135c26b20ed39461aa8e50a33f02e4235519d825e43fa8c3c03301ea01523c6c45f0f1a1d928bad169041e290c19c8a46a2d345a44cc514fa29e139a834c6bf20d14516157803b228945a619c899ca2cb1adc35a8227044a0aac0428128a2c304bc860515b825a43028abc0ff08a5450619c845ea26344c4103820f131d44c64cb82051421442e30a8638a20b04bc24090fea20343c48358760a1ff1b248ae8760a1f7293c10789a4a10b196c84250e1810e103a86bc6a10d5e192a860c481179f2f3c27350a18c2a18f2841d0d709cd41a630a85bf0c7a1f4c3dd41f380be07ca829c7a50f7a16fa827c06d1c714116504820d13d141060f885b4950b1cb410e4a71807606aa06ec5df01b90c7e5428a70832f0c7c0cb406383ea018a81ac4d121c1406635491649ecb14848f446e380321b8a7afc6c72215117623b845c9eb7468c7e747e9847e1fa25d8c08917612e7e0968b9e87e308fc1f8465585ee19526ebc05b22d1371e06291409b7f1b6c83a4a7f882229fa544c53b1511367e16f91048fab1b3c3f04135826a1f523e3c1310f8d1d8636487609b3307548984d2b81222b9a66ac4412379332e030906897eb135c80c437386e62fd2661c13b027a32fe76f81e31d4932b608c806e995306fc0d98ec6991b0d941ad8e5298bf317c0ff82031039317e41781fd10ad315607e80a4988f01f40524c298c5230a2613c5470a921aea25ec4bd184d099630a8264988300d40189030987b139479383ac984f0fec611c0cd0935301e2a7834c97e72fcc6ce82351ae52fce12682371c3d2fbe1ab83611ca12fae5f5823b04a63d7a5f5cdc7047a36625f4cbe9047a08ec6df4be99b2e)))) (q (q (ReplayFast.packedGroup 6 0x1bfc17885cd241d1cfe2d285a70b361abc40e8821132612c490c899c8e7b397c0b78ea285e313744cb899105e243fc1619123223e265212cc259243517ce054920b15b244c22a0c3cd0672095e2f984e68443151c2b840a9a416095c541825704421abc29c88711dae29bc43990db0c7e29a42d38a590b4a482c50e86a10b3641d413e8293134a28e40b681570c2e02a48c487430f2a1dac2b983490672450489f83651d39095e90582570a82449c898426394860f3413145f39e4e44fa2a0c5f30b4a169c2d182570442482c29c86af149615cc2a0873b0e7a0d240b490211d4e45a42e58fe08e7b16942d18221241614e4357863f242e096442b90da8e771d8451546ff948e26741018a168be7095c905913089c7016c1e68ac684af088435087e1044214e435782570b46169427185418902299431f886c89c7095c2d285a70b461a8429c907520420a4c110920b0b361abc2b9917b1326207441084b10a3a18fc4ce44b19342263c4cc8a2b1c35095e76b8a6b09023b5c35089a320ea0a4c29c922d204245ea110c25704423b5c8938a6e84af08848938256857304ac168830884c728445218a471c3628c212bc2211dae482c53091311dae14e484d8293245a268c810847f22f5088690582571506095c9058263044211f452542a3941a080c4c9425984b2147462f884884b3212c10188208443095c9058a4b04ae482c12c922b04ae098c2fd82210d82169c90582a3057212c40978a3709ce1e8c3e98ffc89630a8c5188a410c2a1cda15cc2a32416098c2d38539096204bc51b90ff05820b0c8b682b9141d12c6151920b0d8216942d385a30a72284442b88591486147452084af0e6e137c309879f148e1de49138dd714910886915825704c6482c1108259949a288a110c6c1241617ec15182f104b212c4803822123ee1e8c2a08a3084b3255c101895e844317ec36085a3241614e435484b1012e401c8fb87a310ae216439d87d321b618ec110817d04b10bc64a28997131e12c41688ea485470a3c146899684c7482c8b24257a456169c350825714da298c52c847b062a098c848896484c701a453182c1025a025c16e83cd0dfd095e848922b05461a8483a920b062a169c2cd847f052609f412b896312ae25144ad89590d82055c30a85fb0c721f3c39e88c305ba257212bc29304fa095c5148a0b144a264450f84cd0d82401c179805b02ae18543d1879f0e821c943d782dd04c607b41508a2084af0b04149827d0bf6025c16e82f11432268451a8a3f02ae095c39f88c285e317ec360900721ca1e8c06087d3221628ba151ca5f2122482c50a86a120ea0a4c519899b02ae169c528805b0a7216942d1921104fa0c544b08481025a28cc30a920b142a0bcc36084cd144e0b04354859b0d5e0b7451e80c105e2085446182a3206a297439e84e314b61f3c25084030c7241442f9522b8a7248a28fbc28d23ed45968b2899aa433486486d522788062fd2538c3c91bad28ee51d8959058e288251dc2d105862572110c2c10596088451d42b98406265213ac16904e9088611082b914e20aea8b2d1651489478e06981aa8e03478c3805221823e01ba8b6c5a30d52032c8b682bb027a06ac1109220a44b0ff42345221801e436a76bd20b0b6e44c435092210fc2424476b42a3842a1e8c3cf87410e8e0a8a76bd20b0d4241d414b8315058209f4913922b245e0a4c91a8ed705ba0f64240812d0d7e139c35f87a30f3e1d043e987472142158c4c7899501820854151c8c303c60a8a910d20b0d4241d414b85b70a72489c9169225065e11fc2b09220a46f156c325509d81820b2c84e5235941a08144c95233827604fc13a52318b0e31f2917c945040a255a916c5470ad948ae4d08205143148a62bf8598a44f287410289a4a44b2854102899a969b16bc5a65223801e0152910c32d1fa5487e0549140a40709fc90145f38bea17ca90ed2170a39486e42b88590a3948661fe834d08c9485e194832508c9485605a827b208e17c609f83290be21472909c87110e61472436c86b10da1472908c85f10c21472907c6a10d5e02bc32585e508d1482e2d485ad22e947fe14689909c3f08fc70f51e994ca29b423a8a6894cb120423c8a64a37b46f423c847114c546f652d847f14d146c62b085671345465e09e813b03e545ee35486b50d423d6c753d1bd02fa05bc75346938bca183a31fc3fd214d18ee31f86930c7545d629c85989bdb37b40fe81ff13bd45961018a149497292c4d04a41879a290a50dc33722ee45a23e8c3cd15191d8626e8a1b079a080c5214739879a277239bc6c10bf612bc5204637825e0b443b04255842a185412a86370e6e04448b2463784aa1cdc39c87470fa20a943488636a2cb1cf413250e3a24e268229cc5930a7141a6057834d08d53ff631f86390c2a159c4c947338e66138276fc04922f53b4e01c81aa9d4b080c88089a097df3b4c5f781b31dbd3a267fe8fc706ae3f82731cdc722e2375a730c49f022e11b270dc05b158f02a456345418c2a15026f6ca8f041226c26f3c3c7135d35c66f381fd1ae1379e5498209136d35c60ff89e4958f0ce430b8ac696cb2d9410481fd152d2d964dd81ff13d12a7661489e09507269452782031439292e50c8203149529561e983c714a9290654e84de8f771eec5204a37946e080c50d4a4d9416) (q (ReplayFast.packedGroup 6 0x1b483550859d0205c470745518aa247021d9c3b3180d151e2e48546a10705cc73c506b897201527f9ce9902e239227f1c54f0a3935767e88d5d07223fca319c62f0c6218cc79e4e1b9c362fba7e4c39507163c3a519ce61085610b46c74a159466055c50a4fb99fc63ee41ae8fc89fc70d8c1aa8fe29cfb1eec73e506986aa0d8c1af8fe2a0a3356c7f483911f8d410636489e89b9b1f94876842d082a373281ace0d1e6e05cc73f4b178a5a16621e3c3d507a60f1c58b4f27807a125406c4f1f9e3e06e40e28d149897312c7844aa18406083c5504e7d9c163cb40b98e7c989738140b98e7a93a30a1c4e84be58d8a312c6ba4b099612080c1078aa68b871b1488185c293ab2f944f249a9939e26a410389d495073c9c5414c8d991a279a803c55120813ff679391289fc304bc096894c963f159c2b28b1e9e4f44345344f1f9bf206f46804f199a8238ec0dd8ec89dc338cc1c88e369dbb26c44ef820713f13b662938e709daf081410788809d4b15440b44ea39e7210d46c44e619e323c4c2178d849caf176c2ff4e2383fe26ba70dc3d31ae1379e23c847f1235151e2a38ca98a5a15c2584cb09040a2a4a646c9db058e254a5f2ca05040e26da44dcbe51136242c10288829137083c101889a97cb210c412820710612f3e75b8f090372383a55dc2c7157520b641a883d108a11f44164b5f87a60f5449d482d906a20f441787ed21a220b24abc95708f212044fe4b2b898213b257cc83d07b2210256fcadf15e72bcc78f83551e2d2bce1ae83631e192b7e78e8f1306ae3cda56dcadb14c23c5c1a98f1e95b73c4478d83571e59296e1ea8a5a958f04b43994abb81821f0a552c6c515492aa60068054954b0f5c88445c5a40a15842e24a9ba3a20f6457c4a838d8e0c32534c6c70b8529961c78f2294c30d6c1b08f0c94bb4574833462f9df63cdc3178f3894b70f4c5844a598d92139c835911c94af437c8f190bc8e9f023422747458086077a34cc63f24390a96360847721061a62132c2270a2e406a088c2ef0c2a0a0c10a869b0e8a1d3c13281110549294609e813903bd293614682b89497368c79f823b1c4d292609784e6948f165c28e46378d9218da521c6c10c2611dc5e74a418c2a0a1c3eb4a3f8d86458251bc6c1079a456a51ac12b05a21f5a518c0830895257e1e9895e945f1aa43578e6083db016c0f6473381821cca515cf7d1f1e0d5c7b94a298d0e13aa512c19d0081288603083dd00dd286e8a783688b6b143c28a85b4942f1b0c18444b18962299a509c5e7044d283603083bc92b325645628af30596260a4f9c6c10d862c223ebc6c30fad27b61ff8468931712cc252898a930347c4734497789d60f8a4b1c4ff12c5259646189771281230e24089649097212c23c88c292ef11d4498496588f224b24aec08112b9258e28085b492c3025c6dd495d92ba463a4afc3c7122d257628b822692b70b44161896892b325644bb82c71575256616882c313011f4619c83ad0efa1de43c8879f16be45023a9c033006204a2155c0890556088a12cd20b0a724084054825903fe082417e91310b4e16942d18c070ae61d4c89190271bce2fba3a9c5cb22611ce62b389e684b314e491491270e7216dc054820b0fa216cc02f9197228a395c12c89dd13ca1adc2cd8a570ea604b44f0894d230640b23e8c5b70152082c10086a10b3644c44dd89b707b241d4149848104fa388c4d4473b842a2b7a39cc5390e72408439d85b3180e451435780a91cae14e491689e7158a2c242b381430fa239a239dc539245a02a439d8be50d4244c483a80b905260c5429c90210d6e166c360848122f626e4420884313aa0bcc30a895900c22e8456e91831406254c16e82a313b525662cd86af180e45dc4dc89f113fe138c4ea473b940a07f455347398a7216942b985a30b52169c05486a10d5e408439c8b6520ea0a4c0b6834d0b9645dc39d895703fa1eec54d8aa892af281c23a8a008e7702a48bd873b13e60f3450347398a7240842d285a70d421abc39c907512ae0d348cf49578d4241d414985392042168c2d285a90b4e0d242e591230152255c23c8c8d0e7606cc770835b1db1255e0548957090227f40fe8aa492af02a48bd873b13da0f344fe47398b4616a42d380a91ae2120439c85cb0e751e5601d81288e7335c439c81fd0f29230e2388b0090972c1c23f8afc8fa345dc240847516551cde23e87368f2b1f4454947618a3210323a1c3290646112a39fc907079223da39dce5f038206cc6ad8c7d1db91bfe6548e39036a37f231dc2cf00d11816262919a8be713048cd44b18bea18ea178c0a704f50a8e2669085173d098e26090ae84b30964485820910850966105820d1061095e2638780815317cc2d285a70b4602a490585390d421abc56c8259224e292c39d825722ca18fc30286ff0c9e192c23a82950b9a1cfc0b690210e79095e90580a915b217cc2d385a5224e292c39d859b0d5e11ec15182f104ae41a413142578b361abc4cb898f1332286c09786c904ad0bc62d286af015a05a413c42a38a7202a4810920b0be6169414a816d15b2168c12c85a70b361cec23d82f10962098e37f82630546080c09786c90c2e284c2738adb243d12c690785cd0e790bc690580a915b217cc29c85a30b4a096423d85a70e76137414a827d0b36265c4c984b1025e) (ReplayFast.packedGroup 6 0x4a2189c2d11606180c3049109062512fe07381fb09a213341be84cf097e2c825a5c297062512fe0668bf5097e4734344810483f701840fd433586fa337c1ca8c930a760cd2230c6a708c21b6259bc5af068e0f02597ccb706c20d6c64141fb86fa07ec59786af166e17948534b378d5e485c59b8ceb16992cbe0fd837d09960f1481783c1165a0d1c5974b37899e13341e284ef12652cbe193837d0a6a160c4e64b23864e14d490841fb88220df426584cd078a2c8c81783c1064e0dec1a38ceb065e2cb428e90cd027607ec1968c0317c22cbc44a81e318392cbe34384ec965b178c2f285e1024211a2591cceb06fa0f1459685e50d5e485c2d585af16461472596c6af147a11a41da849e96470f1427785a716bd12363a6848c962b142c2878347084d0df61be83c509de1b3c1be40d181a200521becceb06fa409c246437d86fa33ac591437d86fa0d32298c51d06f648a2213cb4d07760f041bd811f08d614721becb1506fa2cb41fd8ceb084e0cbc246c48d19260d4c657448d86b20d7c6414427962a0df4596840307f60ca46758531099a0d1c597837b091a0cbc28e8921065a109c6494b2f965a2c541be83fb19d60cbc1fe83c519d648a42d38220965b33ac5964b1599d62c54596cb11069e2c8e2a5902707f9127e08b811f1696127a58ac0af19d6409c1fe83c5147a0d1c67584690c3a15ca36cc119076e127a1bec4d3099e133436c8b1506fa0184591437d8db20df45174b23899a1b6426783c506fa134459084d3162a28f41a38933126a33ac8178b2308d218849084b23899e133426880af164128f62338465023e1abc1e04a2f899e13342688b210d5e429a36cca2f09a2133c07386d907aa2c8a517c37d214e0f1434f84ee939b28f428e43fd99ea0ff21bec3c515660df21fecce506be327a1bec4d3099e133458a8061245a133c26684d11642273423084d3162a0d1c499832919d614c41e2902f07aa2cb41fe851d06fa28bc8e98b1c945f104419690c5065e324c2178b8287fb133c26684d11642132c1fe85ed166e2c741978b2f065a1b4c5174b37899e13342688b2107fa2c74265847f166e1b342f4522d899e13342688b21139a118449984d3162a0ca467a8ceb0d42169c5a683fd163a088426784cd0c96339423f8b2e939b133426784d3162a0f1491689cd078148b626684cf09a6018458a522980c240ba4e6c5a724491ea6331849e89330eec1de86a90f51125e24b84990d52273289dc0d7227528be59a86ba8cd728bc1dd46678cce19ac28e4cb7996e0d4c64f522780c20f02588c4d309a2133458883d519962c9a59cc4cb0a96154c59c86baa44b0f54596521f807a0e12236c6af076a11b2858c061216148762a486210a39109e2138c98a423160c28e52058a12166267acceb06c20d948138c9299d714dc2968ceb06c20d7c6724ceb8a5a327c1b28c92994b00dc00a4531a40a14c465283610a5a33d2298d2050a6248446755205a40a409c652521b806200dc817521981060052908c36519e9483e2a5834f0ae6482e30e90a6a40b0d7c675421b8bbe086a0c8c1c3053a078c0c8440989221034204862122ed446e36284e48e03001427f816880eb04bc88d407380ea01cc03b8700a3a3180c3048b4ca1070be430f86baa0d7420c8e88c4120d5064e01f8192a0e702bc56e446388c62e8281ac3df00be155c81e4ea78ad615a428e4d958a723e0a6b6cd6d04a608f46ca4d4f9a92353c1ab8d5e8aaf155c1a64e179d4e40d2235c62508d50ac615890729adb35b411f8e16a3e71424280857297b714a45ed45e98bda17a435d51f18c421aec2f6846ca3c702ec6e945e38bc6178435d50c38cca0afa631c05b218531866318c610251474687781d521052976363812f07b229728e0c61b0c321472523c591148d467e36990f90c32180c326517b9f123e4420f8f72a0b318a482c516d852a41228b2c61d0c95453e36c85d4a02f182c5704df385ca458a25ec3df00c212f40374d639ac637ca617c68d020528f60068384897b0f7c03090b119960c942d3902f09b61b34021804d21223e0c2ea90270b1e46d42a59081202e2fd425f8663069e453c25e9227080a45bc09490f91cc21e7401480f90bae28f462f816f104528f660d8c2d185e30642128a3ca2c3180c570515d8206456e0218028a29f118c1a750858c3a11aa841c05f15993a8e841908502fe05e46ed4e8d8aa61aea730c1f500292bc62b089ca956f05bc0bd8e8c8a8b114c2a2844c947b2bc455b8a27058628f255bc2cf058a2ada578ca4515e22afa519ca331d4639828a2c50f069945062388926a27f184c23c9140a253142c1a650839dfa420c7014265827e02ac05682649e6727ec2b089f89b173c5479984211b1516262c4837e8b8b1afc1ec85c4a0b302d46149047215e4162891c6c3025e419c240915ca22302b413d41e983d24472038c071177d443636a84eea217153488b9076a2130a5c30751038a9615c27f1c94712a6081c4a64eb7864a3f8a4eacb0913a917062b285c09a5b34b40dd8eb6a00f406c56e47239376081c4f444a3825e1c8a22ec4a308b9161e2c3900696571b3c59550ff8c4248924f9c6bf13e543962d0913e8f73198c3dc463f8c4218fa868c62923e542be2ab8168957b0b8488849bf89a62af2458c4db137d063e458818ea0d7))) (q (q (ReplayFast.packedGroup 6 0x462d824105fe0bdc17d83b90b0a06bc00581351886175c17c82f504ba2aba011cc1b176a000417b82fb05ea008c60091c30b0a075464381af169e00b401280bb18b60bfc1208a74804b00642eb816f03620b0417b82fb1702014412680e1028a00944b4413585ee0be411140258e161cac38786ed04220b1c0254023976a0b0417b82fb030a077c021842318860a7411a8a728003306c6358025077230042eb82fb000204d48408bb502de008a09ac025077230042eb86b7024a06c40ee81d9169e2ed41fe91db003205bc643837d026a009c38d8719190240a4384874d0a96052481784f10a521c7c0b08ca32392191c12e8c5a8003306c2eb8c9d02ee31ac01283b918020bec0008b4f219207745da80238366263a000cc1b0bae32740bb8c6b004a0ee460082fb0046321c0db8135131e1c6c38c81d920521c245da80010de100960e991548047476c0218c1b0bae32740bb8c6b05ee049417582fb05ea0dac8e28c01077206dc4c789ab135a07645da80190de20ed4384870f004e009401187190dda32040ca857b00de012c1e283af025603044df89ae87fb47140218bb523c200648ed85d7024a306c1be802719021d341d7806e86fb30042eb83b902de0df21dcc5d703c630021a8cc4701e6413215ac0ad05f218a435d827b056a2ec2133c4810d82159c1448157214243043e7810d04cd087614281571cf1052e10e8c9b02962ff45df414b829642345e5421d82960ccc5e5414b82962d9c64d414b829601b426d814b09ae087483e8cc6843b0e24668414b8296109c1a88ca9029608742134351824e0c762e8806e843b1534618816f17e1052e26b84db043a326c0a58cc706fe1404813414b843a326c0a585250931052e5b0802d043a326c00c814b026205241fe8351063a0ee467843fda05606321dcc3b904a61bca18ec7090f0a1c3c5ba8cb3063a2f0466c8ce108ae0ff404883b90dce0fd401385df00e22fc4629854d20fe442a1fecb99031a1124851421d96c20e4459d8cc68297052c61881bf18ed052e0a58c0d036630c20a5c14b18a22d820a5ccf108c2094c1dc843907fa06c401a848d092e314c0a5872d043a0a6c650414b84a600742948709029630c40be8499a0562efa24bc0350362125a246c035087206c464d848d18a6125e1548ca0891b118467883b907fa06c421a82530a52328414d821d0e5a1f142ff4461887206c45cc8c3103821182236c52909f2395a230cb61006a477221ccc7b037e30c21dcc07900ee0ee2213cbbf02fa30c21fec5dd0bb60ee66298b7b19b10ede1eb911a876b00ac1bec37d09e613c4811819486fb05241be870909ee1c640ca437d8f8205221bdd0af00ca155a19ac053020d07ee86d85d4820b04b48bc40d58a960d22068c0d501a1039e08280e7091a0ff2082cceb204d039e67580e70d3e0cd490b83c5076a07ec08286a1162a0dec5af853086f71b34073433589a213341da80e707aa1b3459341fb876a039c26784cd0d9a4892082c0e70d9e133408284cf078a039c350837d0bca1344590851100c240bc837869f078a4884234410586fa179407386a10d3a1a7c26884cd078a04140fd849b1846045c1bd83b508d20cd458c8989096a335c20c8415172e409464c43b5878a07ec274437b8c0e0df20fdc0e70cfa0df2082c3bb0db240ba073c37d078a039c0fd81050bca17841bd83b5093e11a21dac37d0bca132c5178b2c86f70df408285e503f6132c1e28b2d076a28f2082cceb078a07ec1db83b901ce041426584cd06f624841fd8a3d16be483c83043b986520c9c192866a86f72d3458a84270cce14741bd902f024a118435d43b7876e07ec073810506fa133c26683c5126a2c744998439147a0d1c6758b4d164648a21dbc1fb01ce0df426784cb099a0edc49983b908da0d1c1da8b2d164511b60fd837d078a11b42f28a3c88db0f1426780e7099a0edc49a893303f611b45a683c1023e0ee41be846b164511b61be853b0a5e2cba1dcc0e7076e133c08284cd163a07ec31f80e7076e33ac26684cf126624d45a683c524510ede0fd80e7020a0df426683c5076e125c24c85e507f62484914837d0b563adc8a9852f07f90ede030866309960df40fd83b9078a2cdc0738105099a14d45918921204e0eda1dcc5e50936045c08d846d0bc50ede0fd84cb07f6126c08b811b08da1aec30e81fb078a2cdc87383fc83f7039c082837d099e132c26884cd078a2c84496892b163207ec30386630c1a2d34516837b0a3a0edc1e0855316721aec1b086ad16690ede26684d101ce24b4495810516320df43068607099e2c841e281fb0cc62d3451683b716210c4e333851d06f612720fdc10501ce13342688b19099e12ec5904105878a13bc0fd837d062618ac1dc8687099e13342688b210a6a04144c484b518f212fc8c98af705962b5a25fc4110d2504160668bf5239a04121dcc68906f90c4e0fd841106fa133c26584d1099a039c590892d12562ca425f898915ae025c189866323a2180c304868b15de481c8e6837b16620ee2577c66323a2180c304868b2076481c08d837b0773417435d431381ce13440fd84cd097e262456b80971652133c590841106fa132c1898b3316fa47341dc84cf099a13445908aef1eea30fc10a8af701ae19bc15d43b98c3e432c05685e717fe035c89d90630772) (ReplayFast.packedGroup 6 0x56456c80b9084a2bd485b866a892b42bc189806d07662d9c1c8866080b32b6402c43b3876605bc2ff43b39a1e05f467b405986260ecc36983df0e9a1b84813834b0d5a0f848578b75063e482c540864b017643f482f8687202e165434486710d76175c0118001005212545ea839900b22f2224ac4251bda2852249c39907223312201c32d06cd0f461e88beb13850c4e1898ad90c110c4e36983fb062617521fdc5a7180d0c4e8868b75064a152c3a6856b069e018427c861d0b06482c0379027008646d48d9840309260fec24a83132096175c011800106be333c3ca90c902de1e723cac835095e20f20a0cd6d02811d8670b835f0cc118265ba860900de01843a686ad180e1d822c0c58113811dfe4ea83cd15360f6454c82030a851d8609286cb15c219c435d4609a21a275485783d30efe18242838139220639f2304c77f221a275489883d300a6013c0338b75064a44e480d8795069e1d8430484af0cd51e5685784ff0a9600143dd477f8f2a44344ea913107a6014c027806716ea0c943a88fe30efe44e480d84b30a9e1d841a74795a21a275489883d300a6013c0338b75064a142428a834f2272406c3b08609095e12cc335894e8eff0f4c26e875122622dd41928067009e014c89c901b1fc612cc3b0834b0dd648a423a906f004629ea3b0d20b0c12101404384c9199d1d464208823040e20ba2c0c9cb040e269a2bfc57f0b021aea38fc71f22611ce6005800d00611cae6b889a08e3f0964291471d8c52485238dc5a90b551c666e98d73047a3672389c24904823eca387c1ef22fe3282385c69f20e909be13791fc8df719c433a84528de719ec34084528de31b2c32946ed8afe161488c45ad9c7607046a041a5834a16b488c40b38166136404386ed09dd00c61928015194a00c2304c61d13d9180e30186090a391bb634f84688dd727fc4d9820713c11b9e10389b082a7054c8ab46d99ee2105c7bc41cd839a053a356c5530c3a0d22349c61f04f519f65a284259c2e1984212842b0cfa05dc0b78e6d0d0e39c233ec67d02fa3aa43438eaa8cfb37bc3438dea8cd72a84547820515fd07ee36981fa8ccf2a8c1018b008a67161429946618cc2378c0bb8e4a8cc305f40b78e9a8c1b18340be816f1d41183672e81771bc917fe0bb8d0c806300c481745e59f0e0e5c69c45e18af6377c0bb8e2e8b6309642d5c6cd0ba915ee0be8ab68adf15bc1c483911ab515be7f483971aa914ee19280508a6732840d4803903f114c60c0817b1cd1148e02f81f889f301842d383df205d13c630e846889d304b425384e489970f5c25985c2897f16140ea8b24893f0a24557449d8ac21ce224dc0ad20ed10ee31486fa87033bbc11d8d8e828305047264193832607241c044398a16140c2b64431817642e4879857282b305648134423847a093c1298d9286570cac11d824d1e950cae6da82351b410c7e30f916c85af194c32886a519aa03440944191858e44aa06ec6d71695008e0118b670001008e16b8b910322010c06e832b02360c7c63981010046038462691bf235633a422790ed04a225d2011c0dd0322010c16b831f18e6475c604829d00450c7e17b811b05ea076461782e880470b5c5c8819100860bdc08d8c730202008a16bc191008603748eb8c090bae0bdc08d82fb05ea2cf48f68c73189a0a7461681e314e62a1c11c895b19d21a1c083419181ba43245ad418f832200a206ec0dd0d12063a06ecbc5084631346398235031e0084295832b05f61a1c2188b5b0052366418f8c090e1a0a740dc875101ba0b5c66980db010611040524431873233720c7cce9178a108c626823d0bae0bdc17d849f031e2d6c6cc8c09032231cc14e849a83230bdc17a87c8831f063c2188cdd093a108c626802105ee0bec21c87090e32064460491c3072233020c8c5d7032230b20c7c423189a08f4010852b097e31cc0e284390e120e441cc8cc119ba4714604829d031e037421d8cd2897f0e643468cdc893f2f142118c4d0a560cac5c88029086a01dc1cc86e319ba12763468c72884746ac66991bf19d20cac21182f705f20bec693822504462e44288800b035e1c4c604449b955a29ca24cc2e30629125e26c916a891b0b8c8b14461896a4272224c0490f850ee61b6865b018a371c1dc879b021e1dfc1d544398a521c721dfc037232a0efa213c8f710660a4448c4407841e29721fec4a506da0ee62728ad509150ed611f8e1083e7017c0f990310b6241da1bec6611bad0bae0d380390f29086e247840680f701ec10d421d8d5e3a9413c4211840608720edc06f023e02f20cac08b0ec2460a0c5d21708d204a4041918e828305046b68f55047636f20b1c5231db1012e00c814d0dd6012a0b0cf731f1210846d441498a1e141c2b741458a1214042b6413586960d3c1df8509070902c617c80b123f2187c13b4051a3060402012c18b02c5008e11b80e112e1000660d82f705f60bd4000802322aa30041dc81b51422283c1618a0a804700041608c1b02360bec01181cf03b630041dc8b4f004a310c8df91ed19462e04080825101c2259a012c5d705ee0be417d829d14fa09742998c5a8047000460d8bb500460ee40ea8b4f004a01441278235239101465da80190bae05bc0d881450e1e1bb405d82fb05ee0ee48e18c87005a06c45c080e1009500960118c1b176a)) (q (ReplayFast.packedGroup 6 0x18403791b503ba401c18a87508317023409a803116ea0c940c5831307aa279a189c06105ea02bc0378753210e2be4189418b815e0234030806f026a0ae402c8b75064a062c17a8753214e021c00a8841108a208c2b08cc283170234030806f026a00c415c8059215e26b4202849d1b3232fa046c13500620ae402c90af066e0c948a2834b069a13fc2a9836700d6463c1c3808d13ce26b420289dd079e1274872877d0ece0da423f90a707fe277a046d0af00b20ae409a834b069a13fc2a9836700d60c948a2918f070e049408c850b16ea001484383bf092a421c05790a7031602341ff832f0c1e0f445f58bd508bd12561ec854288bf3f1c7ff84351b890efe50289b704022e2c4d04387800a1eec85383ff065e1d821b3c34d0aa6301c09a8031057201648578b75066e0e1c1b3845f077e1dfc20189f305ae12042b3810f06d21d943bc8495152a439457d4495840a2d045464403961a081454b436789fe100c1b3445f93aa0efe17a86d1077d0e1e1a685530696301c8a28135006201645ba8337064a0e1c20182f5015e429c04380150ea647ba201c2f50dba425427586790d750e1e4f389ad080a277424e83cf21ca1df43b3836908fe12044ef87d513a904d6018805916ea0cdc1fd8135078a0f7c1f0834b069a02bc2a9845f070e27944d689e913ba1b0424090e50efa1de43b3879f0806137c4ef84a5216e278a22fc2f50db60efe18a86770d750e1e09a83df069a0d2c8a286e1204e0ae485783250a12117c1ef806d076619842128495072216e4306413587f60ae42d54031857200c409a83fb056b0f848a7413580620bf415c90af026a0ad41ee86e106cf409c3ea867d0cd50ad65598030826b42bc02c82fd0e3e00c41928751056a02ce1ee8a21077e44e4192901b07ba01848fd86a10d4a02cc56e8134856b00c45ba834d180e13fc2a990270faa1b3c27586750d76000419686e713f100c617e836700620ad42ca872a856b0bf46b882030b2a2862018c36707f600c415c85d5078a0bf402c8337025e1b2415a820904060b5c1c344958bae05dc0b78bcd08bf16540a743878b2a287215ac059056a2d942ca89a4856b0fec15c85d507be0d341a580af228a2d9c036806b078a2dd4192845f15ba14241bf90af205a0ad42a986bb066e0c9424084e70f461e7c3b3877908060e1c8538087002a034c2ca86fb0cee19c433a814f017645246ae84a5138d117e2408022870f27ac87289b086cf0bf402c833713aa0f4c1c384050902008c19b805905fa0f4c1c38405025e1b242408a1b0ac2139c3cf8779137243944f880610f461d9c1b387a10dee1e5c3c88b75064a16ec24a902d02521bac053c0a708bd125617e8751017e03448c180d31316280c24a8fe28b770bf43a89185002a406c8038fe30252262c50180bf019e12564ed86e50cb60e4424544058e4628221c3c6c9025e083c1018aab05af12042b38a1a80630bf415c8059215e1a7c35086a50d9a1c7c4ea838700da013c1e982d7006204e473e87508063019c036902f16ea0c940189007010e41bc28490a7069d0b5e85780590e3e019c5ba8325228a0d2c16b9138870f0bf436689d5025e0164857871f0d7a2dd419b8387078a01ac202834f09fe409c2ff84950b76139a2ffc6a50bfe413437945ff89fe415c34185e1800a077a202c2fd0d9a42bc02c871f0b2e1a941c3806b205a02bc36690af00b20bf438f83e3068e0f144ea812f0d3e1af419b83250d061644528869915ba460c20284e5092a16ee3d1876706d2100c3358f32892b0bf424a89d4880b129425984af130d0e1e36680590d3e0c94037806100ba45141a5834d002a13fc28482fd00de01843bf805d24422754234840507fe0e1c1979051092b11ec24a457b80c20f7c0374495892a27ec24089f6892b0bf4101866709022a7a189c01505af021c85342b980b2038e19285750a961d348f983fb069e15cc03084f907be141c7c186a501c641cc83740e380c201ba02cc05901c60566296910281c71b2c07184e921fa192a071cad902b20ae436580592262038c274831300d602ec05c864b0af6125401185bb13aa46348d682d68b7711d4375920b15120b5a2bdc06d0d12077a16bc0290722000215cc1590571038e0ac80e3057313a402c831300d60f148578b75066e0c9418f8ad913521d4415c834b0dd60f7430b89d508ea44d43c987690806464476e42b9a41602bc16b80bc80370ae4682801b1c890ae600c80211a8d038e2bd8159062601b403580e316aa355c05c8495057115ee02c831300da0c941d7914506960d34284857b0b7301ac05c8add205a00f41c3457b85ea471489881df07c61a348c640e382b213a402c831300d6038c15c8ad9017602e424a86a517762e2432591bf189208ec2c04495827a2dd424a812889d3154c30e834e857309f402c90af01722d9c2bd85e103c626e44d385b90b760ae4011836300010ae656c89ad00b21d44189806b078a2dd419b832502522b748c18fe3136a0ae43ae87a70ed613a41d389b707ba26ba2f0ce9506c63a7a2bdced106c63b6a071c15900b20c4c0358b75064a332456c80bb01721d446e1812923063f8c07080e31f5a1a347fc449596ea0c9482b803b069e0054043920a82b342bc212849502b21832212c57b208a17820acc059062642bc1d786ad0696) (ReplayFast.packedGroup 6 0x4c191850d065204b425984e10f3e1de41d68dd70672240c47f913b0b7612ec1d5815b045623ec05f816d11920cb43748e9704be3d42072c69512060c9419384850d2a240c1dc8883064a0c9c1e283e107ba242c47b859f00b60db46eb877b0ef21dd43db839f01ca201c25685b90d220e6c2df832d06ae23ec2608fdc81cb178434a89030772220c282800f0a2603940d788d90b32398c173829c873f1a5448186cf0b560e7c25484c311f5178602185ab00da12e22d5c6951206201c256839f8d2a240c1928327073e12165068b2b11ee16ac47d439f8d2a240c1dc8883078a0f7447b8dd706da1dec3ba839e853b236428b801306460c9c1c983991da23e5414e82291e9d0eae19383290f510e762548dd706da1dec3bc83ab0f321e7c1ce84e509c21054348848487770c9419383ba8b570db42d5453b8b5241aa1dcc3b9211e0b740078513171606b487785050b310ee60078513064e0ca41dc8903227614ec48590ef0b2a06b229dc3b9120616ec1938329097623ec250913b11b214ec40386ad120e04b41db87a10dee118445443b98a76201c3568907025a019447b84a7079a154427087a10eea17841dc890a8bc3165442c836d00920e7a1dcc06511ee0db4356873f0d7a1a3429d8807120e129c09685050a2616dc2ce86c5076e16641dc87a111b21dd40cc839f0086178235ec53b100e1ab4483806511ee0f341b684a7025a1544270879f0f2e0c8c19283271f8a3f747f587cd06ae1a5c7fc90530ba2242a356c6cf09d6019447b869512060db426088fb0b5723dc1918325064e0ca42d54695896e16ea33ec8fb213a22a229dd0910a76443c483453b80ca424447b867d0b2a242c2ce912f078a1b1429d467d8a0a144c2cc805f21220c9c3dc89030cfa216403288f705f6003c28990e921de06b441890f7157a0db4454826f02862ef233ec37b0a3643a2333c22715790cae211832a84db09b483b4617852602b438582768c1b1b4483a460986460ca4804900308363f4a2ffc5ff12821b144a145ff8d7e1b0449e45e58ffe056c40645c59cde38841198e2c8b770c9c19487148b731c848b887cc8b570cb47db833902ba23fa2a9c611242d1256192849487571dcc3bb87790f4a1a541d545518652120423a890d241623fa2a1c19903bd14ee03288f706522fd46cf890311b212941dc44dd8902171224ec60b0e851256308861322ee23fa032c5b3064a0c9c03283c28927187490b445f864a0ca40ae443f865211ec23f847112821016905892c88070c8c19490011fa210846e7436786ce20821eac4af095224d21ddc5a707750f461968323064e0ce48838928877f081c460437b8a0a0da6289859886cf20a41678830862b030409686c108ee2e7c3d1879f0f421f4c3a386f720ca03ac118823f22e50c4e14a911685b743ec71d42d7932e0ae68ff89a484cf099c503847f13ed099e240847b13f504d609a824f065504d609a8d770472359a09ac23704a23892086cae3180e07e205ac6810cea1aea020c5e51eed00c608685c7213e02d402080310aae07242a8837b16ea0c9423482fb0252021c01d8e60821b00c45718c070a45038e71f81771bc102ce2f4840c814f0a344d3408d81c6175202cc481051a4672020c5530c520d3a018c059215e0c940188135011a010416b80a7021a2e2c44080b31525043638f91b71432082c55340a7a15e043405380410572099a086cb8b014e1b0426e82d700820234030813500620ae48578337064a127454a888114b612041df8369021a385c4b58769062a2a4216bc0a700820234030813500620ae402c90af066e0c9410282db0e3e12744848313161227cc2408e1714b60b5c1b4810d025a1da45828983062b1e9402990b12306137c1d78333205a12845b1849300010c4e484832501650b6e02081fd040a023409a91b705b62e2c53542db8082029c15c90af1716099e240814f1c2d062e14990d88193185413340a7808204d401880590806029c55581fd171629ba053c059006204d40208403041608145c58a1c808304d402c80c906ce04d4064808d03160f7418990af00b21c7c17a806d078a01845ba8337064a1b040208481062a0f4442082db12a612cc26f87a30f2225e48168129014e27fa16dc2f505b50f4617a8b75066e0efc100882305b6251a18ac2f5066e20744d183bf128a0b6e16d80cb06290c4e50289b704022682020d0af00b204d4064871f05ea02340c583af00da0f140308b75064a120436083131082276c4d1838512a6460c8c2902d008210fc1a74385818212cc166804902090c4e19b83bf212225141008946819302340c583af07ba01b41e28061026a00c415c8059066e0c4c5c589e7080a12744ea89f309020e141b4810d1fc21da437580c90f4a40b426f8cc907262d8a1dfc12d07090e1e0698a24870b1b142b0848114350c56826853a86272e2c046818b07ba01b41e281350062016419b8325080a1d4424e89d513e6120450d83691fc21da48c1914d02061e9425084de821b184c24e8a1b06d204343c6418b811a018409a803105720164192806f03160d3c2a7902f0e72143c284806100de0e1480382f50bae471c4d68405093a078c607418b811a0184037813500b242bc192818b0d3e1abc359902f0e7240b4189871f062a03d488943679376282410089a48627))))) (q (q (q (ReplayFast.packedGroup 6 0x43d412d83b90412065c0a88f12832f0ca479841518a4e17740a84147813a08cc2ee802106460ca47f98527028e09740b88e6502a301ec39a87cb23d5051e0108de902f639fa04ec2331051008600381b121ed0066142887a800f0eb4003802100320c940a38151013a3df469a835320a9054619183251a9e01b4017409d81761414191850d065215cc3748647089d0066003832700320e4472d4019800e02741ab80210a0a1434193832900323fb47fa8f810b561f642b98ff70c161ba204ec007064a0c9c1c88fda805f3a241a983611fcd008604e802f08ce1a1c13e80070a0a0c8c2868325065238347988f3915be4044010841f0bb61cc45ed409d805e119c3468f06805f09f404e802f000e119c19383291fda396c7d5817b00421a2c7fb841f049211b2017c27d013a001c1c8802e828f0c947298d0906a61252017c4670d1a001c1928fa51a820d4c0368fae80330e440034009a0ea0392003c46706320c8c192832706523eec7e18fcb1c92051c0cb800707d60fb40048d49005e0dc400c409d85821192017c3230a521a1c7ea4019803204c419f814d06864602004c39f03aa119a003c39f08ce0c8c7248147032e0ca47e583271f860c947dd809d03aa352400c800909e613dc27d814d0e1205443c283f9000e0dbc1a24009864639242338147073e07546a48019005e065c09883291f960c9c7e183251f760c6400483ef0d0e3f54294814d0e121d8c3d6833b06f10756007832301f6015405d81dd1ee63c4c2328f98813b119c1cf802f064639240a3819708220ca47e583271f860c947dd801306320d041f481d5001200645fb8d48805f0c8c1938fc3001e00bc016809c83ab0c8c1938fc3001e0c64279857d067e027676a8d4901f6075402a400982620fd419e833900121b7c3c4870901390fd6098837907ea1dc43b783410e221e1c04ec09d07f10fd6004877106f10e7e233814706ef1a1c1cf419788220c8c0cb8db9073e09343458f98832f0c8c2a880bb1f3209047b941478646051c3048fd4828f0ca41918fcb032e084c72483271f860c947dd850506321434294823d06ee36e405d8f7307ea051c0bf8ff308623f4a1fac32906463f2c2ef82130a0a1434384870d0e5a1ed403d8f6504ba3f4c2188e98867f04c41fb4197864639241948fcb064e3f0c1928fbb063218247ea8377032e09242dc419786460c641928fbb064e3f0c1948fcb1c923d4c3048fd506ee176c29481310a2e004c113822902b60a6c45a833f032e0fd476a43f7803200b48ac43f58646145c7a9801304520aa47cc8db90b723c4c05d846486ef176c2948131003a1f1c03c87090e221e141fa83f7067e0d0438383770dbd182634384678dba0c8c23386091c911bce2dd891e8c130c8c1938485071e0e540368fe888cf1b74282850d064a119c37386090ab615c42b986d3224e332c83a849301ca1bcc385883f106610941e6812f0d92286a385c32702f62992379c32519960c8c7dd84250dd705ec78946098dce0c8c19383290c123f0c7e58fd3090605fc2dd883a8c1318241938357071e3fd2304c323064a0c9c30444678dba0c8c1928327065202ec22686e908ce18267ed838f1f75119e19283290172119c19180bb089a1bac30483571f9610746dc46eb906e246c19c890f00ca43d470b46e9864a0ca405c84670176145c00985050a1a15c42b98ccb0c8e0a541cf82271166246c8f3890e8dcf1414191850d064a3dcc7be8a2b06a615c42e88f848dbb0c8c19283271fa23f941a98ffb00da121235fc0a3089915be19183270ade41447e1838d1a911af606e80e48d5b2b6407244859aba12147e183931a9119f605d839e8bc33d0411e8f908b7f3d9c05d8db28b730c8c7b980bb1b7116ae1938f81017637022cec0bb1ae5119618884648aa3004c62a449580da397a242c38f07323552232c2ff01c9109641c8339106510861c88d28875b141400243a38b3e167448c8065113d0e7e191832921da3f5412bcdd308424012115c4251d450396072890704ae201c096822b078a15441dc888300260c8c25984e10f3e1de41cf89031bae23dc45483ad074623ec26480a5065a25821d6c32500c20c9c1e1859b1996242c072890704ae201c09683b9121a226c26e43a3864a0394483855104ae201c096822b078a12cc270879f0ef20ee4441839f1206375c47b8061064e0f0c665890b0d8a166c35790150f4a1ef430592370b7d0e7e07289070aa2095c403812d04560f1425984e10f421bdc1938329227616ec25d867d11b1095e11583c501ca241c2a883b911060c9419387b912060e7c47b8ccb1216167c252825710b208045f242578772220c1798325073e23dc665890b0b3e039448386c5064e1ee4481822b094a0f142a884df0f3e133426d80610786099446c865b0f5e125448686a905ce095c1cf88f709b6018419283270786099446c87b912060394483822b094a0f142a88ccb12161b1426f879f0f2e1abc19488fb0fbe119447f4265801e2af4132916e873f08ac07283b9001e144c1d1839f11b2447c1f1859503550e7e1dc8883064e1ee4481822b078a0394483829d894a398a115c0e5120e0c8c1928327141a23dc1e6822b100e1ee4481836d23163efc263832d11f508ae0728907064a0c9c50688f7079a0ee4441805b0b42154426682f30a2e) (q (ReplayFast.packedGroup 6 0x1b7a118c3250652184c30a85e4832f24a40ad88ce8037117c00d414da122039200dc197067e0d0400d8197231a248c0a68813002616ec49a84ab0631065e1a0833b068a11cc0cb88bb0faa22ca0cbc3450682053400d83230652065c22687d50122204c41f85bb046203943688316846324d4147812b05a2285c3ae86fd095a08c21a2c341067625043ea9140868311d419d433f8036127219dc01b06460ca419d891b0896182c19d891b0faa259219dc01b08f6431c4964319814a006c191832903bb372c6dd84191f9905360ee814d003646341d3801b231a10fc00d918d029a0efa0eec14d032f0c641f5414d80360c8c19486be81bb104c6db401b832e053421f8923098e065c0a6845f01ba0c9419d8ccb122e0ce44b288bb00362b64072881305a2488c4af81dd00da3e8219dc45f01ba11d40cb845f12ca1414286893d0ae220fc191832515be2b6410780e4832f117c06e819709820c6623c9140832f065c00d425b9716488a0cbc06d221905fe36c842b082a3e2a0a8c0610785006e1d6801a828f117c496401b829a006c21f8923028e11544b2868d0d02131c0a88b4b10260d14072414d88ea051a02bc3651f79006e260814700361b3c34a819706da11c48fd890e803713040a3825b00ae0c8c192832700360cec0bf831900921a1c29586950d1a065c0a88235029a1c343da833f08f20d543008fde867f0c64193832907ce10ac7f8431986460c94193832906e105fe19283270652353422b8d52828f117c06ec319125a0374887880c81bb0c6449680dd123611fc498817f123611fc49886d523f624440a383e906da1a544944147828e246a18cc0dd08f6246a0bfc2c10631037634680dd0982259206ec3cb101a128431580dd01ca130425d892d125205fc488833f0681015e346845f00ae0e7c1e5880c87d7379c49843e986460c9c19483e88797128419183270652131c88787b9123624b4494847d1262037407283cb068224441b683e99f5210547ca43cb8a2e443c496847d126203740728013116a0b3c161886511ca367c55e822721ea0c7a1cfc05704b60e7c263843f077f11d4491439f88ea204a12dc4c1221e11c4405419788e2247a02bc05708be230c2608de680af117c3468057032e24c412d84c11235096e06d825b06330cfc35e425b8822004c191825b063202946d7433f85a222d20cbc05701b61a34009832306520cfc1cf819701ca0b4445980a50d0e37320cbc0db0a2e004c84b83bf014a065c0eac293044d065e0cb824d03a90efe06e8068873f130402b433f8d1a054218cc013065210441df405788be1a3402b83a7073e054618c8151067d0efe12d8415014a36c21cfc0db064e0ca41df892701ba0394163839f11c10efe06d8327065211bc4a080dd01ca0b1c1cf88ec874f10fc48d439fa276132212dc323065210642168f9680af117c02b825b097624a212dc05708ea096a1b8cfc108ae3eda19dc325064e0ca472784571cb105461c88323064a0ca40a8425b897624d20a8cf9708ae3e4a02bc45f0d1a128419283270186096c19d8941125a245c032889705e60374072812b068a0de449e86c7040e0dc418583c502a2015c1de4379864a332a1b8c0651ebe225a1a2c2d111750cee12d845f0d1a1284096833b08ea2444032888f06820b4c4328595125e0d0e2cf820707ae170a1a0c065111e0c9419384f9141a24bc1e283be867f0c941948d3d08ae34fa0a8c4cf064a0ca43ae8755022a054422c8fa28677039406e896484b7117c34684a102fe250449686bd06da0c6406185170a0a144c286812b05a60b1c43688ed0b2a24f41e5825b0a86225a18cc325064e0ca47cf84571f5105fe09680c3079205fc072833b01ba096c498417f87920db409680c30d9213943cf879702fe1de418c417f8d9204b419183291262182c22780911ade0b440bf433b8772039406e889e8633122c243869708ae0e9a12dc36d05e6375c2d0805b0ef626fc3cc8459090d08c609580c301d5075619283291c3a115c70c4197864a0ca46cd84571b2d05fe22f88b482a31e5c268845708b612220a3c01306460ca43458c551b990276706809d1a36070475a409d836606ec694407b80f602740bf8151028e0c8c1948bd91165051e05d83230652051c201841d08663f2a0bfc68702fe19f40bf809d01764354459417f80f61b9a04ec07b0426027411a823b047a16fc0bf868b23c617820bfc09d047601ec0a380bb02a30c8c1938f731f020e3c7c6414786460c9c1948db9089a37046e48dcf0906106c379409d80f6084c0108e2b013a38ec05d8bf2813b008403d8e2b013a1a2c735823f0b39027601083271cb60c8c0a88e4880f700841918327013a01ec1168231045e38ec6b98e491cb639ac0a38151871e399a0a3c4470aa101ee010807b028e05440bd81751bd1054670681711cfd051e03d82130042001c282850d064a0c9c83b90f500ca0ee417e82091c1a3c8c78e817f1e6e051c1d287db1e51051e865842680f705440a3802106523834798852b171a1c24396807b04b6097428d8e7e82a30544003850d04b609740cb83b9041a210c83b90e8832f008400381b1001e144c80981ab1bd206cc73a41478646051c12d825d0a363a620a3c14702a3084c42390cb1055051e19180210dd6392204ec007064608cc04e81470a36) (ReplayFast.packedGroup 6 0x4e0328009021e0c9c1948013227623b43608bf50756200c05f80c3072203a404b88a481870ca40048bf5021e1b0400d84df0f421dd41a08329064e44ec401885500920e82009c01306f20a8a009c2a300ca002408780c90036145c28282310d82137c3d187a10f161dd406188dd002613243078112829b1854143863882270b842ca81130bf622b2089c85d00360c8c194832d07423e7421b81c301223cd2009c00911ba0a8c032810f0192145c009850506460ca433286cd0c1e22b434785fb05c202946ea40c3821e0a8c03280090192145c282836d11d205340ad86650d9a030c307868e8187044c16e80c282b7002447480c90a2e004c33384c8829b0db40a640c3818603920a6c3250652056c032810f029a0324264806500360c8c192832d07a23eea0a6c113029a030e06188b6846324d41b68916841b3dbc69b40c3851a1cda032c2a300360cfc087820d0d86032419483270012238489d891f00362184032880b018612b41698049046204140ff8259124641ac4454065819221841068329064e0024470913b123e003c28982e1223e06ac032890f06da096c104883684b703241938f03059e22ca118c0c3095a0b4c224420d8192002447080e505ba458a0ccc01b0add002600481990b7612841d580bf06522fd434a810f00360834021825b01ca1b0c09582c70dca041437b875706120a3445d420d8012066433185bb0536006c194800700421a340d882cd21663c62004c1990b7612841d5811906522fd434a810f1026083400487ee841b0c9419383c507920ef440440098d8208c400d84df0f461e943e987bd041a205c36685670c7a09f41488008841b08c400d85630c7a41c414883e883330a8c10683e103310996191832706523f147e6836d07ce2442106cab30333043c064801b0546066448f8935000e1b0400d8385095e203c14d800f0a2606c40d68325199637cc877891301ca224c1e482c503fe23020ccc2a3021e032400d851700261414191832903321b04252820d01ca2e2c1328df30992183c0528dd50bf6213c1c287fa84cb2e2c00d8861070a4244405420d894a006c19390f10f3e1e5c6e384f9021e032400d890f08ba0cec143859522020b1442e41998546032400d8323064a0c9c4918ccb241a245a0cbc3c90539044e19283290c2618540cb410f821e0a9c479410f86520c9c89d8939003607544a082ef12860f5c0648927095e35d43cf87790746044c88f826512320db46eb8721113e043c1dc819910e60834552426589b6018413242a7803607544a082ef12860f5c0648927095e35d43cf8797074617fc08982a7099a0c9c3dc89390cb61f7c3d7855312610bbe089832905de2fd449c42ef83aa25041928ccb12320f2408980c9124e12bc00d836d1be6039487887a10eea0cb41cd411383aa032449383250616132449c82ef1996044c48c42ef90320c2c49c80c305de07544a080c9124e12bc4a185ff07ae03a404b806886170bbc40c81d51282032449384af0036145c28285130a1a0c9c194913b075623cc05f830b0bfe0e1408292131716433a185c8f305de07544a08819025a032449384af00360c94665891907921ccc1609163219d0bbe40c801b0092001a153c2ed05e60ee444f41d5a24e0a8a0a8c32706524682089c323064e12a41b6832d1f89032606483cb1272006c3ea8941074e044c1dc80e5113e01a45c5909110e6075440c88f3025a030c25382d50cb6061c82d84e08227006c003801b01921f544a083a70d9229243d5875f025e044c1858209108d044e31d80c98192044c3ea815108be20e417782a700360a448918407041224bc2ca886485df145c00983b901ca2e2c30b81d50451032608987d502a2117c15388cd0c2a20e42b380c90512223c51f83b8854f0c9c1e683d9122213e449742a58bfa2922151c01b0a0a144c00381b10b3105460a381138faa0c941938113078a0eb2089c1130faa054415288bb051a184c00d8813054628d2152c15102260f2c00d85170026141428983230a1a0c941dc80e50da22e2c1ba87e1204221b40ea88bb102624d444b82d5045223b4061865b030e0a9c3a587d305de0a9405d8a2a85df09f483a42a5803612c4151c567107d054619183290146131c226411380361b040a88a490f461f4c08982a50ff60a8c2fa86350ace20a2152c6c1025e184c14682a5218217d42b387ef05470c8c19480a3098e1142089c01b0d8229243d5875f0796044c52688b68227006c3608a49094e47dc151887700ca22b41b68112854704bc360801b064a0e7c1b888ad199622fc10384dc82a31b0430983cb00360ee40728b8b03aa0bbc8488151116e1fec4528877073e0a8a0a8c2ef0d82184c2688315101e1fcc40187f7018a196c1648187054e1d243d9859b0b42054440443158d82006c1d48315070a21a218ac2cb094e0c521d4c01b11d20efc42a41d58a2e004c28982dd14ae075418842a5825e0a3415241138f3e1de43d18791227e0ce408983a882a30c94193815087d7082400342ef85de0bcc43f43e987721fda1e5c4bb0b750efe16a8ede875b28344af43a7864a0c9c1e283cd141a24621cfc3250b3e168445f8ccb11590dd6282850d0ae50dc62d08540868b0c940328ccb11350d0600d833f8362001a19dc3250652232c0ad89108633006c003431786ea))) (q (q (ReplayFast.packedGroup 6 0x141c2cc4009818a002444a868d23350026024800901d6024c440800d0a2a230425984a502a21fd2024c199018a01644248139027a1a348cd889502c21fd402484b31a3a06cc685416181262204062868d2336225400480eb001a145425e8875070605843dc8075094a22420ccc009018a03ac02c809311022aa407f919b112a07540cc807483ab031402c8aa901fe466c44a800d0a2a12940a8c891097a0e0c3dc400980b221240498881001208244114009800e016442480931102146428385150a1e075444a86c90792221427c84bd139a1fd4004804902a10756062868d0d9a44f2062c0eb00b2212406280db827204f406d814902b733fc0db8df6829306cc0e08d1281b704e409e914a818b016428385150b3201640498881027e003428a80db0fea295c30284bd10fa225444283830d9204bc1e487b91122031432d83fc81b7016406d8aa880b316540ad87f5113201640ea887d05ce052443a8199012622041618231098a22541eb8074846304fc09c8fb51c7a08f47a3414982b61fd40a4815b0fea0b9c25084a51122033419a415b8126220409588990d8e21d4168816106121d743d3815b012e22243ea8895076e21d40ad809711121f54259889482b707540ad887c83ab04fc09e82df21bd056e049888110ea0b4409588990d8e0584184875d0dfa426425988950126220443a82d102562264363816106121d7437e846102b5066643a81618126220409d828d04fe227418f887880b3226407581610fea0664345887503aa2254049888102760f6402c889d0c160c7c444887908f6480a0eac5190a0e46343ea860e833305843fa889901d6024c440813f027a437c43e88231dae06443ad86870cf61ef40c1889509da0f142e0418387ae12cc460416185ce04ca075c093110204fc09e82c121be03ac43e4149a21e2252099c05314a103ae1618874812b04ec73d4093827e04ec049818b10f1024e56c80950126058443e813f113a03ac43a821505063d143448f3e81d7227404a809302c221f409f8139027609f443a8823042a03ac44c848d1092050c12a8ddd02ee3802075c16110fa227410a8823012a024c09f85b70ac6052412a8f4902860b8c4244093812602560b0887d10ea0b2c04a40938126025684887f481271b4483a809310ea058443e813f052621e44118215012a050c42482e30176108a04ac13f027202ec6b3409381d6227443a85f90bee058443e87eb027e04e409d813d0122024c1298095047e092c70a8d631bba384c1718293109221e4099882281d704fc09c887501d6094c11f824b052e384a075c87501b6058443e813f002204e409d80eb014a0a5c18f8879042a359c1248d9081d7098c44a84b304c6225409685f510ea058443e80c1027e04e409d80eb0df21bd43a08747052e0c7c8c888790c3a3be444688910e7612ec12485c482c304fc09e82dd21bd002606b800882b71f544444151912a1fd443e84b31575051e0a88147082a10646d241518822147c1978160828f3e246d3842d1ee1044e019806e821f001c00a9139159d03a636090a081cb0aec15b858b18f9032e16782c913b101ee2e585d30bc5006e87687e51b9a095a00cc0191f923c941c48f1480333c84795838f1e21004e00386690cda3a9a007c23d17b5002609f813d0cde0afa003c01b000e06c428280090b6e0da2004c0cb0012006c1f5801280130a8c065800f01ca143483b8325199643a4893800911a60064465400980f6055c004407b912e221c00cc3cd00f5002600c8009112d006600c8323064a01ec83387590e2e29840c1400980320024194891718c61ca43a091890809039607280bf0011032e007850d20ee210c41590e9104a0c9466588330b42002400d83292416449c41c84e3107d03262d084e280f7006400d807a817f1b4c55c407b8d920a92032c1d10561003e00480190036003c289829521960c7c0568065000e06c487a90ef00be06b41598c6080cb002414a83250032006c28283230a1a15c4515401980360cfc00c837b0026449c0324019803201ec18c4019802604bc00c801b07a6296203dc01305fa0b4c16782c500f60a141b3407b914a0ca4193913b05ee006413e80092416228445a87fb116e187c18f80ad223e032c8c890f503de04a445983e71855019641f828b117500862cf837d14d1006600486ad06060c0417e800900360ca41a280211136482c8938019107220cc41f83711049006601090f500120c7c101801880430bf41a280090a0a143403284930a7615c4010406585fa01941a280090652482c010c05f05f609f4004862b0036003c2898325000e008403d8531234e06c4212911903f206b46588f5904de146a032c0090652482c17e834506060c0400d855b000e0824419883f084a0f3450d40138d5a00261518013078a0eec03280090192006c1938329017e0754074913b0992043c07d8376821f0f140cc40e991da0f2446e40c3872e107c6ac40bf8546466c2dd8013017e0a8c1e283bb00ca030c1e4891301d20e2422f826481d316ec1518013078a0eec06183c9122602fc032832706523fbc1f3845f1221030e1518013078a0eec2dd8065126a245c0a88146817f019425084af095202fc2dd89348027004c00d8323064e3f0c19680648027075400940bf854612848cd401380ca004c25085bb07a9) (ReplayFast.packedGroup 6 0x16600682c1001223ac482891505162dac39387250e921d540cc83050d22042a024c4bd001a0b9409f81390276143c09e8049118e23d421d834911fa0ce46fd4049801a0b040e34021801a0b0400488b9114e07a4455400d801204f402c802101d6061c7568009004203ac0248093001a14540ff909101b6241425e838311ea1ee40cb890081d7012404984bd009216540498515001a0e0c3dc8059001204ec09e885b10ce0db47628e9103c63c0a073c009123a23e449084a310bd0086049813f027a437c0738021078a12e40764021801204fc09e90df01ce23bc84788d7040e024c006851501d623ac25c83dd0706236c3dc802111cd03ae004813f027a437c07388ef211e235c103859f00b204bc7fe40e7827e04f486f80590126002400685150c0a12f40998df311d60e0c082885311ae1ee40ff88e7094a230202cc093027e04f486f8059078a12e407380eb058a03b425e810481d7423c0498059078a12e40758905097a0f2447a410591d60f2446d40e7812601641e284b9020a21ac1eb83c910de12f442d405980b216dc024c105009101660828093027e04f486f800d0a2a060c25c80e7009212f46f9805907061ee408a88d7025e23aa02cc0e70126060c25c8059008604fc09e90df0012003428a84bd1be60e0c3dc811511d6236c473805b23160e740b0418380da0166082813f027a437c0738183211e01620c1c093027e04f486f80090272141c00685150c0a12f46f9902707063c7c3dc811511ae07fc1968ac302c3131c46f411580120b1448288f5053a2402073c105012604fc09e90df0012003428a885310de181425e886b10b60e0c3dc829d01cd0416099809281db23bc1eb88ea81d724241eb890481cf165443340db8d9a024c004800d0a2a12e41ed83c5070623d43dc89011cc612a426188f8812b34440dc8cfa812703ac04a809304a90256075809501b6095a049c093027e1fe409e90df100203ac04a80db01da039c4028009030e1fc42ca8815040e04e411d8e0481db04fc09c813d1d76097c6fb40eb827e04f486f80931002025436781610ff20b0c24c880481b700443ea80a48127024c04a86cf23c9030e0048203040a2422049ca5101ce025409f813d21be002428c80110a0e003428a8aa901b6214c42b80931442216c1c180490be6466c42f832f094212dc433840d0d0e0db47318f9501863ea206dcaa901ce04fc09e90df04c6235c04980da81cf425404ac1151716025409f813d21be039c402826511ad039e04a813f027a437c073880105861fe2073c13f027a437c04a82c705a2228a04ac1150316039c04a87fd17161654463800901d6235204ac11501ce04fc09e90df012a20040768b8b11ad03b609f813d21be00242ca88ef01d7081c0c14095827e04ec0758e87020a0a7c08a80e7012a07542ca8a511716010c4028201121203b43b683b6812b04fc09d80eb1d0e085408a80950012081c2ca88bc8323447483d81ea81d7041408a80e703aa095400481e503ce1334179829f042a03ac2ca819083ab04bc0968b8b1009064636288bc81cf062c08a8105027e04f486f800905e604ec475881111a2030412a8b8b0b2a241449d8f5f02561b1c2cf820701ce39ec0f280ea83170454082813f027a437c00481390316075448288eb1022165449d859f040e1b1c0c8875f0e8a04fc09d843b1256134409e90df11d600241798abb094212d425689211266198c3c0893f0c261a6c1508254840312cc40241d5831604540ea818b022a00242ca8201040604bc10484b3102a167c1eb8ffc841300241018b5f118108060048805121204b42cf82050995075600481e1105e16543a881d4822b041409f813d21be002409d820104b6214c3f8886b018204b410482551cf60a840f381e504c2214408a908f10ad098610a884c841304fc09e90df02c10456266800905e604fc09d86c9223a1d743aa811504121eba12dc13f027a437c0b08aa901b50806004908f18bd0416847810483ab1fb40c18840820b080409f813d21be0024082885718be096a082c00903c216540828805105e2414484812d1dae167c2654105827204f42ca8a5100860984004813b051a041409782c7102a07543f6859f07ae37c4739817115050a36130800903c204f440889d5058e3ab2132c2cb114d041636480090a0e04f47568207102a03042bb84b3126e3b2c082868709763b3c492832f08563b02130c201027e04f486f8853100223ac09f813d21be235c096813f027a437c004859511de12cc1a14201827e04f486f8201211e098446b4201827a04e410082cd1bee06c41328aa90291099609e8201059a3ab212fc23b1af908060d8813f027a437c0b0800904be2054100813d1d59097e0d8813f027a437c004916304be2012131c2cd01b509860d8813f027a437c004825f83fe096e0498eac84af002409d813d1b0635f40f18d7a84ab002409f813b027a3aec77281e31d0d08c618f92128413184417841d58012080c52880530fd9066609f813b060e447413e81991079062e09f813b0315066614290d911a100268cb800882c305840cc885305aa20020ccc2c905961fc20b0c84d11460b343fc4151815e4212075c2a104be09843d840c5a1860ba2049c0930fe20b1c4294093858a0b4c400405990de242416288ee8013016400480498a2a)) (q (ReplayFast.packedGroup 6 0x1aac08e81cf0579007e09180bd0a5e02940018c3b027e0c1c0a586b90d56048c351811d0d621a2c7ba8c0b088e09e415e90b505ca0acc0d18302800702940018239046e08d4012801f026f2ebc8468ae6804b2e745e883291a55007e87e80bb16d9000e109822d047e000c21e90fd18fd000e116823b042608cc5df8003064e0d7465c4003845a08cc5df8003047e01dc09b86b5024e43f40e68333000a42ac8188c13194e13fc5b48c370e0200ac18d801f21122fe465d81e302ee009c0124323860e46b40a54233a11a024410983070646052a116c213060e052c07d822d04660c8e34583228467423459f422d814a08b411980bb211a2eba194d08d17a108ce11e830702961a2c0528c10845b0c1c0a5868b014a34ac05d832918d1085e183868d029503ee5bf80a501763162052c0a5211a09f409180a51a5602f2052c0a504fa048c35880fb02aa09e41b840fb814a09f409180710a5e02f4052827d060e052c35c86ab02461a8c08e86b1045a111c345923304ee09e42f390b518160b940cb830303460af2052c27d0d4641d413e80a505160a3c35886a30c9e0db426a84d9160e11d458540a586ea0d24183814b014a2f4407d8217192e2f0c13e86a309b21ac41b6864f08ae18c450040a586ea0d241198081060e052c07d824904822d4c63f80fd06da02942228355194d08ce119836718ad0dd6183868702950dc611680bc81f703ec13e812301790d261a48bd104962db21a4c24704922e7207dc27d0d62048c0aa8279045a0db413e86b10246055413c822d04660c1c0a580fb06922f445d5824501022ecc07e8371176e1114052437189b61d341aa8bb886930c1c0a582490482315c63f808101fa0294183814b088a329c1aa8349197503ee13e86b10246055413c822d04660c1c0a58091177e06341b8824916d2315c07d8081014a2dc41b18ca686e32efc048818d060e052c13e8b43175603ec04080a516e20d8c5db422d84fa0c1c0a58f750d16307c5d5822d17650db66768249178d0da61b4836d16f209045bf436d848e093462c4369975e2db41218bb286cf09245d54233846608bc5e8434989b2136c06a43459626136426d834b19090d0e26b84d906462d1c1928b8e868332245d18c04867f15842b2895486772efc0bb8173174d0cd61488aec865308f45d74327989e08ec5e3432599b6094c5e1432386322e745b6823d16ed0c662de8c5704762f4218ac5110a061662183c4d509b60c1c59d831516ce32241ca8ce6861714dc2cc430786321ad435185d5062a136c26b830706fe0c2c18a84db09ae0c1c1bf839900da2d5a18cc31509b6135c183837f205632241ca85d119790c561c7839307162d9c5a8806d19150c2e5b38c88860f142428a851104610c0e14a861f063e4454329416397ba058a09cc009027e04e409d8303060e078c6ef8e8f047a3a12183c13f027204f475c8df5047a3afa182c29913ae0c0e09f81391dfe380c11e8ee28333066443843019b1e35fc11e8d6485fb0d546a842f182364572177c265020500fe01f858d03550b960aa90bf0a9a01c215fce41047e38520f7c2bf025207bc0b442e3809a079a170c50f0a0e15ca0f6c5a103d90b7e35786a10c9904261738108859715342b841fb8a9e3a32003c00703f50ade00390068567001c30142b1800e291a153c00715c906560038194854b001c90c42a3800e3292150c0072439034600380d080a3001c028429f800e398214ec007233d0a6e00391c0851b001c5a64275800e2b72132c0072305018e003806284c7001c8c74261800e453212fc00721a5096e00390ac84af001c80c4255800e44e2118c00721f1086e003900c842b001c3ee4209800e422a100c00720b907ae003865e83d3001c80e41e7800e406a0f2c007203d00560038014832f001c28e418b831606cc68c418b9bfa06dc68341878bda123c207400f801e055e09c813b0456055c05d819682af04e409d822b017635e2007c1390276385c0c581c7001204fc0078157030e04fc09c8e0f1c020fc47084187803a05cc77687e91e79003e004813f027204ec09e8ddb1d0239dc7398e83003a177403b91b90c5a003c3e281871509062e04881c7027e04e40c58a6702e607561da8e00838f1a240064199890221aa0cbcd6502e636320c8c01d001f1774007418b827e04e409d818b1bde08ec745418b827e04e409d82532375060e00481e1027e04ec287813d04e609d408b86a7057d05e6231874c813b04e409e809c82c7175c5e681791759058635485d481cf039c46f4143827e04ec34940c381861d4209ac2c10269032623a80c882671b2452441158bda086a085c52b02c5041630c916081db317c0044065806a0192075c3cd0fa1036e0968d6e812709f43194059827e2572024c47506e1008600682c100120b9417380210c0a12f4024818710ae21ac42d812f223a1b242d0805b0eba06443d3815710a201641e484e680b304fc09d843b10c621ac28c85070a2a143c23b8230809312f4302813f157a003417282c1001204ec46b88eb11b604bc2d0805b0322055c462843b11c6012452c8477063e23c2024c13f157a12f43028104804304fc55e800d05ce0b9416080090c0a12f401080590092215c0f4885a80930034172813f157a181425e802100b2002409c813b027a050c6ec81570091) (ReplayFast.packedGroup 6 0xc471a40cb800e06dc67f8e3f16ce38cc1b0904e814f0c448e580070366029c2e886ff16ce3b041a980311d85029e00381b302923b345b38ec106c201b47634007862206d40df833b23960d0405383112396070c0da81bf067633e419382ff1bfe060403686d3001a06c46ca80070baa0b7c85280cb1381029e18891cb036a06fc19d80a71bfe0d062e88dfd006240ac6fd83531bf1029e1938181014d0cee00681b122aa16140d4833b06821b4c33285930536009c02585a505390d060d8803f067613e418885850352449401d80391b320c9c0d88259159a070c17f800d1ae21b3409180c70462152431385550c4a0ecc4e789e1135a03244ee433b8622472a10fc0a5032d0396006801502da033c10f80e4864f0c9c0df81b5038637d46cc8cfc814f0c448e581ef014e434419d83e112ae01b487d85ac86770c4482486270d3e06c412c91cb1b2a15cc2ea41ff81020052053c3110362472c05381690a9a16c2053c31116ca07fc05389ac83ff0c448e583e11ae242bc66581ef16ca07fc4ee85a100b62a74075c6c10902184c075417b864e05ec0ba81811bc2445471f43279c4e06cc0e08ebd1b3234ba0eac32703a90ce6123824b1c210cce0f380bc824f19dc093432ba2ee47a2092c12500dd0ca68be8dbf0ae90c9e1298380862f0c5c03443258e7a3ca20c5d12d0086062c70581bb1d650c8e1e68a9886430474113431ba0920c7c2a4857280270bdc0098026863338346c4823b1dd50c5e240847915ad0c1e38c825304763d8a181c0d3019e0052175cfb91d110656066819485cb348c788838d1e1d0afe6038ada857b0994012805d00ce0984081426f85f202b4012426b80be0092134c32b057e35aa12bc25707b20f3c91389ee84af28141e6922713e108fe2e8815884731b3c8a14237815e02f2077c13701de00920f1c54d2172173c12b81970c46009a06cc06b015a0a54865802504ea02c40f1826500760362119c6db05ea458c6df805f21d208cc012826b046b19dc0524233a1de458c116c2af042f00ec65041ef93ae26f403482871381000e00181ee83f7000c0fd407b800601ea109c0030e1d0826001857e8167000c05940b5800602d20f1c00304dd073e00182ea839b000c1a840b1800602c20d1c00323e1063600187528297000c84141378006311a098c003209904a60018fce824f000c61341238006195208ec0030bd503ee001916e810f000c04340c78006031a052c003217d02660018f5a80fb000c324407980060822038c003207d012e001904a805b000c03e402780061aea012c0030251007e00185e921c1000e001801f09b2136c1a9835f069632c200fc003003e33340368b5d167630d200fc00306aa007c5df83630005007e26d874d1956136c26a85d107c5000e5b380031929005e07081c50095000e00b8003060e1a8c26c86b109b603ec1a58bbf190a0d6400f908d08ea12045db80690c9e0a5414b827d138a42e45608be302de1f8a00ec50b0a0615c200bc3070296048c26a84d70646005c5a8801d017a111c5d4401d860e052c5298323191e000c87e80bb176e32545c2807914fe00745f390430e1a009c1918c9501762e1453f90fd176e000c183814b14a6323c03c8be70dde1e1400e8131002e2d445e98c890642136426d874d0a5e191c64284570af20fcc62290b51592009418b4017860e052c5298323191e02942238b8500f2005c208802d0642000c09180bd013243f43779043176e1e1438681310dbe0094013cbbf00e205cc3df4025826e1044183814b14a60c8c64784db0e9a32142bc802700490296052818d06463254183814b14a6323c26d874d190a115c00184d509b22b5c23d8ad0814b000c1918c9514fe1364183814b14a6323c26d80a50e9a321422b8ad0814b0c8c64a80fb177d00b6016802b068101d6285860e803f000c26a84d909b62b2c19c8ad68007007c59e8002804b31144b78be2803f007c052802501762e4a012c127014a00940d1811d06862e7420b81cd089e01d20e6d02b167d049e00f80bb014a2e4c0d184db06862cfc22b874d170d029601281a309b6024419281cf024e1d34815844f014a115c65d8253177102960d18025064a106403ac4d909aa2c6426d8b0f00060b0400f80a5060e0f34240807516360a5c57e412783461a8c358864b024e07340e7c1a319da094c5e341cd89aa13644ab412783460c64001801f0d72049c19d826906e5068e00183070d16052a07dc3630689000e00f8003034603ec1268c9081f703ec0018bbf18ea0c8c1b18c6c83472d1407d8323178e136426d834b039d000e5a2800303462f1a001c0fb060e052c5a281cd0006110c26d874d039e0934637835518d9073e5dc8355176d073607d83070296000c221844709b61d345c98b8706aa2e12001c0fb0a5e007c3238b45000642d421e80bb16ed068e07d83070296068c2238c75049a2e4a0d1c52f003e191c00190b5189d04de183814b0886325207dcb4501f62f4463f824d023a2e7207dc137168a2ecc12980fa826f2d14127825116da047605d801e804b0c1c0a583e514a6325c1a1401f814a007c634821718b2093c1288136803f02940018c3b060e052c09186b1003e01c40aa82791eea00943458368804b02940018c3b0bce1ac4091801f00e2055413c8225060e052c29e90210d16)))) (q (q (ReplayFast.packedGroup 6 0x7140de8df0812b000c04a41b39e6e0d8478941ad999613e45eb85830541049e0d89155024d063e001914a828b163c2c981eb06ad0476174835105ee0474861412780062fec8af8b4881ff0b941cb83891a4902c61b28f1680cb0bfc13b400785fe44ca001c1b7000e06c40018065016207e48e540b185ea45f436b8643024d01962968fd70d061c7c17a80fe8007000c0db806500be0c72046c03b0359019600181b7000e06c429685d124424084018902b04e206ca001c1b70162000c56c8007061e012e17a82a4800702c40d881b7000e02348e580030096063a001c2fb04b2051438f9119164a153481c8065055e0aa4001408d836202c40db8007011a17242e7852d01da42042b4864300262d9c174868d00f203e4178408d836e001c0d8808c83f31bb458b418f85f64464032807c824f082458b40ff824e41b2058c1b7065206dc00381b101fe0bec05890ef21d208b42a683448163017c2ba804b03f2310414f854d016241da07fc1b1036e420402180072056063c8e581b1000e06dc84080ed205603fc8c38d990a5a1724105408d8b92173c2e8902b2102010c04690e7054a15242eb868d0f3a466c0b7917712ae008a07fc04d01fe03e417881e705790c2e17482f706150a9629681270ae5096e35786a10c9d095e1528029010d08562a5846a8417026c18541fd9c920d4c72941b383660d0c1a9818a806b079c01a40c780ce099402680c6836f06dc036825b0416472c84381b700da00c403381b104b6082c8e58ad904b20f046cc8b67029e07f45f7420b836e01b40d89127042a2b6412c915083fb095c10581fd06462a9a10ac1b1029e06dc5b3825b1b3200c470d41cf842a073a0dbc1b1029e00c40db4271a24a08b48aa805d0049079614d864a83831b341b68026806f00dc15181e5010e11a20dbcb6704e106ce0db81b30382345a02ac18d00a90db60fd834f0c4208c21a1c3430366070468a43218cee0c82185c2e90616163c17f812286d3096409141618d3a05821a8c2e90136089c86143278cf20c9a12dc35103c200240d891190a72096c12c43678b52078400482fb0b1e1b342c9867706af0bfc013425b820a096a1a8c0070d0619dc0d8822d06a2164c0f080090b0a0bec2d4802705fe0bec09490e886a31c0c27f853900be07e413790768693078400482fb004e07e417f855520ed0d1624d826a868738a46fc41b79a0606dc6fd4307892e18940cb42fd8e320c1c70f8e6a84e309c41a081c105fa35141ae8d4a85fb0d8c17e43418682390c1ae8e4a86830d8c1aa8e548677021c85d43278d0a009a190c1fb06990c2e17486830642430a17fc6270c46065a16dc673004d09c66a781c104db39a472483571ca5087e15782e8842b0abc01241e38cee1a0c013400799de001a0e1c1c31f360d747c941c386aa0d8c7d3417b853619320adc55504d9032e0aa85d7023a09c41048196818f079c0124035819e0092003c007036200d401fd0e9018d00d601a803e818f017c10a40a78b52310414f82fb001a12fc10980cf03d2021485c82bb0d3a175201fc03f000e05ec0639035014e340c2e880cb16ce0d5c68040a796ce00fc0bd80c703860f7c053815a818f00fc0d8815b0b0a0c2c0f18d01001a001c02f8215018e0b6c06541e3836200fc0ad800d000e017c10a80c703c6032a10ad22b03f1078e01f81c316ce0b6c71941818aae04320bdd093000d031e296858502f5029e81b8ee0809714e4110403f800e00340638585014e16a402584bf030214b42e781e3207a046401f41e38ba214b425f85a90b0a0bec00681e28303012c0368180837f3dac1298da28097001c05390e9000e029c063858505f600340df852d0a9a065c10a804b0c4642e20f8c5cf0a5a16142a68197023a42e48658572837f029c0e081bf000e350c0c090351a7a164c1ab90271a750606003871b014d01ee2c986cd00f619c410f40a7818e161400381b100be06040538035818e001c0f8803505f600340d8829f03ce084a0dac05f20ee0a7c067826e814f031c2c281b1162e029a0bdc2fb03e215340bd4181a2ea07e20bdc56d02930a6c03c40c7800e43bc00381b10dda45d488c400785fe458c003403f818e065c2a48122800f0bfc003803f0ba205ec6cc8b670dfe05240c081b500620d4c6fd4181807e05ec6cc8b670292001c17f85d103021bfa0bdc007007e06c40bd815a85ff423c8e54007800e366403686ff007e2d9c0a482ff036a0d846ff42ff800e366403686ff007e2d9c0a483611c7d001e0d8803f02b6449401d803922aa092c003415b82b606d40e18cf8849702e401241499c6606d46fc40cb9c7e070c686403fa11e06fc01f81491b3206cc5b38ec12396174406586fe829306fc0d8814902f7449401c833a807f00fc03680a7837e0bfa01fc03f1b3206cc0df86ff1d9a2d9c1b08ec0807f06fc0d88149224a00e403740078362029c01f8007064e38dc188817b068248c463e806d2452142471c834d049638d21a0c0a703620c9c0038cff007e2d9c77042db86c60b6a193c0a71b320c9a125c3a504950c9e18880a70362449401c832706770c748e54327800e0bfe0e08d43006234f41ab8b671a75092e71189dc834f092c72040e598fa00d428480e5034d032e1af8ec8814f001c18891cb014e37dc06585d11c722d9c719818186a6) (q (ReplayFast.packedGroup 6 0x45a47bd4047a24e004c6df80210032265c4d086c9025e011c1ef899900b6263c024899d0c3a1bc2023c013008d00de0aa8165006e263a023c6cd008e175202dd0e9232e1b340fb81550bae1b342c9858f00f605ea023c5a505be071c14e403380d60092013c307004d004e00981550bae00cc36d9163052608cc11a816c806700cc2e88019004200cc1e283df07c203242d486cd132e2684009855702aa175c09d86ed0b26016c11881330f461e440238019004200cc1f089a107be26640098993226e267405c87e680b700640108033078a0f7c1f080c90b26004c376813b02aa175c03d8198808f05940a24037858207b48b38a71030a0dac4cf81cb132a0b1c3dc89448067004c0aa85d7008e153485c9115006e0a5487785a9195a00cc8f981b51649011e00986cd0e3601160aa85d702d244540b080a4802709f4010801921d2004c05f9163052642444c7881b103e26444d282c105ba264c4a282f3132a185406080eb078a0f7c1f089991342134c02d85a109661b04240812d146e2b1c61e80db022215742af8045008e0cf403986570cb21c12075c0190042458c05f89a505ea03944cc81eb0152438c24083cd1e51004e87480210032004c1e283df07c20326064827d131e264414c89971332268402d85a101d503b6904865c819309f414a8993131e26444cb899913421b24097805b0b42032431b899d128a054419b8c3d094a12bc4cf91211335004e00980e521d209f40108019131e264414c89971332016c2d090e301d7269490080eb079a0b0c4ce9123132a18a41b4401381ca1b34874827d0042006489382951342264c4c7881d1322265c364812f133203241e6899d02a2187419b90e50f061d7c184830d058602a44ca80130ba9039627c857b097a444a04cc09103a900de24d826b02d100863668099004204ec8d180ff0a9a051485c402181da008404c8019224e00dc07240ed813200848158019006e1d3407680a90b9a012a076c099004200dc3a69127210200648f982e10d9a1744296823103890086874809900320c7c01086b30bae03b48c890a3142a0cb400040ed8132420405d85d116ce02d68ad81248043026400c802101520fec12c4021813215a42b58ad9063e006401081f10b1e052203ccbe906aa0502010c0990ad215ac56c8643024601e400680ed00420ba204cc6cd0032052c09d91a301fe0ad42ea83df00da164c2c78b6700f6155c0cc82310132009c05a866303d1026609d86a705fe0262118d1e906561a9c18341e98b1212120ccc29b15c1052e0a786cd003208ac05c80bb03d2449c70b80a723d243fc0cc829f0baa052c1ef858f16ce08c43598001005204748a3803107220dfc612429f8d5e0fec195414b8d9a052c5b386fa83d32b6418f90e9003202ec0a78e1703d20a7c5b386b30bae00040148ae1202e28543438399085a2e520f4c5a30b4a07a214fc6cd0baa0f7c2c9858f16ce07948a280ed15e5079614d81e5051719c40134287851e06e452740d981b243ba13bcc1702de2eb2138c2ad044900de170806109f2332c1ef857b17ae3cec34f86a5006d09662e6902b0097012c13b8f1d06a63c4a0f8c00910a2084442b41eb8d9a0a942ea41e9a1ae071c15941c594aa0c92053c0a708f611fc53641b985160a4403441b7810e10320d6c26f239e43620d5c2270189063e137803d0029039635980230e9a0caa053ca630902297a04ec33100510066677809d00da029c5b38019036e06b40d5818f199603920d5c1ad16ce1b342ea85a701cb41e40d54019813a2d9c053806d0032000c78280e51e020d845e741ab800606ac0dc8e07071238220d5ceaf07123ac201ac0350029039604e902b0ba200640018c19031e332c83c80e4831f14b404e8019001a063c3a640e59e023c141c48f02814f027403680190362366405390e8813b006404a8585024e00340d886cd0b26027400c8095024e1b340e281ab16ce039204ec5d1013906ae03583df0b0a06c481a81ab069507162c281b103ee071204ec5c903e243a4299809d03d507061c88f02820f0034132810683770b344b941a38816006a0cbc2c505a625c20c5c2f903d20054012808904f5015e068921e805f0bac02b802f1f760d6c7e94057a0d20d6402b414b8b26163c0e081a3032e0476312855881ff16a4752401981fe2d9c00c806d00061b342ea85a7057d03fe0d8811d244232b4093800316ce01bc135857b00ba09c427a80fe823b049c2e98b6707be0c8400c80e4813b0a6c009404b9e363c441aa8f288033027402585c90b9e06c433b8287230e052c00c8ad9023900663468b670ba2000c25e9079003103fe07f818a813b1744092804b0ad2172429680030b1e05245b3813d013a06ec1af818a81370bdc012404b8b9e012c12c80430b9e026c07c902b00520a9204dc1b104b20a1c2e491870a5a2aa404d830a850f36641b390b921d106f64eb81bc8377000c6918e0703763aba13bc35f06b23c3212cc5d1024a173c152420b92aa252c143894c841300b4043844e835706ac01d902c83fb079c00a802d017907e60fe835906be390a0f7ce511c8d07ae8f981c59da601ba0dec1ef00d20a4424f4187830e113a072c00315bd029e05380e4836f000c5fd81b9174906b60018e0b03723aca0c7c067199613e40d6803717ad0256001818f012a) (ReplayFast.packedGroup 6 0x42342ba801d0a8e0b2c2b891af0406191c32182950a460204025806d026600cc82b81e303bd04ce000802306aa3082040c1b300f20504113808102f5042e0be8e1702de1982082c2fd02ee255a06cc2f917d902c6116810b1c9a148472540578162072a013c0d906320d8c0994005804e165c02b802f15be001410a810521ae0f8c0e3828c800b01ac0368597000a1a843578b8b0b2205344bb868d001a077c2c38299032209ba0a6c6b70d5e16cc2d78169053208bc06180bb0172062c2f8816b0036113c0bd40578d6e1abc5c585910b2e153c6038231029a16cc0b4871d0531009e5c585910b2e015c3678ab309d61f5411c806b0d0e19d405d8349004e2b7c0bd801b065a0892013c0310466009a02bcb8b0172015c0178adf00d60f8c06183c301820004011836306aa32d202bc5910b2e00c41198027046a072c5af83c72452015c5d04235806201b41f183af158508ce000802306c630ca118c54f069d072e79481cb1e2108563658a2921ad05362c8859715c2071c0a640278d1a0034013420b968a077a0fdc67b0415009e33a8681004e07ec1a7407b83921b8403d4203842a421483641c19462114a0dacd2103823c0206ec0dd1b163cc420d8f128297052c16381b5191a080c54541b5841e06d203dc1c90aae44a403d410981460422117d111053104761a3811c81e703cc012422d821614a42928fd88453482c82382988117022c793420b8c0e19c40fd82b0840f113c82f813483731a9c35786b3004d022604482268183160c1d880c081ab06e416b40498092082a064c0d5019101260248291050a25f20fbc1f7040e01a41448a1e844b000400c417f82fe45ea10dc56514dd08164ab8efa83eb08140fa4213815e30a4235907681f303e400682e2841b08344fe847113ed083623a847b13e907de4d28993050626420dcc1b9050e288a0eed01103ba07dc7854207851e0a0451c42058e2638ec1228e6a837f06fc71341f7849238120face2b1ece093c7c841f1810a08a20eed0111de103766e581dd085203720f5ca450fc6297a0b5c00b03d600920a6c14d0a9e05aa09ac13504d103de07b8024817f000c05f403f802600fc898417582ea3ca20f7c02901ea0092049c09300d102fe004881d040a21ba042c085017d05f61a0826c82ef299c0be81771ac1071655f89c3041e2b4a0b7c35502de3a7203cc07905f906ce0d9858083473dbc10681c5071e34ca0a9c153034507b66d58e2f04763d0a0f5c27b01a62e6a04dca130bce02260448085013608920f4c1e91c0636041298efe83cb01a42b38af083670794107820514e902c605881b2822b02a488c9130811f045404741e9867235941248d8e83cb2b141018a7883ab0d2c1a785af245102c60ea80b11e2107561af81cb86c63cb2040c0810e9d026604c8300838b3dbc69841af945606bc7bb83551efd06d64ec8207135506be1ae83631ed9054e2b381531619038e071817d02de3a4a0d1c15313cd06660b28650832f0be41ab414d820a0ac20a5c14d0296083c7f141918076062a0c3c5090a0215c20c2cfd31ba210d4805417b8cd63b720bacd871c163cbc774842f032105360a6898282db113c22984bb081d030e8cb80c282d71b2c0f241658a5a15c42848b1682c30cfc4c6856712a5024e049862f1dfa18b477f41538aca15844f4414d9fc6080c4b6414b9fc608144b5414989fe48120a2d1a302ce017c0b541418822068a099cd8d1c1e08ec776412f9e4610847894017849a005a095c0f902a501460068050824728ec1678196822307d4153407ba32e086a039c07b00e503fe2f7827081db0bec13540eb83a608b2072c08b081102a600180a881b709341278dac81b33614703823b1dcd035619a8ae905122c0201cc039007604c2065c1ef1cbd0196032813b04e503264fd89d113bd030602b8024817f022401240b380020d5462e40a5814a02cc72f822f1eb902ce0fc822f1eb20d4c7a940a5814a07bc1178f5106aa3d5a052c1f906be0d641178f4c80f7175c0b88175174901ce13b85d680b700341314049930a0a244bd4047825629043eb861313a5004e2ca8012808b00ec0d74037889a021c2a24021830e114a00cc0870165004e010801921c6008400c80131b7e265c01b86c9008e0ae417c8019002636fc0108997025e2074369831f219601141ef89990aae05444ce804901b2263a022c0450b5205947c180ca808f008400c80131b7e265c01b899304fe264201bc0370ba21b3400c80131b7e00844cb8037008e03944cc90e3134a156c09783cd1dee47646ca861521ba0c6c4c94037808e004c6df8021003220744cb89a50d86016c1e283df07c226644d09105025e120489184e70d9a02a43cf85930b1e1c943bc807305f202b417f8145006e09e2039c019002636fc0108997008e2694361812f0902139c3d187d30f221e7c3669105103a264c30a9137029a03a44ce85210aba02bc039898f05f643bc874826b0076084c00a40738bea1de416084d305da207c40d85a11bae459c3d7899f06de176487580ed09f9016e00c8021103a011c02d86cd0baa16c45b382be80b7018427c85a70af6160c2ea921b20de1a9415b40478026008400c9127008e268402d83df00e626748b480d508ea3df2039c74d02a1016e00c8021008e449c4d0801301ca26643a683cd02a2))) (q (q (ReplayFast.packedGroup 6 0x141c05f801480232d9c00980050172001c0518b670026003c02180670022003413280c701da0bd40149131210208ca008c043025607ba007c00716ce028c0c48050800f004c003800f05f202b40c68067002215d401a4011815a0be414a814303f9003e003804316ce004c007800d00ce00d42ba8037009e095412f81e7017a191c8468011089d00de0098165006b001c0368b67003d003e0038b670026063c050806d001e00dc12a400f831e001c05b800f16ce1834036801305d20bdc01a80378a1e141c2b8801e802b00542b88ada802b01b41a781d50a1e0a8a007c0bb001e2e2c00a401f80ae00c40174015800e019c5b3804303ae00a40e881f3009e004c14c801f0c86191c1048453002a19e4193850f0a0e22c42da401f800e0a64033860b003d003e003804316ce02ec05c814f00520152003c037001e003403b800f001a00dc003803905f209bc0fe803b041500e601b800f0622001c01b800f001a00e405780bd007a1104853815d0d6607ea01ec01316ce00dc0078007007202bc05e80a1001a097c31f8b450fce00f4020908502b21942020c00d0aea06f402087d5056204741f140398072182c01c800f001a00dc0328b45000e2dbc0c54039801e003401b806504be028405b8b45000e06f403d8a13088e037c0ef80d50b0a011401c8c610d4a01cc275895680f706f40098575001a097c0508b67007a034402083dd069606ba01ec17d007a403a032c03700ca02f40558b670026182c0754065801e003401b80bd03ce2d14003801300de077c1e2819d0faa0192003c00f001a001c04982f900f5024e01b800f062200dc00380af017a18fc3f3800f001a2d9c01f80930882429c2788625037a2c8c0c84093800e02bc3f3803f006e18fc0a7800f002605ac0378021210a08fc32840218aea024a003c7d5029e00dc007800d004202b413780bd0606031429a8c0b000d0316006826f06060c4417c81fd0076004c06c80950189008601b800f06221f540a78037001e00345b38013004203a406a81672262182c2ba81bd04560812074c01316ce00dc00780210faa053c00680d5226207740cc80d18aea06f40d34021829e02f408b80ab01d2113c010905f05760344075c651003a05b2074c0ab022e053c509860b01b742f4068407b80f6411a06cc2f92196194400e81f0818b03148f481f481ab0bec01c81f280cb06f403280db235215d452580e903d901962ba806903ca3bf46d58d391ed204b40708959041e25ca020c57503ca0102003c0070dda0192062c57503ca05340628f0900060352068c575037a03140f68a4b0246022a062c57503ca05347b440c1849a0532007c7d5001d01de08f813e801f00dc5b38013001e047c02e806b00c202f412f850f0a0e45142b8802e801f01dc0e9800f006e2d9c009826f00de05145c581d904de0304359802300e61644344859723220f8c2ba8957037a338c08e8169027201a2060c131031101de03b800f018a0be40568033018103160078b6700260304035868d02920c541f18689031241dc57181c1016e05840d540c1801e00dc037922100ba02f412f8179027a0312058d13115bd011e4ab8046801f1f54007408b837646c410d400f801e01de01b860c801f00dc009800f0aea32a430d9190801f00dc007860b0ca1003e08c803716ce10440098077011604ec28c80c3001e209c0d686890609022e0098cad07c603ac0e4811b022e030434686830cee16442cb8141037a068a03bc01305d20c0c0c186890186003c1828826806f2d1401b401f803e0a6201bcb670026001401b401f81762d9c22784530172036401284910d0a007a01bc077211e00da03bc689006e423c05d8b6702bd00de3ea8036803f113c06c90d722ca007a01bc0bb16ce004c0df80370aea0a5432390b9040e00fc03b812716b2306203bc013006e15d414a80bb16ce191c22790b9007e06fc10380b900ee05dc019804a80ef00345b38303011605340da403781722d9c009815b05f200dc07680332262015a01bc1bf001a056c05d80b9052a01dc08c80d10d0e0be45b3844d00f600da03bc2f9001a2d9c2088013089e02c403d81b9026a079418b8dd11f62357c7b08e6900ee1b8a0adc29916ce405c274815b007e2b7a0dfc0bb031f2d9c0c4416185d20bdc0e7412d939225244e2812d1485048e091814c82a704ec05f822b03d2209a09fc05d04be02f201ec38702f204fc0c7803d1a4e0bdc0984065a1b208640324047837a011a074c15305a20582023c0e9008e27cc82040e9808e3f848ce815301d227a2023ca0712a227945028561008d06ee8d889a481a7059c83b814501da1424046407b87fe30a41318015205a034c01d807b20b104160828098837304fc5a384010f1e005201ac067031a00d20d3c1e5062e3e3a074c4e714861e8c4e987d301d1065e6968e0e8323347c77a83911de5062e0ef80398072097a071c0e3189505a60b4869882fb452406d411d8b5e04720bcc13f03fd00d617b80348023004412b417782f22f5a065c1f9019505be17a813682d7036c575900e82470b5409182c912fd05360918ab50376288a06dc0db029a05ac0d38d6a82d709141218d7681b706fc06d8e3104a235a20b4c69f037104262638108829b091c12082491b69050610e8196826702141114005800a14b488180bb0172) (ReplayFast.packedGroup 6 0x2f40a781270bae055401f80050236040c250827d05f21acc0038299221e1a2c57081eb214628ca001c005000e0024005800d000a00240268003002600ec199400d800a0024008800d018d0046004800501ea019c12540098006004c00a803b001201bc002811f00ba098405e4009800a004c001803b04ca15d400380bb01720a540808103004a03b45d0826300221d3403e8151001100560018005000e004c01d801d0aea428c035826515b200cc098902d04de02e4080833b2172423400a803f002615d4013825b003607a42918020802b0b9c002400f88724692001c007000601b400a4003800a001c0018017016e027c0078107057a03c4287850717420d34197802e802f000c00b81da80070014003806b000604c40e680f1020d000e002805100d6005c0038013003e053c015826505de09bc816868b000500ae3448152803f00ac0024017800e0cc400b801e80570b9c0284017817202ec002800700da01ac019805101f603dc0668265032a141c1978005000e004c1739091221e02fc06e80e68017027c005400f81fa016c079400b81f203bc638805a801303fc0474005800e004c00280090d4a175c01184ef001e428c2ba800b16de14bc87e910302a2083405981710195002e0078009000e428c00280bb211a02d2004c00b00be00140f08009005602ec00b81fc80570014005800f00be078400480130aea00b41898031005607f2018c00f002615d4189800b03c200240c3802d017203b4181808d03e500b600581e10012017c0078005000e004c0d89093021e013c0558085005a021c53d90a3032607f42ba9033235e191c315910d0e9a0f1c846801b008205d2005c00f00260594003800f2146003c009857515b2003c8468045222a004c2ba831f000a00ec003810f001602ac0fe80bd00c2016404180110e9a00c433880708063012c0bd81b3014a05fa015c05f03e601bc0d281a11649005e0898130802b0cc400f400f800e0cc400f80058026003c17a82fb05f204842eb8005002a01b48409131003a049c00b80bd182e01cc8ea899304ba305200bc06d001e004c17d800505ea44c45a482f7002a061c0d48bfb0056001c851800121022e9429580bb16e60ba400b8c18802b001400782fb05ea001c009806d226230cc00a8bdf0116049c3978232802b0bec17a91311866175c05d8b73029e049c5d281731336251404b8990800b003c01186a50d66001c00980150aea0014323852f220643f48bb807314520832002c0072146004c2ba86a50d6600143274015801e008c17c82fb05ea001c009801517be00f401880190662000200cc42b003100c65ef80230d4a43f40b18a2904cd00661b18cf2802b001c1988044801f004c0078575006a003c03580130aea007401d803717ae0054840801904b6004c00e803b006e2f5c1948007214604dc18990b90a4600c201bc0af006e13c200ac00f002a004c2ba80358c8214bc110864505150056009800f0aea054400a806b003200ec0fe800b0652007400390a304b6018c88a831f00630cec09b801b010207a4010ca77157e270c1088ab0802b4234007c06b0032001c00780af0041003e00c800f000e0d2c19883af07ba171c018806d168a08ac106812e801f01ac00c8007002a003c0579085205a30a402a917702ba02f434f8621012241d48fa803700ca055c416400f800e0cc40358019000e003c0568021826e02f2007c06b000e04dc00c806b002a053c1e280bd0156001c00980030136003c8d390a915b202c408886cb0251003e0098003022e183400780da800719440108003011646f40fb8f8e804307a4010401580d600640038013168a00d40579085205a0154109917702ba02f403f822b0c4210340b780370186005201ac007066200640358007026e02f405680ab168a01b4023800d0622077c0fe8049033606740cf91df0a6a08043788034808f001c09b868900ad003e1608013001e1a2c83b867f09d608ac0234057817a02b4055800700261944024909b20ea0b64350822300c6059c115810504ce270c0f281848093194405e80ad037a06ba01ac013007a051c0248adf065a00d4425814b038500d66a78f9901c236e2013c5750c8214bc322822105b500660038331000e004c022806d00d602ec05c8033003215d484091af003a0c4c323808900ca026451988af144e0c0c1748056803302e4019806b00da011401a908f029e0a5c14980b90176004c18782ab0032000c56f8027213e04340f281cf032d00660a780070026022c00c80271b1a3c5c79b842d144d0066009808b029e001c01880a9017e09d4181801901a6057408591bd1302264201ac04500da01ac05c80330176053c01a800d0606015c03a831300ca04cc0698027029a038c4c84075829e02ec035800700260a640458075014e46f41ee9059030230a203ace691f6203046e84035800e087c17480350606035c0678adf0a1e14642068229069d019600980bf007e0c0c0694057842e025202ad19901ca0572022c0130009010603c81c4807315d417c82f500720324632403d8aea00e4064817b1df900ee28785070ae100e658f8f32806f001c13a81b6806b004c08a4015800e09d406b882c8023258c110400f89fe01d2003c007001e014c084400f800e028c008823716ce004c007804d00da02f419980ab0a1e)) (q (ReplayFast.packedGroup 2 0x2c297800f2206054488780730419002e0118bdf02c6443c133400180060bdc17c80091a4e0bd400380130176008c5b78575037a00e46718c3918ce00640348001047a14fc5d640098006046c00280070012040402180530662053c01440098006001c004804321560272004c00302420bd400f8125078a) (ReplayFast.packedGroup 0 0x26001c00280030012000487e80bb0046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26619 : (runProg 6 (evenMask 217) (s26619,get4 s26619 0) p26619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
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
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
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
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h36 h38 h68 h72 h76 h88 h90 h102 h108 h118 h126
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u76 (R u72 (R u68 Z172 68) 72) 76)
  have u66 := (R u76 (R u72 (R u68 Z178 68) 72) 76)
  have u84 := (R u76 (R u72 (R u68 Z184 68) 72) 76)
  have u100 := (R u76 (R u72 (R u68 Z185 68) 72) 76)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26619 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4142,(R Z7833 u108 108),(R u1 Z3 1)⟩,⟨Z1186,(R Z5301 u84 84),Z1186,Z1186⟩,⟨Z2116,Z6310,Z2116,Z2116⟩,⟨(R Z2991 u62 62),(R Z7202 u88 88),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u65 Z440 65),Z4326,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1396,Z5436,Z1396,Z1396⟩,⟨(R u36 Z2259 36),Z6534,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u126 (R u118 Z3217 118) 126),(R Z7317 u88 88),(R u126 (R u118 Z3217 118) 126),(R u126 (R u118 Z3217 118) 126)⟩⟩,⟨⟨(R Z718 u80 80),Z4534,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1623,Z5736,Z1623,Z1623⟩,⟨(R u113 Z2526 113),Z6907,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3460,(R Z7512 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z988,Z5135,Z988,Z988⟩,⟨(R Z1919 u102 102),Z6130,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z7083 u88 88),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3686,(R Z7662 u108 108),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4192 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1274,(R Z5328 u90 90),Z1274,Z1274⟩,⟨Z2145,(R Z6366 u88 88),Z2145,Z2145⟩,⟨(R u127 Z3056 127),Z7223,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4372 u90 90),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1465,Z5491,Z1465,Z1465⟩,⟨Z2348,Z6560,Z2348,Z2348⟩,⟨(R u127 Z3250 127),Z7374,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4658,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5853,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2543 49),(R Z6948 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3528,(R Z7539 u88 88),Z3528,Z3528⟩⟩,⟨⟨Z1063,(R Z5204 u84 84),Z1063,Z1063⟩,⟨(R (R u38 Z1950 38) u54 54),Z6172,(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R u63 Z2826 63),Z7106,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3759,Z7698,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z244,(R Z4242 u84 84),Z244,Z244⟩,⟨Z1299,Z5361,Z1299,Z1299⟩,⟨Z2172,Z6408,Z2172,Z2172⟩,⟨Z3099,Z7247,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z621 15),(R Z4414 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1500,(R Z5536 u90 90),Z1500,Z1500⟩,⟨(R u126 Z2386 126),(R Z6610 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u63 Z3270 63),Z7434,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z864,Z4716,Z864,Z864⟩,⟨(R u36 Z1774 36),Z6034,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2594,(R Z6987 u108 108),Z2594,Z2594⟩,⟨Z3575,(R Z7573 u108 108),Z3575,Z3575⟩⟩,⟨⟨Z1088,(R (R Z5224 u84 84) u90 90),Z1088,Z1088⟩,⟨Z2028,Z6210,Z2028,Z2028⟩,⟨(R Z2882 u54 54),(R Z7147 u108 108),(R Z2882 u54 54),(R Z2882 u54 54)⟩,⟨Z3831,Z7742,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z335 72) 79),Z4288,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1356,Z5400,Z1356,Z1356⟩,⟨Z2229,(R Z6474 u108 108),Z2229,Z2229⟩,⟨(R u127 (R u126 Z3152 126) 127),Z7275,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z688,Z4488,Z688,Z688⟩,⟨(R u126 Z1536 126),(R Z5581 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2476,(R Z6676 u108 108),Z2476,Z2476⟩,⟨Z3318,(R Z7480 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z939,Z5081,Z939,Z939⟩,⟨(R u36 Z1830 36),Z6088,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2664 36),Z7037,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3620,(R Z7624 u108 108),Z3620,Z3620⟩⟩,⟨⟨Z1129,(R Z5262 u84 84),Z1129,Z1129⟩,⟨(R u72 Z2076 72),Z6255,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u113 Z2940 113),Z7177,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3880,(R Z7777 u108 108),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4160,(R Z7843 u108 108),(R u1 Z18 1)⟩,⟨Z1193,(R Z5310 u84 84),Z1193,Z1193⟩,⟨Z2131,(R Z6330 u108 108),Z2131,Z2131⟩,⟨(R u126 Z3002 126),(R Z7207 u88 88),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4342,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1403,Z5447,Z1403,Z1403⟩,⟨Z2318,Z6540,Z2318,Z2318⟩,⟨(R u126 (R u118 Z3221 118) 126),Z7329,(R u126 (R u118 Z3221 118) 126),(R u126 (R u118 Z3221 118) 126)⟩⟩,⟨⟨(R Z723 u80 80),Z4542,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1629,Z5747,Z1629,Z1629⟩,⟨(R u113 Z2530 113),(R Z6912 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3488,(R Z7519 u88 88),Z3488,Z3488⟩⟩,⟨⟨Z1031,Z5179,Z1031,Z1031⟩,⟨(R u38 Z1925 38),Z6138,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2743 113),(R (R Z7090 u88 88) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3706,(R Z7673 u108 108),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4200 u84 84) u90 90),Z194,Z194⟩,⟨(R Z1286 u90 90),(R Z5336 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2149,(R Z6376 u88 88),Z2149,Z2149⟩,⟨(R u127 Z3063 127),Z7229,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4380 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1478,Z5504,Z1478,Z1478⟩,⟨(R u38 Z2353 38),Z6572,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3254 127),Z7392,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z4676,(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5858,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2550 49),(R (R Z6954 u88 88) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3539,(R (R Z7547 u88 88) u108 108),Z3539,Z3539⟩⟩,⟨⟨Z1071,(R Z5209 u84 84),Z1071,Z1071⟩,⟨Z1999,Z6182,Z1999,Z1999⟩,⟨(R u127 Z2841 127),(R Z7113 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3763,Z7706,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u38 Z267 38),Z4254,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1303,Z5368,Z1303,Z1303⟩,⟨Z2182,Z6418,Z2182,Z2182⟩,⟨Z3115,(R Z7252 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z646 79),Z4428,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1505,(R Z5560 u90 90),Z1505,Z1505⟩,⟨(R Z2396 u102 102),Z6618,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3274 63),(R Z7439 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z887,(R (R Z5059 u84 84) u90 90),Z887,Z887⟩,⟨(R Z1812 u100 100),(R Z6046 u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2622 113),(R Z6996 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3591,Z7585,Z3591,Z3591⟩⟩,⟨⟨(R Z1100 u54 54),(R (R Z5231 u84 84) u90 90),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u38 Z2032 38),Z6218,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u118 Z2886 118),(R Z7158 u108 108),(R u118 Z2886 118),(R u118 Z2886 118)⟩,⟨Z3848,Z7751,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u72 Z383 72),Z4296,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1369,Z5406,Z1369,Z1369⟩,⟨(R Z2238 u108 108),Z6492,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3163 127),(R Z7284 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z693,Z4496,Z693,Z693⟩,⟨(R Z1547 u90 90),Z5601,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z6686 u108 108),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3327,(R Z7494 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5090,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u36 (R Z1843 u4 4) 36),Z6100,(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨Z2678,Z7041,Z2678,Z2678⟩,⟨Z3656,Z7640,Z3656,Z3656⟩⟩,⟨⟨Z1153,(R Z5266 u84 84),Z1153,Z1153⟩,⟨Z2087,Z6270,Z2087,Z2087⟩,⟨(R u113 Z2952 113),(R Z7183 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3886,(R Z7798 u108 108),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4174,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1203 u8 8),Z5316,(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨Z2136,Z6346,Z2136,Z2136⟩,⟨Z3018,(R Z7214 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z459,Z4350,Z459,Z459⟩,⟨Z1412,Z5458,Z1412,Z1412⟩,⟨Z2328,(R Z6550 u108 108),Z2328,Z2328⟩,⟨(R u63 Z3232 63),Z7345,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4628,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5824,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2534 113),(R Z6932 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3496,(R Z7524 u88 88),Z3496,Z3496⟩⟩,⟨⟨Z1044,(R (R Z5194 u84 84) u90 90),Z1044,Z1044⟩,⟨(R u38 Z1931 38),(R Z6150 u108 108),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u126 (R u118 Z2788 118) 126),Z7095,(R u126 (R u118 Z2788 118) 126),(R u126 (R u118 Z2788 118) 126)⟩,⟨Z3719,(R Z7681 u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4212 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1291,Z5341,Z1291,Z1291⟩,⟨Z2153,(R Z6388 u88 88),Z2153,Z2153⟩,⟨Z3087,Z7237,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z550 79),(R Z4395 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1482,(R Z5514 u90 90),Z1482,Z1482⟩,⟨Z2361,(R Z6584 u108 108),Z2361,Z2361⟩,⟨(R u127 Z3258 127),(R Z7403 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4688,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R Z1760 u66 66) u100 100) u102 102),Z5883,(R (R (R Z1760 u66 66) u100 100) u102 102),(R (R (R Z1760 u66 66) u100 100) u102 102)⟩,⟨(R u113 Z2570 113),Z6972,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3557,(R (R Z7552 u88 88) u108 108),Z3557,Z3557⟩⟩,⟨⟨Z1076,(R Z5215 u84 84),Z1076,Z1076⟩,⟨Z2007,Z6190,Z2007,Z2007⟩,⟨(R u127 Z2850 127),Z7122,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3773,(R Z7724 u108 108),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z281,Z4262,Z281,Z281⟩,⟨Z1307,Z5390,Z1307,Z1307⟩,⟨Z2187,Z6434,Z2187,Z2187⟩,⟨(R Z3121 u108 108),Z7258,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4454,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1512,(R Z5566 u90 90),Z1512,Z1512⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6640,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7445,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R Z5069 u84 84),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R Z1817 u67 67),Z6064,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u113 Z2633 113),Z7006,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3602,Z7590,Z3602,Z3602⟩⟩,⟨⟨Z1110,(R Z5240 u84 84),Z1110,Z1110⟩,⟨Z2038,Z6232,Z2038,Z2038⟩,⟨(R u118 Z2897 118),(R Z7164 u108 108),(R u118 Z2897 118),(R u118 Z2897 118)⟩,⟨Z3859,(R Z7759 u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z406,Z4306,Z406,Z406⟩,⟨Z1382,(R Z5418 u90 90),Z1382,Z1382⟩,⟨(R u36 Z2244 36),Z6504,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u126 (R u118 Z3208 118) 126),Z7291,(R u126 (R u118 Z3208 118) 126),(R u126 (R u118 Z3208 118) 126)⟩⟩,⟨⟨Z703,Z4506,Z703,Z703⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5656,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2509 49),Z6700,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3417,(R Z7501 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z972,(R Z5103 u90 90),Z972,Z972⟩,⟨(R u38 Z1879 38),Z6110,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R Z2696 u84 84) u100 100),Z7046,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3670,Z7646,Z3670,Z3670⟩⟩,⟨⟨Z1168,(R Z5289 u84 84),Z1168,Z1168⟩,⟨Z2095,Z6280,Z2095,Z2095⟩,⟨(R u113 Z2958 113),(R Z7188 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z4126,Z7807,Z4126,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4184,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1248,Z5323,Z1248,Z1248⟩,⟨Z2140,(R Z6358 u88 88),Z2140,Z2140⟩,⟨(R u127 Z3045 127),Z7218,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4358,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5485,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2343,Z6555,Z2343,Z2343⟩,⟨(R u63 Z3240 63),(R Z7357 u108 108),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4644,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1659,Z5839,Z1659,Z1659⟩,⟨(R u113 Z2538 113),Z6939,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3517,(R Z7530 u88 88),Z3517,Z3517⟩⟩,⟨⟨Z1051,(R Z5200 u84 84),Z1051,Z1051⟩,⟨(R u38 Z1942 38),Z6156,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u118 (R Z2802 u102 102) 118),Z7100,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩,⟨Z3735,(R Z7692 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4232 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1295,Z5350,Z1295,Z1295⟩,⟨Z2168,Z6402,Z2168,Z2168⟩,⟨Z3094,Z7241,Z3094,Z3094⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R Z4406 u90 90),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1495,(R Z5528 u90 90),Z1495,Z1495⟩,⟨Z2378,Z6592,Z2378,Z2378⟩,⟨(R u127 Z3262 127),Z7411,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4704,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1770 36),Z5943,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6979,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3564,(R (R Z7560 u88 88) u108 108),Z3564,Z3564⟩⟩,⟨⟨Z1081,(R Z5219 u84 84),Z1081,Z1081⟩,⟨Z2019,Z6200,Z2019,Z2019⟩,⟨Z2866,(R Z7132 u108 108),Z2866,Z2866⟩,⟨Z3827,Z7734,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4272,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1314,Z5395,Z1314,Z1314⟩,⟨Z2193,Z6452,Z2193,Z2193⟩,⟨(R u63 Z3139 63),Z7266,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z669,Z4472,Z669,Z669⟩,⟨Z1528,(R Z5574 u90 90),Z1528,Z1528⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6660,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3298 127),(R Z7456 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z925,(R Z5074 u90 90),Z925,Z925⟩,⟨(R u36 Z1823 36),Z6078,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2645,Z7015,Z2645,Z2645⟩,⟨Z3616,(R Z7600 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u118 Z1120 118),(R Z5247 u84 84),(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨(R u36 Z2047 36),Z6244,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u49 Z2917 49),Z7173,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3866,Z7767,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4318,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1392,(R Z5428 u90 90),Z1392,Z1392⟩,⟨(R u36 Z2250 36),Z6519,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u126 Z3213 126),(R Z7308 u88 88),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨Z714,Z4526,Z714,Z714⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5728,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2515 49),Z6902,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3454,(R Z7506 u88 88),Z3454,Z3454⟩⟩,⟨⟨Z979,(R Z5113 u90 90),Z979,Z979⟩,⟨Z1897,Z6124,Z1897,Z1897⟩,⟨Z2700,(R Z7054 u88 88),Z2700,Z2700⟩,⟨Z3680,Z7651,Z3680,Z3680⟩⟩,⟨⟨(R Z1180 u88 88),(R Z5295 u84 84),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2109,Z6292,Z2109,Z2109⟩,⟨Z2980,Z7192,Z2980,Z2980⟩,⟨(R Z4134 u90 90),Z7812,(R Z4134 u90 90),(R Z4134 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4144,(R Z7834 u108 108),(R u1 Z5 1)⟩,⟨Z1187,(R Z5304 u84 84),Z1187,Z1187⟩,⟨Z2121,Z6311,Z2121,Z2121⟩,⟨(R u126 Z2992 126),(R Z7203 u88 88),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u65 Z441 65),Z4328,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1398,Z5440,Z1398,Z1398⟩,⟨Z2300,Z6535,Z2300,Z2300⟩,⟨(R u126 (R u118 Z3218 118) 126),(R Z7319 u88 88),(R u126 (R u118 Z3218 118) 126),(R u126 (R u118 Z3218 118) 126)⟩⟩,⟨⟨(R Z719 u80 80),Z4536,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1624,Z5739,Z1624,Z1624⟩,⟨(R u113 Z2527 113),Z6908,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3463,(R Z7514 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R Z995 u4 4),Z5145,(R Z995 u4 4),(R Z995 u4 4)⟩,⟨(R Z1920 u102 102),Z6131,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z7084 u88 88),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3688,Z7663,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4194 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1282 u90 90),(R Z5329 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2146,(R Z6368 u88 88),Z2146,Z2146⟩,⟨(R u127 Z3057 127),Z7224,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4374 u90 90),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1468,Z5492,Z1468,Z1468⟩,⟨Z2349,Z6566,Z2349,Z2349⟩,⟨(R u127 Z3251 127),(R Z7378 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4660,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5854,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2544 49),(R Z6949 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3531,(R (R Z7541 u88 88) u108 108),Z3531,Z3531⟩⟩,⟨⟨Z1064,(R Z5205 u84 84),Z1064,Z1064⟩,⟨Z1977,Z6174,Z1977,Z1977⟩,⟨(R u127 Z2834 127),Z7107,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3760,Z7699,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z247,(R Z4244 u84 84),Z247,Z247⟩,⟨Z1300,Z5365,Z1300,Z1300⟩,⟨Z2179,Z6410,Z2179,Z2179⟩,⟨Z3106,Z7248,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z622 15),(R Z4416 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1501,(R Z5538 u90 90),Z1501,Z1501⟩,⟨Z2387,(R Z6612 u108 108),Z2387,Z2387⟩,⟨(R u63 Z3271 63),Z7435,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z875,Z4724,Z875,Z875⟩,⟨(R u36 Z1775 36),Z6036,(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨(R u49 Z2597 49),Z6989,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3578,Z7575,Z3578,Z3578⟩⟩,⟨⟨Z1090,(R (R Z5228 u84 84) u90 90),Z1090,Z1090⟩,⟨Z2029,Z6212,Z2029,Z2029⟩,⟨(R Z2883 u54 54),Z7149,(R Z2883 u54 54),(R Z2883 u54 54)⟩,⟨Z3832,(R Z7743 u108 108),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4290,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1363,Z5401,Z1363,Z1363⟩,⟨Z2230,(R Z6476 u108 108),Z2230,Z2230⟩,⟨(R u127 (R u126 Z3153 126) 127),Z7277,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z689,Z4490,Z689,Z689⟩,⟨(R u126 Z1541 126),(R Z5582 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2477,(R Z6678 u108 108),Z2477,Z2477⟩,⟨Z3319,(R Z7489 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z940,Z5084,Z940,Z940⟩,⟨(R u36 Z1832 36),Z6090,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2665,Z7038,Z2665,Z2665⟩,⟨Z3642,(R Z7626 u108 108),Z3642,Z3642⟩⟩,⟨⟨Z1130,(R Z5263 u84 84),Z1130,Z1130⟩,⟨(R (R Z2077 u100 100) u102 102),Z6256,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u113 Z2943 113),Z7178,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3881,Z7779,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4164,(R Z7847 u108 108),(R u65 Z28 65)⟩,⟨Z1195,(R Z5313 u90 90),Z1195,Z1195⟩,⟨Z2133,Z6334,Z2133,Z2133⟩,⟨(R u126 Z3003 126),(R Z7208 u88 88),(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨(R u65 Z450 65),Z4344,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1405,Z5451,Z1405,Z1405⟩,⟨Z2319,Z6544,Z2319,Z2319⟩,⟨(R u126 Z3222 126),Z7331,(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R u15 Z726 15),Z4544,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1630,Z5748,Z1630,Z1630⟩,⟨(R u113 Z2531 113),Z6913,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3491,(R Z7521 u88 88),Z3491,Z3491⟩⟩,⟨⟨Z1032,Z5184,Z1032,Z1032⟩,⟨(R u38 Z1926 38),Z6140,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2744 113),(R Z7091 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3710,Z7677,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4204 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1287,(R Z5337 u90 90),Z1287,Z1287⟩,⟨Z2150,(R Z6380 u88 88),Z2150,Z2150⟩,⟨Z3071,(R Z7233 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4390 u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1479,Z5506,Z1479,Z1479⟩,⟨Z2355,Z6576,Z2355,Z2355⟩,⟨(R u127 Z3255 127),Z7396,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4678,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1712,Z5860,Z1712,Z1712⟩,⟨(R u49 Z2551 49),(R Z6955 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3547,(R Z7548 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z1072,(R Z5210 u84 84),Z1072,Z1072⟩,⟨Z2001,Z6184,Z2001,Z2001⟩,⟨(R u127 Z2846 127),Z7115,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3764,(R Z7707 u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),Z4256,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1304,Z5369,Z1304,Z1304⟩,⟨(R Z2183 u108 108),Z6426,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3118 u108 108),Z7254,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z647 79),Z4440,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1506,(R Z5562 u90 90),Z1506,Z1506⟩,⟨Z2401,Z6628,Z2401,Z2401⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7440,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z888,(R Z5060 u84 84),Z888,Z888⟩,⟨(R (R Z1813 u67 67) u100 100),Z6050,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨(R u113 Z2623 113),Z6998,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3593,Z7587,Z3593,Z3593⟩⟩,⟨⟨(R Z1102 u54 54),(R (R Z5232 u84 84) u90 90),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u38 Z2033 38),Z6220,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u118 Z2888 118),Z7159,(R u118 Z2888 118),(R u118 Z2888 118)⟩,⟨Z3849,(R Z7754 u108 108),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z386 68) 72),Z4298,(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,⟨Z1375,Z5412,Z1375,Z1375⟩,⟨(R Z2240 u108 108),Z6494,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3164 127),(R Z7286 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z694,Z4498,Z694,Z694⟩,⟨Z1553,Z5606,Z1553,Z1553⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6687 u108 108),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3375,(R (R Z7496 u88 88) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5091,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1871,Z6102,Z1871,Z1871⟩,⟨Z2684,Z7042,Z2684,Z2684⟩,⟨Z3658,Z7642,Z3658,Z3658⟩⟩,⟨⟨Z1154,(R Z5285 u84 84),Z1154,Z1154⟩,⟨Z2089,Z6272,Z2089,Z2089⟩,⟨(R u113 Z2953 113),Z7184,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3915,Z7799,Z3915,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4176,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1235,Z5319,Z1235,Z1235⟩,⟨Z2137,Z6348,Z2137,Z2137⟩,⟨(R u63 Z3024 63),Z7215,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z465,Z4352,Z465,Z465⟩,⟨(R u76 Z1426 76),Z5460,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2338,(R Z6551 u108 108),Z2338,Z2338⟩,⟨(R u63 Z3233 63),Z7350,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4632,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1655 u80 80),Z5826,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2535 113),Z6935,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3498,(R (R Z7526 u88 88) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z1045,(R Z5195 u84 84),Z1045,Z1045⟩,⟨(R u38 Z1933 38),(R Z6152 u108 108),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u126 (R u118 Z2790 118) 126),Z7096,(R u126 (R u118 Z2790 118) 126),(R u126 (R u118 Z2790 118) 126)⟩,⟨Z3721,Z7688,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4224 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1292,Z5345,Z1292,Z1292⟩,⟨Z2154,(R Z6390 u88 88),Z2154,Z2154⟩,⟨Z3091,Z7238,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z551 79),(R Z4396 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1490,(R Z5519 u90 90),Z1490,Z1490⟩,⟨(R u38 Z2363 38),Z6588,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3259 127),(R Z7404 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4694,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R Z1761 u66 66) u100 100) u102 102),Z5911,(R (R (R Z1761 u66 66) u100 100) u102 102),(R (R (R Z1761 u66 66) u100 100) u102 102)⟩,⟨(R u113 Z2571 113),Z6974,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3560,(R Z7553 u88 88),Z3560,Z3560⟩⟩,⟨⟨Z1077,(R Z5216 u84 84),Z1077,Z1077⟩,⟨Z2009,Z6192,Z2009,Z2009⟩,⟨(R u127 Z2852 127),(R Z7123 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3774,(R Z7726 u108 108),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4266,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1308,Z5392,Z1308,Z1308⟩,⟨(R Z2188 u108 108),Z6436,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3122 u108 108),(R Z7260 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4456,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1514,(R Z5569 u90 90),Z1514,Z1514⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6654 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3295 127),Z7446,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R Z5070 u84 84),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u36 Z1819 36),Z6068,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2634 113),Z7010,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3613,(R Z7592 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u118 Z1111 118),(R Z5241 u84 84),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨(R u38 (R u36 Z2041 36) 38),Z6234,(R u38 (R u36 Z2041 36) 38),(R u38 (R u36 Z2041 36) 38)⟩,⟨(R u118 Z2899 118),(R Z7166 u108 108),(R u118 Z2899 118),(R u118 Z2899 118)⟩,⟨Z3860,(R Z7760 u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4308,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1388,(R Z5419 u90 90),Z1388,Z1388⟩,⟨Z2245,(R Z6514 u108 108),Z2245,Z2245⟩,⟨(R u126 Z3210 126),(R Z7293 u88 88),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z704,Z4508,Z704,Z704⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5660,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2510 49),Z6706,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3418,(R Z7502 u88 88),Z3418,Z3418⟩⟩,⟨⟨Z974,(R Z5104 u90 90),Z974,Z974⟩,⟨Z1885,(R Z6114 u88 88),Z1885,Z1885⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z7048 u108 108),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3671,(R Z7647 u108 108),Z3671,Z3671⟩⟩,⟨⟨(R Z1176 u88 88),(R Z5290 u84 84),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2105,Z6282,Z2105,Z2105⟩,⟨Z2961,Z7189,Z2961,Z2961⟩,⟨Z4128,(R Z7808 u108 108),Z4128,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4189 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1259,Z5324,Z1259,Z1259⟩,⟨Z2141,(R Z6362 u88 88),Z2141,Z2141⟩,⟨(R u127 Z3049 127),Z7220,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z484,Z4360,Z484,Z484⟩,⟨Z1447,Z5486,Z1447,Z1447⟩,⟨Z2344,Z6556,Z2344,Z2344⟩,⟨(R u63 Z3247 63),Z7359,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4652,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5841,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2539 113),(R Z6941 u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3519,(R Z7532 u88 88),Z3519,Z3519⟩⟩,⟨⟨Z1052,(R Z5201 u84 84),Z1052,Z1052⟩,⟨(R (R u38 Z1945 38) u54 54),Z6166,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨Z2806,Z7101,Z2806,Z2806⟩,⟨Z3738,Z7694,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4236 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1296,Z5352,Z1296,Z1296⟩,⟨Z2169,Z6404,Z2169,Z2169⟩,⟨Z3095,(R Z7243 u108 108),Z3095,Z3095⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R Z4408 u90 90),(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1496,(R Z5529 u90 90),Z1496,Z1496⟩,⟨(R u126 Z2380 126),Z6600,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u127 Z3263 127),Z7412,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4710,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1771 36),Z5951,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2575 113),Z6982,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3566,(R Z7561 u88 88),Z3566,Z3566⟩⟩,⟨⟨Z1082,(R Z5220 u84 84),Z1082,Z1082⟩,⟨Z2024,Z6202,Z2024,Z2024⟩,⟨Z2877,Z7133,Z2877,Z2877⟩,⟨Z3828,(R Z7736 u108 108),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4282,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1341,Z5397,Z1341,Z1341⟩,⟨Z2198,Z6454,Z2198,Z2198⟩,⟨(R u63 Z3140 63),(R Z7267 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z671,Z4482,Z671,Z671⟩,⟨Z1529,(R Z5575 u90 90),Z1529,Z1529⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6672,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3299 127),(R Z7463 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z926,Z5075,Z926,Z926⟩,⟨(R u36 Z1824 36),(R Z6082 u108 108),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2647,(R Z7017 u108 108),Z2647,Z2647⟩,⟨Z3617,Z7604,Z3617,Z3617⟩⟩,⟨⟨(R u118 Z1121 118),(R Z5255 u84 84),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2064,Z6246,Z2064,Z2064⟩,⟨(R u49 Z2920 49),(R Z7174 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3868,(R Z7771 u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4320,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1393,(R Z5429 u90 90),Z1393,Z1393⟩,⟨(R u36 Z2253 36),Z6520,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u126 (R u118 Z3214 118) 126),(R Z7309 u88 88),(R u126 (R u118 Z3214 118) 126),(R u126 (R u118 Z3214 118) 126)⟩⟩,⟨⟨Z715,Z4528,Z715,Z715⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5729,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2518 49),(R Z6903 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3455,(R (R Z7507 u88 88) u108 108),Z3455,Z3455⟩⟩,⟨⟨Z981,Z5116,Z981,Z981⟩,⟨Z1911,Z6126,Z1911,Z1911⟩,⟨(R u49 Z2713 49),Z7057,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3682,Z7653,Z3682,Z3682⟩⟩,⟨⟨Z1181,(R Z5296 u84 84),Z1181,Z1181⟩,⟨Z2110,(R Z6294 u88 88),Z2110,Z2110⟩,⟨Z2981,Z7193,Z2981,Z2981⟩,⟨(R Z4136 u90 90),(R Z7823 u108 108),(R Z4136 u90 90),(R Z4136 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4146,(R Z7836 u108 108),(R u1 Z6 1)⟩,⟨Z1189,(R Z5307 u84 84),Z1189,Z1189⟩,⟨Z2122,Z6312,Z2122,Z2122⟩,⟨Z2994,(R Z7204 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z446 65),Z4338,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1399,Z5441,Z1399,Z1399⟩,⟨Z2316,Z6536,Z2316,Z2316⟩,⟨(R u126 Z3219 126),Z7320,(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨(R Z720 u80 80),Z4538,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1627,Z5740,Z1627,Z1627⟩,⟨(R u113 Z2528 113),Z6909,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3465,(R Z7515 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z1023,Z5146,Z1023,Z1023⟩,⟨(R Z1922 u102 102),Z6132,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z7085 u88 88),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3697,(R Z7668 u108 108),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4196 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1283 u90 90),(R Z5332 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2147,(R Z6370 u88 88),Z2147,Z2147⟩,⟨(R u127 Z3061 127),Z7226,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R Z4376 u90 90),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨Z1470,Z5495,Z1470,Z1470⟩,⟨(R u38 Z2350 38),Z6567,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3252 127),Z7380,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4662,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5855,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2545 49),(R Z6951 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3536,(R Z7542 u88 88),Z3536,Z3536⟩⟩,⟨⟨Z1065,(R Z5206 u84 84),Z1065,Z1065⟩,⟨Z1978,(R Z6178 u88 88),Z1978,Z1978⟩,⟨(R u127 Z2837 127),Z7108,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3761,(R Z7700 u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u38 Z256 38),(R Z4246 u84 84),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1301,Z5366,Z1301,Z1301⟩,⟨Z2180,Z6412,Z2180,Z2180⟩,⟨Z3108,Z7249,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z634 15),Z4422,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1502,(R Z5539 u90 90),Z1502,Z1502⟩,⟨(R u126 Z2390 126),Z6614,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u63 Z3272 63),Z7436,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z885,(R Z5057 u84 84),Z885,Z885⟩,⟨Z1791,Z6040,Z1791,Z1791⟩,⟨(R u49 Z2598 49),Z6992,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3579,Z7577,Z3579,Z3579⟩⟩,⟨⟨Z1093,(R (R Z5229 u84 84) u90 90),Z1093,Z1093⟩,⟨Z2030,(R Z6214 u108 108),Z2030,Z2030⟩,⟨Z2884,(R Z7153 u108 108),Z2884,Z2884⟩,⟨Z3842,Z7744,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4292,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1364,Z5404,Z1364,Z1364⟩,⟨(R Z2236 u108 108),Z6482,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 (R u126 Z3154 126) 127),(R Z7278 u108 108),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨Z690,Z4492,Z690,Z690⟩,⟨(R u126 Z1542 126),(R Z5584 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2478,(R Z6679 u108 108),Z2478,Z2478⟩,⟨Z3324,(R Z7490 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z961,Z5086,Z961,Z961⟩,⟨(R u36 Z1835 36),Z6092,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u36 Z2666 36),(R Z7039 u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3652,Z7631,Z3652,Z3652⟩⟩,⟨⟨Z1141,(R Z5264 u84 84),Z1141,Z1141⟩,⟨Z2083,Z6260,Z2083,Z2083⟩,⟨(R u113 Z2946 113),Z7180,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3882,(R Z7787 u108 108),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4168,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1197,Z5314,Z1197,Z1197⟩,⟨Z2134,Z6336,Z2134,Z2134⟩,⟨(R u126 Z3008 126),(R (R Z7210 u88 88) u108 108),(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨(R u65 Z452 65),Z4346,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1407,Z5456,Z1407,Z1407⟩,⟨Z2326,Z6546,Z2326,Z2326⟩,⟨(R u126 (R u118 Z3223 118) 126),Z7340,(R u126 (R u118 Z3223 118) 126),(R u126 (R u118 Z3223 118) 126)⟩⟩,⟨⟨(R u15 Z727 15),Z4548,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1631,Z5750,Z1631,Z1631⟩,⟨(R u113 Z2532 113),Z6914,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3493,(R Z7522 u88 88),Z3493,Z3493⟩⟩,⟨⟨Z1037,Z5190,Z1037,Z1037⟩,⟨(R u38 Z1928 38),Z6142,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2745 113),(R Z7092 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3716,(R Z7678 u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4206 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1289,(R Z5338 u90 90),Z1289,Z1289⟩,⟨Z2151,(R (R Z6382 u88 88) u108 108),Z2151,Z2151⟩,⟨Z3085,Z7234,Z3085,Z3085⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4392 u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1480,(R Z5509 u90 90),Z1480,Z1480⟩,⟨(R u38 Z2357 38),Z6580,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3256 127),(R Z7400 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4680,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 (R u36 Z1723 36) 38),Z5863,(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6956 u88 88),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3553,(R Z7549 u88 88),Z3553,Z3553⟩⟩,⟨⟨Z1074,(R Z5211 u84 84),Z1074,Z1074⟩,⟨Z2002,Z6186,Z2002,Z2002⟩,⟨(R u127 Z2847 127),Z7117,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3765,Z7709,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u72 Z275 72),(R Z4258 u90 90),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1305,Z5370,Z1305,Z1305⟩,⟨(R Z2184 u108 108),(R Z6430 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3119,Z7256,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z648 79),Z4448,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1508,(R Z5563 u90 90),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6636 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7441,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z889,(R Z5062 u84 84),Z889,Z889⟩,⟨(R (R Z1814 u67 67) u100 100),Z6058,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R u113 Z2624 113),Z7001,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3595,Z7588,Z3595,Z3595⟩⟩,⟨⟨Z1107,(R (R Z5233 u84 84) u90 90),Z1107,Z1107⟩,⟨(R u36 Z2035 36),Z6222,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2891,Z7162,Z2891,Z2891⟩,⟨Z3854,Z7755,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z392 68) 72),Z4300,(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨Z1376,Z5413,Z1376,Z1376⟩,⟨Z2241,Z6496,Z2241,Z2241⟩,⟨(R u127 Z3165 127),Z7287,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z695,Z4500,Z695,Z695⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5636,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2504 u80 80),(R Z6688 u108 108),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3378,(R Z7498 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R Z969 u67 67),Z5099,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u38 Z1873 38),Z6104,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2694 u100 100),Z7043,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3661,Z7643,Z3661,Z3661⟩⟩,⟨⟨Z1155,(R Z5286 u84 84),Z1155,Z1155⟩,⟨Z2090,(R Z6274 u108 108),Z2090,Z2090⟩,⟨(R u113 Z2955 113),Z7185,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R Z4122 u84 84),(R Z7803 u108 108),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4178,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1236,Z5320,Z1236,Z1236⟩,⟨Z2138,(R Z6350 u88 88),Z2138,Z2138⟩,⟨(R u63 Z3025 63),Z7216,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z476,Z4354,Z476,Z476⟩,⟨(R u76 Z1430 76),Z5461,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2339,(R Z6552 u108 108),Z2339,Z2339⟩,⟨(R u63 Z3234 63),Z7354,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4634,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5828,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2536 113),Z6936,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3500,(R Z7527 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z1046,(R Z5196 u84 84),Z1046,Z1046⟩,⟨(R u38 Z1935 38),Z6154,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u126 (R u118 Z2794 118) 126),Z7097,(R u126 (R u118 Z2794 118) 126),(R u126 (R u118 Z2794 118) 126)⟩,⟨Z3722,Z7689,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4226 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1293,Z5348,Z1293,Z1293⟩,⟨Z2156,(R Z6398 u88 88),Z2156,Z2156⟩,⟨Z3092,Z7239,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z557 79),(R Z4400 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1492,(R Z5521 u90 90),Z1492,Z1492⟩,⟨(R u38 Z2366 38),Z6590,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3260 127),(R (R Z7406 u88 88) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4696,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1763 u66 66) u102 102),Z5915,(R (R Z1763 u66 66) u102 102),(R (R Z1763 u66 66) u102 102)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6977 u108 108),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3561,(R Z7556 u88 88),Z3561,Z3561⟩⟩,⟨⟨Z1078,(R Z5217 u84 84),Z1078,Z1078⟩,⟨Z2015,Z6194,Z2015,Z2015⟩,⟨Z2855,Z7127,Z2855,Z2855⟩,⟨Z3823,Z7729,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z4268,(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,⟨Z1310,Z5393,Z1310,Z1310⟩,⟨Z2189,Z6446,Z2189,Z2189⟩,⟨(R Z3123 u108 108),Z7262,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4458,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1517,(R Z5570 u90 90),Z1517,Z1517⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6656 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3296 127),(R Z7448 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z917,(R Z5071 u84 84),Z917,Z917⟩,⟨(R u36 Z1820 36),Z6070,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2635 113),(R Z7011 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3614,Z7596,Z3614,Z3614⟩⟩,⟨⟨(R u118 Z1112 118),(R Z5244 u84 84),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R u38 (R u36 Z2042 36) 38),(R Z6238 u88 88),(R u38 (R u36 Z2042 36) 38),(R u38 (R u36 Z2042 36) 38)⟩,⟨(R Z2910 u88 88),Z7169,(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3861,(R Z7762 u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z4314 u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1389,(R Z5420 u90 90),Z1389,Z1389⟩,⟨(R u36 Z2247 36),(R Z6516 u108 108),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u126 (R u118 Z3211 118) 126),(R Z7302 u108 108),(R u126 (R u118 Z3211 118) 126),(R u126 (R u118 Z3211 118) 126)⟩⟩,⟨⟨Z705,Z4522,Z705,Z705⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5688,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2511 49),Z6707,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3451,(R Z7504 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z975,(R Z5108 u90 90),Z975,Z975⟩,⟨Z1886,Z6118,Z1886,Z1886⟩,⟨(R (R Z2698 u84 84) u100 100),Z7050,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3672,Z7648,Z3672,Z3672⟩⟩,⟨⟨(R Z1177 u88 88),(R Z5292 u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2107,Z6284,Z2107,Z2107⟩,⟨Z2965,Z7190,Z2965,Z2965⟩,⟨Z4130,(R Z7809 u108 108),Z4130,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4190 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1260,Z5325,Z1260,Z1260⟩,⟨Z2143,(R Z6363 u88 88),Z2143,Z2143⟩,⟨(R u127 Z3050 127),Z7221,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z485 u12 12),Z4362,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1452,Z5489,Z1452,Z1452⟩,⟨Z2345,Z6558,Z2345,Z2345⟩,⟨(R u127 Z3248 127),Z7367,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4654,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5843,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2540 113),Z6942,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3521,(R (R Z7534 u88 88) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z1057,(R Z5202 u84 84),Z1057,Z1057⟩,⟨(R u38 Z1946 38),Z6168,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u63 Z2814 63),(R Z7102 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3756,Z7696,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4238 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1297,Z5356,Z1297,Z1297⟩,⟨Z2170,Z6406,Z2170,Z2170⟩,⟨Z3096,Z7244,Z3096,Z3096⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R Z4410 u90 90),(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1497,(R Z5530 u90 90),Z1497,Z1497⟩,⟨Z2381,Z6604,Z2381,Z2381⟩,⟨Z3264,Z7423,Z3264,Z3264⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4712,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1772 36),Z6030,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2576 113),Z6983,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3572,(R Z7565 u88 88),Z3572,Z3572⟩⟩,⟨⟨Z1084,(R (R Z5222 u84 84) u90 90),Z1084,Z1084⟩,⟨Z2025,Z6204,Z2025,Z2025⟩,⟨Z2878,Z7136,Z2878,Z2878⟩,⟨Z3829,Z7738,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z328 72) 79),Z4284,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1343,Z5398,Z1343,Z1343⟩,⟨Z2212,Z6458,Z2212,Z2212⟩,⟨(R Z3149 u62 62),Z7269,(R Z3149 u62 62),(R Z3149 u62 62)⟩⟩,⟨⟨Z677,Z4484,Z677,Z677⟩,⟨(R u126 Z1530 126),(R Z5578 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2454,(R Z6674 u108 108),Z2454,Z2454⟩,⟨(R u127 Z3300 127),(R Z7469 u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z934,Z5076,Z934,Z934⟩,⟨(R u36 Z1826 36),(R Z6084 u108 108),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u36 Z2655 36),(R Z7027 u108 108),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3618,(R Z7613 u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u118 Z1122 118),(R Z5260 u84 84),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨(R u72 Z2065 72),Z6248,(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨(R u49 Z2921 49),Z7175,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3869,Z7772,Z3869,Z3869⟩⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4322,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,Z5431,Z1394,Z1394⟩,⟨Z2254,Z6530,Z2254,Z2254⟩,⟨(R u126 Z3215 126),(R Z7313 u88 88),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨Z716,Z4530,Z716,Z716⟩,⟨Z1606,Z5732,Z1606,Z1606⟩,⟨(R u49 Z2524 49),Z6905,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,(R Z7509 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z983,Z5125,Z983,Z983⟩,⟨Z1913,Z6127,Z1913,Z1913⟩,⟨(R u49 Z2719 49),Z7071,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3683,(R Z7655 u108 108),Z3683,Z3683⟩⟩,⟨⟨Z1183,(R Z5299 u84 84),Z1183,Z1183⟩,⟨Z2112,Z6298,Z2112,Z2112⟩,⟨Z2989,Z7195,Z2989,Z2989⟩,⟨Z4138,(R Z7824 u108 108),Z4138,Z4138⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4148,Z7839,(R u1 Z9 1)⟩,⟨Z1191,(R Z5308 u84 84),Z1191,Z1191⟩,⟨Z2130,Z6316,Z2130,Z2130⟩,⟨(R u126 Z2997 126),(R Z7205 u88 88),(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4340,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,Z5443,Z1401,Z1401⟩,⟨Z2317,Z6538,Z2317,Z2317⟩,⟨(R u126 (R u118 Z3220 118) 126),Z7321,(R u126 (R u118 Z3220 118) 126),(R u126 (R u118 Z3220 118) 126)⟩⟩,⟨⟨(R Z721 u80 80),Z4540,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1628,Z5741,Z1628,Z1628⟩,⟨(R u113 Z2529 113),Z6910,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3467,(R (R Z7517 u88 88) u108 108),Z3467,Z3467⟩⟩,⟨⟨Z1025,Z5173,Z1025,Z1025⟩,⟨Z1923,Z6136,Z1923,Z1923⟩,⟨(R u113 Z2739 113),(R Z7088 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3703,Z7670,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4198 u84 84) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1285 u90 90),(R Z5333 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2148,(R Z6374 u88 88),Z2148,Z2148⟩,⟨(R u127 Z3062 127),Z7227,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z512,(R Z4378 u90 90),Z512,Z512⟩,⟨Z1471,Z5503,Z1471,Z1471⟩,⟨Z2352,Z6568,Z2352,Z2352⟩,⟨(R u127 Z3253 127),(R Z7389 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4668,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5857,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6952 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3538,(R Z7543 u88 88),Z3538,Z3538⟩⟩,⟨⟨Z1070,(R (R Z5208 u84 84) u90 90),Z1070,Z1070⟩,⟨Z1998,(R Z6180 u88 88),Z1998,Z1998⟩,⟨(R u127 Z2840 127),Z7112,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3762,Z7702,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u38 Z265 38),(R Z4248 u84 84),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1302,Z5367,Z1302,Z1302⟩,⟨Z2181,Z6416,Z2181,Z2181⟩,⟨Z3112,Z7250,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z645 79),Z4426,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1503,(R Z5540 u90 90),Z1503,Z1503⟩,⟨(R u126 Z2393 126),Z6616,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u63 Z3273 63),Z7437,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z886,(R Z5058 u84 84),Z886,Z886⟩,⟨Z1808,Z6042,Z1808,Z1808⟩,⟨(R u113 Z2621 113),Z6993,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3589,Z7584,Z3589,Z3589⟩⟩,⟨⟨(R Z1098 u54 54),(R (R Z5230 u84 84) u90 90),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u38 (R u36 Z2031 36) 38),(R Z6216 u108 108),(R u38 (R u36 Z2031 36) 38),(R u38 (R u36 Z2031 36) 38)⟩,⟨(R Z2885 u54 54),Z7157,(R Z2885 u54 54),(R Z2885 u54 54)⟩,⟨Z3847,(R Z7749 u108 108),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),Z4294,(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1366,Z5405,Z1366,Z1366⟩,⟨(R Z2237 u108 108),Z6490,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3162 127),(R Z7283 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z691,Z4494,Z691,Z691⟩,⟨(R u126 Z1546 126),Z5591,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2479,(R Z6680 u108 108),Z2479,Z2479⟩,⟨Z3325,(R Z7491 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5088 u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u36 (R Z1840 u4 4) 36),Z6098,(R u36 (R Z1840 u4 4) 36),(R u36 (R Z1840 u4 4) 36)⟩,⟨(R u36 Z2667 36),Z7040,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3654,(R Z7638 u108 108),Z3654,Z3654⟩⟩,⟨⟨Z1142,(R Z5265 u84 84),Z1142,Z1142⟩,⟨Z2084,Z6264,Z2084,Z2084⟩,⟨(R u113 Z2947 113),Z7181,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3885,(R Z7788 u108 108),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4172,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1200,Z5315,Z1200,Z1200⟩,⟨Z2135,Z6338,Z2135,Z2135⟩,⟨(R Z3015 u90 90),(R Z7212 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z455,Z4348,Z455,Z455⟩,⟨Z1409,Z5457,Z1409,Z1409⟩,⟨Z2327,Z6548,Z2327,Z2327⟩,⟨(R u126 Z3226 126),Z7342,(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨(R u15 Z728 15),Z4624,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1645,Z5817,Z1645,Z1645⟩,⟨(R u113 Z2533 113),Z6929,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3495,(R Z7523 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z1038,(R Z5193 u84 84),Z1038,Z1038⟩,⟨(R u38 Z1929 38),Z6148,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u126 (R u118 Z2781 118) 126),(R Z7094 u88 88),(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩,⟨Z3718,(R Z7679 u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4210 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1290,Z5340,Z1290,Z1290⟩,⟨Z2152,(R Z6386 u88 88),Z2152,Z2152⟩,⟨Z3086,Z7235,Z3086,Z3086⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4394 u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1481,(R Z5510 u90 90),Z1481,Z1481⟩,⟨(R u38 Z2359 38),(R Z6583 u108 108),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3257 127),(R Z7401 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4684,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5864,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2569 113),Z6971,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3555,(R Z7551 u88 88),Z3555,Z3555⟩⟩,⟨⟨Z1075,(R Z5214 u84 84),Z1075,Z1075⟩,⟨Z2004,Z6188,Z2004,Z2004⟩,⟨(R u127 Z2849 127),Z7118,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3769,(R Z7713 u108 108),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u72 Z276 72),(R Z4260 u90 90),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1306,Z5371,Z1306,Z1306⟩,⟨(R Z2186 u108 108),(R Z6432 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3120 u108 108),Z7257,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4452,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1511,(R Z5564 u90 90),Z1511,Z1511⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6638,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7443,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R Z5066 u84 84),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R (R Z1815 u67 67) u100 100),Z6062,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u113 Z2632 113),(R Z7004 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3596,Z7589,Z3596,Z3596⟩⟩,⟨⟨(R u118 Z1109 118),(R Z5236 u84 84),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R u36 Z2036 36),Z6230,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u118 Z2896 118),(R Z7163 u108 108),(R u118 Z2896 118),(R u118 Z2896 118)⟩,⟨Z3858,Z7758,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4302,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1381,Z5415,Z1381,Z1381⟩,⟨Z2243,Z6500,Z2243,Z2243⟩,⟨(R u127 Z3166 127),Z7289,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z702,Z4502,Z702,Z702⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5639,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6698,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3412,(R Z7500 u88 88),Z3412,Z3412⟩⟩,⟨⟨Z971,(R Z5102 u90 90),Z971,Z971⟩,⟨(R u38 Z1874 38),Z6106,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2695 u84 84),Z7044,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3666,Z7644,Z3666,Z3666⟩⟩,⟨⟨Z1167,(R Z5288 u84 84),Z1167,Z1167⟩,⟨Z2093,(R Z6276 u108 108),Z2093,Z2093⟩,⟨(R u113 Z2956 113),Z7187,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R Z4124 u84 84),Z7804,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4180,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1247,Z5321,Z1247,Z1247⟩,⟨Z2139,(R Z6354 u88 88),Z2139,Z2139⟩,⟨(R u63 Z3037 63),Z7217,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z478,Z4356,Z478,Z478⟩,⟨(R u76 Z1439 76),Z5462,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2342,Z6554,Z2342,Z2342⟩,⟨(R u63 Z3238 63),Z7355,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4636,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5832,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2537 113),Z6937,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3510,(R Z7528 u88 88),Z3510,Z3510⟩⟩,⟨⟨Z1048,(R Z5197 u84 84),Z1048,Z1048⟩,⟨(R u38 Z1937 38),Z6155,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u126 (R u118 Z2797 118) 126),Z7098,(R u126 (R u118 Z2797 118) 126),(R u126 (R u118 Z2797 118) 126)⟩,⟨Z3733,Z7691,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4228 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1294,Z5349,Z1294,Z1294⟩,⟨Z2162,(R Z6400 u88 88),Z2162,Z2162⟩,⟨Z3093,Z7240,Z3093,Z3093⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z4404 u90 90),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1494,(R Z5525 u90 90),Z1494,Z1494⟩,⟨(R u126 Z2377 126),Z6591,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 Z3261 127),(R Z7408 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4698,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1765,(R Z5935 u108 108),Z1765,Z1765⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6978,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3563,(R (R Z7558 u88 88) u108 108),Z3563,Z3563⟩⟩,⟨⟨Z1079,(R Z5218 u84 84),Z1079,Z1079⟩,⟨Z2016,Z6196,Z2016,Z2016⟩,⟨Z2859,Z7131,Z2859,Z2859⟩,⟨Z3826,Z7733,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z300,Z4270,Z300,Z300⟩,⟨Z1311,Z5394,Z1311,Z1311⟩,⟨Z2191,Z6448,Z2191,Z2191⟩,⟨(R u63 Z3137 63),Z7264,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4470,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1525 u62 62),(R Z5573 u90 90),(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6659,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3297 127),Z7454,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z922,Z5073,Z922,Z922⟩,⟨(R u36 Z1821 36),Z6072,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2636 113),Z7013,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3615,Z7598,Z3615,Z3615⟩⟩,⟨⟨Z1119,(R Z5245 u84 84),Z1119,Z1119⟩,⟨(R u38 Z2044 38),Z6242,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2912,Z7171,Z2912,Z2912⟩,⟨Z3864,Z7765,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z4316 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1390,(R Z5424 u90 90),Z1390,Z1390⟩,⟨Z2248,Z6518,Z2248,Z2248⟩,⟨(R u126 (R u118 Z3212 118) 126),(R Z7307 u88 88),(R u126 (R u118 Z3212 118) 126),(R u126 (R u118 Z3212 118) 126)⟩⟩,⟨⟨Z707,Z4524,Z707,Z707⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5694,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2514 49),Z6901,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3452,(R Z7505 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z977,(R Z5112 u90 90),Z977,Z977⟩,⟨Z1891,Z6120,Z1891,Z1891⟩,⟨(R (R Z2699 u84 84) u100 100),Z7052,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3675,Z7649,Z3675,Z3675⟩⟩,⟨⟨(R Z1179 u88 88),(R Z5294 u84 84),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2108,Z6290,Z2108,Z2108⟩,⟨Z2969,Z7191,Z2969,Z2969⟩,⟨Z4132,(R Z7811 u108 108),Z4132,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4191 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1273,(R Z5327 u90 90),Z1273,Z1273⟩,⟨Z2144,(R Z6364 u88 88),Z2144,Z2144⟩,⟨(R u127 Z3051 127),(R Z7222 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4364,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1464,Z5490,Z1464,Z1464⟩,⟨Z2347,Z6559,Z2347,Z2347⟩,⟨(R u127 Z3249 127),(R Z7372 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4656,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5850,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2541,(R Z6947 u88 88),Z2541,Z2541⟩,⟨Z3525,(R Z7536 u88 88),Z3525,Z3525⟩⟩,⟨⟨Z1059,(R Z5203 u84 84),Z1059,Z1059⟩,⟨(R (R u38 Z1948 38) u54 54),Z6170,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u63 Z2815 63),Z7104,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3758,Z7697,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4240 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1298,Z5359,Z1298,Z1298⟩,⟨Z2171,Z6407,Z2171,Z2171⟩,⟨Z3097,Z7245,Z3097,Z3097⟩⟩,⟨⟨Z618,(R Z4412 u90 90),Z618,Z618⟩,⟨Z1499,(R Z5535 u90 90),Z1499,Z1499⟩,⟨(R u126 Z2384 126),Z6608,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u63 Z3269 63),Z7433,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4714,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1773 36),Z6032,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2577 113),Z6986,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3574,Z7567,Z3574,Z3574⟩⟩,⟨⟨Z1087,(R (R Z5223 u84 84) u90 90),Z1087,Z1087⟩,⟨Z2027,Z6206,Z2027,Z2027⟩,⟨(R Z2880 u54 54),Z7144,(R Z2880 u54 54),(R Z2880 u54 54)⟩,⟨Z3830,Z7741,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z334 72) 79),Z4286,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1355,Z5399,Z1355,Z1355⟩,⟨Z2214,Z6460,Z2214,Z2214⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z7273 u108 108),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z683,Z4486,Z683,Z683⟩,⟨(R u126 Z1535 126),(R Z5579 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2475,(R Z6675 u108 108),Z2475,Z2475⟩,⟨Z3317,Z7471,Z3317,Z3317⟩⟩,⟨⟨Z935,Z5077,Z935,Z935⟩,⟨(R u36 Z1829 36),Z6086,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u36 Z2661 36),(R Z7028 u108 108),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3619,Z7617,Z3619,Z3619⟩⟩,⟨⟨(R Z1123 u88 88),(R Z5261 u84 84),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u72 Z2066 72),Z6254,(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨(R u49 Z2932 49),Z7176,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3875,Z7775,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4324,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1395,Z5432,Z1395,Z1395⟩,⟨(R u36 Z2256 36),Z6532,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u126 Z3216 126),(R (R Z7315 u88 88) u108 108),(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨Z717,Z4532,Z717,Z717⟩,⟨Z1617,Z5735,Z1617,Z1617⟩,⟨(R u113 Z2525 113),Z6906,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3458,(R Z7511 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z985,Z5127,Z985,Z985⟩,⟨(R Z1918 u102 102),Z6128,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z7082 u88 88),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3684,Z7657,Z3684,Z3684⟩⟩,⟨⟨Z1184,(R Z5300 u84 84),Z1184,Z1184⟩,⟨Z2113,Z6306,Z2113,Z2113⟩,⟨(R Z2990 u62 62),Z7199,(R Z2990 u62 62),(R Z2990 u62 62)⟩,⟨Z4140,(R Z7826 u108 108),Z4140,Z4140⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26619 ok26619)
