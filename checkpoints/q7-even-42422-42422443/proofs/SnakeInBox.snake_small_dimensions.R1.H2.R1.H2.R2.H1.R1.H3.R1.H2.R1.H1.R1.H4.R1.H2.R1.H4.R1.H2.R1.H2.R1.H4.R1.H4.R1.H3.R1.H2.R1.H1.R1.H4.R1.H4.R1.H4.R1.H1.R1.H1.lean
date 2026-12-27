import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1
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
private def s31844 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440987) (lf 990907372917112900) (lf 57349)) (node (lf 96218610196615) (lf 1080959575597105180) (lf 96218610196615) (lf 96218610196615)) (node (lf 8929206032956583854226) (lf 1004403881905946644) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528306159701) (lf 129749620228104) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10403029131) (lf 1008913528579162128) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260750) (lf 131953073193006) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956933029675210) (lf 1004423674323501094) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615675) (lf 9002839847275296391180) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161240211) (lf 14228676692) (lf 14161240211) (lf 14161240211)) (node (lf 11511308765289750265880) (lf 1008911881861857334) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1990887) (lf 990893079467360312) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 9002956945263654748180) (lf 17249050873) (lf 17249050873))) (node (node (lf 10478164982626875817996) (lf 117657408552976) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5302214667) (lf 111057050353672) (lf 5302214667) (lf 5302214667)) (node (lf 7584194667) (lf 122609640210514) (lf 7584194667) (lf 7584194667)) (node (lf 3162411) (lf 101162049536048) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335443) (lf 3342691) (lf 9003002010946742485066) (lf 1335443)) (node (lf 31339370061863) (lf 1135024762163740700) (lf 31339370061863) (lf 31339370061863)) (node (lf 14295916693) (lf 105013293416468) (lf 14295916693) (lf 14295916693)) (node (lf 139104933028069) (lf 1062960569982205960) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 79174300680324) (lf 1008913529116033048) (lf 79174300680324) (lf 79174300680324)) (node (lf 11289920815357025861650) (lf 117660227125306) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725987057749) (lf 122606955855914) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366109) (lf 990868890815528972) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1677910023) (lf 16912449603) (lf 1677910023) (lf 1677910023)) (node (lf 16711622809) (lf 1080987068757049440) (lf 16711622809) (lf 16711622809)) (node (lf 7315693637) (lf 115455096930372) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 990882084149395492) (lf 3285391) (lf 3285391))) (node (node (lf 1826971) (lf 1008889885857382424) (lf 1826971) (lf 1826971)) (node (lf 5033730061) (lf 134155384815624) (lf 5033730061) (lf 5033730061)) (node (lf 7584211047) (lf 134153237332072) (lf 7584211047) (lf 7584211047)) (node (lf 3359031) (lf 1062960569982206000) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 3195253) (lf 11074183301) (lf 11074183301)) (node (lf 101716168335525) (lf 136350717116456) (lf 101716168335525) (lf 101716168335525)) (node (lf 15101255893) (lf 105014366863396) (lf 15101255893) (lf 15101255893)) (node (lf 7986667575) (lf 8117234002149041668108) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956871) (lf 131954482479132) (lf 9731956871) (lf 9731956871)) (node (lf 1515669) (lf 123159127523406) (lf 1515669) (lf 1515669)) (node (lf 138553499295956) (lf 122610311200816) (lf 138553499295956) (lf 138553499295956)) (node (lf 16980549869) (lf 9002758786880050085908) (lf 16980549869) (lf 16980549869))) (node (node (lf 31337759301641) (lf 1135014320964337722) (lf 31337759301641) (lf 31337759301641)) (node (lf 2072763) (lf 105012756471820) (lf 2072763) (lf 2072763)) (node (lf 16040911015) (lf 122609103093830) (lf 16040911015) (lf 16040911015)) (node (lf 3424531) (lf 909817291662245924) (lf 3424531) (lf 3424531))) (node (node (lf 15100813465) (lf 138548666662936) (lf 15100813465) (lf 15100813465)) (node (lf 16040714443) (lf 122604942295052) (lf 16040714443) (lf 16040714443)) (node (lf 62129856913457) (lf 1098955282677071880) (lf 62129856913457) (lf 62129856913457)) (node (lf 3293509) (lf 9002920932959310135346) (lf 3293509) (lf 3293509)))) (node (node (node (lf 22541666230281) (lf 3359103) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053937981793255562) (lf 1135012670488936488) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 67626072694859) (lf 90166933577764) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872528070710259515448) (lf 76970377740300) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10805715085) (lf 12214255651) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730988573316399126) (lf 131956428636256) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1843421) (lf 105015306682418) (lf 1843421) (lf 1843421)) (node (lf 2056439) (lf 828743702276407316) (lf 2056439) (lf 2056439))) (node (node (lf 3959644179) (lf 1135030264486920288) (lf 3959644179) (lf 3959644179)) (node (lf 581699) (lf 105014500835336) (lf 581699) (lf 581699)) (node (lf 7449960491) (lf 945866978798223434) (lf 7449960491) (lf 7449960491)) (node (lf 3440927) (lf 828753597881057318) (lf 3440927) (lf 3440927))) (node (node (lf 10773348921001831055364) (lf 954855485616750620) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 63227757764691) (lf 1062972117002059788) (lf 63227757764691) (lf 63227757764691)) (node (lf 7986896947) (lf 1098968476816801800) (lf 7986896947) (lf 7986896947)) (node (lf 3539279) (lf 8117513249515194957880) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 1062970465587003460) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 1135009369000722460) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327672045651) (lf 105013293137940) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306045013) (lf 101159633616904) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13624270987) (lf 756694357796782104) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688745) (lf 12886392886) (lf 62125695688745) (lf 62125695688745)) (node (lf 9224371956382669815962) (lf 1099000915765919782) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 990868890010025996) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944596496403) (lf 15033172035) (lf 15944596496403) (lf 15944596496403)) (node (lf 12416639129) (lf 8855401025763917086774) (lf 12416639129) (lf 12416639129)) (node (lf 1925315) (lf 122607895380024) (lf 1925315) (lf 1925315)) (node (lf 17249018097) (lf 1062930883168501780) (lf 17249018097) (lf 17249018097))) (node (node (lf 221207) (lf 136349106503696) (lf 221207) (lf 221207)) (node (lf 58829174300683) (lf 122609640030216) (lf 58829174300683) (lf 58829174300683)) (node (lf 8389533805) (lf 1098993770618060882) (lf 8389533805) (lf 8389533805)) (node (lf 3309867) (lf 111055641018416) (lf 3309867) (lf 3309867)))) (node (node (node (lf 872488965) (lf 3309929) (lf 9003002015344788996178) (lf 872488965)) (node (lf 57728185999399) (lf 1135030259721961500) (lf 57728185999399) (lf 57728185999399)) (node (lf 16443482325) (lf 1062930883168428052) (lf 16443482325) (lf 16443482325)) (node (lf 139104664461525) (lf 1062970465587003400) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9664831620) (lf 107213658325020) (lf 9664831620) (lf 9664831620)) (node (lf 16308986035) (lf 138550948364346) (lf 16308986035) (lf 16308986035)) (node (lf 68725987057693) (lf 105015306240048) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020088513050675347548) (lf 1098955282677825548) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5838659603) (lf 954870335063883822) (lf 5838659603) (lf 5838659603)) (node (lf 9150449853405433495704) (lf 1135039060378615920) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 6778560549) (lf 122610311200836) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 9002812838871671652388) (lf 3350935) (lf 3350935))) (node (node (lf 1564815) (lf 9150341748868272947224) (lf 1564815) (lf 1564815)) (node (lf 7315628101) (lf 860277698176778252) (lf 7315628101) (lf 7315628101)) (node (lf 110620845065368920025317422) (lf 1099008059235991647) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3277113) (lf 120953259130928) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1543577607) (lf 3375481) (lf 1543577607) (lf 1543577607)) (node (lf 101166412513444) (lf 6863008542915004121128) (lf 101166412513444) (lf 101166412513444)) (node (lf 2040023) (lf 90166329393188) (lf 2040023) (lf 2040023)) (node (lf 16712130743) (lf 6125057699778824273932) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222791) (lf 11274838056) (lf 11745222791) (lf 11745222791)) (node (lf 16443187349) (lf 117661971955796) (lf 16443187349) (lf 16443187349)) (node (lf 778327) (lf 129757338239024) (lf 778327) (lf 778327)) (node (lf 1056891) (lf 909808493555744788) (lf 1056891) (lf 1056891))) (node (node (lf 10330428900450345598996) (lf 1135020368882270286) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516155) (lf 14966128703) (lf 516155) (lf 516155)) (node (lf 66527500754985) (lf 120959097602118) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326229) (lf 8707854084876131860516) (lf 3326229) (lf 3326229))) (node (node (lf 1008911880453030032) (lf 927847086555775000) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1974479) (lf 909804096918732812) (lf 1974479) (lf 1974479)) (node (lf 13577380161132323242088) (lf 828743699054886920) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3227975) (lf 9003074055346641010738) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740061028098951421958) (lf 3473791) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 26941189349415) (lf 9298113868637915480104) (lf 26941189349415) (lf 26941189349415)) (node (lf 104576584825608357357961242) (lf 1062972118612672548) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130805) (lf 990868890009862156) (lf 16712130805) (lf 16712130805))) (node (node (lf 1812111379) (lf 12482723875) (lf 1812111379) (lf 1812111379)) (node (lf 100617327796375) (lf 138554572243056) (lf 100617327796375) (lf 100617327796375)) (node (lf 876645) (lf 1098983324385181746) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 945837291111743508) (lf 2023647) (lf 2023647))) (node (node (lf 14698111123) (lf 864774701002719248) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 105015306240008) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 111063493050442) (lf 16040960235) (lf 16040960235)) (node (lf 3178789) (lf 9002956955159259398182) (lf 3178789) (lf 3178789))) (node (node (lf 15369314469) (lf 11677319196) (lf 15369314469) (lf 15369314469)) (node (lf 63227757748243) (lf 860277698713649172) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577896691) (lf 91264028819464) (lf 16577896691) (lf 16577896691)) (node (lf 3277139) (lf 9003002001051137835064) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1099008059235991620) (lf 1335429)) (node (lf 8486285992611741450374) (lf 123158187999260) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 64327135158293) (lf 909808494965243924) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724918087124272316500) (lf 111055641018376) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1155085) (lf 878297595049787416) (lf 1155085) (lf 1155085)) (node (lf 1369155862660497448) (lf 119858981978166) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 53332555816989) (lf 105014769516586) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315707) (lf 990868890010042380) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981044251920580612) (lf 16107044931) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 136902151184567) (lf 1117005970171428942) (lf 136902151184567) (lf 136902151184567)) (node (lf 1597603) (lf 1099000916973879352) (lf 1597603) (lf 1597603)) (node (lf 17248821441) (lf 6789149506826970382372) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319067) (lf 963875883037933584) (lf 1319067) (lf 1319067)) (node (lf 129207314768011) (lf 12818645000) (lf 129207314768011) (lf 129207314768011)) (node (lf 1135039063399416036) (lf 1062970471157170268) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3178801) (lf 129749620391984) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 9003074078436385194076) (lf 1409392645)) (node (lf 57727649128485) (lf 102265856147496) (lf 57727649128485) (lf 57727649128485)) (node (lf 1098999269653364884) (lf 860278799299035172) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040563618513108) (lf 1099008059235991560) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3154255887) (lf 1597468) (lf 3154255887) (lf 3154255887)) (node (lf 16443187379) (lf 14631305306) (lf 16443187379) (lf 16443187379)) (node (lf 8389369885) (lf 6375899184) (lf 8389369885) (lf 8389369885)) (node (lf 16980599021) (lf 7748371182666264117268) (lf 16980599021) (lf 16980599021))) (node (node (lf 12282175639) (lf 927848737836482614) (lf 12282175639) (lf 12282175639)) (node (lf 11585104751532957909018) (lf 8043744303011894837332) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 134156258156708) (lf 129755190755396) (lf 134156258156708) (lf 134156258156708)) (node (lf 3293449) (lf 945846087204765732) (lf 3293449) (lf 3293449))) (node (node (lf 2214830105) (lf 12886147096) (lf 2214830105) (lf 2214830105)) (node (lf 1495245658788495372) (lf 76972189679628) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 16175194287) (lf 747674506507681800) (lf 16175194287) (lf 16175194287)) (node (lf 3440955) (lf 134148204068912) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4764917767) (lf 3539321) (lf 4764917767) (lf 4764917767)) (node (lf 32438747488267) (lf 8264979106917989695528) (lf 32438747488267) (lf 32438747488267)) (node (lf 2040021) (lf 1004413778584485924) (lf 2040021) (lf 2040021)) (node (lf 16577781943) (lf 8117306059743079727116) (lf 16577781943) (lf 16577781943))) (node (node (lf 26939175854093) (lf 954870334661230632) (lf 26939175854093) (lf 26939175854093)) (node (lf 16443023509) (lf 136353669906516) (lf 16443023509) (lf 16443023509)) (node (lf 1827031) (lf 97862910771250) (lf 1827031) (lf 1827031)) (node (lf 1007727) (lf 1062930883168043028) (lf 1007727) (lf 1007727))) (node (node (lf 12416393367) (lf 1080980471888609364) (lf 12416393367) (lf 12416393367)) (node (lf 1564859) (lf 76972189384712) (lf 1564859) (lf 1564859)) (node (lf 13282160193960349040680) (lf 6980100166) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490073) (lf 801731996492890150) (lf 3490073) (lf 3490073))) (node (node (lf 417827) (lf 1080969473886650392) (lf 417827) (lf 417827)) (node (lf 16174932113) (lf 1004418175020449804) (lf 16174932113) (lf 16174932113)) (node (lf 13577380161132188991536) (lf 1098959680723648520) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3244363) (lf 990893079265837112) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2885787659) (lf 878285499884830736) (lf 2885787659) (lf 2885787659)) (node (lf 61026049777679) (lf 9298167911833444024360) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510733439131) (lf 860285396503117862) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956283577) (lf 9002812825677532119052) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 82814444134824463330082835) (lf 1572899) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076653869361651925142) (lf 1080969475363045422) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942187) (lf 122607895085112) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 1098959680724041748) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 981886983751221386) (lf 92368640737296) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 47834057990151) (lf 122607894986760) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943819) (lf 1062972121162809418) (lf 16040943819) (lf 16040943819)) (node (lf 3309861) (lf 828760191729549360) (lf 3309861) (lf 3309861))) (node (node (lf 30239724216359) (lf 13825064988) (lf 30239724216359) (lf 30239724216359)) (node (lf 102158438020455122562727954) (lf 860280997248581652) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880275) (lf 990885382684229640) (lf 16577880275) (lf 16577880275)) (node (lf 3359063) (lf 111055641034820) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597575) (lf 3195235) (lf 8117513259410799607882) (lf 1597575)) (node (lf 26940786663461) (lf 1008919572671741980) (lf 26940786663461) (lf 26940786663461)) (node (lf 64327135043605) (lf 1004418175557320724) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114419) (lf 129749620391944) (lf 16712114419) (lf 16712114419))) (node (node (lf 15944059559941) (lf 105563317362712) (lf 15944059559941) (lf 15944059559941)) (node (lf 32439284424723) (lf 138550679928886) (lf 32439284424723) (lf 32439284424723)) (node (lf 8389369947) (lf 1004413778987139114) (lf 8389369947) (lf 8389369947)) (node (lf 2072701) (lf 8707773006888699510796) (lf 2072701) (lf 2072701))) (node (node (lf 14295441557) (lf 16643981379) (lf 14295441557) (lf 14295441557)) (node (lf 12953526425) (lf 1008923977160851542) (lf 12953526425) (lf 12953526425)) (node (lf 7852597349) (lf 111063492804676) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 828752495148138532) (lf 3195139) (lf 3195139))) (node (node (lf 1826977) (lf 8265069165716397735952) (lf 1826977) (lf 1826977)) (node (lf 1053962173196812426) (lf 129749620613128) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 138554371817700) (lf 1099000919389798492) (lf 138554371817700) (lf 138554371817700)) (node (lf 3195187) (lf 129749620408368) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061833) (lf 117659019165736) (lf 31339370061833) (lf 31339370061833)) (node (lf 12618104422856248573974) (lf 860285396368900132) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147479) (lf 666609715228344332) (lf 8121147479) (lf 8121147479))) (node (node (lf 3154239495) (lf 113262784528412) (lf 3154239495) (lf 3154239495)) (node (lf 12013838485) (lf 16913006716) (lf 12013838485) (lf 12013838485)) (node (lf 123160135155924) (lf 122609103093808) (lf 123160135155924) (lf 123160135155924)) (node (lf 141304224653533) (lf 747678906567671828) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14429905047) (lf 1135014320695902262) (lf 14429905047) (lf 14429905047)) (node (lf 16845856939) (lf 9298167936022699835476) (lf 16845856939) (lf 16845856939)) (node (lf 7047274567) (lf 134148203995204) (lf 7047274567) (lf 7047274567)) (node (lf 3440913) (lf 1098968476817063972) (lf 3440913) (lf 3440913))) (node (node (lf 6509830169) (lf 119856968712216) (lf 6509830169) (lf 6509830169)) (node (lf 43435743043599) (lf 828739303625916428) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855513644349823500462) (lf 909804095508938760) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3547567) (lf 97861233049650) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13745036271623) (lf 3391869) (lf 13745036271623) (lf 13745036271623)) (node (lf 129205167055019) (lf 954868685393788968) (lf 129205167055019) (lf 129205167055019)) (node (lf 2039961) (lf 990896932388569124) (lf 2039961) (lf 2039961)) (node (lf 66528440393833) (lf 6789167508031340363788) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10035244966473436872716) (lf 1135014319756378152) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 31339772698647) (lf 136353804124246) (lf 31339772698647) (lf 31339772698647)) (node (lf 1585320401457348640) (lf 945860937054306354) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105591) (lf 828743699994705940) (lf 2105591) (lf 2105591))) (node (node (lf 828750302635278484) (lf 1135024766928781398) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 17248559289) (lf 122605478772744) (lf 17248559289) (lf 17248559289)) (node (lf 1925227) (lf 129757338239046) (lf 1925227) (lf 1925227)) (node (lf 3490077) (lf 91266444820518) (lf 3490077) (lf 3490077))) (node (node (lf 1466531) (lf 9298140881439586730008) (lf 1466531) (lf 1466531)) (node (lf 16175079569) (lf 105012756545548) (lf 16175079569) (lf 16175079569)) (node (lf 1990771) (lf 90164517175304) (lf 1990771) (lf 1990771)) (node (lf 3408207) (lf 1062950674377523256) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2885902347) (lf 878297594512916496) (lf 2885902347) (lf 2885902347)) (node (lf 131403384971431) (lf 12886327342) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003407855819) (lf 122606687125542) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 7748461250260765179916) (lf 2056315) (lf 2056315))) (node (node (lf 14161191059) (lf 13825761358) (lf 14161191059) (lf 14161191059)) (node (lf 31339772715033) (lf 8855274924974350483510) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990885) (lf 1004413779926663224) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 8707773011286746021908) (lf 8658067553) (lf 8658067553))) (node (node (lf 51129237020685) (lf 102264245534736) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736550504384708614) (lf 12818366472) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772246187) (lf 990907373118521426) (lf 15772246187) (lf 15772246187)) (node (lf 3227943) (lf 1098976173398310960) (lf 3227943) (lf 3227943))) (node (node (lf 88859811120685952419553314) (lf 15033171996) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 133605361377491) (lf 122605479002132) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 4698013704) (lf 16309182643) (lf 16309182643)) (node (lf 3490135) (lf 990902974870536260) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 115455700910148) (lf 155653)) (node (lf 127005338443943) (lf 837769590141796380) (lf 127005338443943) (lf 127005338443943)) (node (lf 8929206034056095482002) (lf 105013293121556) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329415253) (lf 134148203610120) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11476770955) (lf 1080971122617221136) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664227982) (lf 136351119769646) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8191345281055680184474) (lf 105014501376038) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255332411) (lf 76970512121868) (lf 8255332411) (lf 8255332411))) (node (node (lf 14161436819) (lf 14362894422) (lf 14161436819) (lf 14161436819)) (node (lf 1405189058262794264) (lf 1080969475899916342) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1892547) (lf 1004423675531460664) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 990873288862040084) (lf 17249050865) (lf 17249050865))) (node (node (lf 10478164980977407000588) (lf 119856431841296) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7181393995) (lf 122609103093768) (lf 7181393995) (lf 7181393995)) (node (lf 8389501035) (lf 1062964973599031378) (lf 8389501035) (lf 8389501035)) (node (lf 3195179) (lf 1062950674377408560) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597587) (lf 3178857) (lf 1062960569982451786) (lf 1597587)) (node (lf 26940786663433) (lf 1008926169741606940) (lf 26940786663433) (lf 26940786663433)) (node (lf 134705007206611) (lf 81370840555540) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980582645) (lf 990907372917112840) (lf 16980582645) (lf 16980582645))) (node (node (lf 79174300680324) (lf 1080971123154092056) (lf 79174300680324) (lf 79174300680324)) (node (lf 12550856883) (lf 123157785346106) (lf 12550856883) (lf 12550856883)) (node (lf 53332555767837) (lf 1062972119015325738) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419804) (lf 8707854071681992327180) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3691192343) (lf 16913031292) (lf 3691192343) (lf 3691192343)) (node (lf 106115288604825) (lf 1117015865776078944) (lf 106115288604825) (lf 106115288604825)) (node (lf 7315693605) (lf 122609640030276) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 90166933192740) (lf 3293443) (lf 3293443))) (node (node (lf 1237135) (lf 92369177608216) (lf 1237135) (lf 1237135)) (node (lf 7315628107) (lf 860268902083624972) (lf 7315628107) (lf 7315628107)) (node (lf 7584211023) (lf 134148204068959) (lf 7584211023) (lf 7584211023)) (node (lf 3424567) (lf 1098989367538040880) (lf 3424567) (lf 3424567)))) (node (node (node (lf 90169886736517) (lf 3277173) (lf 90169886736517) (lf 90169886736517)) (node (lf 101166412513444) (lf 138549740404776) (lf 101166412513444) (lf 101166412513444)) (node (lf 1761493) (lf 90166329376804) (lf 1761493) (lf 1761493)) (node (lf 16712130803) (lf 666609717644263436) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745239183) (lf 136352529055772) (lf 11745239183) (lf 11745239183)) (node (lf 2007225) (lf 131955220676686) (lf 2007225) (lf 2007225)) (node (lf 1826911) (lf 12818645040) (lf 1826911) (lf 1826911)) (node (lf 16980549853) (lf 828743699055116308) (lf 16980549853) (lf 16980549853))) (node (node (lf 18143619751945) (lf 963883583041880142) (lf 18143619751945) (lf 18143619751945)) (node (lf 2072769) (lf 122606552866852) (lf 2072769) (lf 2072769)) (node (lf 16577781927) (lf 115461539381318) (lf 16577781927) (lf 16577781927)) (node (lf 3195157) (lf 8707773020082839044132) (lf 3195157) (lf 3195157))) (node (node (lf 12953329809) (lf 864786796167675928) (lf 12953329809) (lf 12953329809)) (node (lf 13893197967) (lf 105012756267020) (lf 13893197967) (lf 13893197967)) (node (lf 70926084186217) (lf 738671705165299720) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342661) (lf 9003001997752602951730) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9739988966106397196292) (lf 3383707) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1053944578863022218) (lf 8265069178910537269288) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 50033349713947) (lf 122606553202724) (lf 50033349713947) (lf 50033349713947)) (node (lf 13872496543863466164280) (lf 76970511958028) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 87970662170764) (lf 12215148598) (lf 87970662170764) (lf 87970662170764)) (node (lf 101717107859607) (lf 136354475212896) (lf 101717107859607) (lf 101717107859607)) (node (lf 2105569) (lf 122607492726834) (lf 2105569) (lf 2105569)) (node (lf 2056431) (lf 8707691946493453205524) (lf 2056431) (lf 2056431))) (node (node (lf 6107389979) (lf 1135043458626453624) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 105014769303560) (lf 614467) (lf 614467)) (node (lf 8255266891) (lf 1004418179181199434) (lf 8255266891) (lf 8255266891)) (node (lf 3473695) (lf 8707691956389057855526) (lf 3473695) (lf 3473695))) (node (node (lf 10773348921001831055364) (lf 1008898681950502940) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 47834460741651) (lf 1098983321835044876) (lf 47834460741651) (lf 47834460741651)) (node (lf 8255332435) (lf 91262686642184) (lf 8255332435) (lf 8255332435)) (node (lf 3162451) (lf 9002956965054864048184) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1098999263142838340) (lf 1106053)) (node (lf 127005875364007) (lf 116561118134300) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132995624981) (lf 81370236370964) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727329300565) (lf 909828284765110280) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 11476885643) (lf 878294296514854936) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688721) (lf 113261912113206) (lf 62125695688721) (lf 62125695688721)) (node (lf 1810525) (lf 105014769352746) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 76972793823244) (lf 16980599003) (lf 16980599003))) (node (node (lf 46731190509587) (lf 15033983072) (lf 46731190509587) (lf 46731190509587)) (node (lf 16711622839) (lf 9298122885732774887482) (lf 16711622839) (lf 16711622839)) (node (lf 1925283) (lf 1062954527768805432) (lf 1925283) (lf 1925283)) (node (lf 17249018049) (lf 1098959680724336660) (lf 17249018049) (lf 17249018049))) (node (node (lf 221199) (lf 138548129792016) (lf 221199) (lf 221199)) (node (lf 58829979607051) (lf 120959097602056) (lf 58829979607051) (lf 58829979607051)) (node (lf 13429788193594314408036) (lf 1099000918718709842) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326251) (lf 115454224400432) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409359877) (lf 3342697) (lf 1098993765584797778) (lf 1409359877)) (node (lf 57727112241161) (lf 1135043453861691420) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832803989) (lf 1062972117538930708) (lf 14832803989) (lf 14832803989)) (node (lf 16980549861) (lf 1098999263142838280) (lf 16980549861) (lf 16980549861))) (node (node (lf 1171471) (lf 286748) (lf 1171471) (lf 1171471)) (node (lf 8929061901273685835922) (lf 13825998926) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8389369941) (lf 105015708942384) (lf 8389369941) (lf 8389369941)) (node (lf 14020102025498824900700) (lf 9003074034455920082956) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 5838921751) (lf 1008913530592428078) (lf 5838921751) (lf 5838921751)) (node (lf 67623924949019) (lf 8043735292514105196622) (lf 67623924949019) (lf 67623924949019)) (node (lf 16443613413) (lf 12818645060) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 828752498369429540) (lf 3178761) (lf 3178761))) (node (node (lf 1826959) (lf 95667712540696) (lf 1826959) (lf 1826959)) (node (lf 6241689613) (lf 738667311078342668) (lf 6241689613) (lf 6241689613)) (node (lf 16175194347) (lf 1099008066416705644) (lf 16175194347) (lf 16175194347)) (node (lf 3326265) (lf 1062970465587003440) (lf 3326265) (lf 3326265)))) (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (node (lf 12349415590) (lf 864791195287994408) (lf 12349415590) (lf 12349415590)) (node (lf 1761433) (lf 122606552924196) (lf 1761433) (lf 1761433)) (node (lf 16577880279) (lf 738667307924226060) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892968591) (lf 13087604776) (lf 13892968591) (lf 13892968591)) (node (lf 1351829) (lf 119860995244116) (lf 1351829) (lf 1351829)) (node (lf 778319) (lf 134153237332016) (lf 778319) (lf 778319)) (node (lf 1056887) (lf 945837291111579668) (lf 1056887) (lf 1056887))) (node (node (lf 10330428900450345598984) (lf 981901273039798307) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516151) (lf 12818645087) (lf 516151) (lf 516151)) (node (lf 66528037642341) (lf 120952655151174) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375385) (lf 1062939679261524004) (lf 3375385) (lf 3375385))) (node (node (lf 303139) (lf 963875883574804504) (lf 303139) (lf 303139)) (node (lf 1695889) (lf 1004413776973873164) (lf 1695889) (lf 1695889)) (node (lf 13577312605488510992432) (lf 81368424022024) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3293511) (lf 101159767932984) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740061028098951421956) (lf 3506559) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 26941189349391) (lf 8855401018067335692328) (lf 26941189349391) (lf 26941189349391)) (node (lf 104576584825608357357895706) (lf 1098983323445657636) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554745) (lf 76972793659404) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3422724115) (lf 12483584058) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 138555109113976) (lf 135801968418983) (lf 135801968418983)) (node (lf 942181) (lf 1099000916571226162) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 990873288056537108) (lf 2023615) (lf 2023615))) (node (node (lf 12550627467) (lf 8264825971336519286800) (lf 12550627467) (lf 12550627467)) (node (lf 5704818693) (lf 122607492284424) (lf 5704818693) (lf 5704818693)) (node (lf 16846266603) (lf 122609103339594) (lf 16846266603) (lf 16846266603)) (node (lf 3195173) (lf 93465468076074) (lf 3195173) (lf 3195173))) (node (node (lf 15369281669) (lf 12214255644) (lf 15369281669) (lf 15369281669)) (node (lf 102158438020456222141603906) (lf 738671709124853780) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846332147) (lf 91266444738568) (lf 16846332147) (lf 16846332147)) (node (lf 3293523) (lf 1062950674377801784) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1062964968028782662) (lf 1597573)) (node (lf 8486322021408760414342) (lf 131954281152540) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 64327672045637) (lf 1004413777510744084) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936101522781798484) (lf 115454224400392) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 15944059559947) (lf 878301993096364056) (lf 15944059559947) (lf 15944059559947)) (node (lf 11216124826914795094032) (lf 123157516910646) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6241869909) (lf 93464864260138) (lf 6241869909) (lf 6241869909)) (node (lf 16846250203) (lf 1098955282677547020) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182981046450943836164) (lf 16107724912) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107875993) (lf 1008922877649223764) (lf 101717107875993) (lf 101717107875993)) (node (lf 8929278100447367282850) (lf 12818366532) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9482761497348356702400) (lf 747687702660694052) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1319063) (lf 1008911879311720464) (lf 1319063) (lf 1319063)) (node (lf 1053962173398212802) (lf 6980100104) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135039063399416036) (lf 1062970465587028060) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3211569) (lf 134148203774000) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483134469) (lf 3375473) (lf 1099008059235991656) (lf 2483134469)) (node (lf 31338833158153) (lf 12886278184) (lf 31338833158153) (lf 31338833158153)) (node (lf 1761367) (lf 860280998322323492) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 6051198665889813790732) (lf 2023543) (lf 2023543))) (node (node (lf 5301739535) (lf 107214061027356) (lf 5301739535) (lf 5301739535)) (node (lf 1466533) (lf 15033958496) (lf 1466533) (lf 1466533)) (node (lf 139103322218715) (lf 14965833776) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599005) (lf 738671709728833556) (lf 16980599005) (lf 16980599005))) (node (node (lf 14429659287) (lf 963877534855512118) (lf 14429659287) (lf 14429659287)) (node (lf 11585104751532957843482) (lf 8265105231896812109908) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1892455) (lf 129749620613188) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 990882084149559332) (lf 3326217) (lf 3326217))) (node (node (lf 2214830097) (lf 113259898847256) (lf 2214830097) (lf 2214830097)) (node (lf 1495254456089526284) (lf 122604942131212) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16040943791) (lf 76969035268104) (lf 16040943791) (lf 16040943791)) (node (lf 3506491) (lf 1099008059235991600) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 4765048839) (lf 4765048839)) (node (lf 58827831894059) (lf 8855274917277769089064) (lf 58827831894059) (lf 58827831894059)) (node (lf 1745049) (lf 945860936114782244) (lf 1745049) (lf 1745049)) (node (lf 16577650871) (lf 8707601870102859120652) (lf 16577650871) (lf 16577650871))) (node (node (lf 26939175854089) (lf 963862690173468712) (lf 26939175854089) (lf 26939175854089)) (node (lf 1098979476094877844) (lf 138552693194836) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1827023) (lf 122607492431922) (lf 1827023) (lf 1827023)) (node (lf 974959) (lf 1098959680723877908) (lf 974959) (lf 974959))) (node (node (lf 10805780629) (lf 1135023667417153620) (lf 10805780629) (lf 10805780629)) (node (lf 1564855) (lf 122604941836296) (lf 1564855) (lf 1564855)) (node (lf 13282196222757368004648) (lf 14966128710) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3195163) (lf 828753594659766310) (lf 3195163) (lf 3195163))) (node (node (lf 1351843) (lf 1116998270905679896) (lf 1351843) (lf 1351843)) (node (lf 1974497) (lf 990868890009985036) (lf 1974497) (lf 1974497)) (node (lf 16175194349) (lf 747687700647411720) (lf 16175194349) (lf 16175194349)) (node (lf 3342667) (lf 101162049634360) (lf 3342667) (lf 3342667)))) (node (node (node (lf 5033271307) (lf 10939924496) (lf 5033271307) (lf 5033271307)) (node (lf 91277957943850287122169870) (lf 9298239969427482083368) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 138003542139083) (lf 860288695038050342) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712114361) (lf 828739301813977100) (lf 16712114361) (lf 16712114361))) (node (node (lf 10134659219) (lf 1573027) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 8265123225404600696878) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106994141370981130044981282) (lf 105015709057080) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 1098959680724058132) (lf 2105473) (lf 2105473))) (node (node (lf 15944730714125) (lf 864783497095872528) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736550504854511682) (lf 12818350088) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943787) (lf 1098989372571549770) (lf 16040943787) (lf 16040943787)) (node (lf 3326245) (lf 97861098684464) (lf 3326245) (lf 3326245))) (node (node (lf 56628540153895) (lf 14227767324) (lf 56628540153895) (lf 56628540153895)) (node (lf 102158438020456222074355730) (lf 1004396185324437524) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880243) (lf 97859890708488) (lf 16577880243) (lf 16577880243)) (node (lf 3408215) (lf 120952453644356) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204363) (lf 3228003) (lf 945866979402203210) (lf 1204363)) (node (lf 31338833174565) (lf 981901273039798300) (lf 31338833174565) (lf 31338833174565)) (node (lf 12544308438262509879316) (lf 990896931314827284) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104664576213) (lf 134148203773960) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1140957189) (lf 927848735823216664) (lf 1140957189) (lf 1140957189)) (node (lf 63225878470707) (lf 12886425658) (lf 63225878470707) (lf 63225878470707)) (node (lf 6241869853) (lf 990896932791222314) (lf 6241869853) (lf 6241869853)) (node (lf 68727732084845) (lf 9002920912068589207564) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 954846693886673028) (lf 16644595832) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16711688377) (lf 1080981571198910550) (lf 16711688377) (lf 16711688377)) (node (lf 7047258181) (lf 111057050353732) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 90164517273636) (lf 3219847) (lf 3219847))) (node (node (lf 1269911) (lf 10200776728) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 129757338238984) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 138554573168868) (lf 129755190755432) (lf 138554573168868) (lf 138554573168868)) (node (lf 3277107) (lf 134148203790384) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630814725) (lf 3506545) (lf 4630814725) (lf 4630814725)) (node (lf 57728186064937) (lf 119858042454056) (lf 57728186064937) (lf 57728186064937)) (node (lf 16577650899) (lf 1004400584444756004) (lf 16577650899) (lf 16577650899)) (node (lf 8121147447) (lf 666609715362562060) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301723143) (lf 117660831105052) (lf 5301723143) (lf 5301723143)) (node (lf 16443138213) (lf 116562057658446) (lf 16443138213) (lf 16443138213)) (node (lf 1135030266232520916) (lf 115461539381296) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17249050861) (lf 7453232284685629177876) (lf 17249050861) (lf 17249050861))) (node (node (lf 7896026202252887867526) (lf 927848738104918074) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227823600260169882) (lf 8265123247394833252438) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274535) (lf 134155384815684) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 990882084149575716) (lf 3457297) (lf 3457297))) (node (node (lf 6509830161) (lf 123155503644696) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339946054) (lf 1004403881369075724) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1974385) (lf 990868890009567240) (lf 1974385) (lf 1974385)) (node (lf 3178821) (lf 97863514751026) (lf 3178821) (lf 3178821)))) (node (node (node (lf 22541129293831) (lf 3416479) (lf 22541129293831) (lf 22541129293831)) (node (lf 129204361715851) (lf 1008911880922333224) (lf 129204361715851) (lf 129204361715851)) (node (lf 1117015867253227672) (lf 990882084351082532) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70926621122665) (lf 8117333081340843999244) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10035244966473436872712) (lf 11678277678) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 65424633258023) (lf 138552827412566) (lf 65424633258023) (lf 65424633258023)) (node (lf 12987084341976450695200) (lf 990896933328093234) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105583) (lf 7453313349478921994260) (lf 2105583) (lf 2105583))) (node (node (lf 1269787) (lf 1008926176385433690) (lf 1269787) (lf 1269787)) (node (lf 1153027620231119008) (lf 105014366601224) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449976939) (lf 134153237332038) (lf 7449976939) (lf 7449976939)) (node (lf 3522845) (lf 1062940778772693030) (lf 3522845) (lf 3522845))) (node (node (lf 1351717) (lf 11274616860) (lf 1351717) (lf 1351717)) (node (lf 131956429406352) (lf 76972794044428) (lf 131956429406352) (lf 131956429406352)) (node (lf 8255348851) (lf 990882084149297160) (lf 8255348851) (lf 8255348851)) (node (lf 3440975) (lf 8117477220718175928376) (lf 3440975) (lf 3440975)))) (node (node (node (lf 5033385995) (lf 878301992559493136) (lf 5033385995) (lf 5033385995)) (node (lf 131403384971407) (lf 113261375242286) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410684874907) (lf 122606687141926) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615731) (lf 8117396131735627300876) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013723795) (lf 13826023502) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 927847088569040950) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876163) (lf 945860937456959544) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 9002920916466635718676) (lf 8658034801) (lf 8658034801))) (node (node (lf 10477894764999764770828) (lf 12886081552) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1663051) (lf 6375915528) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 1004423677276291154) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260711) (lf 101159633616944) (lf 3260711) (lf 3260711))) (node (node (lf 88859811084653856798556166) (lf 16107044892) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8929206034056162730178) (lf 860285395295158292) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9224480056519836713138) (lf 111055640854536) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3539287) (lf 111057654333508) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 548869) (lf 3539291) (lf 1098993765584617540) (lf 548869)) (node (lf 100616656707719) (lf 105565330522140) (lf 100616656707719) (lf 100616656707719)) (node (lf 1744981) (lf 81370236354580) (lf 1744981) (lf 1744981)) (node (lf 68727597867109) (lf 97861098684424) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13624254603) (lf 1135014318145765392) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 138550143057966) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029675162) (lf 1098983323579875366) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 909804095509397516) (lf 8255135803) (lf 8255135803))) (node (node (lf 7748434236364146507923) (lf 14631329882) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 1116998272918945846) (lf 12953526455) (lf 12953526455)) (node (lf 1892515) (lf 105015709335608) (lf 1892515) (lf 1892515)) (node (lf 17249050849) (lf 8707854076080038838292) (lf 17249050849) (lf 17249050849))) (node (node (lf 10478164982626875768844) (lf 123154966773776) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 7181262859) (lf 115461539381256) (lf 7181262859) (lf 7181262859)) (node (lf 68727060930661) (lf 1062964968028889170) (lf 68727060930661) (lf 68727060930661)) (node (lf 3244331) (lf 1098979471933243440) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 1098989367538286666) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 1135026961187029020) (lf 57727649128487) (lf 57727649128487)) (node (lf 121510330785941) (lf 122605479460884) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114405) (lf 1098993765584617480) (lf 16712114405) (lf 16712114405))) (node (node (lf 9664831626) (lf 1135014318682636312) (lf 9664831626) (lf 9664831626)) (node (lf 12282388627) (lf 131953878499386) (lf 12282388627) (lf 12282388627)) (node (lf 8389402717) (lf 1098983323848310826) (lf 8389402717) (lf 8389402717)) (node (lf 14020102025499227619420) (lf 9003001976861882023948) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5838675991) (lf 878301994572759086) (lf 5838675991) (lf 5838675991)) (node (lf 136902151184553) (lf 1135030264285593696) (lf 136902151184553) (lf 136902151184553)) (node (lf 7852564549) (lf 120959097602116) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 1062939679261065252) (lf 3318163) (lf 3318163))) (node (node (lf 1564823) (lf 6420223625954293252120) (lf 1564823) (lf 1564823)) (node (lf 6241738765) (lf 666609717040283660) (lf 6241738765) (lf 6241738765)) (node (lf 7584210991) (lf 134155384815720) (lf 7584210991) (lf 7584210991)) (node (lf 3506487) (lf 990907372917112880) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1105927) (lf 3309941) (lf 1105927) (lf 1105927)) (node (lf 101166412513444) (lf 6715398561528040243240) (lf 101166412513444) (lf 101166412513444)) (node (lf 16711868629) (lf 122606552907812) (lf 16711868629) (lf 16711868629)) (node (lf 16712130791) (lf 8707529812508821061644) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892722831) (lf 138551552344092) (lf 13892722831) (lf 13892722831)) (node (lf 12416491669) (lf 136353267253326) (lf 12416491669) (lf 12416491669)) (node (lf 794719) (lf 6980100144) (lf 794719) (lf 794719)) (node (lf 16980484317) (lf 81368424251412) (lf 16980484317) (lf 16980484317))) (node (node (lf 31337759285257) (lf 981897981551394894) (lf 31337759285257) (lf 31337759285257)) (node (lf 16913006778) (lf 12818571332) (lf 16913006778) (lf 16913006778)) (node (lf 135255904018598) (lf 115455096930374) (lf 135255904018598) (lf 135255904018598)) (node (lf 3277077) (lf 9002956954059747770404) (lf 3277077) (lf 3277077))) (node (node (lf 15100813457) (lf 864791194214252568) (lf 15100813457) (lf 15100813457)) (node (lf 1071978770998050958) (lf 76972189859852) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129722695729) (lf 747678904554258440) (lf 62129722695729) (lf 62129722695729)) (node (lf 3162439) (lf 1062947375842918450) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740061023700435124228) (lf 3408255) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8633913991695749628042) (lf 8855392010868080934952) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 67626072694811) (lf 1062954526426628132) (lf 67626072694811) (lf 67626072694811)) (node (lf 13872528070710259417144) (lf 909804095509233676) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1204243) (lf 12214362166) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 138553498501216) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843361) (lf 1062954527366152242) (lf 1843361) (lf 1843361)) (node (lf 2056383) (lf 9002839851673342902292) (lf 2056383) (lf 2056383))) (node (node (lf 85232590957988797898440714) (lf 684626310076760080) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 680003) (lf 12818186248) (lf 680003) (lf 680003)) (node (lf 8255266859) (lf 990902975072010314) (lf 8255266859) (lf 8255266859)) (node (lf 3490079) (lf 945847186716393510) (lf 3490079) (lf 3490079))) (node (node (lf 1315106069256880132) (lf 1080956277062172700) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 63228026216531) (lf 1098955282677751820) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255332403) (lf 801731996492808200) (lf 8255332403) (lf 8255332403)) (node (lf 3195219) (lf 990893080071340088) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 129749620686916) (lf 1138821)) (node (lf 6715398561535624495238) (lf 117660629778460) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 64327135158341) (lf 122605479182356) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582389332) (lf 101162049536008) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13624369291) (lf 10939990040) (lf 13624369291) (lf 13624369291)) (node (lf 62125695639569) (lf 116560447045686) (lf 62125695639569) (lf 62125695639569)) (node (lf 6510321755) (lf 860285396771553322) (lf 6510321755) (lf 6510321755)) (node (lf 16980598971) (lf 1062926485121695756) (lf 16980598971) (lf 16980598971))) (node (node (lf 15944596496389) (lf 16107044899) (lf 15944596496389) (lf 15944596496389)) (node (lf 106115288719529) (lf 9298276008120105762874) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990851) (lf 1062950674377728056) (lf 1990851) (lf 1990851)) (node (lf 17248952545) (lf 9003074038853966594068) (lf 17248952545) (lf 17248952545))) (node (node (lf 188431) (lf 864786795630805008) (lf 188431) (lf 188431)) (node (lf 99740291233317385788735498) (lf 120952655151112) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091627) (lf 120953259155548) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359023) (lf 120952453627952) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483101701) (lf 3244397) (lf 1062970465587101788) (lf 2483101701)) (node (lf 31339370061861) (lf 95668786282536) (lf 31339370061861) (lf 31339370061861)) (node (lf 16443416725) (lf 1098983322371915796) (lf 16443416725) (lf 16443416725)) (node (lf 16980549845) (lf 129749620686856) (lf 16980549845) (lf 16980549845))) (node (node (lf 1140973579) (lf 1335324) (lf 1140973579) (lf 1140973579)) (node (lf 1515699) (lf 14228652116) (lf 1515699) (lf 1515699)) (node (lf 6241820701) (lf 122607894986800) (lf 6241820701) (lf 6241820701)) (node (lf 139105067245805) (lf 738671705970737172) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10268893331) (lf 1080971124630487086) (lf 10268893331) (lf 10268893331)) (node (lf 67623924883483) (lf 8265096221399022469198) (lf 67623924883483) (lf 67623924883483)) (node (lf 15906676901) (lf 6980100164) (lf 15906676901) (lf 15906676901)) (node (lf 3211529) (lf 8707691955289546227748) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140627507527822) (lf 100065759117336) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315431437) (lf 1004392886252634124) (lf 7315431437) (lf 7315431437)) (node (lf 16175194343) (lf 666609712007053320) (lf 16175194343) (lf 16175194343)) (node (lf 3359035) (lf 1098999263142838320) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (node (lf 12349415588) (lf 8264961092519480180776) (lf 12349415588) (lf 12349415588)) (node (lf 1843413) (lf 909832139095752740) (lf 1843413) (lf 1843413)) (node (lf 16577880247) (lf 738667309266403340) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187857) (lf 878301994170105896) (lf 1187857) (lf 1187857)) (node (lf 2007205) (lf 123159530176596) (lf 2007205) (lf 2007205)) (node (lf 1843423) (lf 134148203995184) (lf 1843423) (lf 1843423)) (node (lf 1056879) (lf 990873288056373268) (lf 1056879) (lf 1056879))) (node (node (lf 10330428900450345582600) (lf 1008922871206674467) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 516143) (lf 134153237332063) (lf 516143) (lf 516143)) (node (lf 66528037642281) (lf 122610311200838) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424537) (lf 1098968476817358884) (lf 3424537) (lf 3424537))) (node (node (lf 319523) (lf 981890282084319256) (lf 319523) (lf 319523)) (node (lf 16175079631) (lf 945860934504169484) (lf 16175079631) (lf 16175079631)) (node (lf 13577380161132323242032) (lf 945837291111350280) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3342663) (lf 909828284765208632) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1138699) (lf 3539327) (lf 1138699) (lf 1138699)) (node (lf 61026184060971) (lf 8855446054063609479208) (lf 61026184060971) (lf 61026184060971)) (node (lf 121510733439179) (lf 1098968476817285156) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130745) (lf 1062926485121531916) (lf 16712130745) (lf 16712130745))) (node (node (lf 5570207763) (lf 12482797626) (lf 5570207763) (lf 5570207763)) (node (lf 135801968320663) (lf 864791195690647598) (lf 135801968320663) (lf 135801968320663)) (node (lf 876647) (lf 105015709040696) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 81370840334356) (lf 1958111) (lf 1958111))) (node (node (lf 14698111115) (lf 9663905808) (lf 14698111115) (lf 14698111115)) (node (lf 11953940565910645915652) (lf 105015708942344) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726091) (lf 1062960575552520266) (lf 15906726091) (lf 15906726091)) (node (lf 3227941) (lf 828755794488393770) (lf 3227941) (lf 3227941))) (node (node (lf 1026913085091496068) (lf 12482723868) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 102157552558725185994768402) (lf 1004392886789505044) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662547) (lf 1098969576328445960) (lf 16443662547) (lf 16443662547)) (node (lf 3342675) (lf 1098979471933636664) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 1062970465587003462) (lf 1138823)) (node (lf 8486322024707295297670) (lf 136352327729180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132995510293) (lf 945860935041040404) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936103172250566740) (lf 120952453627912) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1140957195) (lf 878304192119652376) (lf 1140957195) (lf 1140957195)) (node (lf 1369155862660448272) (lf 131953610063926) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 68725718605909) (lf 122606955561002) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250171) (lf 8117477196528920117260) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268876947) (lf 16643981347) (lf 10268876947) (lf 10268876947)) (node (lf 136901614297257) (lf 1080980471687282772) (lf 136901614297257) (lf 136901614297257)) (node (lf 1876069) (lf 6375915588) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 747687705076613156) (lf 3162371) (lf 3162371))) (node (node (lf 1319055) (lf 1080969473349779472) (lf 1319055) (lf 1319055)) (node (lf 981897982089117834) (lf 14966128648) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131957302051044) (lf 1062972122370768988) (lf 131957302051044) (lf 131957302051044)) (node (lf 3244337) (lf 120952453644336) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630618117) (lf 3441009) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999397) (lf 113260972589096) (lf 57728185999397) (lf 57728185999397)) (node (lf 65426781003847) (lf 105014366699556) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147507) (lf 666609713886167052) (lf 8121147507) (lf 8121147507))) (node (node (lf 3154239499) (lf 12885188636) (lf 3154239499) (lf 3154239499)) (node (lf 1466517) (lf 16107700336) (lf 1466517) (lf 1466517)) (node (lf 139103053766869) (lf 12818366512) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719085) (lf 9002749779680795328532) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159251) (lf 1008913531129298998) (lf 12282159251) (lf 12282159251)) (node (lf 16845856947) (lf 9298122900026426048596) (lf 16845856947) (lf 16845856947)) (node (lf 7449944167) (lf 129757338239044) (lf 7449944167) (lf 7449944167)) (node (lf 3375377) (lf 90166933356580) (lf 3375377) (lf 3375377))) (node (node (lf 6509830173) (lf 116558433779736) (lf 6509830173) (lf 6509830173)) (node (lf 1495254456089477132) (lf 860285394758287372) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 16040911023) (lf 828739301008310280) (lf 16040911023) (lf 16040911023)) (node (lf 3522875) (lf 828760194950823986) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 10994736874783047434250) (lf 9297996775047603634216) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 2040033) (lf 945846088077295652) (lf 2040033) (lf 2040033)) (node (lf 9150697582724241866934) (lf 6789149493632830849036) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 26939175837705) (lf 981877088682983464) (lf 26939175837705) (lf 26939175837705)) (node (lf 1499191) (lf 123159664394326) (lf 1499191) (lf 1499191)) (node (lf 1843297) (lf 105015306403890) (lf 1843297) (lf 1843297)) (node (lf 115457138689183988937637950) (lf 9002812830075578630164) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12416393365) (lf 1008923977362178134) (lf 12416393365) (lf 12416393365)) (node (lf 1564847) (lf 105013292728328) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860044840) (lf 129755190755398) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3375389) (lf 91264028901414) (lf 3375389) (lf 3375389))) (node (node (lf 1368227) (lf 9298086838244058185752) (lf 1368227) (lf 1368227)) (node (lf 1843345) (lf 990868890211549196) (lf 1843345) (lf 1843345)) (node (lf 17248952557) (lf 90163174998024) (lf 17248952557) (lf 17248952557)) (node (lf 3391821) (lf 1062950674377506872) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2885804043) (lf 9664225296) (lf 2885804043) (lf 2885804043)) (node (lf 91277957943850287122137102) (lf 100067235512366) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510733373595) (lf 105014501081126) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018041) (lf 828739301948194828) (lf 17249018041) (lf 17249018041))) (node (node (lf 10403094675) (lf 1572931) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 9298140893534214635566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 101161445670968) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 8117477200926966628372) (lf 8658067577) (lf 8658067577))) (node (node (lf 51129237069845) (lf 95667175669776) (lf 51129237069845) (lf 51129237069845)) (node (lf 12027664488512300269574) (lf 6375899144) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250187) (lf 1098989367538212938) (lf 16846250187) (lf 16846250187)) (node (lf 3162407) (lf 97861232902192) (lf 3162407) (lf 3162407))) (node (node (lf 30239724199943) (lf 14362001436) (lf 30239724199943) (lf 30239724199943)) (node (lf 120410953392339) (lf 105013292957716) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315731) (lf 101158828245000) (lf 16846315731) (lf 16846315731)) (node (lf 3424599) (lf 6979895364) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335435) (lf 3260771) (lf 990902975675990090) (lf 1335435)) (node (lf 22542605918217) (lf 1008922871206674460) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832804051) (lf 990873288258060308) (lf 14832804051) (lf 14832804051)) (node (lf 16980549875) (lf 990902974870536200) (lf 16980549875) (lf 16980549875))) (node (node (lf 1946296333) (lf 954870333587488792) (lf 1946296333) (lf 1946296333)) (node (lf 63225878437907) (lf 113262180548666) (lf 63225878437907) (lf 63225878437907)) (node (lf 68725718605853) (lf 1004423674591936554) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732019293) (lf 8117513225325939146764) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1237015) (lf 16912449571) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 1117010368217940054) (lf 12416524441) (lf 12416524441)) (node (lf 7047258149) (lf 122609103093828) (lf 7047258149) (lf 7047258149)) (node (lf 3227907) (lf 90164651491364) (lf 3227907) (lf 3227907))) (node (node (lf 1269903) (lf 105563317043224) (lf 1269903) (lf 1269903)) (node (lf 6241738821) (lf 134153237331976) (lf 6241738821) (lf 6241738821)) (node (lf 1957999) (lf 129749620686943) (lf 1957999) (lf 1957999)) (node (lf 3309875) (lf 990902974870536240) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10000375941) (lf 3539313) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128457) (lf 123156577386536) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430134423) (lf 860288694903832612) (lf 14430134423) (lf 14430134423)) (node (lf 7986896951) (lf 7453151215494289850380) (lf 7986896951) (lf 7986896951))) (node (node (lf 5301985295) (lf 119859854393372) (lf 5301985295) (lf 5301985295)) (node (lf 16443138197) (lf 117661569302606) (lf 16443138197) (lf 16443138197)) (node (lf 138553499295962) (lf 115455096930352) (lf 138553499295962) (lf 138553499295962)) (node (lf 17249050845) (lf 7748380189865518874644) (lf 17249050845) (lf 17249050845))) (node (node (lf 1253401) (lf 981891933633462330) (lf 1253401) (lf 1253401)) (node (lf 1581243) (lf 9298167939321234718810) (lf 1581243) (lf 1581243)) (node (lf 7986798631) (lf 111063492804678) (lf 7986798631) (lf 7986798631)) (node (lf 3490065) (lf 1062939679261245476) (lf 3490065) (lf 3490065))) (node (node (lf 10805780625) (lf 131951596797976) (lf 10805780625) (lf 10805780625)) (node (lf 12322920488879339945998) (lf 105012756250636) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129856946281) (lf 76972793364488) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195205) (lf 1098976173398458418) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13745036271621) (lf 3506557) (lf 13745036271621) (lf 13745036271621)) (node (lf 837765199679471754) (lf 1080969474960392232) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1794139) (lf 1004423674189283364) (lf 1794139) (lf 1794139)) (node (lf 66528306077753) (lf 765688909446594572) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10035244966473436856328) (lf 11677491246) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 93696104730989123407855638) (lf 123159932829786) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12987084341976450695200) (lf 990889780932476978) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 7748461254658811691028) (lf 2105567) (lf 2105567))) (node (node (lf 3959660571) (lf 1135026965952036954) (lf 3959660571) (lf 3959660571)) (node (lf 1597507) (lf 90166329114632) (lf 1597507) (lf 1597507)) (node (lf 7315742795) (lf 134148203995206) (lf 7315742795) (lf 7315742795)) (node (lf 3359007) (lf 1098969576328527910) (lf 3359007) (lf 3359007))) (node (node (lf 1315073083908046852) (lf 819747494782369820) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1728595) (lf 122604942589964) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 90166933094408) (lf 7852679251) (lf 7852679251)) (node (lf 3457359) (lf 909828286778523704) (lf 3457359) (lf 3457359)))) (node (node (node (lf 5033517067) (lf 954870333050617872) (lf 5033517067) (lf 5033517067)) (node (lf 855780147877691534) (lf 116559910174766) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 138003407855771) (lf 945860936248999974) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615723) (lf 828739304229896204) (lf 8389615723) (lf 8389615723))) (node (node (lf 14161207443) (lf 14227767331) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136281) (lf 954868686333313078) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876131) (lf 1004418177973239864) (lf 1876131) (lf 1876131)) (node (lf 8658034785) (lf 8117513229723985657876) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127537679366701088780) (lf 113259361976336) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 6107553867) (lf 14965850120) (lf 6107553867) (lf 6107553867)) (node (lf 1941613) (lf 115461539561554) (lf 1941613) (lf 1941613)) (node (lf 3309863) (lf 909828284765110320) (lf 3309863) (lf 3309863))) (node (node (lf 88859811120682653817520134) (lf 16643981340) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8043744303020015894674) (lf 1004400583371014164) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 120952453464072) (lf 2007157) (lf 2007157)) (node (lf 3359067) (lf 1062960569982206020) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 120953259130948) (lf 155655)) (node (lf 127005875314855) (lf 1080963973643681820) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132995625029) (lf 122605479165972) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867093) (lf 1098976173398310920) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11476787339) (lf 107212584484888) (lf 11476787339) (lf 11476787339)) (node (lf 26941189333009) (lf 102266795671606) (lf 26941189333009) (lf 26941189333009)) (node (lf 9224371956933029609626) (lf 1098969576328912934) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599027) (lf 945832893065232396) (lf 16980599027) (lf 16980599027))) (node (node (lf 1220629) (lf 15033720928) (lf 1220629) (lf 1220629)) (node (lf 12416639145) (lf 8265105215404137693238) (lf 12416639145) (lf 12416639145)) (node (lf 1990891) (lf 101162049855544) (lf 1990891) (lf 1990891)) (node (lf 17249050817) (lf 9003001981259928535060) (lf 17249050817) (lf 17249050817))) (node (node (lf 270363) (lf 131951059927056) (lf 270363) (lf 270363)) (node (lf 50033081278475) (lf 115455096930312) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584194661) (lf 1062972121699680338) (lf 7584194661) (lf 7584194661)) (node (lf 3260715) (lf 4698177584) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1089541) (lf 3260777) (lf 9003074068540780544074) (lf 1089541)) (node (lf 31338833174537) (lf 1117015860944044060) (lf 31338833174537) (lf 31338833174537)) (node (lf 134704470319253) (lf 1062954525352886292) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712114389) (lf 120953259130888) (lf 16712114389) (lf 16712114389))) (node (node (lf 9463480452) (lf 92369915805724) (lf 9463480452) (lf 9463480452)) (node (lf 16308953267) (lf 136351925076026) (lf 16308953267) (lf 16308953267)) (node (lf 6510321693) (lf 1098971775352168490) (lf 6510321693) (lf 6510321693)) (node (lf 14020102025499227553884) (lf 1062926485121990668) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 3691175955) (lf 927848737299611694) (lf 3691175955) (lf 3691175955)) (node (lf 136902151184537) (lf 1117024661869101168) (lf 136902151184537) (lf 136902151184537)) (node (lf 7852564517) (lf 120952655151172) (lf 7852564517) (lf 7852564517)) (node (lf 3326211) (lf 1098968476816900132) (lf 3326211) (lf 3326211))) (node (node (lf 1826967) (lf 864783497632743448) (lf 1826967) (lf 1826967)) (node (lf 7315480589) (lf 1004384090159480844) (lf 7315480589) (lf 7315480589)) (node (lf 7449731119) (lf 1099008064269221996) (lf 7449731119) (lf 7449731119)) (node (lf 3522871) (lf 1098993765584617520) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1006706695) (lf 3252619) (lf 1006706695) (lf 1006706695)) (node (lf 11342758052) (lf 864786797241417768) (lf 11342758052) (lf 11342758052)) (node (lf 1843415) (lf 105014366879780) (lf 1843415) (lf 1843415)) (node (lf 16712130775) (lf 9002677717688710758412) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222795) (lf 11275624488) (lf 11745222795) (lf 11745222795)) (node (lf 16443187365) (lf 138552290541646) (lf 16443187365) (lf 16443187365)) (node (lf 778331) (lf 129755190755376) (lf 778331) (lf 778331)) (node (lf 9445872513900345131228) (lf 81368558469140) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10330320810210796666888) (lf 1008919579315667022) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1564735) (lf 14965850175) (lf 1564735) (lf 1564735)) (node (lf 66528037642343) (lf 122609640030278) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293461) (lf 990882084955062308) (lf 3293461) (lf 3293461))) (node (node (lf 15101075617) (lf 9150404799263056248856) (lf 15101075617) (lf 15101075617)) (node (lf 1843407) (lf 122604942311436) (lf 1843407) (lf 1843407)) (node (lf 70926084186161) (lf 81367081844744) (lf 70926084186161) (lf 70926084186161)) (node (lf 3211591) (lf 1098976173398753330) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740061028098481635332) (lf 3441023) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1433647) (lf 9150539916047970631720) (lf 1433647) (lf 1433647)) (node (lf 67626072629275) (lf 1062939679261450276) (lf 67626072629275) (lf 67626072629275)) (node (lf 13872528070710125199416) (lf 945832893065068556) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1543675923) (lf 13087719478) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 136355548954736) (lf 135802102669463) (lf 135802102669463)) (node (lf 843877) (lf 1062972119552196658) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 909808493555908628) (lf 2023663) (lf 2023663))) (node (node (lf 12550627475) (lf 83572547584016) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 14965669896) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 1004423676739420234) (lf 7181262891) (lf 7181262891)) (node (lf 3522847) (lf 1098969576328691750) (lf 3522847) (lf 3522847))) (node (node (lf 11342749829) (lf 1134999473395925020) (lf 11342749829) (lf 11342749829)) (node (lf 50033618214931) (lf 1099000914021089292) (lf 50033618214931) (lf 50033618214931)) (node (lf 7718199347) (lf 828753594659684360) (lf 7718199347) (lf 7718199347)) (node (lf 3227987) (lf 8707854095871248138296) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 134148204068932) (lf 1204357)) (node (lf 8486322024707362447522) (lf 119859653066780) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 46734814781461) (lf 909832138022010900) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172250681444) (lf 1062950674377408520) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624500363) (lf 13087473688) (lf 13624500363) (lf 13624500363)) (node (lf 1369121227842846736) (lf 117659958689846) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 68725987057755) (lf 860288695306485802) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 1098955282677530636) (lf 16846315739) (lf 16846315739))) (node (node (lf 46731190542357) (lf 16107462768) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115288719513) (lf 954876383585796174) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990819) (lf 1098983324787834936) (lf 1990819) (lf 1990819)) (node (lf 17248952513) (lf 747687701318516772) (lf 17248952513) (lf 17248952513))) (node (node (lf 86441664369572614215221262) (lf 864791193677381648) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 120410416439435) (lf 122610311200776) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104396091621) (lf 122610311299164) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506479) (lf 6979878960) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630585349) (lf 3211631) (lf 1098999263142936668) (lf 4630585349)) (node (lf 26940786647049) (lf 100066832859176) (lf 26940786647049) (lf 26940786647049)) (node (lf 134705007206549) (lf 1099000914557960212) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443547861) (lf 134148204068872) (lf 16443547861) (lf 16443547861))) (node (node (lf 1140973575) (lf 548892) (lf 1140973575) (lf 1140973575)) (node (lf 12416606373) (lf 14362869846) (lf 12416606373) (lf 12416606373)) (node (lf 68725718556701) (lf 12818350128) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180253) (lf 738671707312914452) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10268893319) (lf 1135014320159031342) (lf 10268893319) (lf 10268893319)) (node (lf 11584834533905444192282) (lf 8265123242996786741326) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16443547813) (lf 14966128708) (lf 16443547813) (lf 16443547813)) (node (lf 3260681) (lf 909817289648930852) (lf 3260681) (lf 3260681))) (node (node (lf 1318945) (lf 102264782405656) (lf 1318945) (lf 1318945)) (node (lf 7315628045) (lf 105012756086796) (lf 7315628045) (lf 7315628045)) (node (lf 16175194319) (lf 738667307118723080) (lf 16175194319) (lf 16175194319)) (node (lf 3391803) (lf 129749620686896) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617368583) (lf 3506553) (lf 2617368583) (lf 2617368583)) (node (lf 1400875) (lf 8855256902879259574312) (lf 1400875) (lf 1400875)) (node (lf 16711950549) (lf 909817291058266148) (lf 16711950549) (lf 16711950549)) (node (lf 16577781975) (lf 7453223273088327909388) (lf 16577781975) (lf 16577781975))) (node (node (lf 9346855575561) (lf 954855490918711336) (lf 9346855575561) (lf 9346855575561)) (node (lf 2007189) (lf 131955623329876) (lf 2007189) (lf 2007189)) (node (lf 1827035) (lf 105015306387506) (lf 1827035) (lf 1827035)) (node (lf 1007735) (lf 81370840170516) (lf 1007735) (lf 1007735))) (node (node (lf 10268893333) (lf 1008922877850550356) (lf 10268893333) (lf 10268893333)) (node (lf 1581247) (lf 105012755791880) (lf 1581247) (lf 1581247)) (node (lf 108807751488355205487820840) (lf 12818645062) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3473689) (lf 9003074047650059616292) (lf 3473689) (lf 3473689))) (node (node (lf 352291) (lf 1008911879848591384) (lf 352291) (lf 352291)) (node (lf 15101190289) (lf 945832893937762316) (lf 15101190289) (lf 15101190289)) (node (lf 13577380161132323209264) (lf 990873288056143880) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3162443) (lf 945857082321043512) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1812045835) (lf 138551552344099) (lf 1812045835) (lf 1812045835)) (node (lf 26941189316623) (lf 9150593959243499175976) (lf 26941189316623) (lf 26941189316623)) (node (lf 138003542139091) (lf 1099000915631702052) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018101) (lf 1098955282677366796) (lf 17249018101) (lf 17249018101))) (node (node (lf 5570453523) (lf 13087752250) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 954868685796442158) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942183) (lf 101161445654584) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 1062930883168206868) (lf 1958079) (lf 1958079))) (node (node (lf 14698373275) (lf 1008885487810871312) (lf 14698373275) (lf 14698373275)) (node (lf 56630687948871) (lf 101161445556232) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726059) (lf 1062960569982378058) (lf 15906726059) (lf 15906726059)) (node (lf 3260709) (lf 8707691958588081111082) (lf 3260709) (lf 3260709))) (node (node (lf 1368103) (lf 1572892) (lf 1368103) (lf 1368103)) (node (lf 102158438002440724053245970) (lf 860278798225293332) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662515) (lf 93461709930504) (lf 16443662515) (lf 16443662515)) (node (lf 3391829) (lf 9003074058645175894072) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 1099008059235991622) (lf 1204359)) (node (lf 1384489) (lf 138551351017500) (lf 1384489) (lf 1384489)) (node (lf 64327672045589) (lf 945837291984273428) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028083) (lf 6979878920) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1946263563) (lf 105563317100568) (lf 1946263563) (lf 1946263563)) (node (lf 1466419) (lf 136351656640566) (lf 1466419) (lf 1466419)) (node (lf 51133398294557) (lf 105014769532970) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846119099) (lf 909804097522712588) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268876933) (lf 16644333688) (lf 10268876933) (lf 10268876933)) (node (lf 12953526441) (lf 1117009268706312276) (lf 12953526441) (lf 12953526441)) (node (lf 7315726437) (lf 14965850180) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 801730896981262372) (lf 3187075) (lf 3187075))) (node (node (lf 1564833) (lf 1116998270368808976) (lf 1564833) (lf 1564833)) (node (lf 1053955576127045770) (lf 129755190755336) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 138554573168874) (lf 1098999268176199772) (lf 138554573168874) (lf 138554573168874)) (node (lf 3162419) (lf 6979895344) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 116559507521576) (lf 57727112224777) (lf 57727112224777)) (node (lf 12618104422856248672278) (lf 122606552743972) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147495) (lf 6789068428839538032652) (lf 8121147495) (lf 8121147495))) (node (node (lf 5301723147) (lf 12885450780) (lf 5301723147) (lf 5301723147)) (node (lf 2007219) (lf 16644571256) (lf 2007219) (lf 2007219)) (node (lf 1135030266232520916) (lf 14965850160) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224719069) (lf 747678905225494548) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12282159239) (lf 1080971125167358006) (lf 12282159239) (lf 12282159239)) (node (lf 12550758555) (lf 8265123246295321624660) (lf 12550758555) (lf 12550758555)) (node (lf 7986815079) (lf 134153237332036) (lf 7986815079) (lf 7986815079)) (node (lf 3408145) (lf 1062939679261229092) (lf 3408145) (lf 3408145))) (node (node (lf 2214797329) (lf 117657945423896) (lf 2214797329) (lf 2214797329)) (node (lf 1695823) (lf 860288693293219852) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 76970377445384) (lf 16040714415) (lf 16040714415)) (node (lf 3350935) (lf 9002839868166017318962) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3375485) (lf 11208417415) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 927847087629516840) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1843353) (lf 1004418176631062564) (lf 1843353) (lf 1843353)) (node (lf 2039929) (lf 747674510937079820) (lf 2039929) (lf 2039929))) (node (node (lf 10035172900632860393480) (lf 1008913530189774888) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772796967) (lf 131955757547606) (lf 31339772796967) (lf 31339772796967)) (node (lf 1585337444088922204) (lf 122607492448306) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105595) (lf 828743699860488212) (lf 2105595) (lf 2105595))) (node (node (lf 12416458905) (lf 1080981571400237142) (lf 12416458905) (lf 12416458905)) (node (lf 12953526433) (lf 81370235961352) (lf 12953526433) (lf 12953526433)) (node (lf 13282196226605860028456) (lf 129749620613190) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3391773) (lf 91264163119142) (lf 3391773) (lf 3391773))) (node (node (lf 1400995) (lf 8265123213309972791320) (lf 1400995) (lf 1400995)) (node (lf 1974417) (lf 1004423672578670604) (lf 1974417) (lf 1974417)) (node (lf 140753663541484) (lf 828752495148040200) (lf 140753663541484) (lf 140753663541484)) (node (lf 3359055) (lf 1098979471933341752) (lf 3359055) (lf 3359055)))) (node (node (node (lf 5033287691) (lf 13087408144) (lf 5033287691) (lf 5033287691)) (node (lf 91277957943849737030778894) (lf 102266258800686) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 138003542139035) (lf 91265841004582) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153058410315284664) (lf 7453313345080875483148) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013707411) (lf 1597632) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 864793395250806838) (lf 1515577) (lf 1515577)) (node (lf 1925349) (lf 122607895101496) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 909808495569223700) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129505521685) (lf 100065222246416) (lf 51129505521685) (lf 51129505521685)) (node (lf 12027736546106338197510) (lf 14965833736) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250155) (lf 1099000918181838922) (lf 16846250155) (lf 16846250155)) (node (lf 3211559) (lf 97863514603568) (lf 3211559) (lf 3211559))) (node (node (lf 56628540203047) (lf 14630469660) (lf 56628540203047) (lf 56628540203047)) (node (lf 133605092925651) (lf 81370236190740) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315699) (lf 4563795976) (lf 16846315699) (lf 16846315699)) (node (lf 3473751) (lf 129749620408388) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1597579) (lf 3309923) (lf 8707854105766852788298) (lf 1597579)) (node (lf 57727112241189) (lf 1135023662652096540) (lf 57727112241189) (lf 57727112241189)) (node (lf 16443416787) (lf 1004423673115541524) (lf 16443416787) (lf 16443416787)) (node (lf 16443662549) (lf 111057654333448) (lf 16443662549) (lf 16443662549))) (node (node (lf 79174300680324) (lf 981891931351760920) (lf 79174300680324) (lf 79174300680324)) (node (lf 11289920813158002606098) (lf 116560715481146) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510321749) (lf 105014769811498) (lf 6510321749) (lf 6510321749)) (node (lf 70926889558125) (lf 9002956940865608237068) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1677910035) (lf 16912769148) (lf 1677910035) (lf 1677910035)) (node (lf 16711622825) (lf 1080983770222166106) (lf 16711622825) (lf 16711622825)) (node (lf 7852630117) (lf 115461539381316) (lf 7852630117) (lf 7852630117)) (node (lf 3260675) (lf 909817289648767012) (lf 3260675) (lf 3260675))) (node (node (lf 1564827) (lf 981868287690506264) (lf 1564827) (lf 1564827)) (node (lf 7315480645) (lf 134148203995144) (lf 7315480645) (lf 7315480645)) (node (lf 7584211051) (lf 129757338239080) (lf 7584211051) (lf 7584211051)) (node (lf 3326259) (lf 111057654333488) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11074117765) (lf 3178869) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999369) (lf 131952670539816) (lf 57728185999369) (lf 57728185999369)) (node (lf 1108007568553951382) (lf 1004403882979688484) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986798647) (lf 7748299120674179547148) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731956875) (lf 123158389325852) (lf 9731956875) (lf 9731956875)) (node (lf 1515685) (lf 119860592590926) (lf 1515685) (lf 1515685)) (node (lf 138553297944788) (lf 122609640030256) (lf 138553297944788) (lf 138553297944788)) (node (lf 139104664527069) (lf 8707610881700160389140) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 13745439023113) (lf 1008913531397734458) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980123835) (lf 9298276037806919712880) (lf 16980123835) (lf 16980123835)) (node (lf 6912794663) (lf 111057050353734) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 8117477209723059650596) (lf 3522833) (lf 3522833))) (node (node (lf 12953329817) (lf 136349643374616) (lf 12953329817) (lf 12953329817)) (node (lf 12322920488879339913230) (lf 76972189843468) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129856946225) (lf 1062926485121237000) (lf 62129856946225) (lf 62129856946225)) (node (lf 3260741) (lf 1098976173398474802) (lf 3260741) (lf 3260741)))) (node (node (node (lf 22541129293829) (lf 3539325) (lf 22541129293829) (lf 22541129293829)) (node (lf 1053944579064422562) (lf 1116998271979421736) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51133398278219) (lf 105014367158308) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259515496) (lf 828739301008605196) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9731956877) (lf 13087653934) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407757334) (lf 136354072559706) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1585337444088922144) (lf 1004423675128807474) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105535) (lf 8117396136133673811988) (lf 2105535) (lf 2105535))) (node (node (lf 6107144219) (lf 1080987068958376032) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 122606552645640) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 134155384815686) (lf 7315742763) (lf 7315742763)) (node (lf 3408159) (lf 828753595465138214) (lf 3408159) (lf 3408159))) (node (node (lf 1315106069458231330) (lf 105564390883356) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 50033618231379) (lf 1062926485121916940) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679219) (lf 1062939679260966920) (lf 7852679219) (lf 7852679219)) (node (lf 3490127) (lf 8707773031077955321912) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9597722763) (lf 963877532305375248) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260774) (lf 123156980039726) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003407790235) (lf 990896932522786854) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615707) (lf 8707691942095406694412) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013756563) (lf 14227767363) (lf 12013756563) (lf 12013756563)) (node (lf 66524279021593) (lf 963875885588070454) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925351) (lf 990896933730746424) (lf 1925351) (lf 1925351)) (node (lf 8657969249) (lf 945837292588253204) (lf 8657969249) (lf 8657969249))) (node (node (lf 10478164982626875818004) (lf 116557896908816) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 7181295691) (lf 111063492804616) (lf 7181295691) (lf 7181295691)) (node (lf 68727060930667) (lf 115455701016658) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326247) (lf 990893079265738800) (lf 3326247) (lf 3326247))) (node (node (lf 100617059377319) (lf 16912449564) (lf 100617059377319) (lf 100617059377319)) (node (lf 8929188018558074372242) (lf 860288693830090772) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867123) (lf 6979715080) (lf 68727597867123) (lf 68727597867123)) (node (lf 3391835) (lf 1098989367538040900) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p31844 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcc2199c349066511a62638468886f132421b4439899210e21ddc4cb07750efe26583be87e30d941f85135898a136a26bc4c509ad136626284d8a237133c88d505d899e41721adc1c706b543be0eb90eea1c70da4871513383761372865c567219542d61b390b4a17717e485d509b86ce426a898c52320e9429e1b390a6a11b0d84846506186aa418213fc35504fd0a161aa8284878b134c1e2425d83ae0972130c1d704c1097e0eb825e8903133c240439b86ce0e6a1cac36707290e4e1b3839285df0d4c17742f386a60bca17ac35305e90fee1b483fa86770d4419d421383aa084a107c1d5041d08560ea821484c7075c131440386d2100a1fec36907f908360ea820c887f134421f42f186a60bc2155c1d9055509960eb8264872f0d9c1cb439986ce0e62200c369080112262678488890b133c2424483899e120a243c4cf090d43b629690b6a1bf0da486f50d583ae4352288c51121d941ce1a990728eaf131426d880b10b61d5c1a4815d20da0604055809101c544be0a4912d901a1d36426874c850308341098541050144ae23881aca25300e41b651278f4a1fe640987f88f4721343d1512580aa06b2891c5b10bad4486308884586da1f044224f6981d643da75ecebd1ed1447e3a38844a23b16342c78512a23705b482e51198192031c0125117894606d4379903502b605f485790fc86db0d7c1b65115802613ec05451138a06006410843ff86d20ffa75ed1131d7a10647b251138822103475c511189ea02a2887c15d02fd40062089000a21b10642089002a21705b405f81aca2131bf425190fd220f06d440a817f0eb71ee43ad5105837a056226fc4c509bd440e2d685ab0a25440626286fd09b6197c87fc80d1097213442550fd898a06d425184da938b27144d382fd1495271617f82fb13892c6e58a8b1b07be2c7a74dc39f075a3a6a87dcf072016103c81450f98db21b8436350f786be00e40888e2b06d90ffe2fc83fea1cf439c4e94f699d823da42078f66a1eb30bc6c5840f1a7543ce7c98ed3081e3e9a1ffc10307fd43c6256849f144d43be1b385790a2543b62818019042543ae0c8819b02b143a62af807109e60954410878b8f6e1e2a873ca5f05f22c12872c199034e0562871c0f90801438626884cd08b5437e26784d107f543762a185410de10a7e0e8829ea1b70da407c83fea12b1c0c84a50d986d20ffa86bc539009a154c03387cf90521cc640387308f1b1f3c3c6453d816209d216dc53d0bc20b6c27981fd0e52208286ac579011e098a141c3550505434e28d85529d4709fc74cc5b50b66144a1adc71106b53a167428e991d120e7c7514e999d0a3a641ce8e8ca1a3146c1b64e9987463a1674c8e9507523a12867c6f70d4943361d283a12011432e0e7807d04ad1f0640387c0a19303b401b841120de41a40884747900e1d1a863c2ff0c2138ae3e187498f6e1d22711ce231c56103470a42738b4a0d3414580b104e5137626286ff09b94316291855f039e01c483a82550f021da2861d0a90e021bc2860c07d04a91e5e4298796a17f1624572498d8512263285ed0bd0a4e148c80850bd9e6e147c79c50bb8206100a16ec34b05b942e639687bca16f00fc05450b5810a0e52859c8630f1942c626284dd02fa42be40590ad90b61d5a855c7cf0fad42a634486870a2507b62b885b88153074c0f640a5814a0034054421183aa0842853c085072d42961a7870b06220d6a851c34f06b542860c580d8a13f057c235509d8b4a0a242e7509b810a0e6284cc56d0b2920464098810a12f00f482c8024a12b16ac3785093838e0d6a848c0c30386038a847c41901d6044a0f1c51d03c5423629f805306f1422e0f0908980ca421e3b5872d90aa1cb2842c04d027a019a841c1cb0ed2078a840c68d0de141fe3f888630e9541f611b81e0a0f71c5c3dd50798d8a165a83bc23103c141d60e5803303c920b6423882c8e431c844218612a0e7194c09c82f0a0e310440768112a0df149c0f2506d836a063c26d875d10c62022835c11320d31dbc3a2c8310e891d7e235818f0ffe216c3af5067824a18e40a5866520cb1d44409884ea0c706540c982830dce0bca830c5b10505417e1a581230c760b7c33287a110c6212282ec68b0909416e041809e8e4b0d9c2bc808f072d1c6e28c872d0e621c6c39288411052184427785529dab0b341598ed4a0b303d407981aca0a71e5c429883e8eeb414c3ba505786aa0a02419c4d30b6e0f123bfc13106120562394c7290efd1f2e40387ca8f9f218c41947c590a61f3a38bc7170f8941563e2905390a6208a3c0c8530f0141461d18f8c8f571ca43d547e98e421fa2002c0050002413e29c8376904b154c3e3c71b10491e6e390879a8f331c6c3e347778eee21543cc504d805e00b478d504b8a5a403213ec35504f941261658ec4a08f1ddc42a8782a08b1bec330504390a61dd23c2c8470f09410629d855281bb037439dc80f0b3720e439d45978b3613dc2cb4135826e04d4012503f825e04b40124fcd9f9a3f441d08fda9f9b0e941d58fcca07b1b7436d8367078940ee81d8fdf075a3f3281dc3a707423f52306c5190cba183281cc1d50032140c10a50378826101c7f141e18396078281ac6df0dba38ce02a8057035936be6d79035005200b471950359b5e370c0198dac9b5f00ac01880371b5d) (ReplayFast.packedGroup 6 0x18ec16f522786921a042d18818a44b04e421f52238372052a910c6390cc1487e0918125151d407e091921894e73a144318ff9075a407a07ec10101fa06b2529c125243127965298a7323322792512c4a5094e1234512521d938216244de521b87961c9250fc4a5094e127c50f52198dfa464e0dc9192a42f0c1414092158016484e00a80a6a4230334052520f8632056224ac67f092a433a8f1c12b23c546fe041856f04c141b625885890dee06d4847906d227942860d986f7013a46fa39ec1b30e7a1d64850520b813a482a906c0b3241706cc84782098e760362064c0c904120a0a3aec75d01b148260dd918301b5481e2628125219a137a902c04b03f9480e2bb8262a4030f6c8ffd143019616dc86a83c4a3fb06d484751fb851617328fcc7510f49476e8ed817ea3ef16248b84a27894a12c451351f5877a47ce3ee880ea3e312840dc91eca3df0a3452051eda26a47ae89c86a4a3d31e9c410513d8df244f28f3c36906ce120a8f2c18d01b5478e32082dca3c304ac320883ca3bf0c3485191dd8db21b6c8e751db8eb21eca8b8c15d0d0245c40c051d98e9a1d02836c80f0da241b28ebc85f0d4947561a487ad0e4e0cc408e829705e1474e0ce8486a3a31f1c3b351cd83fe09fc13e86e72399473e0ff8283239b068c17951cb82c20cc28a1c0cb228547263918788a38f154c3e387bca38b44e489a414d836a043c0a690fca3871fd44065147a28e0ef28e0c0b301b146168c2836ca37f16248cf51bd8fe2202426f411f8242047c14f879b0e3d46ee0f7824aa37317b486d475d8b361d728dbc1ef05e51f663ff87d8a36b052c8c6d18d01b546ce26f814da25a05328d8d09d226546be7348e61073a39928d6c3a11f21192e32586f0a3570df48d4c5a7077917ce2f986f0a34f07848d190d2a34b154c8d1c7c70ed546868d083ab074a3e228d0cf8d07423e728cfc0b10b4a1cfa8a3d14701b146760d99179211d466e37c9134a13b203c41b859b101242cc14680b10b4a427429e822b01b546660ae86810665465e2b7825e8ba302ac0c585d0a32b204426b519389be44b40a5513b8dfe44ec899519183de091a8c7c27d050616cc131518d8e9a1ce28c5c15d03024626856880b09b1461e0f091858ee61f0a8c1c73b09bd4606342837d08d545fe34b8488864706fc19190a2a2fb166c06c43f58912121c1fa84c0a2f719040958438a2f3057425481b5101642b404e8180a2ef06f4071517582620bc28b9c03d014145c6353885f8eb6217a8b7c13105e542868508180a2db04940a5516b8b460ef28b4c15f093a19fc235515d836a45728a6d14d0b99459e0b78697090d1746199824f20ad172e2e886cd0b9545960da9134a2c7204426f51618d4e1b442e6515f8186415a8aed133215e06028adc8110f1d45660619144a2af05740c05155810a029a8a9c18122a342bc89a514f8d16121a8a6d14909bd452e0af867f07be11a28a4c8111075451e3eb8734a28b16c482b51438b6e415a8a0c5a704e944fe3f487bea27b44d489dc6a7227320c44055137a2661cec06d510b84563c8a874c34f06b5439e3e08760a1a3206440450cd8e4e2022864c7230ec143060df90a281bb0374899483d831e207239fc0d90b9a1cfc41e50b18a4a448284fc67f1099425605980daa1273c6c2928f26a11f1be483bc4a9226941be2068ec4a0db20dc2e650638b6209fa82fc333209f1ed440a4ed58d4a147c3534757836a1d5a751c525210526360e790e890db1314836428183aa0a0216dc1cd05b521ae1aa8ea290d306d485844db8dfa136a433c2fd20bd2196267910a90c70e9c8664861805e4342344c689212914f61a6853c90b727148734859851a263242ac1cb2191214e2b390c0909b131c84f4847832e418a421c70d212520e61b0904e902700dc83741e38396078a403c039211d200e28e90768f730b2c76a41dd8396077212bc1cf04ad09560e78254871b0d8c1c6437386c20dca1bcc36106f10b7e1a582de83fb07340fe41f9839a07e20fdc1cd03f509d61a6827485c30d2c1704277869a09da0efc1cb03bd07960e581e48543074415043ef86ca0fba1bac36106e90dde1b0837687d70d941f543f386ca0fca1f6c36507d911ae263846a877b132c1de47538f721d4a3dac7b90f691e9e3dc87a68e7f1ee439f418f9026063a3acc8130eb11f7e40987de8f6f204c401473d90261cf23a8c8130ea100263db80088ee71edc3b947338f6e1cca3cfc7b70f3d1c8e40387228fd7201c3f54837907220da3eec8390fb903c642680f08feb21343fa483190b621623ffc85b0ffd1fbe42d87ee8fab216c3ea47af90b61eba40cc86310311c9e43187268ffb218c3fe47f190c61fc23ebc8630fad1eb643187ac8f43218c3d0482f9062210a3d4c8310f511f4642387d08f2b211c3ca45a990aa16a23c9c8550f251d9642987648e2b214c38a47e390a61f8a36ac8690da9208643686d4903f219436a481d90d61b5240dc8670da9206643086d48b5320bc2d444f3903a13ca40bc81b09e51d9e40c84f28ecb205c2794763904213ca3b0c81f09e5063e3b2818e8ebb1d8c0c747538ece063a3a0c761031d1c9e3ae818e82cb1d4c0b240f18e8203c2004c72700111c8e39180088e3f1c7c004471d8e3a002238cc71900111c5638a8008865f0d2419743318692)) (q (ReplayFast.packedGroup 6 0x154c2d1835b0df61fe440e5275a1b23622939c02d03c549c629c83610e2e1d9441c85670abe0edc1cb8d6ca347468c2a8526f8abe1d92841c715210549b628082aaa4d70edc2ac837f214e2dfa934c51d234a078a933d08700cd499662f82411a09498e26580bd031d41a60759068a4af179c3b252538e461dc284dc037028a41a2642c35306aa0e4c1ca8c8389fe31fe00a821498fb15b484d4c75a30a0792638c53906e530c6236909a96c3138422d4a5f94be30c464282c316c130c663a8c7f24a630c4641851d14be00dc0f2876f105e31c420b86130d32498a63acc7524ca321492b8a5f083231f2932c351069e496e3618344a4af494c6188c830a3a297c01b81e50ee21f04202925a98e710641b64bef8d320d1252fcbef0582297a576c7a50ea2052252fc2cf14bd270e1a98355069e2bb417e89c294bf494c6188c8318e608d436f86eb069e321433b865d048a297a5b0cc8324a630c45b08237020e06940cb834f18e609240ac9256a4c70d441a78344a4c317b43184c7d869e2ab2638c5df18fa31c292fc35106a6040c2fc82aaa4bb15b42c8525b86da31d263ec35106a617642ee82ab020631f292cc2cd0ced492e1a883552495495e0a289a6a4ab051486b5253859a321415f8c7324a6320c32e9250a4a70b3415f86df0dd619da928c34f156d447e1a88355232d431e2ef80eb223e0a7c3ce87970e8e20fc8638110a23f0be417d8111223e1842927c4e1098149362bc8264a497020c12e5069822241a40f152498a7201341bc5247806e4916088906903c1490e29c90d2a4830794308882f0edd48fe2ef8610a24f449c21c51fb8b4a47ea91ec3490d02206291dc1d703aa09fa91cc70f064517de38485d68be717dc2f952358d021a9a919c09d03660602916c61b0c523a628d4c0bd2351485e36c86e70bad47ae31c81250871423e37c81b523d6423a8fac1bb016647d426f51f7805a08cc29391ed80ce421c0f051c18372458e0a4874d101a137a89cc16f0d2e121288bc6f923d940d60ae8b3f8d020cc252ac1bb2381293e320812b05bd29260e189e5864a27920bdc1c3069e030c848817b20ae09f436d90a3062e485a501c4a903010d6e0928639086d05ee1ad817b07ae0d0c50190be86b70d6c501c0c32122020c91f9235069e44e21adc3d702f62b840bd81c31456030c8488083247e09e491a824f06860d3c59f831921460d6c36e833d15c6098c27f84f70a1215bc85b8a4f149203245018a5114aa29c259fc0c32122020c91f9235206a2cfc37b911722c5295634083490dee278c5268a63233218ec52a516382f6070c5159091010648d4048834f06b60cf4571826309ee42dc8b189e314a206c48b8c4b122e1458e17f8a08967f05ec1a1834f167e0d6c572513986b6445e19e8305247540d60bd834f247a0c141ad89ba94ab1ebc2658a5482f705ec59fc30524790a967d78e2d045e3d2a0bdc1c314560a940619091010648fc91a824f03ae02441a190a30dba0cf413184ff0a1205ec9168a4913b640d40ad800b0de648cc0838119222e21a42548a6882f742440eb8083246a070c061923f21460cf413184ff0a1228ac27b90b70dba1bcc1528279049e02441a18a09245a292400580c9206a48cc0ad8107167e06d40bd90af09bd2cfe4fe82fb13d52c361198f229407280c5044b0b8a520db2524c34f212e29241094af9a2721aaa52ac5a3103d293e19e90d501864244041923f04f20f12524c131241d28ae18d89e58e16428a174cf251f5e08dc70042a594560ba415286f90372424404889fd09520cf44f24a2b87ae0ba4152858915cd280e501823b045a3d2a501cf25046a3eba4f2caa722e227f2174c2a50df206e40e180c32122020c91f8279246a093c0eb834307ae0ba485186d9067a4354131855909fe13dc284856f216e48e40648135004e137c404880b101e1eb4418883714060bfc4f284a50b1244f435586d10cba1722501c6f909be202c41888090f5a28244f284a50b12280c7ef8fd51e5a44f4355854b0a8e0d8c75181cb0cf61d92504ca0914563cac1178f80945708f411b8f18941337d470682311bad0ba61eb82a50df206e40619091010648fc0f79235049e024417b8305140e0cf41744a0783721e9a4eed1630f490ba637c82e91492277452784a523ed280e37c84a5140d0ba6174854d1412280c510c4a50b121a0489e4a098df212a4503d135101a202c42588310cca1b3c2c486a685d31be45038af9095246648279134854b0ba415247a789be48a43abc7a710290ba61a181c30de61bfc37e90a306360f5c59f42a58372070c0619091010648fc13c9235049e02441a1834f247a429418280c921461b6436b86dd067a435413184f70a1242dc84b82a505e241cc169811d033617f426f880d10960ba45158a090eae122c2438a249413279c5048a20945729545858a0985fe4882174ca2b161a129c3ab42a583720a5c17481ad02b6137c404880b0f5a42b41978a09094e060209ac135004a0a94178523f867a463a91ed2352122020c061833d231e48ee13184ff2473084c00580a6a12f020c0eb9096a46f020c05350bfa17e2b8291ac31724624242919d03f241d48c604180a7007e0932917c1b502be12448a9501f85fa407a916c9af1336270482fc15d036a423c340905ea4572a54914c2fd0246) (ReplayFast.packedGroup 6 0x20a43e08d8317d2208c8dc8c6b1ed314ac7b451b9988e14e41af91b910c22d6a8dcc71706be1034629925f187207442ef8765188e0d4c1aa91b9042a140486d90e3086611b41b9837f189946e62ac8045002a0ddc1db837f072e31327b4c35306aa0b2435f86310a023646126820e9b0700e41b6840f083210546298c6b18b217b46b6c52b190b1afc3184119988e046410b8c8516b533961a8835321ee039407582ab18710466202926d18ca30e409e81191ed22fa2642c539009a10141af88610f761c5c1bb83b70f7a1f1c3e18733005e01942a880cd0b7611341ed4c6586a60d3c42d83291879309e6238c5f06a60d5432b8459184e0c7c5ad820d041e49b4017800b002a005c27f850118723194202862706da31ac3df85df105e1842632c35106aa099461981d1009a14e41af8c650f761c5c1bb8379076e10cc1cb90d9189a314c2b3925698cb0d7c4308c650ce631aa632c41902362fa2613c657188e317c36f86eb187a19dc5ad802f047e435c0a282cf17d12e5e23683fa96ff10647b44b4d80762d340f04b45809a019a3b3cb9d0cba2db22f0c037028a08cc8f6458381aa019207bc0f71a2634ac6208d310a722dcc11b802d2526078207bc5e101ee177c9428583188e35543b3823723711d9e6aa839f0ece2dfc2af9279192d160e942858318ca2d145cb4b4d8ed61f1c9214b45807614e42ef81d106be013411b927b24ee1c5c3b2836d06ee104c20683b706fe36446c18d6d08da32122c1d2850a72177c0e8835f06a20d4c1aa858316b601345a28217041a083c00a84ff04ca30cc2af839f0ec231343e58b4d072d2d1629c81d106be0e7c62692791866157c5a287608b07177c1a8835306aa309c10b8237041a083c3b3801509fe157c1328b6281ef178407b8c5f19c200ec92f926d1afa085c93840f786be03dc6238cd51aaa072c01d925f24da350c10b85dd081a07843b487710ede1f0441788610c26451c2c1876481ef339492f926d042e03dc6328d83007649c620690e7a30a078207bd26d042e497c29c835f06a20d4c1aa8c2718a617742069271042a13fc28082ab003603dc1328be9186600e40e7855f21ce0db2938c35f06a20d4c1aa8045002a005c1558b5b0a0e218413287bb1866073c938526d86a20d4c1aa820d041e005c9364c278076072c29c835f03c23a8c3b8876b0f821f1c1b692430aa218042c087648bc30d441a983550bc24a2c6728c27002e0aac28085ef041e34dc6ad8b9d18d6369c10b802f24f9309e6728c2725194a4e3b587c70aa24a462e28cae9a3f01340a28066984f0d441a98355042a140415580f7041a085c92f8c271a3e311c6a192911811309e6328d83184e4a4601d81e3251f103c8c24d1f86a20d4c1aa82150a020aac07b801b0a6613fc106821724be347c6298be9081e00e41b687bd0f8e15442e28c349a3f0d7c0e5803b03c61da43b8876b0dca1c5c3e087c7073e0db42a88b7f0b020e5c68f8765076e0f841b94ce5999e335461c8ce500762da411b927ca51b34dc15b8ccea517368415b8ce0a5131f041b645e18bc234ac942d28517214a1e0418264a50b353c0268c5f0076366c1a98355198608bc0f087690ee21c5c3988065019a03541cf8bd91ad20214941821500160282941c4ff0a66429c5a6c3b706ed17862f08b4d16e62e5c1cf8b7f24f24a0c2af8b62a5070e7c5bf87670bb2179c1a983551a3e085c106820f002a13fc5c2839908da0ea45c54d1f80760d4c1aa8b8503c21dc43e0836d07520eb42028b8b1a3e2d3a940d24d19551d9e1cf803b06be451c0e887670ec61e643b9927f042e078a93fc35306aa08341078045002a13fc5bc8b7f072e0edc41c51478a722de25a6cb5b0bc307441a8835306aa178410b8237041a083c6208c4718d63194022801509fe1404299835f04ca30cc2af839f189a0e5c1db88390f32451c3b345e1969a17846898c471aaa46e68dc839f1a7946e601d81e10ee21db43b587310f8220b43e3836d075235248dc85c5196946e62029279192e157c0d283530dd60d542a885570b1614cc32b8699042a0114033813d09c2116c25b846d087d17862f08c4118ca0e7c626853906c2074493c8c330abe2d143b085d9228f179c629835306aa0ea41d68c591752108c68fc46d010a10041cc801709fe08525a2d2791866157c0178539009a0d840e887cb0e621f0441c837900ce0db41db8433027a10141d48c8518b211b42708c5308b6179c32b87651046490a372c02f075a0e7c8a345e18a7201341b081d10dca1bbc0d48347033e00b48dc8b451a62078c2f087690ee21dac64887170e621f1c93c837900ca15441e28d19086603342dd855d0eca0f6c2ec85e7089a138468f848707f549de0169276a37300b41b091b9230e21828dcc02d237249f61d6839f03c6451e29c804d0ed21dc43b587170e621f1c41c806700ca15440db80b30b8a16f48a351b9880a00b429c804d24f61c5c1bc843303c61dc43b587310f8e019c2a9813d0cae116c2708d91082a101c61391b91b0549ee016876903c549e61a883550af2023c132524d8b8a15425a6c351068e0d5469b8d5b169a31ac6d3835f0076178465283ad073e2f8c6b98085249949de3e1877303c5178629c804d03a2157c0f087690ee21dac38b87650e621f1c41c83790bce17942f080670aa2))) (q (q (ReplayFast.packedGroup 6 0xd4c1aa9111041d2de6399882b16f200bc01c914716aa0b145b682d10ece434c11d8b6496f32d846298b79042e090416687330f860db45c88d5b083230261658c0897231ccc3e1836d17221014415872b0e2e0d7c29c92430aa219743b385bb194a332c02681cf0b8a0de462c843319ca16542b3807d0a0e1d9438a83e101ca49d25c8c82b06be343c6798c8f172214e492181cf0aa218042dd87631a1715642ca4ce58a72490c2a8865d0b7642646b94c5386a60d546294c599b4e355432e92429723342c679853925012d8e132835306aa34ac5c88c5316c52e461a983551722314e27a81e9041d2e4662c8d9b1a9e2e44026802f03b62de410b824124ca01946618c53019a03545ec80a3010a0e7c6b44c59972200bc2968b7916c6085c62c8d4f172232160268c83a4220192632c4ff0b312d8e5b18c9f16f209040ed926518a631640e78d4f17220134017835f06a60d5439587330f860db463292130429319620287170a0214cc941837706f235a41bf838108661d9438a83e101ca43646be4c5999862e440d48197069e2f6407180d512f5314e6618b91034a06a40cb8041007e30840ac8bd901c62e2e0a280d512cd2de61a98355041a2da600580a896c749e46b4911f073e366a5b0c35106a60d5412f8c8304b909961328d2b0a4a0b346d042658a36146408cc2cd1a6d001600280f781ee147428d8c4081ef34ac2948c5e800b297c00280f71a56353c01d81191722013413281e10ee21cc4033806506a60d541a78cc306e60c7c55b8a7915120a2c4338ab50dfa1fde1e98ab286e70d3c5194265972208bc66141199a0a04641198b908233341401d8d4f0dbe1bac0f087710e622e4402680670bc204f46108119059e19da08ccd0506a60d3c126885a81ef297c00280f70dbe1bac08c865704ca19dc311837318a60dcc1a983550fee14cc6c849c389fe16421b9c235046e2db2132ca5f04ca195c1a98355063e083c29983730fee08dc3398b9c8fef00ec8d343739a6e2dcc311823718a5099632b86df06a61bac1aa85fd0cee0c7c107853304ca2dcc11b91a524e5099601d8265234d046652f8005039603dc4e1811906be00ec13281e10ed21dc43b587170e621f043e3837310c2101420c8413081a2d845b190d30aa218043b2859f16d201345a2837706f201941bf80b306b60ef43ee87f696d30b046044b6386a60d542998539041e0854604831d0016005c08d4b6180760d4c1aa8b610a6614e410a8cf31812002c022801723ee04f408d4b61a1a619746798cff009a2d141bc813d08662d821b9c00504ca451c01d81e10ed61f1c3b887c10ed21c5c1af85fd039606a40cb8b79169a0db42a886010ece101420c84130b761d945aa8b8b24ee10cc1b983b724d6038c27083da84cb00ec1af81cb06a20d4c1aa8217046e0834107926d228e005427f8b6904ca177c5b181e50ed21c5c3b2856724fd046662c81df1a2614e43b587c70aa21dac3e38d130a72154c3b887310ed21c5c68985390afa0d541a7865b16e600b4026806506ee168c08c8a789387297c00280f706a60d544e1840518ca00ec1b687c30ee6078410b8237041e13d427f8b9d0c5a1662632cd370c5a314c62cc23716e5314e689853918a61dac3e385510b76165a629c1e1005a2dca4e1ca5f000a03dc62989c310561dcc0f0803b006e34dc1678c0298a70d4c1aa834f042e08d411b820f24da2db45ce84f50a022dcc5b482c9065218c45aa813d0d7e03ac5c5841521ed270e4e18d130a72154452f80f71a6e16ec3608c478a5618c428385909387297c00280f7007607843b887c106da270c6ad8c47059e3022623c52b081e10546a18d490bda32124e1ca5f000a00ec07b81e10ee21f041b687690e2e0d7c0e5835306aa14e45a685510b76270c2078415188e0bdc6298045009a08545ce8b8b09ea13fc35f859098a71bec1bb83790b4618e4910884f0ff21f7c21b818d02520ef41c08722988f16ec52f80f706a60d546268d909387297c07b8005169a14e401d81e10ee21cc43b487170afa270c5aa8c4705922e72626c4f509fe1652623cb9d1ed22e2c1ce824d24fd270e37d804d168a01941bb8379027a06dc2d181191386309e09292210f1b41940a44119851647ec3c6853c800b03dc1a9834f1882317c623835f184e04640028c4d0f9a1c5c39987bb1b062fa46328c6b05923da461e8c5916b600bc430823f093e101c9218b4518a60bf42f690db088e2c02632cbe9188e33946328b5b027a00bc5a2823f02aa30f2672cbe9188e085c921865d2371313607b8c41184e317c08c8005188e14e41aa834f24e22fa401c8d830f861ccc6268c59082a339410b855116b630d4026806505162bba626c0f71882309c62f8119000a311c29c835306aa3134635852b0d7e18c42808507041e164410b927b8b761542626d27117d231046138c5f0232311c29c8419189a30f45ad804d06f210cc672831d16c133961a98355041e3194280813d19c949c607b8c41184e317c08c8005188e49c462c927b187a3da4635865d248608fc5ad527b988e317c29c8b5b009a0de4219927782aa2d82938c119059e31ac2098c4d23730b0461e4c4d869e197458b4005988e317c41188290e2e1f046c18be9237231641678c6b08260db401a8005073a2ea41db8c4d24af15b485351b998be) (ReplayFast.packedGroup 6 0x1e746528ccb04d229e23cec0050bbe29143bbc219043e330a1a3cb85184107d60f9840516e601dc0028ccf177a300c0fa82d719da00141618d370bbe0d1c52241f5800a0d1c01b80eb000a2bf43bb41f396e601dc00281f5199e2ef4601924b006e03ac64881f30f3a2e443bb4aef8a4e177c0f0829f0f2e1da23cec34700091dde3ce876903c213ac273829f0eee07e23ced0430f2e1e720f9cb7315de2ef403b8ccf000a0b5c6768b7903e60b0c69b41f3800a0b5c676924b1922177c20b8d250a4e00140e6835106aa0d3c1a286c51a62157c4f4881311ba043c3b489ab0eca0c740f98a2c96f300145de8afda4962f0a577cbbd15fa0d541a78aee95fb492c6488b910009291601b8527173a07820facb7300ee001401d852903ea2ed45d180eb15fa29145db4afd95fa10645a74afd95fa2d3e1618be295fb01dc5da8529007600142ef8b9d18a60782522c2d7043607843b490430f2e0a7c27781fd00962d3a0fac351069e07d45228bfb082a106466d925b19d129160fa8afd16f2308420c8afd17e2368400281ef06a60d541618cc304d2341412282d714892fc600282190436332c1618caa96f3001410f853b18d62de460d8bf117fe303c1618c2c981f14a401d835f000a07342ef840d03c230543b487650ab2159c6188c0e97e3001429d821f0a5200ec16b81e10ed2410c3cb81fd000e0a7c2ef8bf096f3001429d821f0a5200ec2098c2d05862ffc16b81e10ed2410c5bc81f898d7105420c8bf1800a087c294803b03c21db4416835106a60d3c1a28bf105861b0c67f82d715112fc61a78351068a1a646cb86c51b4e157c2c585c519952bf69258351069e2fc420a84191936496c65241f583ea492c64685290076001457e8c8f058632942ef8b9d03c208646454b9d86a20d3c5ce4afd800a0d4c1a782d715f907d60fa8299970a33820facc6b000a0d441aa8a9f14fa0a6412881f4970b14a45c241f58a5200ec1af81cd03e207d48414c6b86a62a3261ec529007631d2604c6c1181130e607785e707e130ce931881c981314ac2b6859897d30a2c0fd4b7984d22fd23cfc2a10f3e1d8a5b9c07718822dcc61e8c3916f20d441a782c105862fa41a28c6b0bbe149401c8699179b21143094ba9839a01d4027800896f30b041618be9083231aa5b9cc39000a0b5c1a9834f15112d0627b85070c61269622f83f08f3b07e4277829e8eab4a243ce407780ee0acc5d4875506a20d4c15587b7801e006c05347558eaa0ad45f44755820e141c5b98c33000a07bc0d2819706aa0ab461e8c35044209a45ad8159048605144d2446ba08607ea124c14521ed01de03b85290a4e2de203bd25f000a0ad4235803b0f6e02945e68ba3081e01dc5f182b118122eda03bc46b056a09243db80a51746497c5e6840f01da2d0401d85dd190a078403b87710ede1d1c4178111022618440d88754990b0014629c219175d2bde01d8af703c12fbe007801b01412bde62980048f6f11ac01d82b524be00141a8834f0f6e086c57b8c15056e30b420685dd03c22e763b7882f17de184a57bc0050f6e086c235803b24be07843b887c118e62bdc20782b71b112bde002803b18111d562fe925f052e0d441a9834f05fa2bdc57e815d0862122c0c087550f5a0cc481a85db0c251ede23582b504921edc066803b24be308464b8b9d0832439a5cec2b1019a497c0028d89190a2e7264bc00519f62db4642c40f190901de03b81e0990b012c52f47b7800a08641568caa88d709246954347843232ba03bc5dd082203b41b28005039a0d1c3b487710ede1f8c3a3882f07de0fc483881110c22184c31c81250cfe12740af81b10dea1994833884f00961edc0c7871500ee11aa629c219043632aa604c21b21cd2dce1a88355250d1cfe2c4873e96c7103467d4249856a09224e2c65d0c2109265b1803b000a087c0ed925f16e630545c2840d185a0ac40f18bff0ed61f1c002853b03de06940cb8353069e056412489c521a52e1601d8005043e46140f14b7396c600ec002821f03c61dc43e08c730076001410f81e324be4a3c6c482b119f62e1402585e096c7001410f8b6303c600dc15a8c0296c72d8c5b94b79856e34da5b1c76920862ef4002853b043e012c0fd8b631a622de45e1cc91172309a46574b7986a20d542b7928696c7001410f853b0ed61f1c5b192910a9d2d8e0ed800503de06940cb8353069e2d8c69b82bd056209240ac89c519d92d8e32e82ad19d92d8600d82aa96ab14e42a84a5f805e0db485c8064823300ec873400594be04640024767883e43622c1c7cb0ec109960ae910882332d8c1328b55042e09042c18d1316e60464414873119da339401582cb180504666898539048233b410b82650aa6197408c458396aa090410b8b790ece00bc5b08cf3190a160a5b0cb7916aa09043b38b91005e0d7c10b8b6106a20d4c1aa8c5319ca325c0e78c0900ce01ac02280cd01aa08545e185010a66028c166801b010a356c1558d3d0cba33542b390d30bbe4742604c1451811339636f86eb168a49641a9834f24a2316617e8a8898a700bc65a8b45028a0b2c5fa4b9183ce2d522c1ccf319562edc026858296ab0d4c1aa820d00162e423b3c2cd06a60d545ce876716aa002c0f3820c96ab314c8a38b91042e434c41487c106da10645aa4c5380722d561658b549723)) (q (ReplayFast.packedGroup 6 0x31d460f43b9899e31f460983630a3a072c59a87bb0f7a1d943e3856717e6147459a856f077249ec2ca4c978f861dcc1dc81e097fb1d7c5d384cf09a6325c5fe4d2b899e134c042839a97fb42d46094b1b89a2133c2ee85df1832314c5fe460d97662c6c30684cf09a642d46098d2b1856325e1cf8c068a9f184464b854e9a5713342678d2a9767183426684cf097210ac3064b1b8c1a1d7c5d382c5163503760dd80dc9637338c5f080510dda1b740cc90a30bae2ecc2e28ce917a21344267842b1635338e5f38bc0944f073c28b926e8c1b0b2c306875f099e134c5d38c2b183e42d41d18c128c1b0b343af82cb099e2e9c63e8c13007e307c02886dd0dd230bc15982bf17fa300433b81d10bbe197428c8363166a133405390f1144e020c3068bf319c620fa631c41f1919208607785e70f3d1d7e3af8c8b18c620841d68c069a4b108c646482198c6339c69e475b8eb62082673c4cd099e10ac25c4ca3819a0f6a631c05118c6146c69a4c6380a21d7c6158d251b0e344c6518d41099e134c1c985591a6a00d467387bb06da0eac2068c631b29339e0e78ce69a8314e46ac4ce786ca1d942f385dd19ce0af46d54d3d875a0ebc6944d2f8066200a631c42f1b551d7e6318cf30ebd318e3af842b18c5342629d804b045607ea217c4cd099e10bc67f4cfb8ade098a674c42518d5338e2b3876499b714e46254ca182aa356a631cc130742301a59ac53918191d7e3af83ab166930e629c8d40984b1d2c0a54bdd846e078a5cac51b046e154a5a4c0b324112cd61d28d1c966714e468b4b31846232ca595cd4f1af5253626684d314be154406685bb07b51d7e3af8d66929714e46a6475f874234a2366c56f0b250f968a485cc877308c45fc43878a3a41d20a0c45f187102ee26784d32169014666d80510852350a037c4cd099e1afc25e40519a5e336c6468d81099a133c028840719fe363a028ccdb00de014401c803b1a7a3092037c52918c60b3466d405199b632346c0805101da03bc61282bd19c501461b687bb129a354c66d84d1191a36041b284cf09a60144595894b166202dc1b8871500de133c2688b31017604942698b2b03722d2426187530fc2481c3668381077901be26784d300de01ec67d8bdc80a30db43dd8d5319b632346c08b3300a2118c6744051817625340dc8cdb099a134409e845b0ce634246468d811692130c028845f077213644048b9502821c9a028c0bb03721f8c38b8cdb191a36041b28b49098635ac6898ca1039e02dc1c383ef09de0de41f285e300a21d7a1f2ccdb09a2123c3118b34870f0d941f28386966702ec2688cdb099a04f422d867309a61b740cc90a3161d253666d84cd09a232346c08365099e134c59b8b33165a25341f383e51aa60e1e26784d306e20dbc38a876500da0e1c2ac839b1ad5336e26684cf1a5e336c6b5839d1b1e12e46978cdb1ad60e746c78da50a4a13342678405083a36042ee88051a5e2e546d2802f080a14944224ba983721bf489a8b3ba1fe1992402c9d50c2520062ef87490a4a0d7c40380eb0c2618440d8815f0bca0a8414f849d08d2048c40088050f461ed43a9922917524662597c4cd09a2130c26784d316762cbc095835b016e1fd43a04d738bbe184a6adc42b21c1355609281b90df244bc89a49d985fe419a05dc9d91ad602ec1cf8d2e9a9f10846354d4989ee098a69ec2d118c51c8639087be98cb13d463240bb8176367c69e8c751b1d350e69e8d8e991f13342678c8e9a7b27646b5839d1a5d02ee22980ba9a6f1afc26684cf085e12da695c6c50979349626884cf09a60e541c9801b0a0e100a4ecc4cf09a6276485a8bdc9a27133c269808f0af20e6a67fc6c3097527664ec8c8b1b3d27661d68d2e933f1b0c25e40bb899e267c26680bb13ab1a6425e40bb93aa367c6978cdb073e35aa05bc0b701761c524eac4cf09a6322c6b58cff13b20df44ea4cff8d8a267a67dd0b51ad5275e26884cf18a5268616186c6933f363c4d084cf091a129c4cf49a1899a133c4d0849b13ad33ce26784cd097133a666d8d6a99cb03b42ee90c899b7133c26990b519162f741d68d9e99ab1bfc8998ca5a292173a64dc26903f5325e417882697cf2f9c5ee4c8f8d7e12da635c4d1099e31aa646c5ed21bd31ae07c83fc98a70da485d4be797ce314c5dd82bf175a08c45d94c5384762eca5f3cc8d0a36314c3e187bd0ee61f1c6358be717760afc6474be98aa22fa40324be78cba2f9c1668c8f83c22eb2646c03b00722eb41658ba698a7322c6298bd718ea1014215836d00722e9a645c4cf09a632162b6839298eb133426786c5096d31ae9218bc698a70e741d58bca98371be43554c15a34246ba2f2c5e50d020a82607c4a50cc243fc89a4327837e0c9c8514c0383aa074c1224bff898a128430384db21fe19825fdc70321012fc618982f28ecf03f43b34bc3847a49325dbc05303f52e8e3458480973b15bc2cc4b918ade16525c2c56d072d2de62bc8398969f04f422d4afd847a3c9a57bc53b009607ea522c539009a0dda3cac5390aa51de63299224868f1e543bc4299843207820fac46d21c507ce0fa81f316e60a641a3879d8a522bda1a3c529007610148c2429996e607cc202807705322ed45d18b4f0bbe00146298a4485332dcc0fa81f3080a01dc1a382990586492c0028355069e) (ReplayFast.packedGroup 6 0x5d41c483b907360fbe017803b16bd0e6e20384050a360d84181839b07de1c5c21387650396074415e8c3a884f0c0c1f085e706f2013415e8b6a87df1334267876903c212e462e439b8a3615642ae8d2b18a207843728b82871310141c48c8d0a6600dc28e8175099a13441cd8d2316ee102c11b907d1a521dc421387310ce62d3c5a2439b880a323401b851d099a13442078b8907de08dc83e86730ee2116c3989084871314cc01b840502ea0c0c26884cf09a6196c69d84111a460ff486f80e500361764283839b1a3a0e245bb465b8a6600dc202810702ea0c0c26884cf09a6106487a83fd21be039400d85d90a0e0e6c6bb8ba1071314740e58361009a41f43b487170e2a1d941c48a448a67196c4008533188a10646374533880a041c26684d1099e299c597841921ea14cc6444b2f880a133426884cf18f2348c299c24107fa437c00b85010a65299e202810702ed200632d840502ea32346918c570a3600e416383ef99fa041c5c490e507dd196e2028175081e102c2088c451a7634a41638427884e145c6478d34884f2ddc015810721ca33c41f7d0e1047e051432b90d685631f2c3b842af8056347a0bbc6dd099a134437490e50cee116a0bac1750a36345a0bacd1706be109c2028b7d10c21efc41787c30f760ac4625860d166a00ac32d81751a9a10746a3817719ae43dc5be82b1189618340a282af19ed05de1af88610f761f8c3cb824921ee04fc1f741759abe1d243cb8d1706be101459a8107168e134426184cf091610c41b483dd21762ccc66b81d1100e448487b8613053e05d40bb880109522cba32dcd17084e10145be82b11896183432d8145058e33da32dcb3521ed109e1588c4b0c1a196c2138d168cb7345c1af8b7d10c21ef43e38303099a134432d845b0cae434c11e8cb68cb70ac462585c18c1a041c15f90e485632df436e86e903b6147411b85c11a8e0ac46af865b185e2f1c60c8cf70cee093432e8a66985f17740168b3508220784922876f027a20bc308865721c1196e5be802d0a3a41f420285c11a8e0d945be87710f82218468b4659805a14745e1882b0ee62f72158c5370b82351c158840f1a2d0ac659a85c11a8e2df401682370a3a426c1588cd720d2078409f87690f2e1f8c1f742b196fa08dc59a909b056233da2e0c5c118c6357a2e0c4d1099e0da485d8cd7185e170420c8d168b832df411b92730ede20bc0168b3515de1dac3e387690f2e177c28e8b470606130c308861320d2196c32c92290bca1e8c65b881b0b821542617cd4f07712f1e1dc84cd099e10146358d471a2e101c25c8d4c87df179c14f83ef149e19048934b3581da03ac59a8d470bf2335a5d3c2370a3a426c00385e0966b134426780e501da100c6a34b3389a2133c2ee85df1a8e42ec66b471ba4f60f6a29bc2cf07710c0e1818b328a67084c184830b08b50c0e29c853306061014213c419081e357c6468d46860714cc27383030a7214ec2138d5f0ce60bdc29b84ef16fa1c6c1588cd68e3700e41b687bb0fc61e5c26684d101d643dc14f813d027e0b7c22d87a5083e1fe46a3843907dd109e2998039084e336c15f83028a9300e41b687bb0f2e03ac14f922921ed109e27384ef084d14ce29c830309ce13bc30683b919b6353c58d803b1a8e357c2068427a2420db42a49186860714e467b84e70606275c5be84271a8e2ccc076840f0491109e2138ba70605109e29c8cf716fa08fc18189d709ce357c299860d19b600b40f0876f105e109c599840d1a8d14ce29c8cf71abe197436e86e90cee2df411f84cd09a2041c015814521ca116c2028533000e1c6c03347a9846a0782213c4e709de2712181c539084e2cd4181802b16f90c0e2138b350a7233dc66b80eb16fa0c0c299c4e7080a09245994303884e0c0c66d90e50dba1ba492c90e0860714e467b823509ce07843b787a9084e439459a8cd701d62df484d8145080a438432b8302884f069c37482f10a7614e467b84e70a66041c5d98cdb046a109c09e8b7d005a07843b8873118f6019c022824d0425109e29c81071766336c3af8bc7185e109c6a08b33099e134c1cf90b5187130be0838bb319b614e467b84e709de1b7426684d10dd2357c33b865d08b61014599803b224130ae11b927298330b041dc4c13850646fa5fed0430e552fe628384f90b312fce1dc860d0ebe133c2138bad18fa34dc6288c45073a31725f3c08304c12e9e15e83b8963719cc58d494b8e661f32213c051084e252c32b851d166632cc118855310561dcc0ef494b884e195c1dc875f00a2133c5f38c7d129608c411a8d371982133c63e8673073a33e24a5c03b0a3a07843b587c70aa630e469b839d12952c6e0aa8bf2884f109c58d8ba707712fce21690e0974f345c0288b77005a14740f087710e6210b4870908516ed109e58d80510a3a0ee4213875f099e00ec5f381e118fa1dc439887c106da101469b8ba7080e3534870813d168a2e3a5d3cd7b073a358a213c42718d52c6e1dc8051046208d41648cac877318343af8051174e2fb45fe8c2b07721474603803b16361f0c3b9880317f12c6e2678c7d18260db41ce8405191e307a1dccc2f0ebe2e9c5fe8c2b00a218345f6851d180e00ec1dc84f91636325c1b64b1b880a103486f8c1887732fb401d8c2f1636133c63e8c130a3a0ee41b6839d080a)))) (q (q (q (ReplayFast.packedGroup 6 0x1b6c6c881e90686162467c45c792ce0a344d141eb857e360463490650a5e1b9c36d86770b8e07a40f582cb05662adc3aa8fb510ce26c48ba8a8905f628ca7dacfd3075a39f23aaceab0dce1b6c33b8ab709f614543aa89b1037a45d437786e30dda1b6c0ac90eb0e92412a3aac8670eaa3832433c2ff14651d567f68fd31dc23ed4017841901d6219c3aa837890cf219c1118a32a0cb07a4695504b834640fc7e2c08304f93da68f789889d5728cc1448a7898d336042e282bf03d231a26d5c1ef03fe48aa634c52f0dce1b6c33b8ae7147e08ec11e86db156a43a48518ae1037e1bf44de89fb18d2486408781251b4b2b3c2218ad69b3f14ec2a84d818a5e1b6c3738d81057e19dc7f58d9f15ce36946d3c2ff156a43044de4d9f857e14bc37386db0cee40cc825851503d23fac36d8d9f1b220b2c1598f091f8a00e420c90c71465367e36d86e71a56428c0c981bf1fd60b2c1598f091f8a0bc401c8419218e28bc52082fd134536066c082bf1b3e36960f48a3e9b3f08ec11e8e0e8cb7196c6cbc1a301c5363e3e780649b0314bc36d86e7057e19dc6c08d9103d2363a6c8c1c32145363e55b854d1465360629781e91b01361e70780d51cfd360e2db83da9b031b9c36d86771aa634ac4b8828b145a16dc87483da9afb1a148684d6b93120a2c5414d63950a0a2c4c54d5994f20a2c4bd4d53851a15344c44d4f827207fc1794d4383fe2eca6a0c28d12d9196e27b84f50dde323c071865b018616e269ec63b0cc934de69b8f3307463cba69bc39f07523cfa697c0ed0e2934ae4bd828d1465347e2c48a4299f3290c146898a99ef2ad466dc5891571335e061827c99930df451d4cbf901e20dc2e44cb784f216e2656ccad1e5e0e9c7264cad875a0e7c7274c97879616e2647c191033a038a644d011204e0e847554bfd805e012c6848bfd00c931ee1e090a698f304948c94c6b88a22b3a631c5df01d60a825f4c0eb06f1208602587bb0f861ef482187330f8e2fa21b2c3651041092628d82488ecf318c3b34c69837246ca625c1b9240d30e6145919e938b14644e24bff8dea2ffa5e1c51717851b9629086e4969b146c5a64a03836a280a61bc6f923e119660da8658841306ec1044c2f8066078260cc03703c10506205814097f7146c8944bf386a22fea5f8c34313dd2f460df920e978f02f48d5416382c6460224bc4972295136e26284da97771bf44334b0d8e1e428a09bc13716192ece0988bf090c30d7c4304853839e214a421c34f1085204e0e5881296fb041c5d94b4f850e231a5a3ca09045a08ec6ee4b4380e2157c12a4b3588da0e623d4c51b00761ea2599c4a922750b7631d82dc9663020c03f9056965f44d48f983be95f31bfc2c48af923f92c6e00d800f01c20282586c20505e5299e33b852f1412269611c899f847e2c324a6c41308323c0a400c53b03f51dde3bb80048e9343741098745825e449232dc4d3018a06b232cc4912269178e1ef84971df9082614580b1041244ca2ecc0b30b460efa29bc08d08ea0e62299c08304c5130e36d86e30d8d0c9e385832688cb28dc030897e886b168c66a442d959a181c571439b836a05fa0c0c1b503010e2637e92208703146432e90c724a90de62ef829e82871bf40dc91bd06b5050607689a480df01bc1bc8d3517e601bc1bc8d350286311428e8c631a4605041c480ed07022f04360839b084f00dc83581e08737133426781791a5210a425d438180de050c6228c631a460de469a803701da072c5bb83810ed22f721c0c175009a133c63e8d1d06c21c5c52283810e290de60378143188a0c0c5bb86591965050e3068389028201bc63181751a4603b45bb802b058e33c40a28d1f0e5e1d140884141859a01bc5988c4480df14dc1668143028201bc28d8389007203b41b687c30e921dcc0f0837882870b340a18235028201bc28d8bad0ebe00c41c480ed06da1f0c3a4837982261334267899f06f1050e161814286f32eb40bc8c5c82870de40a182311959050e037851b028600ec1cd8bbb0ebe0e241b687c30ee634bc656439b828600ec28d8b1b07720e24873414380de050c5d682c71775050e0a18379859a30fa0a1c1750606146c3af803107120db43de87c70aa6154437d87c30e661eec3f18717028203b42fe84c3058e2d0c5af804d148a2d141bc8a5f0b4604fc0a18435244202cc42488510ea6206423285e307e10506037851b18c62f443af803107120db43e18773028233f41cd82c718ad0e6e6978cbe82831d7c018851b07120db43e18773073608d40a0439b806207840a0c2cd18ad01be0ba806f028200e41c48c6307362e2428d836d0f7a1f1c181804d047a25321cdcc63197d050628d860d07722fcc6a78b1b1b0e315c67e803b046a07843728b8880df14dc166839b0a36133c1c4803906da1eec3e187e30ee6109c63e806f085a07846288c5d02820adc61d442d885a30dc11d82c3187d10b61188235058632b2213cc6903c208c4664439b85860e6a1f7c6fd245d0e6e1cd83ef047e08ec5b343ef995a08f45b8439b82ea146c181839b0c1a0e2401c836d0f861ef439987c70aa217146568d1f16cd0e6e0ba851b06060e6c1f783b900720db43e187bd0ee61f1c2a885c503c230da1f7c51b023210b41f7851b06060db43e187bd0e661f1c2a9865721c204f45a28b5e8737) (ReplayFast.packedGroup 6 0x4a3c93b86250f494a3e0c385b124f649cc37c81b90dc61b6c17f814b12ee0c148518191090e4a36244928b883a1302944c28700c229ec059809d01ad4a1e1a180a5134625c45168a351486276c04e8a3d01620d3437186990df247f440487d723522f1c1bd8a3b147a3a14260841d0886122451c815b18953ace1178eb2a50b0574941d18907354a062e98186a4ff052c0ae8740a4fb3c2c1188eb4a4f726141438a7e9837471460d527992ce0a1c4d55277948226241438a82a4eb25b414389e8a4e7262c1438a84a4e30c64860526f825610da0a5c1230e9a212c0a5823d1a7949ae57182fd15251e9636d86e7063619da0c3c7a524d6061a883d107226949b6188867692970134924894b00c949ae1a18596a4cb1b6c37383250ced498e4c2828b14fd496e3be822ca3d30d2c32091e9149d496637c84a1226949560ff8307048949460c48868a49b3cd41178e168f4b1e9455a522f82460b728dcc0650e331cb438c47a58f4a34ac1ea81870a561b9c36d922f0cee0bdc3d2857d0b3a112422c8a3315662abc4d886ff024a06e48c9823d23714916243848102d24362917c7a51a560f540c3857d14662adc559854d0b3a46e4915c1b513dd48965818b2713a22c84909c6fd140d483e37f84dea40f1bfc26b51b3894e454a825c1b11421099608782648f4b2ad40c3852d049a0c7c8d98ab70df6412c0c3852d048e07fc54485b7155607bc4bd83db0b2e1e948f8c45713611e96059863b0696132c371859d036e048c91487a50f461f7c0c7881b077a056c233837b156212cc24351b3956a0f5482581870a5a091c0ff824d063e46ca4eec9dd149d46ce296824703de09348f7813d236547be55989b1037226c45598a89156e1bfc3d3504b992e3aae6ac8ab483d73aac55a418789fa07ac0ed81872096093264bc4f709ea325a8ecc04d1b1f363c5aa51bd8c760bf433251b98dfe32fc26f51b3863a26c28d7c15d23b2052207fc0ff035940ee81d8e7f1ce60e7c73b4d2f9a5e1da28d5c69b1031469e3428818a34b00b4615804d211146861a18ae8a33f0c5c55a519582720bca8c3c03b03c111ae2358768a24f18ac2984d418c0e199a5ddc31721452ede18b824c8e771cec06b422d8a7e2eda0c3cd41030e08b40e1865a8b93408c75383a120190f3e3c9876b03c108b655a81871a8207ac0ed8a33045a08c41178eab0186167407183d5035e06f455989b113de1bfc253814d226a2ab440788370b92162455c86290a61061e6a083d50db60f3c6a08d9103d6061c10c8231224e2b8418c831b060a26f45738bbb1529449e1e78343030e0a241e781eb046235042ce817b13d22a1453f86f70b1232fc8fe43cfa24e07ac0c38ab50462024455986ff079e27bc0da84a7226a202c85681810eb705741a08a9a879f2ae437f859d0b1212942e491951075061e6a086db079e364451941838306061c0c243cf9a8228cc04889db147e13dc27a859d06860c6c182817b067a290c5208a2f0b7228c437b863b06960574340875b079e28f23adc4c50eb6280a893c3d51a8307ac6a08d2b224e43a4570918593f6261c8c0c33d06862a948aed19d15d1449e6a08987208e16dc56180b3099634ac2ce89fb03660c6418d89bd21722b9a6a0d127208e16dc1338d2b0db60a346a0915d21d2428c4c281af067a0d0c4bc8cf902ba1a0425491fd227a202440587ad215a46648628a02a2bb0a344be84cb0432167418c831b060a171c7b489770df60d2c31d92290f46206c19e834312f21a0467c514b984e451e2238a38a27706240bf51279a56449c874904704ce34ac19e8343147e35044b88a3d146233e425491fd02ba1a04404915d22761eb48629198a24f34ac18c831b060a0cf41a18a3f208e16dc2ce8d4112e228d467c8a311346290451781b3099602cc37b834922430574340909aa22312a48fe90af030935066a089daa08f411c51f8987050e2a02695cd2b156943d60f4824ca1e300f483850e58426335a871c2ff13a1437e02b8212a1a3434486dce0d044a379a868c23d04463d82400c05310013d0e04280a29ca73cdc72983a11e8543260b7833a9a6f34dc7a18f37073a3d2285dcdd3044a37727e2c0c71f891dd629d8d090eea1542584c12502462c22833c63b17fd2cce0af910894cf3bb44a68f0a83d707ac599906714cd369e19e8343154a31a4574462f8c5e14c2533c24d147e1b6c5338ae71b4e2822533c6db0dce299c5a350b9867a0d0c1828aa515d227ec54a834902ba1a0437a909b8c76048c41e50998dfa06e426f508d930a0a3451e5085946e420e146897ea08f420c144828d12e91f2e4d58289134507ee82381fa8efb1df43e5908c868f07ec1a3828ea10725c41458a2ca0e302040534b3383d61b6c8339071067a0d0c8748d91049a2cca840c967051626aa796ca75051625da599ccf90b123cb46ef82391462276c51e89710d022cca838d06703d60934838507d93622acc55c917709ae0d045f8809110162a6c856815d030141d60268a5ea0e3419c0f5906b156e28cc2a68f2b04722d1a835c6db0dce189433b506985f228ca833c1eb209541960158dd8a0970b0c2984755866e098a0f5c52f03d61d5436d86e7057e0cf41a1867721d2428c6c88aa515d227ec5738ae1035e261c6c0c6f518d345e483b4755956a07ae6c082bf03d6)) (q (ReplayFast.packedGroup 6 0x56c2448ade88c305ec37f84690b6e12543f086db06461184423c4c50dc616744d989ad12ce26dc1a5812b0c7606ec05984df23ea2034404837b0fea2064393843708ce056c1ee84891371118637f84690b6e12543f086db108e428c0c888f90372137c40884c50dc616745458a8f12ee050c31c91f507ba0dec2448a9108c220741a4833d150d211e18b84948fc30c348ef81ff108d11a62248469092a1b6c19189bf15c6110c0dc8ad10fbb0cf44fe810f25091b5667c89fc88d3195c24a86e710ce1b6c19185b7166611a44dd8ac1152649ac36a87db82f6261236ac63b02460d2c26586fb0b3a02cc0db85d90fb61f843ee87a30ea61b5416e832b228f0cf455148f9a376281a234c443092a0dfc47c8469225f07bc6a7c31704952cce37d84950dce219c21986db0646085c133925b166626ec549926b088618ec91487a110921984216834315c92cce2198267092a085c92d837f11f2110c234c6fb0dce125443386db06460c5c85181af0326137c21f880907ba0fe43fe8b33136a266c4dc84a302be11a433f834313812cce5038a8d13d62a440878b3291f31b9c43384330db60c8c10b85b30b6a16dc133906911f21bfc84690b91a9e06e40f7925b252a20243eb85d919921b2c289801319ae48dc84850b9911a223c289508d922e246c28948f991f223ec2895069920e242c2894d4f9a9e3a644718a071119353e4478a0711cd219e1868d4e8ff30a9c178449590ce115c2d88495156a219c22987f89d67122c25284c31571171e320812b0dc61b9c3fa87a30b8d1fe61bf85b1092a34ac06181bd01c642dc3fc8ab3155a1bfc24f844b155e481c406884b08b22adc5a3854d0c720bdc3324d53854e45d2433c5b1092a34ac1ea85b1092a219c55a4a5383724a540a5880c90cf12544d88a530ff22acc0dc86ff08862abc907880d1096219c2288ab690cf219c2a6918494a716c424a8a53156933e60dc810f225e43f2529ccf90b62125469586cb06fe26c447b8ab3155a3a640dc86ff14a62a24834812322c6350608789ee99f316c424a8ab506fe16c43fc84951a561b2c4d88ab711ee2acc55686fb10ce153474c81b9241e2034425814b1472198c5448aaf0c0e2ae41538bf120e60afc160810f1d660532529c6db0dce18641858676947304940a192210822458a3fcc49514651b2e0eb81d519ad199e1fc84b88b8f10dc8f183dd052e17ea24ac17b254a1254226849508aa16c424a90e90b8e16dc2ce8f690ff2261c56181b7099602cc85c46638cce1b2c33147f98b3a16dc2d88a390b8e3da48748a53055a1bec14690e905ee1b8c37384471aa626044278639024a1fe421b83dd058617ea51ccf6921d20bdc51a84cb228e28fc37d908514720d0c67c4a398c72181c9108d411091125624a8451092a16c4846928f1471294e2d885b30b6a0dfc5298cc9051a243c4898e98999321dc439851294a7231c4658e98947316c42e385b70b3a3da437e8a53118e28d44b888cb147247d491684c3096a3322529c1b91ed24a54406884b0dfa0bfc2218a531aa70a346a98981230b18e43324a398b62171c0dc8f69252a202437e84c50b3a290c2218a390c72350691e8a3b867a28c224ac3430b6242346a08495230a16cc2da837f051a21dc43985130c321e9224ac5b10b8e423484281b90b6e16cc2da837f0dc61b6c2ce88c7147e28d44b888cb14861bfc90791f50a26202c1bd88310f4a17f433985ed2146064424a8489147535062d885c7211a42140dc85b70b6616d4133837f08b63da437e9295101a212c95182ff1a8218bc5744d4199f2354c6a052a383724a5440487d70dfa10cc4638a3f146a25c446585d90a26496c3d38a2f0ef217e49409072a51f16c42d9837f0b29294e4c38ad700c2294a2e3c5c7137942368468ae09ed33da45734b47968e08e45045085a10a2b3a944c6f9254d0dfe95181870b624a240c383d725460dfc0c385b121ea4a3a955c6070d4943d618e90f4a513085c94492a987ae25ea953c4a509ad49ee93d8a3ca54b1b6c93852a38db649c41bf5275a4ea276a950c97f050e28da939d27314854a7e0438260a53b2acc5558ab103724a548f98bc6a537058c3ecc7d9178d4486244819b087d29be0dc812325252946352885f90be05fa526c34d14c629bc26586f5060a0cf44f18a4d224229428e2d1c52469206e340881aa53308c410c8deaa3271be48c951e983e21a048f45281860a28ba1bfc37f07ae061a60dc4a50372306a890c0bd036244828e8ca3d0c5e28da5dbc23d044608bc78a437f830e0f4c5db837f12f518be0dc8bff0c0e1b3c61b437f976e061c94086e30db62acc4d881bb25324a5440590ad06fe2ae42c781e90c5618bc3638bf1155a122c04e8635821e060a1bfd299030e16c45598a79016207a41bf82f704990dfe2d78aab03764a5440487d70b3a0ef41bf81e9077e23d4478880d10961bf410b85bb0a2a174c3178aad0c0e2ffc33386350c6e47445aa5299956e41ae18f906a8f1b1e343304bb7a50207a45db5297a52a2bac8fe89fca52b1bf426f528595a22a9c2519284a52744bc26c5281830e16c49409291a51225ea947c973251328cc1438a78a50f04e417a5281830e4a041e985af0b620d0c943927924f649d493981b923fa2034404880f0fae166c944897d12ea46a45e3837b1306) (ReplayFast.packedGroup 6 0x202c3a690ad227605226b5c9db051227a23f9ca4305122a121dec3bd1ac606146b587ef87aa2aca20dc35b08361fbc3f947ffa47a1a0442b86a4892f132424b867f0ffe207a759c2cb049935ae09e84d508b5358e0c286db05e90ef61de8d63088e2aca6b1c3bd030a08b436d8563088e2bde51e828914fd0ef60c2822d0db60ef42b18af713dd2cce016908918552bde11686db030a0ef42b18aad03721bfc251810f21fa202c8568af720e60a8c8878a9a95ef08b436d8185060e0ef2478c5690b29158e1868d90877b16ec0f582f5860a3642147ca83051229020c2c18508a20a3c2268184851f08b46b586fb0db616ec8238d590646420437392630372137c40487ad051e3cb418690a303260bc457b82971ab20d0c19e8d63206a0bd2147c1b90df616ec8238d59225e1e9a13dc28b14ed061611685bb1ab2411c14789e515ee0ef4931827b09461b6c1919081021e1bfc87e880b215a0e6c0ae81af030a20343a6856311e2487c0a3833d01aa25e257bc9e9051625b2478c22d0b763564823828f13ca064c19286e705e21b6c15b86768ac71124147449582ba1d4a147c22d0b76411c6ac87db045a1b6c2dd90471ab20c8c840845b045a35ac13d8d5924c606e424a8f2d05fa18ec5ff828e892b08b46b5827b0b76411c6ac86e702720c3417883430546358c3038c370d020bd653b828b12f10a3e1a18d6284f729f4145897e845b0dfc24a822d05ea09ec22885b11b5616c436d85630b622b9c37e890f12263a640dc844315ae0a3c54a82fd166509ee24a82f506fe09ec5248af684f716c4116849505ea0dfc36d827b0ac616c45738acf15ae36ac09285b10dfa0a3c4788a94851f16c44878913051e3a6213dc5b1045a09ec2dac44b137909ee2d8822d159e125417a837f0b6616d4373827b1b570f54570427b95ce1bf413d8a95024623c617e8cf913f50bd62d8822d06fe125436d82f511e2158a599c4df0b8e2032227c44f15cd23c62d888f1089a2b82478c4510b62261c0db890f12263a6457386fd252a20342218ad711e22a5417e85c691e31f8455a42f591e20bd256fc6f50c0e1982478c5b1045a12543ed8ab48fe30bdc30fd0e915690a3e373828e85eb0dfc24a822d05ea16c4487891315bd1766251810f09b244b40a342f58b6e16c45618ae1130e02cc2ce8ae703761bf426f88090fae0efc40687a3121e244c74c86db0dce0bd42b1c9bd06462ad217acae7042e099c09e8dab08b610cc92d9229152a04e417a877886cb004c00f80a6845b08b422a8364877b071c4f24365845a0f54116849506ca1f6c8f84365845a2ccc759861f16661b9c24a837f0b6a16cc4008ab7155e0a3c5448a8f12f623c42db8aab0b3a35041a58639024a02cc0db86fb09960524613874b0c121e843eb87f110321c9c16e85d9077a0d6c2b1832b06de0d92147c307051d3ace2268aac966708b424a87db862e43a22e3c84b0b8e17f4910461f888e08b217ac5f905e91796371859d0316056c0af83bd13720dec1fc8488851f07fc14744698dc61b9c1fb861f0bf50d1e1b489030ef2239a116c22d068e2aca1ddc1ff060e092a170c03d023509ee0ff813905ea11a43bc422d892a0dfc13d822d08b216cc2da8a39217108b613d8347077608b2147c2a705dd08b6373837f0b6a16cc2d8849516661f6c06686ff098a085c13389b1156e0a3c5578d430f2218e454490430f2e165411692072512463c759422d82560d2c371859d0dce203440487f50f46206421b843907ba08b4170829701de17ec2f2918f8c3a2ae23edc6cb0fb52cce24a85b70dce2adc55589b11a862a2431d834b0dfe1314371859d12f62abc0dd80b323ea04ac907837b101a20243fa88190e4e10dc0ad846707ba176e2448ab087770d1c13d844b136109ee1a3827b0bb60eea57bc6cb11ee2b7e74c8a398db61b9c18f8a9087770eec2d985b506fe1b6c3738a89100228e417b8a918c3219da51cc37f0b6a16cc40081b9241e203455786190b8d200647987db91ee144a2edc44904f50eee24a837f0dce07fc18a82ef05e607640d1886684f70d1c55b87db0372483c406884b04f6487c1a38a8f092a085c2db82670b3a176c0dc920f101a212c3d187f510121bfc5479163098a2a241dd834b140e18ec69e82dd0286488451c84391032152c40080eb0bba1dec417879b0bca184a3edc34704f61f6c547cc59156d1f6e1a38ab70372483c406884b0b3a099c2db8495042e0d1c13d84330bb60eee55b8a8905fa0eea2edc0cd027a1bfc1478a8923de1e4480f8d3d20862bda1ddc1b90dfe131455b8aab151218ec80f834b0246483c5039163101a20240e6925b009600ac42587d7103217641dd80651a7a19842ed856310ea1cac2a585470ec909ee24a81ff06fe1b9c3ed91cd05de075c13d8867854e0a8c74c801f231d1f6e183849488d307641b485f90a250d1e1a3849508c30c949328371859a09321a3c4690b6e12543f086db06460d1c4dd8ac115262b8c90f87db0df618ec1a584cb0db60c8c4dd859d016606dc1a1833d13f22b94551868102ba20f21a3c4690b6e12543f086db0646085c133859d098a1bfc2308ad9137e2b1454b812503720d2c32084df101a20243fa87a3103210dc21c83dd06e20dbc4338989068e364417b8a4e90cf1314371859d016647d4393837b08ce))) (q (q (ReplayFast.packedGroup 6 0x27fa186c63b06961bf40dc84c523a218bc0a5881b153d0bd647388e322050b7637e81b905ee2a541a1831715d228fc4fd84a90296203489a41658db60bd403dc30d12f608b41868ab7136201ec559929102ca23e45444165845a26c455981b9030a2ad42d78aab252a202437e859d23ea0dec05984c506fe1b8c37390b914f223dc1a691030ff204740cd81390e4e2abc0a183dd08c6176a03dc30d12f608b41868ab30dfa06e417b84c52522085c0c2837f0b3a2ad42d78aab016647d494a880d10121d343d1884b0fae0efc2168a51069a23cc47b8a89108e440c091863b203e171c16e8d3d0fe605243938819249203ac03d832b08ce1e640b24a5183724a5440686fd11be236c53a9103140e171c92d48478f4623cc47b8a892206048c2e382dd155e0a5c23447f3955a23d4544442d845a0c1c948430d861a262457181bb13fa0cf41a18aa715d645e494b430d830a08b41bf86db0b3a1b9c1868ae1130a29fc483890b137649ec2d781b7069a440c56084cb062e428c0c989f9067a0d0c5518ae502ba1bd434087f91526048c31d8c32861b1b6c37e830d214606bc216896713360cf41a189af18d22702216c30d0db6428c0d786fd098a061411686e7085a261c4ba896d0b5e0d3419e834312fa25e44c580bd02ba1a04254913510da202409191d512ed10b618686db2146064c0d7818506fe1fcc17e842d13d60cf41a18a871b022a62216c6fd085a1b9c85c82f114a20cf415391031162360447747f3830a1bf436d90a3035e10b40c9837f0dce1fcc42388b1115a440c47c87f913d5211e0c286fd0db6428c0d7842d03261314116837f108e294419e834315522a1454c834902ba02c409190cd2529294637390b905e20d0c15389232205211e0c286fd0db6428c0d7842d03260dfc254913510121eb4423833d14a223e637e88f894a345e454348478dce42e41788297206a0cf447782a722051fce0c286fd0db6428c0d7842d032608b41bf86e724ea0fdc2f287f30ff2440a216cda713f50c36216822d061a0c5c93a81b905ee1bf4262822d208e16bc182833d0fe625d44bb897912fa211c1a6812302ba02f43a047f3845a0cf43f9834324e5211e4b8814b12ed1fce37e81b9095244d440687f3050e052c53a47f3a2f228c22f2c8df050e232a1fbcb4f11b50c3637e84c5030a08b41bf89bd12ce26ac446888f13360ef42d781bb0162440c18689b3108e0fdc2f288090fbb129c89a45e5869a1b9c3eb85e50e4e047421f442d8db61fcc85181af085a26fc56887dd15c510b636d87f3214606bc61b89bb159a27e4087833d06862a8c572815d0d021bd421684af14a130de3f986fd186e259c4da899b21fa0cf41a189af22f2270261bd07d13e62fc419e89ff13da181c61b507d8dfa1b6c8518193035e1b9c83e84a3021e43f48848f2d101a202c0c4815d05fa1d348568147030603544bb897905460bc283ec97f067a0d0c54f919d15a51fce18b87f299f32a6456988f5824633e23f9c2f7045a49dc93a927b0dfa06d41de8745094643f4087814d19f2202c0c48123215a05f406a830512ed1d169508a7c877b49e44d141858fe606120fbc215049506161de818503ee114c4d84185877a07dc4d88459077a27bc1de822d156e1d140fb8aad11ea061257bc10702f923d655984a30b7607ac4d8831d0d321bfc0de834120fa2a6c0d1815d02b2041c88447a788962aba3a2c3bd156607dc4d88459077a2ab455c8ab713de08b40c283bd03ee16ec0f589b10f4e181c25086ff098a06f437786e30dda1b6c2ce86e721fa20243d688f515120d2c31d87ff10322a6c33f824b1562437410a816f0e8923d609888f48f4f12842dd81eb05ee0c4c544863b15be213c4089206877b08b40c281f70db6364418b83190f9507de0fb8455077a11440fb43bd877a27bc5598aad0f4e0bdc57b81f721031b6c3738d6b8c4619da57bc22d077a2acc4f78aad0dfe43f440590ad10121f5c251810f030a2bdc1cd818302b6057c04880e3018a29e45588d6b15552bde11683bd156627bc556810f0dfe43f440590ad10121f5c25186e3032229e41cd815f156235ac55583c115ed35ae37191a906f62bde260848691eb420417847a78dfe0ef40fb8cf9024a19ee2248aae877b07dc36d8185051f0c6c6c8426f95262a343178a9883ef06141de828f156e2a3c54487ef13de08b40fb8ab906822a6c0ae81b902460d2c37d84a70f4e21b41378a7883ef06e4262863b02460d2c37d822d0b3a4a548b187a7101a20240e687a3109648f440c82dd14f2198433d867d01d607dc30288f50f3d0a3e14787f387aa0612147c6db030a364411687f3062e0a3a3f9c6db030a364417b83bd045a167437d8343062e0cf457b8d6b0fe613140dc84a9226a2034404913b029618ec8c7d23d146144ee53a8289145d358e2b48592986f1a0461b44c38946043c79643bd877a11346b189ef156e0ef42618ab297cf150412544c383622f9c55c862d098a1bec2ce834115360d242218aaf0c72130c24584b5226a20248d38ab0898716ec1bf84c2a17307540ec82ee97cf08b42dd81eb060e13140d886fb030a1b8c2ce86e7095244d440487ad210241cc1788aaf0336064c0d18639247a2a6c071833b0ae62f9a840c297054640d454d4663a1fe198a261c8f109853cb60d89135101a) (ReplayFast.packedGroup 6 0x172e8a485ca96072c1c25c4a138ad2325c2ca48f58db61b9c18f8d6a90bf1bfc8a647ff9606284c47a8b1487cb0f9426c430d82b21ffc18646a7890e100a155c68102ba217c35340fb81f60aaa6bec7d72351354e2b883c1072534f625a86c699f30574664c1bb199129ce30384a1222d218e7428a7310c60ebc1d58ffc999302748d94c6980a607f262cc09d0e7530de37a9076984f162491a4b4f849a0b8c12341f7826207da59dc1bb25291a8e41886a2940f1bf48c88a068fe71bbc37687f3224a085239dc73b226908b637e822c8207040c20044b389661b1a4cbc26924b5263e4cb896905fa263a597c6f9165d060e3ac8182964b0a9c2fd4b1d887a44aa583c6e30dce448213bc0bd04ed2c1637a8b2495970e741d58e96952312a48e240ff8a56164207dc6ef0dda03ec07f4a7b9f6a3faa529c0f9023529462c49030949b0e8477749e58b1244f24eec6fd1641246e29c8bc2922f00b484541dd805a42240ee47f380ae1fca485c1b50372267209ac1370269238e37f8f2c908f13d4423488da096273a424cb2716462c7450a8b050dfe06d44ee484789ee16e240dc63b160d07de097815103ed1fce37786e30dda1b6c3f948018ae20e5a0fbcbe703ed1ffe37786ed00ff020403f81ac8ff3022c0d647f3a1ba085216cd03f05b200923d3c2cd0d8d1e360da91108eb70acc19d47458c721ffa36ac12b0929179601e80a70bb7006c08d43f985fa0fe22e3c4a32525125e2628d7d0cb11256248815f10d911a61b4913912b9119e25491511405118e18b8d9088c316c447843f98dea06c4087860708590cbe0da815d241e413c19743bf807e416a1bfc61d0bf508b694a86391675061617e8a5280f70dfc116807b030a0efc1fc8a39030a16b42d5837f10010fe62d685ab064a27940c986e724ca0adc1788a391806144c81c824a877f06141eb83be87ef293c8fc9222877f06141df807b0db61b9c548807b045a0c6c948418587ee061455a807b0db60a3a1fbc18500f608b48238461156909be098831322ea056415c824c80f701ec229826e861b045c05342a98d7e1662137c26f08ae01ea137c30d156e0c34559807b04de0c34556822d06fe0aa216cc11502b10aa61fb89ef0dce23cc2d685ab11ee144c1ec8a8914f216bc55580bd069a1bf425182a915720d0454d815d10da04ac3d342a98c761bf42ce84c514f20d3487e8809103242cc40687f509461b8c30387ff0cfe2a6c55882a902de0cec1278261011e09dc24482d907ba0fe421b8aae87ef1b9c47985ad0b5623dc28983d915121bf44f790fd101a171c3d343d98612354a1dec1bb09bd0c36952807a84df01ec0c286db24e22ad203dc26f136201ec1378185137a0f64137807b21d208b418b83bc84df01ec226826f156e01ec0c2826f15ce43a417b8ad1045a2a0c2d78ac5017a132c1a689fd0362043c182833d152e118c55342dd816229ea137c07b089a09bc116837f0dc61b9c1fb85af05ba0c3417b8c59217229e447b89ef1556440c1a680bd0362132c30e82a70ff241cc2fd811d155e0f741a0835b153612543fd430d80f609bc1fb82dd07b20fdc2d7822d155a27bc087830d036229e45558a89069a02f4265812302921d2c3ad8726861b08b4948830711e62ab41bf81b1021e1b8c37388f7220618743fc82a7023a04e42fd8149155e0f74186441b95760df456542dd84de0fdc2d7822d06fe1b8c2ce86e705ba0bdc62c8a7911e623dc4f78aad15720d34881810f095e181c37a87f9054e066c09c8aaf0c72125c20d8ab107ba0d14244872506750b7613789ef08d209bc1fb82dd15722ab4087846685bb1b9c47981b106fe2ae455686f5021e181c61388f7155e0b74881446984de27bc116826f00f60fdc1ec846888cf1bd40d8846688d306c4948830715721bd4556810f08cf181c2168a8887ef061455a43bf86fe16ac2d68cc9045a17941fb426f84de113403d426f868601ec1df85ad21d20bdc1168317060a0b0c16082bf041e0f641374463824646ba137d2750e8a49cc0d8810f0dea181c1378a2f085b048c31d878c87ef16b42d5822d06fe33241fb9102877f0d0c0c2807b21d22b3c18b8a3f13f6043c574860705860b0415f927c8657064c6cb430da0fe0d6a16ec1390ff105961eb8ab48297110c4fa407b830a052c55a83d700f5052e1a1814b137e26ec37e84c506fe223c0c289bd111a440c11689ab0db601ec6c882f70b3a27040b289ad0c760b7418b833d055a11a44d189af23d226da16ec9bf137626d45ff81b51335052e0a582dd05eb0d0c57542dd8296059454b812315c613141bf891b030a2b9c48b9103045a2a0c36d807b1b220bdc2ce86f905ba2b4418b833d055a11a45208aa723d22b6216ec6f90da9052e03d8185045a0dfc0a58ae102ca0d0c54985af1582132c4858907220629fc36d8d9105ee167457286f505ba0c5c19e82ad08d2293455191e915a90b7637a8a930c7616745668adf109248f48a3426f9d6a0864760414b8db601ec6c882f7030a08b42ce84c503721bf40b282dd0b5e0d0c18b833d055a09bc0a58a9913fe2a145638a4315520d2c09180bd24fd052e37e81b9098a08b41bf859d05ea052c2529134829718ec40688090296463a17ac5af13d629d45458a8705ea12a41a680bd02ba11a490f886c84df1bf4137830d19f2)) (q (ReplayFast.packedGroup 6 0x3ec3618062854f148428d8f4a84cb147429185292019018e0fb838101f6188c30e8ebb216e033437786e30dce26841a182b7059e0d9450992151d32037c070826505de1ffc42d813d089643ac3b384851aa63b247fe8ec1005617e4031872d0ed62f7469b42658a82084207dcebb0dc61b6c36380fb085617940de830c81f70e040fb90b71d761b6c37186c706ca284c90a82a706861edc06686ef0dda03ec32b845108aa116422484b901be03846e58dcd1dfa04ec0d6847120e2009c132837f9bf2378c6ea85391c3509966e585f9192e296448b8fb51d59087e7d984191da103ee1c081f7216e3aec36d86e30d8e0d945099215054e0d0c1a080df01c20f5410f826506fe112c2298eeb21d60ffc25c80fb0912141c63d437f819a0e040fb90b71d761ffc1ea80e101be0f2c50986e710b6219c8ca8efd096a2bfa10fc0cd070207dc85b8ebb0db61b8c3638365142648541538dcb1b9a0f5407080df0dde1bb4156837f027a114c0a884b9035a11d42389071004e0f646f98de31baa371c58e80eb043e491a1eccdcb1d721cbc792839f1e3d0dfe1ea80e1079607dc1c090b71d761b6c37186c706ca284c90a82a706861b9c1948b211dfa12d420e837f15fd0a9e0fb86e30dce150410882130b6616dc74c90a7054e0f642fd841d1e3a0b4c18583d50ccd3aee1c088f09d733c6c27b8f549bcf087c6f34e258a76386e10f92689c2700bc85844218842294a6e6cdff1e4613dc7ac4dcba126149c2948f9297fb08ac5fe4d739ae610642078fe29ae73f5c2088fce963b2c746e58dcd081a374258ecb1d0832103c7124b1d9c3610447094855881e3d12397c4f71d7a1cbc75d8ebf073e3ae2397c4f70e5e0db487b87c3000e1ccc031472f9eca21547b344f7843a2c721c0c6e70db618ac7ba872f057e19dc15982cb007e0d0c27b851509ea07dc34c80cd079603841ea9215014e16e47968fc521be04e477e8405070235cc6ff8e031bea3cc632e8ab69ae700bc1b687bf105e35cc7988ecf1da6197430a4f31805e0db43e18733028a3cc26b9cf851ae63dc21c0cf8f1bee3e1c7c990491ef60e047b94f758e5e449a798c063000e43da78ec03d084a294a3d3c7a71e1f325c6ff8f311ba9325e64b910b1e1d325e11b821d1eb11e9e3d38dff1baa37dc5a68df88f4f245c7878f2317fa3c6a397c1f70c5643b464b83d501c2030c27d851509ea1a6406686ef0dda48543db87a7209e101480f8421212e335c16082b504260b543978a09133e23d66ff82351ba91cbe47a872f1baa37dc7018df91bea19745a6472fa09a3dd478e804d0e5d3dd60f089170ed2001c02687971f360de47ba501f89ee16dc85390ed0d8a101431584f90a2a1b8c2188403090e41c4013901f1d8e37548738df69d8f3b1c82dcf1d20ea3c6a827d21509ee07dc27a8efd0426335c1a085329dfb3bac77e845a8f4f48540fb90ed192e0f5407084f70b6e429c061851509ea033437786ed0866112c22484430bca1e9c1a0853319ae084c09c81ad20e2009c827901f9ffa407c11b8ec0a09f3ff4825cec71e46252c78e4ec783c2245c3b8804d0f823e1c7638f95082a0db280fcf211e360e7478f4ffd9bfa37dc1ce8dfa9f6b3ed48794ec99d923b341ce8ec49f6b104420c8f8a9e6308dc10f8de28e5f019452f872f1e723cc44178f978bba184a7abcf311d5e104479c47ff9f063d4c6fa8f19043a1ffa796c1f70dce13d427b8847224e0d0415f82b30a660bc48724efd86164202775c30d061204c48824ec19f3e3e3c1ce8fa897cf18ac30e910286ff0ab415f837f0a623a62590c329055a4a1a186c155029e0c3258ec04b122d1ffe0258523122d0e0601583808fe700e420c90b08bf301340258f56820717e408143ef806e372a137c52303c1099636182d283ef0f5c13287ff03ee030c8bb834107de122c36d84570122118c13741f783ee0992137cb2113dd07de18e8be7037a1b9c12581f704de0c3464787f291eb37fc7c78f971e4601342948a5e906b07a489347a78972116c37786ed01c2429c58e88348ccf116c333883487df26843d3824c84cb23d403d86db08c61ffc1f783d5049a09943d3c6e30db61e9a742ca8f13610996245826487df1ffc4d084e10ffe2684245807b0db6118c132c59d07de12d41328ab293431b8c36d89a09b4f1bfc6524b2195662a6c583c1b523152c0e8f991a895f7074c0f38024909b0bf457d442d85fa10b2132c34113622fc45568ab704ca2a6a1f7c341111a2acc55b8ab50df644d4404880f0ffa20dc5f88a9b15621a141f785cd074e213257fcab714f24a744d8488d921622321fec0fd07f9284e008801d014d1fee77e840d1dd51ed63da87fa8737057c248839a86ff1b8c373837e8fff15a450985b1160e1ffa40dc63910352126735865d1cdd20d6581845a8fff284c1ea85690b621b6c231857d0b3a16540c381e920d618ac92a824d048e0bdc0f787ff1642122c160843107ba110c424922513621bec2e688350fea1e8c1ad922915fd2c862ce8b2116462c9c485885e9643489437d85cd106a20ec3d1881109ae273c9148b008fff16743ff8b2713a62c8c58b8a15094e043c47147ff93621ffc37d85cd106a20ec3d188112452281458081b525291ffe4ee87ff1641284e2e98a129b2f0afc1254d81a0de3b2a583d0f50b29) (q (ReplayFast.packedGroup 6 0x309e37b8c268ff3146c52f45cb8b9644ca12ec25d010e1fe2620c28b0b4a304e37f8ca507790f666b983d897af2d842744bbd81de3c3a5c7c5210a36149481944758a3611d25b0c50909f61642142c1d705092cae32482f08ddb440c2eb44e989c2218a1a8ccaf0dda33b4002835106a60d541a78a79151213a416b825f04ba333c2838b608ddb0d443768d31165643549258bbd074e3462595c6ed195e324427482c11a620afc62090c503e51bb61aa8caf223e13a41a78a7889d300141348c90839b14ec16b82290aa6208c821879703fa001c14f4053839a34a45c78c5d0c1a00e402883030a360d7c1b687bb0f7e20bc0298c811b7a366466f89c51a0609042748d671a26322c64e8a271b2913a65c78c5d07420e7c5eb90ed1b29014e69486ed0356133c26981ef00a601b41ca8d6707420e7c03e8bd71b2a304c64e41cd971e31743068d29080a2cac2078c8d1b31014e6948b8f18ba183401c84e906be073438a80531a9932366468d7a983f03546c74b8f9a52307c2dd8b8f0a5201447d98303234630aa60fcb8f1f6a14a401d84cd09a60f6c0668cc1045e422a595c419081a2cac60f4fb5809a3532274c0ed01d613a27d9c0510462330266fc5df0bba13a666f89d71af511ae07684110bba0fc20fdc07108d613a427381fb04a911ae0f0846b0ed213b43c0825488d711ac0f04f758e1e175a7b5c4a9211d1d76058875c9ecf064c851416d836a454a0b4c16d02d13d168eb92328d270d9c2958f4482d305a4012416f82de45fa347c68f0d26144a7b2c02f1e5b149479640118022008408d45db801a176a668c2b519a13d865e18cb09e8b15b428945678996131c03e8567071907d621281f49e5b10341b6913f1e57131c26485dd07d53c7e11c806898e3132c2648c709e3b44fc78ac4c7099203b41f64f11809a0dd20b0c773185501e63c0807904ae058438a4f0f8bce0a7a14cc529053110e690791c308711f7e05e87de9dfb0d4c32486f093b306dc03089d896f3023c5bc46478c8e19da719ce3304293bae19c92029dbb149c9204ec982ba476c8cc4ec79e0a3bbc1ce8ef8818f0054063821320c13b0639283cf072d3afe7d58f9d074e39a22f8c5f50be21bc275ed05516a917ae5c28725079f031c82b4291879e0a422f4c5eb0bd21bc275dc0bd22813ae62d381f10a793ac632286430a253a1e384911d0c86185c33b4e1b8b461732706c70b1b210ef637f83bc9bf31c04363465f8df60ef4406880f109620dc32f86d30b9d01ae0f882de80d301ac00080689be72974523828b12e50a160ea82848fbf169c8d487df04e937be09881589bcf17b41fd485590aa403a6eec8671f1a3eb420c8ecc9baf10547c549c389ea270a6e9cf8d1f4a103c7664dcd8aea0e4a6e5c56b0b25371e37186d70bad1f7e3ef878e9b7b01bc0284d8f809a171428b823d1b1d2ca637f86f9165136c620c8c3c9b4f3e3c73583a11f3d360614590a0846b15cc11a42a78a520a9a582c6fd1609277637d89dc997f0bf49174c2f8a4630ba65bc653232931ee2b88c7a8f3f07443cf4c0f8dea303a08fc123023d325e6d3920e854b0a947c14b218b6e0d9c590880097bb185471a4bb78ae20e4a590c01d1d312bfe24d84a7166d11ee046847b02e1284e2088e8690ab40ac2078f0a908b211442a8eb4908b103420c8eb08c2b149401c8419108a18524d0cfb51b0243ca4cfc52d0151219e4338ed308263b12433c417082a3e4a031c3d700c5211e2a68a7a8fff030c07147a78a82083a1f2c6ff07c9187630e8f0e870f1bfc65f9134846b150465b41f79bea3e041158f5283db013448b41879b7a08a46d8406383da0acc16581f7030e08d41a180630dce0cac840910505e201ec42d82a59cbe0eb47bd4187846a061c15282cb05660d0c03181f70dce0cac840910505e201ec42d8f82846b0afc0f6c3cb00c60a9411a807b070e07b46d983ad1bed07b664b854103da32b411b8f8f073e3e7a32dc1230b8f06d408785c6846b07dc0bd823504f201ec7878a32846b099c031807b046a1d9c32d8db3218a37ba3b3ce4b075a3c6a32dc2371cd643147b542a5870e061c152438783ee0dfe1a18a32854b0a9403d8e01046e3c9211ac17b03ee28ca0c3c0cd07960f544788515030e211c2968267046a195c840845908921144185838706fd18ae88d8b8486ff1e9c6e680010bf20dfa1c3c52d0c5613e428a84f500c607dc06686e30426323c0058015002e2e1486c811b091236bc25c8ffd1d923ed43b3423587960f54478884702f614b40c3862b00c607dc066865b037a0e1c11a87ff146508d670182351ba91ffe4cf8a08870f0b04478852d030e14546d787ff080a1d9c6d98dd51bee37fc1c3836c8ecf1b143b38ec68fff23c42968daf030e18ac22d84330ffe36cc7018dd51bee37fc6e3841917f60e1e3e18773070d1ffe478852d030e1454362904b0ecf1d9c11b8e6b1f1e0eac7d447679c963c6c1d58f208e5f09a45fe4667a07e441230ecbb7253242ea031c07b00c511d62928f4c87b33b5c772840d1db90e0617d8a8880c70f5c031430d81da103c87b42359bf237dc6ff8df50cba08d45a6421b8a4e3eca07dc0fb043637746e982291bad086e1868235043637aa186cde71c1903ee07d823f044e08cc78a40fb81f63c441158f2a81f708dc10e8f6080c7) (ReplayFast.packedGroup 6 0x22cc2be815d20ee21bc05a8885129e258444084ad0dea181c7a2488582ba1bf40da8cc915222212459c0b520ee130482447198e32019a44fc36706d23fe480c840f1de922561ef926e910f0edc1ed48779d123a742068ea490df142427d850d0a0642323eec07b1ee912061b383690982120239dd1f5074e295232cd0550f29158e0318d3089d31c1c191449586ce4132248c6fd0cb1123e3f1883f1f2d11a689684da816b41dc05a443f8e0e36421f3c3690c72221a1e8c0c3195d02d622980b48713226c092894286cb0d9c5eb435d816602c449540b5816a0d1c28684fb0a12140c834434789f614241b3859901730d9427440b586ce0da426a8389016a22c405c816f097a10c4083835d07ce23da05cc0b9016a22c404f84a90df206d489a880b106220243eb873b11de237c1a38467246a309c43b83a712260f448d488fa87cf12a437c81b5226a202c856910f12790d7625486f9036a44d440590ad07350d1e0da9135102a131446f834d016221b464e8125068d02e605a88b1071212a437c81b5226a202c85684d506ce0da405c887120de027444a816f113e12f40af8af7086102e605c83cb113502e625486f9036a44d44058831215a20243fe87d70f5a0d9c1b4907f113e05bc44a9157233248d4613824f074e228c8d49159112102d6462836706d202d40af815d12ba05bc4a040b5914a06e44b186fd016a122c89a8809114a11a40dc84c50172027c49740b9869a1c9c05880bd211102d6452846912c61bf40dc886f071213141ae83690862041c46287dd101a202c3a687f5215a158c247817d087e05240a382ff05fa00a404f8939125e1de41a68959092a0d6c05a80b101720f9c8dc446986d204940918490887f158c1b3836912ba11a48f384811282066c0ce86e10cf21b8c1a4843f078a027c4ac8949186624ba2b1c15b02be479c4ae448f894e23121c4c48f12c622942fe88c508521bf40dc84c506d2027c47b892f069a22cc427838905fe0bf446c89390ef2256409287dd101222e424a80ab016202f44428949207a158a45cc34d12ba240c8f3856302b6221405887268fbb1bf40dc87dc9167204484c43898dfa0da43308389110f18ec248448f813e10a426a836706d2221c240848f11ee17f484748878bfa135433c888723ce123c84548878dc619e437086f9098a0d9c1b4815b0336067421f83c5212612a444388c3116622ec45c81b9069a30ce09286391865424e33c85fd211530ce2d38c32a11f0d9c1b4908b0cf21a0433f8481127b0cf449e46a38d46202a845cf6b222e06e44435089910a0f2c4a450819ef63df41cf8f82a09b03141e2492b928e41344954209813a082283fc37d213d249604f892483430684378507d8a52461a815c64905dd0fce26484c707e507ee01981fa9c931be42334c6980c6457a481c36706d21b5c383848112b9239e29f8c68892324e43bc8958891f123c24888c4813f027c0bd88f6813f027c458449d85ca084a04fc8f7093a41dc43b81b3209a143427d85090a060da447d8923099602cc04f87e111ce0d2c3ed906923fa202440a873b193a1c9c447811d02560c8c48186d9087d1cee1b3836902be0574482851182de23ba04fc877003e004c04f848b013a232c88a904d11f602cc49181b30a1a13ec284850320fa0a3448983d320d21be439d8061044608bc4478e492056144283ed04d11f602cc49181b30a1a13ec2848503241a41a41e989130b461cfa83bc34311ed41d637e84d6a0e31e8c914449d91ee007c00980a1093912464b0849112b9276637d854d13b12e8e1b38369174522fe3408fb2917b168c42f449d86ce218c27d850906861662247c48f093a12a44ad448f917e123c45e506f813a455a70dc0b307420eb48b590ab1c350f8e09483e3086d41460dd80db209f166c40783bc81bb027406e504d8b6e0d9c06583c4a09712ac249895ca0930d9c4314833819620ca595c2a3165540fe188864905e2064c85246ed89ea140437645f58bea0fea819c58907c9394e0dc8c370eae32fa656ccad1ca540ae0df870f061e428a80fc00f001a05c27fec6f108f23eea357c6b90d5e1bc27f1c1c321493f1637e8cc89f7717c42004fb98d6231927dac1b50922441a6cdcd9b075a2f6250dc48d094e127c50d4fb3895206d489e4f0f8ad215ac3784d999b3207aa702c12305fa488a6cccd2b1b2b01ec6984d67934e0a344b44af19d32144c2b790568bf71b5c2fd46218ad215bc8af42a79dd60d64378426584ca0a9c79b85171e69185e30b86210a2526562b78d6690b321645788287132935ee06280bf072d35ce59880a69acf33ec12f80870505046629481189a9b1afc07f4d3181860a0a694c28d19a914ce2b785329a331c0c89141cd8bbe0732689c07b0bad33063299286820711b40814793837e37ba3c1c3ad1ee63eec1d68fb9183e3812211c42319810a4e3c187930525307e0148c1e88e715d4239839896f32de48a183949a0700541ca4ced81120f0c1ca4cdf88e63732667c717148933062f6846d080132be0ff8282994b08dc8d24a0384d23422325c4d10c951cfe37b873e8c7f14ac2ca463d8f5a12a4340815d233248f491a8ed5140618f431f898c993b0d2c091875296b700145ad8223186932461cf9050991b14b412646d58dfa1b52640c2270456199262ec1c31455)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xea41d58be091431904937489f8c4a18642894659a49208fc32c489d8a5200ec2068bcc91370ebc7c8489383760362104c4a7041121ce40883bc8f4322b443988930f4200446c0891e91270d0c4794555824604942aa47a191e61e8419e88ea8f43224c43987a1120e467445647a18f4223ca44ac607021e37423ecc7d90931224e1e9890e91231bfc8b2473d813a1cf22bcc08f0af20982447c1bb14e5222e90a80e2911306ec89b40018002001c088429385262d0a2c1c58306ed221607683f084ef169c13b477d8dce1b6c33b4557894a40ca2aac77d11cd139e2ab84e70aa9004e0098af08c2f004c30b46ed80261bb2347c0130d1d05a600981689107004c743488180263ac243fc01317cd21f60098afa826b004c09a42d980260b6243dc0131d3121e6009911c90e3004c881486b802621aa437c0132185216600990a8804b004c01245138026144a1e7c72516f22edc1e747a18686247a3cfc1d903aa0c2c815479381d6177c3cf41a1833e06823bbc1b51c91061637e81848933126483f47578d1634f214cc03b0531178e0dc85e28e9f0c2c595474b8eee2d6a23ac52908e91b2618787928d57004c133801122311aa61a5909a8d0b06d488345d98362176233fc6f91835199e0dc8c0e823f074408f463180763a8a2f1c49f09b1151611b8b328a23129457c450f895a2bfa286c1b1186d027e37f809e8a13126c94d4503a4a630aa129c33104a60cca16dc6ff213a0ef2142c6f909bd094e12982da8023236c0ea81d719ae0042010c1d303aa091a008c8db004200441ed81d503ae418a010c0cb0b6e0a12008c4fd11b607540eb923b0dc609f40ce850f16421384287802103a60754243844d08ae111c20080110c3a091c46a88cf11a62224453810f0bc513ee35586c90d51130e0098666897f00e429290c6892f19a433786f0892b02148b944918ba617542f444838a52146c79143f78c8a15121c4c1b50366264a1b4c1b5094e31621b2c8591be50d7624484830d16130205cce651f120eb47d040199ace2742009c01308aa143427d85090a0641a400984511202004c22c888f00321bfc05c84c311610d1e292836c851f01343fc409f837630e2035c70922450066009806b09220064281809f11ee0854192824a80d70d7424a8497092202e40358365013e23dc1a3828f10f60da443f887910e204ac0f883f6868f0d1c440828f80261c24147406b892201ac49b435d892a125c00c84910a06084c05c851107120d7425f90da87131444035c01308b211541b28495092e02e44ab895f114619040959223013e1d2c49687a100d50d76009845908aa11441b280b907920e241ae8955114204ac0db91b4871302e40dd809f0c62249c1c4889b016246349114631813e06ec84a87350b3642cc4078eb909b2127c49445118026116422a8365092a125c24880b9126e14444998935112604940dd92230e9e0f242cd9095126114461438924897f004c18d88f6892b004c22c8494892f004c22c84910172004c1b2845108aa125424b83d7114625444af8b090372127c949810f1181125e24884bf092e228c0308882892f004c22a845106ca0f2424b44bf9126018443d44978172027c24b806110fe220443e88790372127c0f884d90eae293a24bc89b10e2227445088910376127c1438eb922b6136224ac01308aa114424880b91116233446888d7024606e424f9293021e22a2248c0130616004c47b870b013e12448898f670169124600988f7207e23dc009870b0c9219dc15d824c88cf190444a436988b2004a1b3c7090ced0d96224801283071c046b540b985ee004c05c824b049a027c81c88f702c70acc81f40b99196085c88a809f2226187205ac64905e5004e0c180b501720d9405c8163030602d428684fb002618c42608490802702e40b18183002602d41b3836908ce1244477816f097112461b383691ff24064206902088cf058c0c186c3059e227a0b1c16301730f4c05c4163830602d40b183658916119c5d1836482c7058c009836906ce14420b1c0b9079202d42488495128a12e443786fd030602d428684fb092e18c44a486070cfe058c805449780260d0449d449586fa2412248c95b06fa251a05cc0b912250d961b284ab118912067e68e7a885b3eac6488f9c8173004c21680b888cf127c249895a885b0d0447740b9817221bc0c180b50a1a13ec1b383690c622d84216816f209612dc491860714a110b628684fb016a18c443786fb0306004c1b3893f128212943038589204e40448188163096e19e424043e7a00e3a2c1d28ffa817313ec28483670b2a02e20c1c0b51201058e252839f0d464a22011cc891d363ffc1d38e8e803f06dc21640139162004c3409077016a007c25f83650a1a13ec318886f00460d1c009886f0dea057405a894f036a2a44233857d012222ca011c6f506ce0da430390212052402c35283a1081e060c42e4013a0ee02d400f84bf06ca0d2443783e712ba1a1400989610dfa124424b88090b3a1ff40b18949092a2212009c0b512a62574011801306d2115c08d88a5021e178c223895886cb12c42568952868f41dc1a3401f917241dc45d801f002602841e983649187181c3a2c4c90e8922ee1ea88b9a0ee02d400f801306ce13042408679110a22e40538862917313ec28483d70b21221600f80130142) (ReplayFast.packedGroup 6 0x14483e87710e62014c0a0813d168a357a0a0c6dd0dd206aa029c06f00e608cc08c84cf099a05040298175096e1a6405d82f70dba1ba40768419034e04f40d5c67721c1069e83e87710e6200b40a08053168a351c6748c0c80a3133c266814100a605d425b8699017601bc0398233005a34ec0d5852703c21dbc417860f0cba01420bac0bb00de01cc119814100a610142158119180e34ec0a2806f00e647dc401805081db177444e40bb8282014c217814100a601bc0398233099a133c05d8119080a33fa05dc07300de301c0a282f280e701440ba8b5f00de18345f68145061901be0ba8073188a02ec0ba8073175a2d7c03780ed0cae19cc3af8c6f1162106470940ed82ea01cc5af806f00a2153c5f6830d027a1c6a039c38b04920e2c016806f0282014c039805107720c0c11b815507e2356a039c38b005a072c05d81750282014c26784d3034e32145e08d1d06c601cc268841d1a4603b402888030a05134605d817511ae069e0a08053099a133c467840508522f0469a8d3b217a44c40d581a70edd0e2e5bb80bb16a60e841d68b8319162e6a05dc0bb0333050402988cf083a2e242148ba10bba2ddc0ba8b5f113a050402984cd099e275205dc17500de02ec02888030606133426885c10c1a23041dc871b0396147411b8c2b03321da43b887730fc60e2c22d83f18cae49a21c5c3630282014c2028429083a34ec69181ab01da0fc43b1838b0e451c6e0a08053099a133c622851b0e361014214886118de1efc45881a68e37050402984cd09a2133c22d84b70cae19cc34c861518dd18360a08ce700a51706028880300de05d409e815511820ee4186823724ce30aa186c14100a6311428d830d18ae34944eb8c6f11aa30ea2a7c1411942014a05dc0bb02ea2e0c68e8c51049301440ccc529100608dc48b80cd0a5213342698303046e30ac3b587c70e3505de0af8fb480df06645b88175187e33c40838051046e01bc08c840502ed06660ba8c3f16e2050402984cd09a23004215819908b604f467882491a220bce0288dbd119630aa124c14100a633a467e840d023208dc02841998cae00b40288303046e49a20bac175119e050420e805282eb0afc0ba8cfd0282014c26784cd03320afc0ba8d11119e10142ee8cf10a4a10ac46083470f7e069e417880482eb233412488cf034e05d42e0840503320144306823f10f226a4399865d0f86218469d4249834e051430641a783322e840288b7d0cba06645d088cf080a0504029841d11822e242ee88d282eb233c20281990282014c028860d02ea197420e824882eb18340cc86e9057e1b7433b8051042e17044678405034e0bcc0a2802b0a9e0acc1788ceb138e03ac16b811102ea1d0c39682ae8a9f0afc30682f3028a00ac02882170a32435c8dd817485e70144181819903d2085c467840517421464179817506c22d9c3f58b6b03a2177c4e2854f107e16ec2e287651a162e6a3f5c05103322e8428c8303042e233c202829711a217744e2882510810bce0cc86e9057e1b7433b87eb0b82069c0f782f31d0923662ef82d717d2414c4e247eb857e1faa124cba11a76362c0768248919f05046798052919b0afc0cc86e90dba19da0ccc14100a610a40a08053099a133c67f406f8332069c0ac806f060605040298d25099a134401c851b119a23645b88b890452103c467845a91b300e40cc81a702b20c0c26684d1100608ac22d865721a620a439887c100ce21840a2840f19f9235e0a08c7500a523562928b7e91a72ddc8588ba091a313442678b6b18a62e22465d087119522e629588b8919f195c8e3836c919b05042148052919700b4025821d00cd2316117811890f308fc0158067055e21e2460c8c1007200bc5ac48c1980e00ac5bb48bb85ae2ef245cc56f0d82164a459c0331db922c62ee85df18ae275c61d48a788a2114c19448a580921c62451c80f0b36224a43cc04b02e91fae36e819921451cbe28384f90b29117e360859682831fac0a084cd09a60144397839d114e0f6c0668b771966345c026845f192a15bc2ca852d194a311222fc051047a0d8c26884cf039e01f422f8c450c1a14b4015859500ca141c395871501ca03b42018d228fd7322c451472f80a2050426684d3114a34746b883ab0a362f2c1ed80cd170632e411e872f193215bc8df82670b2a2ff429581751aee01342098a5e8e5f014411e851b0e5e117c0ba806f18a201346bb860d082e297a0a0c7eb09a6133c0a083931a3a1fac26984cf02820e4c1d588a91795200e025804d02e9117e0168803194a1da422f81748fd721e41eb87ea90f30e741d18d348fd70e940528ce2828313fc2858507114e21e42b681410fd622a61eb80a48fd713342678bcb0ebe05e43b0ca2513f1050645383a50282338a22fd043140505061ce8363114e01442b7850709a2133c64a8cb3039e01f41eb814117de009c01e803f08060ee45bb8c451a46345c0268d2f100506ae2ee85df1a46275c6694141873a229c2b78c95039e32cc0d5914509fe141c28588790b76133426884cf07ae2fbc0518403002a348c22f81411a7636f41348af3094a2bd20a0c36300a20c0c27f85590a3217743b2876110461fac2a88141042e08c4112860d04223c4a453c8a3114a35c41ce8d34914b0ea41d18d1c9147133c26990b5114634d41d78bc09147)) (q (ReplayFast.packedGroup 6 0xfe44ed4bd793b628f452188bf14612f3673080311d892f2e01a8e4a978315347c04bbda01e105c8034b7d83622df25dbc1a70a252eb6660845a9747018c43c4ba19f263e8c1d08e6e97372e6c5d08f33074a39325d0c39d074239425cdce4f1e5e0eac79f4b719efa397c1d08f7a8e470f5c39140138d96004a2f8c0390be1134601c84d080e700c403944bf883212fa435c6cb10d52db65b88b6c961700ec58546cb8d961e825c4c58f0b1a0f5c3d08512834f07bc0d34b838992478203cc1cf00f11b561a586d48eeb08ac3ba4b39883e4982514ca1f167212ac5144883910628ca5bfc70f21812df6256810f05552496205892520092de685987d704ee46a4127837b0af52dde00a821096e30014113822116c92db60028cab04462db25b5ccc7075a2eba5b4ce09075a383a5b3c3a71fb507de86881f6967312b42588b3896c30e9405d447788ee12f25afcb5f1b720e7c6df4b5f875a0e847104923a1f6248c80082e296b74a3425e4b5981fa0fc250bc23d108308bc7a34749894a129c50b46a38df21a8c89a46ed9806191460187031082485c37687490356185a5a9c37b10c5271638181ef000a07544e2464f8c9e05ca5a2c7090dd9275e10789d704190e5604683949667287c5664b2b9bba2684237c46f096d07c654981f114fd2c8e3fa88a0964312944e04b099a8226c21c0c381156d2c06329845a91072adc17f89b08c8b220c322818295ff16ac2d6889f0ef92bee0f7820f034f00140d34af995662adc4d88ab90c5e2ab24f1c4a513c52bde16781f295eb006c5c24af3a16607c475d4af1868a282615189308227044c50446978d2e0d124f1c4b113c52bb62438489083a4362548c9171e3529561a282a30675294617f8a14949b0d14156895e8f3f0c2c3cf8a02944b0cac4e84a038e121bb490b85d70cee16ac44f49d789ea2da24e8c2b3057e0bc24e3c1bd022e44124e2c20710b316342c78859129126a6358856b0b3126960f78005042a3ee438d496f8a36145c7c8496983a60c740f382d88437148c10d4913836e25ba481c12315da48a23adc75b0689192e289864b0606116a3aac08b0ea90c0e18189028d2b244c1a246658df61992348c33b0d221a5208bc11705b12586348833a913b1b844b0425d913a09724b1c9570d8d097e2bb825e92c315ec328495f8d2e43220b5c7030bad059e159833b02d6059c43e495d80fe029a12fc33904bd256e18690d88353065c0d480e2899f1c2c267495980ae08324abc6b30d16373443148e78d66239a4aac0e101be05024a9d24507f525466cb8246929f1634381858f0d6225263288172928f227c33b494586aa09fc82b80551251250e02a8212854f0d5c1534941868a130425e841d02dd24fe1e48725207524f690d903a92771924185818292731c04124493780ca1f3c921493589523552499c15d1f8924c6184917486d302cc1b4492f87ae165a496c675065124ae8b3928b02dd24a60d38212924f0b940b94925882a0b8a491c2e3083243ea48fc31d0229244e156833a920f15ac34885128c9f192c32785128f6b1ed4450486f960221bc5914905837225a2481c30d086124068af86db1b2123ee30b877c8cb3197432c46958d2a144a47bce7f1cee0e8c73d48f5881e106474f48ef81fa4362475ce391c8e103471f48e78d7a05ca46fca4d1df1236e71c8e45073e38f246bc4510981234e4698415082e3f5a469cfd108323fa2468c4131dbd1946328864d0a25233e347867182d2121a2bac57502e519ae335867102e5233670c8ca51fed232e20c8417201123064ca827e916315bc2894337866e022c67d489d866e050243cc6b10d7605ca33ac66d0cea05ca437c2fd139d04560ca81a3022a0562420c6df0dde175a410c02f0a364762343c5990d0e144a403c709113e201644086769007053c0a98140839b197428c81cc877310bc1dc85988ff705743bb47eb811a2e123afc4a7160d1d263be85f68e8714b4366449d8a8612720d6c1ef000a06b4175842f0a251c8e29687228e5b1b8436b8676855314ac15446f18a561664028c58f0e06014435686f0833322040cc47238c42165238dc1a704291bc60d385128dd3216436346dd8b4e47d2357c52718311a26387927088fb11f40d0460f8d1e121a012c16b02ce0092306c1e90b3117ce58191fc82630d4c0988140822b045408b86aa8923076c248822f046238ba074c4af01d113ee30384af09f5015e02b8055028117c628c8c728bd308dc08c45dd847e0aba2e0c5192081153e20c81188a07149489444d3847a14ec41044d18832201c715834685c70b8c2688f0108263ba2268c40708123bc2171c7fb1e0d0a9e1a782e505c60a9c0458140899f192493644cd8d023daa248cf271f6208dc7014135860e04d20efc52303bd01460288490892f014424b442f80a23c3a1fec0511ff90fc60288fba8773014435742a780a20a9a12ec05104b90e2e02883fc80ff014403f430d80a217c2181c0510bd10bce0288e328493014477e423380a21d220e5c05117e506b602885f281fb014407e41ab80a21a220d3c05121b90666028886e82eb014482c417380a21bc20a0c0510359044e17b89a5168e23d2074c6f5255502ee70e8e11075636e2039c0e902e6044a037c57922cd014e0f887de80a306640ba80bb00de01cc119802d05ee) (ReplayFast.packedGroup 6 0xe746db4afd982a08bc5cd449189223d3457e8de0986f06d426f4a1394263b3260cc23d0462376a2e5c28d0b952ff6108861c89af228c26b4bed9be2035472d4bad81aa2bd2590ce15187a376a57ace511d4230dc74446618dfa1982511c4e11829286e2708ddc942b08f41188dd89427373c06a8e408bdf2c7406a85ee94073e2c7c984091f19265e6e9840b1bad25ce01780391b8524de49b90069297252c6ed48779c46035443b450f9e363e3c11b8df68927286c249850e92973cec4a58f46927f2e6c08c89379fe6329470a43c3809a24da080c431182a04041e14923878a0f6a47ac6ab20ad23ae7908fa9046e37f23d3c0891709015610687a700aa0f12469c5a5103916e62dc81728c5718ac642488f87f6436457a92448b73069c2dc45f58d1617d2438c4750a4e14748074855895a12ac4f3450f9436143a403d0071d420e8480e4493892612b4511447b975a0ca2080c10108f51d761a6875c8dd71b8437386eb0c9d1e7e1d083ad20451de609c8653088611f43bc462990aa443477f840d1dd917ce007801b01f7352405440b5816a116407d45ef91d623d45098e8e897f140457640fb8be612fc07d80b507ae1e84314858f0b1a17bc12583808eeb005467d4629849617cc25f80b50702485c8b744bf849617cc2a840fb816a115c05a8b7f01f6092c51940fb8c5212fc07d4629849602d45bf88a907ae114c1e484c10c521204948872520c512fe16582cd056612fa356c681111d18964c2809d13f1134e26084bd083a134a2f9cb7f016912ee57684ba8be303547bc44bf897e2ff22f7c65122dd155653e8acd13e62aec2f98ad284bb4a7c12e44d392be15e40b740b587a602d21fecf7b1cbe0eac7bf43f788760ff20c3c0d51c2902d61fb824b030e0f5c2698923034602d45f9855183ee28ca269c7091a2615f4125855118b208e4110823b1bd50fde0c383f720561c2432486770bde0f5c3d0879f183214ac43885130d5a31921fbc4d3030e092c5f983d70f422bfc501824b0cae3e047bd8df51ea600bc7128f190a5a43b45b883f70ada201a269c18707ae1e84501834f09a60f5c3d08a030afa1544125855505660b2c5fe8c588aab092c0898c588aa3092c0fb8c5887870f0c0a044d387ae1e8457f8625092e15ac1fb880685bb425416e80da897f328c11c82211b8a379425f8dec830f092c26988830aa215f412584d31152061c62c45518496134c441870f09a6092c1eb80a51a262c82269c55111520f240fb824b0afa0f5c3148971147a29044d186fd09a6418c62c929089a715bc392848105521dd473e8db51ce6395473a8e81005e146c2aa84d30be247023bac0d51c120e84705462983ee092c1eb85bb1ef637d47a98f811cbe146c3ba8267074232ca2a8c24b03ee28541eb85bb12e622a453d8c75127e0a946c388d30866116c202842b0aa218a47048c1f1f95237e6578b5491a7237c1d68e551cea265c72c48d191a63b5c4688ee496d32da46da4a158e1e428c0d7824b03ee344c5f64a05940a267417e8a1494af02241cc4a4794c2296c37c8973148e1b7452b4c99842e43b407d4c75993231d41d583ad1fcd31d673f83a91cf52c86660818787ae061c63a8343067a2c8404e82ff13f932ce5208a2d147a25c46598a3499830f5c51e897103762fb25e3caab14f22f1c5584cb993de02744bd4bed87920f5c5f64c6f885613025f6ca41147a268c4b88a3513b602cc6374b2187ae26ec4e089af1642266c4b28bec92d706cc4b54965837606d44b24cb38dfa1b72314ca7b0aa239ca30dc61b0c52144a657c161105501fe03f80a099333f547e883af1ce5154662282e106da1ef43e385510a76326472a4ca39946088411c8de8994737dc1138f54994301044cf4381870228ca64cc3ad1ec5325668f8a3e99170e747d04c8987a6165a63ac96705fe2622639ca3d12e2276c521919d146131be1eb89712132203c04e917c98b30d0c19e8bd688fb11f40a04187830e08fc1138e5698af04646ea4925924a3dea629c3b71945314629790b6988b146c2908fea85c300bc01c8dc882eb05d41704c3f8b4a217a5f3c429098111c60a080fd08e128762838be6908b21147ab450f8a1e28721cac169072930ee4fc815d15451ab635a86ad129112260b4848898730f5c6ca81ea913b1b9c44e48c78022231c144890e981f1f2c4de492582323c62491cd2b20c24a42171c92305c6105c49248df9f963db44cb8f5e89033f342408c0f073a39da46dc8db11be0e9c1d68ee6986f08c408c4c338ae20e4a5accec5080e3b2a23ec47d16b1301e2b883989137301c730889b1f19301e60383a9075639b2603cfab177b0eb473440b9980e02e2533c7010ced2536533894d177915d61a7807b10f115c62b88574979b2f346ee4c1b80f6457c0f54bcd88da2682335cbcd007200d471a45738aee15cc3354c1986a619242174c0f9f9a39ca4a6ca67129a10548174c0d8e0220124a4c3531291301e60391ad1cd9301e1cf83a71cc12ff65fe8f8f1f623b3c25f8f7688e311c42004bf397e628ca5e5c03b1795040e22d907302061de2593ca5d21c62c9a600c283208d2ff61148f511eaa3adc25f8f5c97e72a2417c89b097db45e48cd466fa1b22682334cf851d8610647bd40ff8cd219bc21780fe97cf13e42c94be1946e290c4d18a41145e))) (q (q (ReplayFast.packedGroup 6 0x1b5c25f838b022f0b8c20d8554817f008418e824d007e06f412581ef000a25740a780df0896115c166803f014e021404181bd03de00144ae819b08a61b8c598847f0a0223bc1ae84b90dd500861eb8021037a038c06080bf06561dfc0ac81170a1613f44638d7b0b2a02e23bfc155004206f407180c301821dfc18c820d057e271e30e8a32833f067c25184a113fd00860de80e3018202fc1958021063a271a17dca9905f62baa57ccf4f1c62329480b4a719c523d2480a8ca5205929865b18d0e897f0564875847f025a12fa52fc08d072d11fe0f780051bde43ac179439988fe0e6252ec68b2489296611a8172948f2e3c514900f0a3e4032514c5170a324042371c6e300c61d6a50bcc9517ad1e7e3cf83a71ff525864b088608e4314943904917922e3a2c75383a91d41245e48b900d075640b248bc3af075a401a293c527122d210660c88408437086c79285171e45126e24d8adc942b3a8481683a7203925661a78c8f21222562507ca610b12297234ac695149a3732502c085065522c626a84a71161279e2de91aa8c2b18540db899293033e4408c8f2492d7290c2548a3c929306c44b549439f562ef47c641f183e228f230ac615139d25065588ab922d227ba148c29112d91d760db875c927f25043928156920b3c241d68e42917b04647a583a91e8d228e50a924c9103386470883a71b6d120e2418f1b0a3a3e3a378cf2302323e3a36acf9302323c9a315c88f0c551a5e1718392828717e452f40c7989a1cbc478865510f1010e16181430d2e010c06382c1062e1b5439783c70d8a1ac4223888f0dd70b8c55646d5857e010c18e831f05821a5c0a183170d8a116c12381ef000a1b546ee8aac8dab1b14556807b05c610ec43c414380860c7418b8697063e0b0422686c508620f7422181428d2f031c2cb4143956e2acc5578143136118560dd8904818f010c18f8043018e163c2c687a1063a185415f824703de00142e983d308b61bac43c46158086031c38182bf048e07bc00285d30d8a1ac40d382c106062e22063c5d5018d183662b8df6833f12ac57240c7833e010c18e80c705ee322457c44d38bd615b463f83968727328c4da419f8086031c1e48c8908860b042e98bf918ca0c1c32a819f057e091c0f78005085e05cc378843109a611e41c944d3880a029434b84d2833f31945fc83070caa174c0cf824703de00140b98cdf1281067e296860d077215ac2b6819f16b50d5e4518b3a818f0c5c021c0430ce6010c22c80c6858b104c2038fa6818f010c16287010636031c695830b0afa114422a866d057e1ac436282c11bba223452c874b0c3a21e457d8279228622f2162c597018f174c02186570636031c34c835706aa00141a8929119962d946618cb50c2a08ac5a68bf5058a30d21abc7a10b1a163c4408878818f010c18d830b07a61c2432b84510cda031c1aa800506a24a446658b65198632d41158b4d14b230d420c82c517e9031e63285d302e60d5c0638eeb228a250c13f4357885e166429685d302e6319410792910c3a29641608b2a85cf0574587429192ee260c4c289810daa2622119ca8513d229dc45f8a7e82af293425e4101a1062b3a021c0a5008502ee50b8b208087055c05d8d2b008604042298155057e41e43608ddd162a2c5c52c88eb0a1e15341d58e6a8203055c39780bb1a56010c83c86b102020f1c2268447111e18ac60a4101a0f234ac16086c11bba0afc23a834106520d4c1ed81c9076e2f2c080887907823052080c32906a60b9c080415780861e8438185d30b1a163c05d82bf0d821b1435889490652229c0ab8155068208cc9488afb1bba187452c423386aa25144608337046502ee1a180438b2e0afc2dd83d3079217542e98357008624fc13385eb01760b041618daf08ea30541488b9a927f31949488c1506f62e14523801517f9010e63282c1067a0c14021893f018e230467d8213002e23d249fcc650afa083c4f344d38ec229c449f435786ae0ab423b85eb128111de269834486af0d5c1a78c6517f215f419e83050982110c32a817308ee283c50288c0941f0bcc4f3c61d17ad0d861af83611fe116e621785b8855712c415548419082389a10ac1a70429278e0db80d6927f2c844038a29127d21ae4f18a0f13cd1d86435876094e312f405d4a29975a3052118ca29166502ee05d8c15173608c44034a0f894e29c24abcfa5081a3eb2458ca11091a283a07fc0ff188d21661a9885880a31634028484d909a2c422e0c2290b8121ae253886a8a0b14145a241d783ae22c2487c7a107ae243a31ec6f90c79094e36782528de30754378458386c2160a42cc70310b10766358895680a3075402841ad83b206b2587c34b170522f65878b15117a2c4a667cae3117e2a9a663ca8513160a2c5744187830e3a22660c9c3143a004a659c9e9051627ea657d0371fad126e24d89f89797296428788eb17960db41d587bb1cc636cc6678e6a92cb06e44b24ca3959a2a349098ad086270c4c6f74c59952e26fc5378ae296c307fc65b45c18cba1702355c6ab15fb21ec82b4a0580ae084a4b0cccf0f751bae36c86ea81bb129c06e4871931e0274502486b89622bf202ac83300a909f6435827d033a258223ac87108ea3ce428c8f3488fb10f421d847c86b30d643894b3d8dea1aa257ec49b167902ee57e80bb16c2) (ReplayFast.packedGroup 6 0x166c4ed853d01b607bc025802900ce2ecc39589eb0e2e0ddc8bd447788ee266c234c46913dd11de23b89ee88f7135403d88ad098627ec1eb85af0b5616b423d896d13e227fc37c8b4900c2276c44f847c8987195c0dc807b0b3a126c4b6855700c627fa25fca4913dd12f636d846313dd126e0dc86ff00f6167445788ab077a217c404880f102a42cc2cd88370b9e126c09389e90b6e1cec4f841278a2e06e4262834d016214f4139889301b6012c29d855f005201c42a9882320861c5403c9205024e1d4a24dc80f0b3601ec030909d212a27a42db89f088f727e40dc807b115a0f5c2d785ab0b6216b44b689f113d202cc23d89fd0c2e11f44ed806101b6166c40785e288fb49944f7447b87ae25b437e8b3b169227bc40480612166276c8978eba88ef008423d89fb068611dc4ff447b804210cc1a189fe88d30d0c4ff846913f60f5c23b4469868627fc2529099101620c437e858908d111de37e84a512da06ec89a880b106211a423b857d0dfa1c3c23d912313d111ee0dd913510121f5c05884d7074e46a41e489f088ef15f43ee4469a46a106a219c4a50df225b40dd9135101620c4613841b867a27b21fac45113e5089637c84a507ae00840e18a4913f6266c4ed8589037244d4406880f0f4620dc70690a505ee27ac091913d0d9e1b4416f85cd044a0e1a1f3c6fd0df22baa1acc56d0c7d0ce60dc84690291095e2af825680a726cc4d6805313550bce16b8aee851f2ab46a0830884c72a2c8d48a7484c3181c331925884bf00b48f64259874237ea11ac2e5041d055e7258db3046e39aa02bc057093904ee1ea81d90042055c1a182bf08ea0ab4066813b0c3a30e423d8405023104ee1ea81d90042055c1a1832900c60afc17288e701760334098813b11d502ee1a18a33068602ec25f8bf082af0f5415f81d902ae0c140bd833d0469055e1eb835903b20084194834502ae0ce412c83cb04be18745078981043e3e4212fc2e514b10306060888a84b301ec4938d98846b070c1eb823512b2187450b423581224854106861d147a28c43af89da82af020452681570ec223ac519421b80ca1f3c3ca41ed8db217ea0e2c6fd0389077673783ad1f2507661608044838b1bfc57341a18c1a17e40a18a90827712fc4f741319bba11d408c4045808a0f5c15f82470262165c35d86b102760b941e585b88277011409883d7057e091c09d8c8f189a0bcc0e1872f0b2e41e418f8ba30caa110c21d86ea827704c402283d7057e165c09d8246826301141eb85970d761cbc0988c8f057e091c10181ef0c42495483c83d500420c7c1a08ba300c619548af90d504c6453c00d844307e20762098c04507ae04c42cb413b8d760c1c90a89a482630d04031853322bd01be037895e81db29fc5608add09364a6c5514045862e0f5415f80ed04360c7c02280e101be085c01083d7019a0f2c08c84051bba268422d81a1127e018c23e41198de2183482d8119194a3e1a076c31f060e011415f8247042e0ab41ea80ed02ca0f5c0668475026204ec0e2894d0b8a29c42098af8838b046445e85c50389076621886968277068423b86b3242a1c6a076c021057e091c0f783d5060e0c7c1e5816500f6011407080df042e0f5c066820122be1c9423a813101da04ec1c9845b08fa06844a685c515f2232c763413b880a107408c8d3681db0f2c0b2807b004203346b9813b07260b8c3148845163a24fc65285c50d322be4076901282771edc1e5802107ae110c218813b034224fc4aa83410eae407a0e2cf4b1e7a0a3c6ef4131826217147fa8e1703da3cd2098d00d119a3cda022c217057e091c18f804504061ffc0e283cb055a323c0ea802107ae14c409883450e2624fc348825904f20ce432541318682018c8af90d5019a06f401188db195a149c6d8804d1d063fc41d38ff6808b0f5415f8247055a0c7c1838daf042e04c41a0816507ae1c4c64780cd0796076412f8579046a1c6c0d38173008a005413085070caa10cc1fa84bd0ec22854538894b0a8a17146fe41d982ca323c066895f02ae1a543b08a1514e2171475f4131879607bc01083d7068a04c405c889b03b2106c1c98bcd097104c61e5816503de0bdc01083d7019a0c244f781d903ba0f9c556841b026212fe2538ab2826304c457a83ad14e1106e0d084b51a061c6a1f3c88d161212b462c890311c62a4a0eec3d7019a218c0ec81bd195a06840ee80450e350f06253849a87331714713438b887a23ba184c02113610a06218800f11e2165c3978595135221e42b6843b0d4d06f65af8880820b379c08241a18d7a0d6205dcc19129a02ea0cdc8a30a1d054687f8664826324dc79941179f1a401c2e29008817f201c56583e6811b0f040468399034102061eb8c1a8043116405f8021033642dc27c8c51007e074c0a88453010243a421f8d9102f61b5c1659105098604b4097813309820f2c04290d90ce2045a040c02101be02fc0cd90b709ea00fc0a881bd242a029c040813104260e042a8419b82a2066c21f90e9017e114c1eb8113148228dc4ed8a3f147a290c30385108337054405f8155822628ca0a8c2bf063202fc01080df02a20554048921503e625544e383090502084c27f8754817f06f41e5844b08ae0c7412581ef000a0084126803f08a6037c4ae80a7029e020c04280bf087e364448082cd0982)) (q (ReplayFast.packedGroup 6 0xf5c10e8eb51da603544b882e5048215f495483d710860cf41a1898512f2049c45f898a85cb0f5c6cb8970843b374478585bb043908ae28d823d1d7a291210ec47d1de5007e115853b009600b40f18769208607f43b587c70ee21cc428e8b9500ca367c10e86fb003d0b4e2b6846d166a354c00d840107e213e435c85d524b90a063868d12846b0f5c021824d0e0616341eb87a10b1e010c16585d3049607bc00286c50d620c0c5db41d797ea103c65d41a18bda0e2a0bcc3a91915054e0a98caf1fd1054e0a98fe1081a3f420a9d03708123f3a098c42b0bb5046e048811b05962dca08dc11b0042029208dc1db0e96024403b82c106a21e743b887c10ed21e5c167803d161600142028a5302360b0453080e5026205e445d8d88826300ec002840d05e63362076c42b0235031e341829d239502ee05d8131087e300c22886bb089a0114362802107ae0f2c626872f03520464125852d0e4623c42ca888d0ada453c22180c703ae059409383c101da137440487d7178d04c605d86c5087e0f5c519815516da14b41658281133d02ee22886c5008a0d5c226802102a60d4c15f80cd05822e8c05d8235026104660ec824c808b024436280cd02320d0c1a082c1057e14cc0f980450102229c5d182e50263187409841198682101429981191932033421f8cd70496118487684750341046622181ef000a14cc22886bb080a0f5c070843f02321654063842f05d60bb44aa895d21e200fc1694119819a1454296824d0226020408c423580420b9424e82350652485484844ab836226c211ac6e10db2069c11a42a98d7e10a41548bf918ca15a46b6849b8a56053c24b415386860ca20a7c56b0d0d01fe0108153029e01fa130ca4921d210fc19e826088d3106428141799ef205e424d84691ce1126e90881799c0e05e47948fc7194a3efa23ec51d046e237a23dc64914cd05e60bc8fc908f61e0c738447b82f23f2415f8fb7014a0f5c0108f791f8e381c2e289bd028a1ee20bccfbd02f239c423b8fc3007e45541ce8fc088ef0294362892e82f311dc3dc90791f8605e4093447787ae0afc7db84771ef22dfc3dc8b8b1c0d11de1eb897b0be2381a234c0d51c0d118661c929086e71c1c3818d2a866f0c1408990a30db2274202bc04300ae0d0c61c405780f60dcc51981ef000a15d40e187070d620b9402b833715f50dce21f8a32867728fc518807b12e234ac82383731182049c0ae833b147a10ce37f8cc886771c1c87481c70d6221e402b82e5066f0cdc4a241d7920e075c0d6833a88373ebc70089611f310fd61ed81ab072d0f7e8ad827286ef0364449861484bf169464b421d8096087412f42c594060b144ab435783520762079c0f312a90c5639686c6806700cc0168db2850b1c3c891426184c2049a13ec4ad094e2b32130cccf15d5089625884a715c9067e03d85f71d55052e296814b08c223020a5c52d057e0acc1a080b50e8609f2051c0a302960d0429940a3807e14b40cf8b310b2e0f5c051419f8b62358a0a5c03f0a5a31a45f7846111e9049e0a589f9024e115c4cd414b97e227fc0a589fd024e266c22989f3024e266c010896d037629cc340841b13dd052e1bb812786ae052c23d89fd033e0c5432491cf024d067e4f589ef08f627f41fa89f9033e27ec5f889ff0df206e4262844913ea19049078809024e0cf41ef89ed244e27c2093c3f513f206e40cf89fb044a25b4907880f106e166c40490b3102a11ec0a5821717e227fc37c88af115627a465985a5024e3102112c3f513f2089423489fc844b12fc0a5c9ef033e27ec1fa89f917e227fc219814b13fa2fc44ff83f5044a27e20a5cbf113fe067c4fd89db0a9a0fd44fc81b905fe09844f986f9050a2034425918502950a165f889ff07ea27e40dc828486bb0634904419f88f627f423b847b13fa0fd41eb896d13f22fc44ff8125033e276c030919313de0bdc17c89eb13b6058c089419f97e211ec4fe83d706ae22b40cf80a50bee2fe4632835d064a27ba1aec24d0a5a1144289924f0ada12020cfc47b13fa0fd44fc8bf113fe06e438482f706ba18cc36786d30cee17f431389f3033e1a8c2be83d712da0fd44fc8bf113fe1be41e480a517ce27c45a991f486bb0f241ae43dfa3fe0cf44f7435d824a0fd44fc8bf113fe1be40dc84df101a1fd421b83dd08f627f4404870907ae25b4262835713e202cc22889f309820f7c4fb913913da0d2491e87270b4e056c4f4835d0bd6448a23dc3f508f511de22489f487eb11f44f783d313f611544fe844713ea1c440e389d91776276a1abc35707ea11644fe43f586ae115c23b89f886af266c1fa835708fb0f544b6435786ae266c27083f486af266c1fa835713e202cc0db8bf113fe11f425e89f3093627ec37d807b0b3a3224255873f0b12386c80444bd933611341fa449b93360f4c1fa447d93fa116423e89fc86af111c1ab447d933611541fa4127824e47ea1fac9f908f60fd44fe447b88d227e21abc9f5076e16bc1e389f913f611ec31c835712da00844cd9099097a20344ed884b0a9a0bfc332447b93fa11f44b6802113360fd623d83f488fb27f44fd849b06ef11644cd435788d227c42db89e9016201ec4cd845713f20d5c4cd89f10b6e27a405885af13f61bec03d859d0dce06ec22589f5167631044068809101e42742a387f52166) (q (ReplayFast.packedGroup 6 0x7360008864835700040d54173800205ca0a0c0010281072e22a88d6835309fc38181cb132a448a0d2c00109360d9a0cbc0010ce9046e82f85ff01ef18dc4c64083a3fa203442585a51022202425484c50df60bf4729863b0246484c8de923d208a013c19c853b0a9619f43c94077834e092a00fc24b0ce6007a039c08300ee187407b823b00e503de03b861d1bd60884039408380ee187411c807280ef187403b8073047e089c7ac40778c3a378c6ff822900e70afc0fb404f869a234a00fc00103b2092a003c5b11b05001642689c8800300141a88001000e013c6558229003e01dc5d780831952046c5fa838d059a332a00fc01f000e03dc66582d1000e01cc5fa40f7803e0d4401a8007009e32ac000851b000a07342e08ca91052497c15c87c103ae0db2039c01f000e013c655800106a2001416682b319960e34654401f86a200d40008005000e013c6558229186a078c3b587c7000e013c65583510002146c0028b650b82012c2f0801e809f001c1a882bf009e06a40218b6a809f02441384007800e024408d840903e5001e003800503de0d541a781a9057e013c1238364809f1bbc36f83d705d5001e00281ef06aa0d3c12580b503520d92000c001000e0b2c62f400780020ad46708cc3000a07bc1a9834f03b608641608244800300141a88cc308c2317c14c876f105e1dc43a3876920861e0410c80f718420e8c0488b4b034a065c1aa82d71b4210640398d9b04ba327c038826903f60954003804f000213b427885610aca109c0d881f911662cf430942d7800a330c62f821903de0d4c1a782b705863384122c2451a0a0b5c52544619986102600281ef06aa0d3c6cb84608747330c002835306aa01dc5ec8ce10236492c0f98c9f04d229d416b82bf1a09020e002853b06a201dc57b8b7303e600ec0f1811b0ed22f8c5da904305ae020a1c6c41911b109c608d81f28437197411f879480eb147c2ef802b043611a43f9869f0d361eec03a87bc844700fc91b41d1809a14fc1118c9a816f107407e407589a223540d8879718c605745f485df01d6074420c803906be02dc199855f0eca011c1c685350d51011e02380750e2902de31d834b024603ac0e8803906be1ec43d987af0f46212c0c7881f0a9246f405b85350b7a156c13885a88727024c02c8008806300c401580391b6d0e3664e88512379086e390834683fb013410d41e5860a2f820efd03b037a051446d40ed8b4a09d2041caef000e07f2036c4e101e501a629187ed0ee60792032c0ed073e0e9c74580278342148c0ed80ed073e0d440328027007a3bb4034900f03ca1dbc41780a5004204640cd81271346043c2048a3680d302941d1842901da0e7c0d083a300ca00f477681db0336077c3b88731024e00840668e1700d2066c70b8145021e3f4c51b84e10ce6091c18381ef072501960d0852301da0e7c70b802d03ca1db441687710e621da43e28083201e0e8c270842900da385c01681db019a066c032804d1fe901b6050806d0719020e076839f034217f41a881db014e029404183d702323e3c0cd808106863252204c1a101da0e7c1d1852309c21074801842f1f2e11744ea438d8aba130425c869908ba162c1c685bb110d0e8e076839f0746401a0d0c0ed073e0e8c80380ed073e3cd4076839f074e3a2c01f8351059a029405380e101be020c7c78e1700f6415c1658eed0342051415f8fd2834300841eb8409181e0c2435e81d9214503b60768e970afa1e7a076c0ed014903ce3618be681db3fec1d4901d01da3bdc07080df01e635a42028419081e409480d85ed034211c2079cffb075240740768f9f1c3e03cc4628f4081e73bdc0668e1f1f3e148401c836d0f861ccc07982bf1fb903ce0a28f1e81db35a401e847501da03d40798bee88eb00f46b4807e885f11ac3f687731025102601083d72439100628d8b5487ef193459242f38e0a0bca064c4a101910fc628d8a2886c706d44a4436186c60d82051c3d701450f06109850103aa13d457e820c8717131431e437787ee256a1abc6cb0d550cfe4d1802112e10cee40490b3102a0d343a98275023a46da0bbc6ff02ed09ae0ae86f7069a21b4135905e85e71a2c25942ed83163322175c0430bad09e618f8afe819306e48cd40c3824e02744b840a387aa0bac051909104f201ec2cb835500421c8c17680c3002a032467d868d125a0552061c59705d61c8c17680a32122030c13c807b05060554175807b06aa127443c42ed85d60d5445c811884f315bc2cb80a305da0bac13c83cb1d821b1460a42ed8b2e158c17540a38b2e0bac45c80e1018231342b180a306aa04640618279042614cc346893901c20084022845b0d761de2175c5970682465a12ec56f223e097210ec1bb23060dda07ecc3108da141c6768401163603f202bcef100ae3c341d48f0709c237447798f0b00ae3c34778821d1da60b9601785c51b1e314c115405780ae0bcc1758eb51da608746e8824d0b2e0b940668d2b067e0cea02bc2f31da6087417680570b2d0bce1758eb51da608bc6e842ed985a076402142eb8a5a3bc410e85970b2a15b477d839d0d8a3c1a172cf0b194a3bca10ecdd105ca3c34769821d1c8e3c2c60f8ef2843b087477d82e51e1a0e7c778421d843a3ad401f83d71e850b9676982e51ba208f478542e585ca22a472342e59ba2) (ReplayFast.packedGroup 6 0x29a001c4c7099203bc1f683eb000613ac1b640ef8fca1e64053402781e6138401380ef075605d460e80ff01de363401a8d4a81ff03bc00e80ff082a352c6c68c710f9a1ccc3b98b8d0bba34041638c2b18b503fe0ba80ef004e0eac60e40f381fe03cc00e40ff804e03fc1eb83c90996131450c809d133103fe00e823706b203fa11bc0ef004e0e841d58d64839b2d041cb4175859e00720b0c52b0d6a17542c840ff81de009c1d683ab1b2503be0138d151a5a31c43e487d101de346c38b88230a722dd407f8f611a6503fe00e852b0ada10242ca40ef803a159c1d383a5192634cc693852b0d7e2e72053cc7107ea2e4a050c5e701de0fca013c01d004e0b3c5d24027977e009c5ea83a917be00740508bc90ada14ac1108bb0804f009c214801c8143009c00e80a108522f52050c39d177d009e5ed802717aa2f145df84150069009e5df8027081e2f3c270801d0bda01a45ef839f1792108c2368b97003612dc21d86b7053101a627085ed0d7e03fc6b6846f0ba6078a013c02716a100d623a8bfa804f2f145df83f50e2e1eec5fd8bda803b009c00e8237006a01a405080a7075212541ce8d6e814f007401a8069004e028411b81cd1b25028600e803501420584053823702ea307201ac027006a02945df41cd873e12546b24175875230a2013c01d004e073400e8035046e09745df8d331a4e301401e8175079a0ee469043cd82c21a8428f848f1e550ee6010842082eb00740e6825d006a2efc60280df01c20084202817484bb008401a816104ba0ee4209840d084e2f546bc803d08410ee601781610752352c1fa907b068d097611b8c29046e00d45ef803d004209742108d8484bb3d940b041cd803a058405080a7014207340a2802107ae08dc6998cb11a5a17144de41cd81420f5c00e823702c207346998d2719de105c0ec8cb11a5a132426285c5047a29b4532844114d507360b080a7814e07341d48d4a839b08dc6ab40a787ea41ec23440a1803a009e11b802716e901a601a823717be0ea45ea4027971a0ea45cc401d804e01a405b8c0509c2058411b8d330a3e131c00e803f16ea310c05084c10d32029c3b4876d0fc620b42358d210002346c2ae8cb10b16171469640a7804e0584357822f196102860138069016e30140b0803f1886131c20e842f1a4100760138069016e30140b084c7003a1074690846b0fce1f4491b8c930ace455468d401d89c212e4260868b00d202840538015003a122405284c9098a03840e6843d15a9029e05380688143009c03480b7180a13840b084cb098a021400080a11a420f2c2088b2c804f01a401380b7807a10ac03f85e4804f01a40b083b91e5a0f340b083b91e5a1384013825d016e305a12ec41908d2097421287ba804f05841dc823707f6106401344258e2e0fd45c343fb98520e7c6084027846e058423e80271b390f36270823702c2302c6a28d57083209741cf8d3e877300bc01c8b5680d300d45df8069174a00d401c816108322f1423e8bda84bb131c262841d08da2cda034c035046e2f7c1658bab00d22f3c270825d073e2f2212ec42508da12e2034c03b006a08dc5ef8161081a01a47954035846e00d46998d151a5a2dd460f8cb0806b09740b08525006a08dc26483ad1aae2e6423e8659083234341608c2884bb08dc1d68d9c846f058423883cd04ba0ee401a83a108123cb46b0856d0b2a35fc2968c551a8a2e1c63882370e2e18c21dccbcf1e5a00bc5a8425d82c211c41e6825d0a4a1324230804317722f6c5e2865916a10dd652e83fa84bb05841e685250996131424e840907560dd439784c9008609741e383b908da36346a58b8d0cb2340212ec3db0f4e113422384e504b9127620483cd0742165c1d586c51ac90f360b084cb099213146968d1516ea146432c8cef008607641ea83cb057e298c11b8c42844301ec26584c9098a16542cc85bb0baa243c24e868b04422af41e68ad4893b132c26384c5157e0f3456e449b8a4a0d1c85887bd09de209224bc5d30baa0b5a23ec34708eb41ec6384471814a118626584c506e9109e20984191839090605180a482c32e7c6ae8da3048231b463881610f9909061208409899613141e983c91581090626584c504820dd61e583d5158109061ba8da90a5a2e446538ccd0b2a15b46ba85670fa61e2c4298269190e099c26290471d56090487480a50c4a2f921dcc4c7098a2b721bac37518da10245f28d39073e0ee46ba4409875a34e21bac37519990fd626584c91e210dd669c8b9f0a463574158c03b09961324117804d03c20ac41ba43b9973e333401f8085014203346ae802f1b1e368a1d1d15f0232083a0d0c1a10b910e663889270871b15dc0f143779c520e646fe419991f606621b3c1730d1608a21b2c6f722e10d56556817b14f90d4e16181d886a348ac880434f824e06cc4bd4339863e060a07ec0570cba3b3a000c00101f902de00080b685a7000416941198002046203fc00100fd0aa600082a8861b00041fa41d9800207620bac00102e904ee000813a860700044a740ff800203fa16bc00106ed0a660008c0684e300042b9425d800223ba122c0010ae108a60008c32844f00045d142218002193a10cc00111cd07ee000830283f3000440141f7800224a2028c00100a10666000819883e700041dc41e38002125a0ebc0010619))))) (q (q (q (ReplayFast.packedGroup 6 0x5361828a7480ab02045528055137a05341cc801c829b00740df898715c20534851837322b9053618c801c80ab02044c3801d01f23da417f806100a9035e0e88c2480ab261c5529047003a01ec0a690570506093c86a818521d20a9c02a8ac30166035a0c2cae120be46820a6cf690156035c57086fd18f205346d240d7930e06cc04e80d70e721d348b6844715ad02061eb8dab07ae2a9400e808101220f5c3fd91a081030f5c01089bd003a03e40e1832b066e061201ac17b003b00d41eb8ab50352007422a8ab2803b0cfc01a83d703d6099c0dc920f101a1e8c107831115120d441aa808101220074093435188a206a2188c1a9006a30e40f78a4f0cf5020601a8081024e0cac0d4824f12761d3c55c905f1535083e51981a9006a0084107823b04722fcc716893b19b506a601a8165146600d419f83110042220c0d48ab3156e06e42a6822d155e049c0668351004e043c089907305723b821a8c03507ae07ac133844306a90cfe1848034862300d40d48ab3187207bc55b820ba4262a220c2ca3f152a0614573401d821e128c00e41a987aa00d618883731a564a44479807b0bae16342c7803510b2082c32881a8806b0c44695837300f6175c01a807b062234ac2c6929107923b0419f838111521b14240433f86220dcc69588f300f6175c021864486230cfc556845106210cfe188833f156625ec0dd8ab90df2128489a880f0b3628cc69583c9155602cc22c89b100c232e44f143119a561fdc1ac89b1156e0c4455c860712f628cc0dd84a1024e133454d835d070208ec504863306a10d768338bff151218cc5044359956e0c4455c8a3305fe0cfc3178ab2867f0f4c69543118622114c55643119a56049c55b8ab9146625ec4d886f500c20f4c1e48ab306d22aaa107c0a3010103ee0398217063603ec4eb811281f7085c18d8a2b032a0cf4385820f20ae044c166872d03ee002c00a80fa841f0c6c38581d50dce15042d9894681f3085c07c8073041e0c4418d81128623275c19e91fe841f133c188903f05762d1a07cc31b01f1069610b85052246083c03940f9968e03e410b870b14560c6c0b18191032a070c0e3834300f60cf416684510892069405a8c00834b01ec4eb86770e5a415c32183bf0be6435425d886281f3085c385831b1b2243a43d083db00f619140398b4718ca14b40d2814f02c60cf407c433b9f2232447c443258146457a18ac68900421c1c1919084861f02744ce42df878201ca15ec6770e5a192457d42b1931625d44c187d912f901a64c4897700d22612016c02d07dd013e14686fd00c20bfc1ae92188023099c008887a8007000c02742a980060cea03ac00300e90a66001875c84bb000c4f34241800620f211bc0030d5108be001923c8443000c8ea41d380061d020c7c003031d074600187268313000c3a9417d800620720bac00310310586380831481ff14b400940f995f6150c1098775128903ce4cb8b591ba503be192824c814f0274093406992ce25ec034880d251202861a1898a80d325ec31d82fd02461bf43a687a31096488c16f8c8103de353c4b8403580f634ac1b982ea804f009c1828035021e06c417b80a1156500d60138035060a0c2201ac967061e25ea013c035004e01a44b3831912f501a61eb8021181e05ec4d8402785ee00d40138069130a0f5c5708289156605ec53f4069821e06c42e384a30312048c26c897710160f5c8568a9502fa0a240488a89212229d201ac2f7006a06c408780690143171c2518189250501a618b8ab2806b0c7418b89b0804f0cfc51e865b145d007637f92510b8d000e0018d150006007401a80270592302a013c0a1000631246a880ef014e35140138d4b082a17a2013c003003a107c2f680350ce6009c6b680f2806b000c6a880ef004e007401a8d4b085202dc60580a71a8a01a4079c00101e500d60018cf51aa203bc0508c49006a302c20a8ba6806b007407c841f004e00d405240f98006354407780a11892351420385e881e734fc1cf8d5681df000c5bd40a7881e3c744304035807a00845294003800600d46908cbd014e315429482b1170d029e0018035197a029c6b080ef1b0a2e1c1fa87171046246c6bf40ef803a14bc2b68220814f074c00180351a4200741cf8d8505520e746bc4035806a2dd41fa87cd0e521f243e880a71a661c5c4118cb1123634b2053c01d0bda009c6588241192607442b38c771a36075463e856d0d2611e40b081a6806b00d407980a717261f3439980ee81e700d400e8b9301e6341c1638c61045e3312079cb9304723312077c04d005e320c0134035814231c43e68773003a03bc01a8b5d05921ea45b740ef814231c438b87bb0f9a1dcc00e841f004e218461580ef17d6105462d800100d2313c1cf8c6681df31c43e687731856028400e841f004e02dc07c8c5b07520e746338c4f092e0d62050c2cd003900d600e841f004e2d5c01a8415171a00040348b81073e2e62036c7a10551000e001806d01423012036c06d1e2a1f943cc800301dd01b6001801d01423014205806d1a4d02860018cd101421f943cc80ef87ea2dd2001c003080e103c07980ef014103ce079817501fe307427083f50e2e14e4411801d17ce1afc6148bc317ed03fe07f802682eb009c61180ff816e007415e8cdc81e7009c5ab80b71719000e00187bb0e2e) (ReplayFast.packedGroup 6 0x2a5457383f9025503260b28ae9024e2b8437c80c9159e1114573850d101a1d343d1884b052a0c1418b8a95147e48a431d8c811c090a560b28ae915c2049c0648acf088a2b9c28688090f5a203442587a30e9a1be414a8a95245218ec70281ef1902092c51f4295852e41ca064c12702ca2ba425481b10192043c134c80b215a443c155416586862ad202ac055156904ae2208ace80ab059402a861f15c10156093801d233e0b7c4c38027150200844de81b500aa007455a812b087e0a54574879123fa12a43cb880d1012202c3d187ad215a0cf45529199221e133481a8269021248a41bc4297852e0a8c81a8aa485bf460455a42d38bb203548c4863485570cf455242a7836602740d44289854e0a2442a89e1096229a2153c289089a21aa144c2a705120d0c52d4289851212b42268a36854f129c144c34313bd07365198343039a25c40938a3d003a290c143c6f905da482a0e6c343148628f41eb8a3f039a049a141c5d9031a2222138c21705bd0976160813a843717743e78b54825f04bc0ac403b8a32086a016c03b0059015610b805480af0b2c166805681771b0405d42338b860972046c245011901fe01e807e841f030c0f5c8491cbd073600e906c838f12944f241a98b120d920c2ca451f1d05b6260889a823712bc76440418582010408d4165862e00720a6c5b10b5a16bc5bb880082570f5c5248ae6822b007418b80e1803a038418f8ab681c32acc00e831d060e0afc4d88a071511009e00e83d5022a07640708127019a099c316802706a9046e126801c822b01ec00e83d1022a0084070843f1d0a457c192824d044624f208ac07b22be007469882030d960384192811507aa046c3808449049a188c33b8643149200840f490ef059618cc0ed81270956195c1eb8217148e088c0ef81bd11b606844de89bb136e00ac86b812b0871046e0ec82710c2d03860bd801d06a601ec00e83d102360534547915f064a0f2c392816501c240ea0b2c07b22be1ffc918801c829b05ec184411b8042007452489b108a2007408d831f1d65046e133835500f60c941ea8231024e043c00e8a4909823c1478185c502c904560bd807b003a0f4454441018df62ad207cc6f70b120aaa07bc50b09fa165206bc0211d09028691583891421020e2c483870cba19fa01cc03b12e500de01c803720c902062ca83db0ada20ca01ac1150505000676b8ee11d86020c0008ee31b92020471b803501aa08f41d08edb0ada353405087f9009a3b62050c03500023b8c20282d307b1021600e8c8d0b29020e0408e371b9216ec76180d5047a208476c4081806a000423b8ee280030b846e48ee100021ef43e38ec312363b6201ac0351c6e3b7c1d58ed6806b3b7c76b80351dae3b7c052839d0796495c76d403587523b8a000c52106da000420280571dae0eb41cf83a91c6e3b6c76f808508e631ec0f184e11db23724770857d1d861714172822b02d60edc0e640018bfa101476b83d911a20eb41cf8e3700023b6a00ec01d006a03e40408a3d038e28aa040c01d006a03e438580810b7601ec0418a2f1fc6429481f8249208e065414b833520ae049c518824f065d020e00e803501f20c9c4d18123003a00d407c834314760d2400e803501f2290c19389a30372020437f84d51456049c0e191fd02ba25ac4b8880902da03440e84035806a020c4b880a1147a06ec04085bb1ed21bec823801d00f60ef440487ad01ae0c141a1833d148628c45eb812706921a042e885bf02ba0884319817481af020401a80830b763da4517863b010200d40418971014228f41de88090b763da437d801d0686290c19e8a3117ae16fc1174083810216ec01a904704ce3da4050801d051a261414688750df60d0c19e898b12f2049c0ae91fd099a22fc3bb88090bfe18142df80f7045d00d60508081003a008406b843f006a1f2c04182891506153417f8a8511ba29fc19e812714ee08cc0ae87770952133428f811b175103de07b905e8107008404080350f96035c00e81c321461b6421f80a11192290451e8a2d148606e419e81271462020c0ae896b0a1a1a04517826b1012063411040d780420284040801d02f61f2c06b81ef02020a2453f8a8324260532080c01d02f6035c0f7802101021f2c0508a41147a484c94040d7814201cc04085bb003a0d0c19e8a168143007405080d702f602840408185051a115c4b340d7810216ec82380210f95028622680d701020614146801d0b760f547b481010c0e028206bc081030a0a242dd80d7089a0d5408040d7803a43a406b82c300ae007416090e8830b007487482f70102290437d81851486115c4d1844d146e181c1ea8971036e452c06bc10f024d02060c2801d01ae01540408a3f0d1206a42268be08353115406bc05501ae290c0c2c3430039035e02a801d147e0f5c34c833d18e5020602a801d147e0204521890f00f60c0c7ba4081803a015451f83d70d320cf418290e918e5015600e833d024e02040528081003a03e402a868907a6035c4df8967135e24cc4dd40d780aa0f24040805507a6007403d80d712f226141a1898b117e15f47ba40d787a6035c17f8061030a0074387807b05d5061604e8db481af007434483630e1e03e44c48aa715c62b14143806101662a0c06b90a3032a4514127905f05e9035e0ae834905ee035c0918305152d)) (q (ReplayFast.packedGroup 6 0x42fc0228083003a38047c880cd03860304062833d0121031615f83051e4a14a427b820d1eb5025e041801d07ae011c09381b5012e290c55c81c3145605ec5758a850a9a097a04bc083003a049c1eb906d008d020e1eb818303860c5c515817b067a020c04b8047024e41b40da83d7008e364436c8021150a2aa44e08aeb0b4a057484c88f915320f2c15480bd158d025e0c18317067a020c048c3d500420f5c0238127154626ec57281b1008a42fc7008f83028a03e2041c183062e364436c86f303860cf40bd8a2b07aa00841eb8055024e020c61d8aa314fe26ec5728ae30d0216940d88091158202f411b8a930442215c57290bf044a48d2048c1c3018a038c04881a88107049c0da83d700aa060c18b8d910db21bcc0e1833d145600842539135101620c4125824d03de020c55489c115d62c1c9098091144a2a62041c4a7036a0c5c0108589038e144461382610da2181c4d788ed11d2020c54f809708862a820c1c183004e0f2c555802107aa2ae45598127008a07dc04891fd10121f5c4d881d906f646a453c41d987aa218c6378be703b2077a0fbc1831572049c1ea8ab30ff647f440587d510121ff425483d700aa0f2c55584990b120ecc558837b12562a6a0c1c3d51566060c0fb802107aa22343a483e50b460f2c55541f787ae011a0e5c3d7008e0f540108a79136201141e5903b06f62acc0dc920f16062aaa09dc847156d03de02184510275007e62e801707ae03dc55c80550b12317400b83d707aa03dc5598b29004226c40dc84df10161f5400e831f042e015455c801f0cae03344f784a908a2072c5568377202a40b40fb83c31faa3fdc0a281fd04763bba0fbc36b1c3200a41da40f7803e195c06681f71c023e4401780f683ef005c62e818387ae33da07bcfaf1c023e644b78ca503fa3c9411c82bf0479007e49780178686005c07b801f146503de022845103de075400b834300c6188c1ea8021079603dc370866d21f228cc08c883503ce0b2c60681831362009c5558aad1566178c4048b7914f1060e1ea84b903062f3455641838af648dc05c40f78e020ce41b38219003a02ea00bc0630c46005c15f866d0482066c2488413043203da00bc451042e1c04311801d1276044c0c1872d0c8e01cc1658643057a07dc13380170cde0d52120c45106862ab211dc26505a2291a11cc2391f5e08fc7004239847608e4716423d9fd6383c11e8f82844f3f947bf85c51fcd04060808ab680cb01942e4421d80e247245a141c581620a2c444419994f22ac455585091535065e7308e8b0b8a3a320bccf6d1cb20eb47b7414798ea12042b683fd003a01ec1258c8d0b2a16642ea83c9138a0d9c2a184d2806f00dc757414381660872047c08f08aa2b32047c44902f225fc22a8327136a023c567814314fa0b6c51b414382f225fc56786ff08aa0c9c4da808f0e16099c00e8127146e2b240a188ff11fa04941de8c7916922034404880f05f22aec3a687ad0b362a342db814701b60cf4124810d0212062c05680af153e19e438f871d06620ccc3cd8785053e13c412a417992fe2b3c19381270892065c53e87e106860cf40bc41978dfe26d41a680b11592312c0ae833d153d05e654f8ad30d0205748fe8fb30ff6417c404880b11fa23fc546857f0b0a2d0c3d690ad10620e2c3c28b3f0b420a6c40b4165894e135a0a9c63b05fa1982008d06b0021050e23289b481ef2104475408f86c625944894087810e023c1e240bb885a05e419d4043808a010a051c15d0d020902042c5c500a901161eb845f07ae165c02280bb07ae054c396872f0b2e1b143808647010a15b44a9843f01460b2c37540a3849a0552042c3d70b2e054c38080bb0c8e1b14396872f079618ac922888f07aa124c1eb8c4d0b2e02ec07b81990a5a145423d877d0d8a028c042814282a702ec1eb8597087e1b141ea802108b6089c329843b1d0a054c55640bb81760d0c4974143819a0e8c4758f8d1bfa0b140a140bb925e0b0c0b28045808a323c05d4165925e0f5416181d90042089c0b28b010651059649780630d62065a064cf831ef60ea47bf4047808e11540644047824e011c2568ae1156a0a5c4de810f03620d0c19e8ae9154a466c0a4d0af221d03260938047095a0a5c4de810f03622b9c55a80c915c209a426d40c995ce0a5c4de804701922b5c55a8639024e043c0d881250fe205243a8884f15be4682023c12701922b5c14b89bd024a01540238165130e029c6358ae705fa0bfc55a8a95147e0cf43f08aa51502057414c4165808e0bdc0b28ae1156a383409384a7156a0a5c4de81b101922b5c57381c50c72136c404817b06860cf41e58a8115d22a9456185a7045d05960238acf089e0a5c4de82ff156a28fc3888462808f2b3c2268297137a049c0d880c915ae0494488890d15c2129c55a816515d247f437c8935101a2024405810d02121d343d6883122da025c15583490d02133481a919902ba21b476a923f008e20fa04bc1b123fa20343a6916d10161f5440487fd10961fd449a8109021a1be425386390cce17fc302835b23d646140268539054622143f687e900121efc279809706da0e141d842a3a2d212641c18582852f049c010898700aa115c5708165050e2ba214ac4b10e79032606485b48257479490c40c9956a032487480c902ca2ba409383050636) (ReplayFast.packedGroup 6 0xd0c0e1400f88a2004a005c0450d820074009804308a2006c8768ca108a6110c0618073031210c41fe800b0686220a005c99f001e002c296800d138628746e5925d0422100c8e980fe8187007400d90ed0086004c2288a41018607aa00dc0130086114400e84050246006c52041238086044a040c7072181004e009800d008615f40238127024604ac0da8c3f01be02042968c8d02260732091c00d002601d4093907904fa029c734407790d2062c26b401383ea004c03b8045024e074c0ad80d3001a049c251801d00860d0c0cc82d3024a048c5578b611511056e1a18ab281a70d0c4d840778256004c08c81b9001a015437f81f500f600740218c8d024e043c25190fd101642b40b780770736034a03bc68b0086323435d86c502fe01dc0ad81ad090a15b40eb80e282df07d4006805502561bfc0098119024e43f440588310afa164c366813b0ada2df4074817701a6257c0b783ff09f6112407b417783ea003402a812b00260464087817680270074006804303fa066400982030495004e006872f001a066400e8043191a247c00941fd803a0c8c383804483eb003402a801d00862ab40a28acd011e0a2c5688a7d0fc22a3447c89b5062a323448f8cc08313003483c4097801a0a1201cc34d0162062201bc46d03ea141c29b8b3514ae07e4098402d807200b401b4017802e025a034c01700d101f600b807c8287005c0a1408f802e023a0fbc01724c5028600b80a08103005c04041f3802e4802061c0170185001e00b8006817f02fc13c4025817e00920f8c0171245076600b830c833f005c0cf41d5817e1ba20e9c01706c5073e00b8290839702fc24441c9802e331a0e3c01710e1070e00b8cb8836f02fc30d41b1817e0e520d6c0bf0c1d06a605f8804834302fc44f4199802e3aaa00cc0170031061e05f868e82d302fc0b44183817e21fa0bec017131d04d605f813482f702fc16c4155802e35620a7c0170391052e00b8970828b005c4bf413b802e262a095c0171309046600b896681f3005c4bd40f7802e2622078c01712ed03a600b897881c702fc28940df802e25d206bc01712f9034e00b8982819b005c4c840c5802e264a060c01707b502fe00b87a0815323dc1d78b66814b00342fb4097801a01540a58d58812306dc030809105ba2b145418a9715e61cd2048c1b700c2023416e8a9303e241c439c408da132203c2cd812a8107003490b407d9e8602ea03ccfef010a3fb203ac017014901b6006816a80c7106403a4051933a29444ef4045801a165a013c68101d1006e37886d50cba2492006c3c907ae1e842dd80430ba617540068217049a3234454802707a601140a3801b017e049c0288bf918ca2e742cc8225029e1564031834f12f60d840c380a717da146c5e98e911b763a540e7807d009a14e420080d3005e208c41487810e2e1d9438a80790e62432c924829d07d204a40e982af01e1018e02188a9028e049c64683d70b762c3491c82cb0322065424380130562061c0538a131d2236ec74a822b028a0df44dc4051808622a40a3812707a617542e980b507ae1e843228235138a014413e8343155a3a144bd844b10ee075c1ba40458d8a010c64681f30dc216642b683d7008613045ad812708a2056c0c890a315662adc7e2897a804f010c05a800d0ba61754646802703e6150c454821707ae16ec1e9806d0d8a2fe42cc856d16e2369c5d085190cba139c41488270f8220bc2608405088610ac228923f0cd619541a381ad1ee5009e0068043115232342ea85d3182a006e2b687eb190a2e142cc905d003608d416b400d804e14b445480a9001a011400e8043170a2dc46d3823f1bee09646d94045804e14b4054800b1152007402180b507ae1e84022864500a2083c52040458086175405a83d70f422fe46328b9d029e08441098013033a06548518a54804f010c089801d07ae0f4c51e8a3512e20a240dd80b309b2203c2cd80a71125008631d817c803f023452f4017803e0b0c00f82cd0106005c1a18154803f005c1eb801f05820b2c04b8113147d007e0138405003e005c041801d068600841eb80631466025c5938001008a044c6fa8f7b1f0a0acc03a8f70808b011400b801d0121025e0418343002e28cc00f801d0042220c5e08ab680c703dc013c01f008a0f54010845b04ba005c00f80830686011451983410042018c42d802721aa40ec1118112804f020c1a18017003e0114519802701be485413840638ca604e44e88112804f0f5c0108047110604ec519401792a2020c00b80450182025c0ed808306860f2c01382230e4a018c0d08f310045018e1e5872504460afc022903a804f020c0228835012e009c1a08205040e0eec0f381d50686018c066889d0432233c06240cd812e020c02280c1004e0acc15f907300420f5422d83410776079c0ea80cd21f204d450282f0819b020c1a184b5018b0f2c0cc89ee804f011404b81e7057e00841ea808306860f2c066845b1d0a031463480270e4a4202062c3cb00420f540418343111a0f5c7428045018a015455989ef0202137c2538809044e1f5c25a8bc6819b020c1a183d50042035c22189b1156627bc1478aad094629bc54440c581060d0c02281cb22aa4202060c2cd012f0464161824c81230ba411c82bf1f05020e1ea8097010605ec5594083812e1fbc1eb809707aa))) (q (q (ReplayFast.packedGroup 6 0x1840468ab2805f0f4c00f8005003a0bdc1bd834306360c1404b8069005e024451e8a35145a0f9c36e402f803a014c4d1401f800a007405a81ef06f6007c51a87df145a025c519401f82260afc00280b5005e1144229801f1106019200fc005003d00be00280b5029a00bc068406580e228cc07c8061136100be002801d0e061c349278075001a02fa00fc14d01e9005605780da800b01d400283d3022a007a002c01f000a01ac04b8087002a01c400f800504ce085c00685bb20760f243928179005e3f5473980d5052500be006801f2076051c00283c9079e11b4392817900e2019410b85bb06be3114017806d1cea39fc73c853916aa208c4148717144e1f0492483e106d901b6017800d188a019410b85bb075a03548ec8fd8803f001407f809707a600341e480b90e4a45140558ab301f22ae49058126802b005c7424005802a0dec00280a5062e0afc12381ef079229e43ef8aaa802b003405280b8800b029400680b904960f4c041806f0792048c00287030dda07640d38229003e0054044821500da053c0a0813908b61c0c00681610ead01b612580050e0601bc04183d30792076400a821505aa01b412680a500ca085c00685bb027a45d415c896f01ae040c0c180fc8207019410b85bb09ce20ac3d58300800b020c002813702460f24392824d00de079c0d88a54800b040c09a87090de6048c1e480a507a6114c06b817d10de071c0a18004826b092c091806f079203444008015042a020c00f872514a9048e1e4824d0496020c037870f214603d40c98801002a274410a40fd81fa1974701821b1f35040e05283d3001a05b205fc2311285029608180bf0149040e081812307a60afc183824703de04c655b8ab304160402081c00d020640ec006810310c6048c12680170202079c0418e85026a04c40ef410382460f4c1268017111a01ec06886f31566137c40487fd0fae079c036808306f6040c7428a79026a46a44a0838f1555040e091824b06f60f4c1268017111a01ec06886f31566137c40487d7156e040447c81e703d2020c03783c904c6081c09a8147020610a420e83f701c60e445e34169891602a447b83a51fbd035e00682a480cb01d406b800d00c9035e1e481690e4a035c04b83cf01fe293206bc3c90e4a0dec1e9816901ae0c5c0e140d787923974735807b01ae03d437980f914f22aac559826d23e905a605a83c9001a01d448b8a7b00ca0f4c245837b024e030c0b580a702e205bc0b48069049a020c586819313a105c691c81c282d701d40b580171cd505ae03a83c9001a01941bd891709160f4c53d80b502de049c061816a82df11440ad84c082d705a40918e6a82d32aac5598e8509b207fc4048d7d14f101c60388e0f0312031e03a814680e301d42be8b6880cf0184828404b8096157c038802900ce1c6439587810eca031c12b416799ca10da0afc54d02a3304c90786d302a1047e31c8439031a006a01cc4a92266202c41890ad10121eb440a86f9069248d481a815d22ae1a0482f80930d4a177c08f803902be07420b0c1ab036d057e057821c82b7049c1a0834308b21144005815b063e04b42458aad111a2acc26c880b215a26c454d810f221d056e093834308b211242288a33155a24ec4d880f900c2487c2ec8ab2825b188c0b0401f848a007a011c7090045048e00687dc8203005c4d840ff801a346207ac00d1ee9035e0068d12810f477404340d1801a175a043c00d224501ae006806a80df00346e3405d801a1cba018c4550015009e223800a804b01741c94023801a069200bc017063a007200bc06f003a085c03d813d002e0034344845304960f24126891f040222a482b80250e4a019481d88db037a0b341f88aad01f200c401180d50cba106486b8e82802f01bc00e807b002e247c82b401788ae01bc00e891f04960804012844b003a09342298223002e0f740138aad059a021a013c01d049a079c037824b0402080c87a81bf06460b34159817b03da096c0714017824e0a5c22c806f003a0eec068832301022f4419e86f3046204748ff8027240e2b8c5608acd0b46005a013c80d10161fd44188027114210dc31c8a96804f2b645648adb004e2a82068ca8902022acc61b880d0fea02f64508aae81170e340d0406f803a093403790e9003a48e402381f70102072419186f3024e030c8fe84a9101642b419e82cb00822f448ab811d0115021e2f780f880df00741268199001a485c6e3807b02d600742fb828101a2092c57882cb068a0acc097847f02b243ac0b389690a0204b40998579010e2bb403781cf01be02f406b40d1835e07040df8ab3001601ec0cc816b003a067c55b8b0509be2024859824b03de371c126819503221d6c1278579078a034406f827701ad034600e81c1001601ec0df819902d606446e3824d0eb615e4159834500df002c0cf8ab7160a049c55980d115622d6c03740d182be3322045c15d069212a4135886d01a2037a020c27b01d1009602081f9011603d40b4802502e100861a58020818706d40d9812a8037413c449401795ca2a8c4618ad480272b9455189bb0dee2df2007c08f1559002e007800b00860932007c2cd0026002c022800f001a006c03d86bb0d8a1ac4165817303f6110c1a180170332069c1dd86548037010c02282cb00ea1a6400d8e6103d62f74737401b808a) (ReplayFast.packedGroup 6 0x114c50f86810dfe169403381bb007e03c4010881120e9019e2d280170aad01960df8313020e114c093823123fa06d40a4405f8b4a112c2298231159a2b945718aa315aa181c37b874480bb21cc047404b816216948998cd5038a202428b854721661eb402582728083115c003400f94f20cf453b800f13560174020845714fd0176013812714fe011c06f805382ba10ca007c00f150a014c0138a7e801f01740078a7e80bb011c2c4805d0dee29dc5be812680ab128c0dd834902ba2c1c88480930132027a029c34300832a14007c0df008201b402984d5001d010604e87fb050e015453c833d008101762268a7c806706ec0dc8118803f007c019801d1d660146035803b01c100ce00f801d062e3aca00fc2cb00660b04089824d003e0a24790401f89c20b2c005800d016e007c3b3403f95c606ec07b403d80d6003201dc07508aa111c013804509c613841e3886311361c9400e807b04fe3b0410181ff0a0e19541224015938200f409d400981f2029400480a1002a0074519803f00a2123426c880f0b36036c06c84590075014601f845d014a028400a818b1162014201fc0a5007e00240508015003a002c519805d08b2017c03280671399017e311868b1bf2122c26c880f0b36036c01d80d880bb002401f80a501420054005818b0c462ac43458df90916014626c880b215a48cc093403b80c20c3a007c00b001d006637b8589007500560528ab28013029455980471466002455b804f01f1002655b80f900a2002424f84a7141500260dd804714660a342a6801900a213742e58d29101a202c40785870b021b4c2d087f5215a166c00a805d0136027404a865f141622d445b860108961d8c50683e3001101760238a33003201442a6828d0cbe1bfc02e854d1a5216841468435037622d450586010896160c08f8a0c80bb135c0c581808033011c37f8051014a28cc44689d30232225c00c8899136a0ef42a6880f1826197c2cd859f0b42180430480150ec6127c4ce805d01ba0274056805f00ee042c0044051956e114c02380a51466014406289cf13b2110c58c4051956e0294229888d008e28cc028854d05fe013c11684430199014655b804714661534229811900d201442e5406988a6129c4ce40518886114c02385810b0e226400c88970232029455b80691466153444689cb077a325c04b865f0c72203440785a100a21fd42cd84a700ba037404e8015031a02b402f816700ed0296013803f808a007401f409f819e074409f80e7114900e60ae86f7095200e204bc90b134e057c4e9404d87be0ef2008ca390021012638c8049009a10e2048c00b004e011201ec04715d6290c0278ae4800f001c023403b89620a5441d885d22c1001e00389bb004e01144e08589001a04043ed801c800f001c2c480d31381001e26a8119014e00ec04f81271356129c44880070196202c3ea83b306f600f201cc03902121a12047c28b0b4a1e3c8dd853c811b44cc4058831215a20243d681bb0dfe1a048ab9235221e417c81a8ed5219e02640758b4305361e243c38747105e0444308805b80b6484a01cd133101642b40dd8039021a443a02dc63b069644cc4058831101a212c3d1874d10121bfc17e8cbf1c0a29bc0a991bd0bbe03ac2a58d090ef620bc3cd8613054208cc91a401580b6005202ec09d02c900be0008fd508323fba013c4e1089a00bc358804321d20f1c0188457004e01d402e862b028e30540448882805f00bc3828075078e0b0c4b1402f88ae0244063802f089a1c141a18075025a3a1465b808d059a090c047408d811a2ab2048c0c7005e0d0c16782b521f20bbc22a8e84805f1c1404883c708ae04b41a18075011e3a141b890f905e608a40174091812e024410380a5059a2d3a052c70501490246382809105e20adc04b8207014b20d40ea40918122025e03a808e81230dc487c408f803a226a046c6c70bea0b8a044ce85077601aa025c04b01d900fe01f800c810f018c1598f70801f16240064005800a003a03cc00500f10216002808e8107001451f407f800a021202ac00500a9011e002804680fb00140f9406f800a3252036c005196501ae00281988033001400c4069800a2772032c005163d014e0028a00807f001467b403d800a07c201dc005018100ce03a801f00660b0400581db09c2288c1fe84831812076c089824d03c20a243b58dfd1f523eb47ca87c70075007e00f800d007a0774164800d03b6044c61787690e2e00341d6889b006e37da01ec033001a148c0ed8db302ae39ac0f08e610dca398a00fc01f0176007c44d803d22a9007e00f8df7001a02dc73091310ed21c5c01bc00509c203047c383b70309007e00f80b7003e30f4206800d075a02e401b8e66803f226c2fe8c3d058a00f403f8420801b3ebc700801f00ea00143b487171136138400680c0803f007c7928c2b1f5d007e7d78005003e3e4403a889b09c23e64060804d076e20e43e6873305963b4410f85dd058e3e0a00fc0051f22106c1db80c109c2226c01f807c801b0edc5228f98800b0034002801d003e01d405c402f82d202a47f3401f8792007a011c1250145007e00f8005003a0f4c0118689156600bc2538126805f0c8455580f9156e02cc37e80a709ad008e002802f1466007c029830b0045014e1e9802f111a001400e801f05ee28cc55b80f91362)) (q (ReplayFast.packedGroup 6 0x49c0618005000e2b940238001002e0c9c18c808115d6290c2a692710db20544016806505f5001e000833d00fa0004023801f000a000c18c812701860cf493886d90de606fc193813d069a02c42d2800700ca056408e81330012002c254804d0041002e0618aa31036028a003c047000a000c09380c3000e12a402681cc800f00040238017064e2b8c51e854d0059001600080030632049c19e92710de602040028ae519f22aa2002c001000649c436c800500f60c64093833d0db606fc00f812f000e25a415982cd03d2023c01a8159006e01bc099824f00ea038c0f683dd001647f482f880d150e2c8c550400b95462a4c56a87b52331001e000800306320932002c001042e000c18c8081027a006a001c00100160afc1a18003001a01240038ae313760184002400d808e0004001800b057e0d0c0068ae513820044575400d8002085c001800b057e049c1a1833d05660b34007801900fe00344dd80130d5a26ba006c00b057e049c001800f003e012c0f7800d004647f4909801510122a1c47288e100aa2252011ca9307f22b32006c127080a003402382a71545006600080470dee085c09380c3069a02c42d2801b00ba2a8c61d8681046e2a4c8398ad50c72008a00ac047095200344d6808d135d003602384a900b62a1c47288e10071000e0008047024e0d0c19e800315ca014c55440038002011c005816301f601240f48a2b032a0afc166833d0e16049c061834304961144224808504621e940d48559000601cc01b824f21aa01d404a887d01ca0034087921f00ae046c305860315462a7447688e915421e3416982830b4602cc597836f004a1d8a006c9bb20be26ba001c001008e002c0b180fb00920a2c001400b80020d0c005800d062e0c6c00a400d808e00041a1800b15ca27040068aeb002a004647c805d00fe2a62005c00b0022045416182ad05820162009c001008e085c0938343067a26ec4d789ad003612a40464011808e049c126801d0031003e023891512322a9c5718039137d003600080ef00bd002602386f7154e2b6454b868105cd001e00a80070002011c024804f122a246419e8aa70072049a002c2ff00e1000e000812702b6085c00d8451008e08240008231010a00045728909024e043c0618047067a015c61d8aa300261a6c0014001801200042298457027a085c0148083002e03e418e824d0896007c02382cd155a219c5598067238644ca000c00500a20002002c00105860afc00f804300c5000612682cd000a011c0008027007601dc02284e101910006002800100e2093400f824b03de003c04181310016007c00682b30081003e023800b00ee004401e4001803e0004038802b049a079c0f4824b042e195c0188451089211540ad802f0576186401f806f001e022c0f180370126061c0ce81a3020900fe0238cdb007900be0008047007e2ab403c802f083217147e9403f9f023e147bd86690935001612681e9003e011c002808901f23a14041805d1566009c2268aad09c2286c59c80f2800b09341668455111a1124228824d03ce092c023872d007e020c03980f9000a2acc907880d0fea007c0338a89155e119c4508ab107ba072c8aa85ee80cf007c4d083dd017a2a2201fc455008e00fc07c40658d920ae44984063855a0166006806d00b201ac034806300cd012e125804a802300040328f85010e3dea007c011001d006e133801a8043099c010402984ce00a201ec26700790256419800e807700ec0074035806a003a03ec07d001d024e1ab800e811f247c00740838776003a03fc7e1001d01ee6a1800e80ef099c0aa407584b6003a016c02d1e4501ce100800e80df080c007406d805a3c6a035c02d1d5901a60168f1680cf00b46ea4065805a3c6202cc02d1e4d00de82b800e805b024401681db006e044c00e800d06fe01ba01bc02d003a00dc006807503b6055c1d6819a806f00b40248319001100b602c802d0086003418b8050805b007c03a802d006e01941d682c300cd00de01680371c2d00b61618217005a01a403583ad0a9e3702035c3ad1b5901a6016807f1bed00b6161821703b600b413780370dca0eb471d854f1d2500de0ed8217005a09bc3b48717062e01a41d78043008e014401b811680d3010c0cb804680cf36c4754406580862414776405f8226012202cc1db0499013637f91b0809701cc024c1270092012c5214003816216941a686f70006036c39a873721661eb411781d1106209d4090805e800702c42d2834d0dee0164026878f0f662174001827500bf3b54129404d8eb2063c09f910e8097012c0a5801d050e28f2025c00908aa012422681e521d101261a1800880833e147b8800100e2018c7bd402180420022014c00f008e00a401381270082052c1048a3c808300840238029004e003c07c831d007f0174559402980420024023800f08a60c74014813b08ae08c457291331022023a014c00f0042011c0938d8101f100860078041004228f40a580830412049a010c01b09d2001a00dc007064e011c19e800f0b4a112c00b8041069a017c37f802115522b6c48e8aeb124204ec31c80b103760ef400d804d20a22024128802902ea0124196812903a10086007804100be1bfc2d2844b002e0d3401088e9154223b40748aa7077a02c40dd801b0c72202461f81750d3a012a010c00f00ca) (q (ReplayFast.packedGroup 1 0xc002832701ee04ac1a1813b067a049c07480c30d0229cc2298144800b0004001833d068603a409d8047000604ac0198a208007000400183190102) (ReplayFast.packedGroup 0 0x40488003062e0afc16182ad0582007402c4003800643a400040038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31844 : (runProg 6 (evenMask 217) (s31844,get4 s31844 0) p31844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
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
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h32 h38 h78 h86 h88 h90 h94 h100 h102 h104 h108
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31844 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3737,(R Z7755 u98 98),(R u1 Z3 1)⟩,⟨Z949,(R Z5099 u78 78),Z949,Z949⟩,⟨Z2134,Z6124,Z2134,Z2134⟩,⟨Z2968,(R (R Z6804 u68 68) u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z225 65),Z4036,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1179 u88 88),(R (R Z5324 u22 22) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2342,Z6280,Z2342,Z2342⟩,⟨(R u63 Z3128 63),Z6981,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4288 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1418 u26 26),(R Z5604 u32 32),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2531 113),Z6479,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),Z7162,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4793 u22 22) u86 86),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u38 Z1875 38),(R Z5999 u68 68),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u38 Z2756 38),(R Z6664 u116 116),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3517,(R (R Z7509 u88 88) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3774,Z7814,(R u65 Z31 65)⟩,⟨Z975,(R Z5182 u78 78),Z975,Z975⟩,⟨(R u108 Z2166 108),(R Z6158 u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3002,(R Z6861 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4108,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1260 u26 26),(R (R Z5357 u22 22) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2360,(R Z6340 u116 116),Z2360,Z2360⟩,⟨Z3194,(R Z7031 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4311 u22 22) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1436 90),(R Z5747 u32 32),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2547 49),(R Z6547 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3324,(R Z7211 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z750 79),(R Z4917 u78 78),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1931 38),(R Z6028 u68 68),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2811 63),(R Z6706 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3572,(R Z7544 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3843,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z998,(R (R Z5206 u22 22) u86 86),Z998,Z998⟩,⟨(R u108 Z2269 108),(R Z6194 u98 98),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3037 63),Z6897,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4180 u78 78),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5393 u22 22) u86 86),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R (R Z2400 u78 78) u102 102),(R Z6388 u88 88),(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨(R u94 Z3221 94),Z7067,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z573,Z4512,Z573,Z573⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5879,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2633 113),(R Z6572 u99 99),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3405,(R Z7269 u116 116),Z3405,Z3405⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4951 u22 22) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z2006 104),(R Z6064 u98 98),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2866,(R Z6730 u68 68),Z2866,Z2866⟩,⟨Z3639,Z7611,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z158,Z3880,Z158,Z158⟩,⟨(R Z1072 u86 86),(R Z5267 u32 32),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2312,(R Z6223 u116 116),Z2312,Z2312⟩,⟨(R Z3094 u44 44),(R (R Z6949 u88 88) u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4261 u22 22) u86 86),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1367,(R (R Z5412 u22 22) u86 86),Z1367,Z1367⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6438 u116 116),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u127 Z3253 127),(R Z7115 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4720,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5966 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2713 49),Z6607,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3463,(R Z7340 u116 116),Z3463,Z3463⟩⟩,⟨⟨(R Z887 u22 22),(R Z5066 u78 78),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2086,Z6096,Z2086,Z2086⟩,⟨(R u49 Z2927 49),(R Z6763 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3688,Z7674,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R Z7764 u98 98),(R u1 Z18 1)⟩,⟨Z960,(R Z5137 u78 78),Z960,Z960⟩,⟨Z2142,(R Z6134 u99 99),Z2142,Z2142⟩,⟨Z2979,(R (R Z6819 u68 68) u98 98),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z233 65),Z4054,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1189,(R (R (R Z5341 u22 22) u32 32) u86 86),Z1189,Z1189⟩,⟨Z2347,Z6292,Z2347,Z2347⟩,⟨(R u127 Z3152 127),(R Z6997 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z460,(R (R Z4299 u22 22) u86 86),Z460,Z460⟩,⟨(R u90 Z1423 90),Z5640,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2535 113),(R Z6484 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3295 127),(R Z7170 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4797 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1887,(R Z6008 u68 68),Z1887,Z1887⟩,⟨(R u38 Z2767 38),Z6670,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3524,(R (R Z7523 u88 88) u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,Z7839,(R u1 Z36 1)⟩,⟨Z979,(R Z5189 u78 78),Z979,Z979⟩,⟨(R u108 Z2174 108),Z6163,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3008,(R Z6879 u68 68),Z3008,Z3008⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),(R Z4124 u78 78),(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨(R u90 Z1268 90),(R (R Z5362 u22 22) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2364,(R Z6350 u88 88),Z2364,Z2364⟩,⟨(R Z3202 u30 30),(R Z7035 u116 116),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z525 15),Z4344,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1445,(R Z5751 u32 32),Z1445,Z1445⟩,⟨(R u49 Z2551 49),(R Z6556 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3328,Z7226,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z754 79),Z4935,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1941 38),Z6034,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2829,Z6711,Z2829,Z2829⟩,⟨Z3585,(R (R Z7561 u88 88) u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3858,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1020 u68 68) u116 116),Z5235,(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6199 u99 99),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3051 127),Z6901,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4191 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1330 90),(R (R Z5397 u22 22) u86 86),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6396 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3232 63),(R Z7087 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4648,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5942 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2656,(R Z6586 u99 99),Z2656,Z2656⟩,⟨Z3420,Z7288,Z3420,Z3420⟩⟩,⟨⟨(R Z810 u78 78),(R Z5004 u32 32),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6071,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R Z2880 u40 40),(R Z6736 u68 68),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3645,Z7632,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3884,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1130,Z5297,Z1130,Z1130⟩,⟨Z2318,Z6228,Z2318,Z2318⟩,⟨(R u108 Z3100 108),(R Z6955 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4265 u22 22) u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1381,(R (R Z5416 u22 22) u86 86),Z1381,Z1381⟩,⟨(R u49 Z2510 49),Z6446,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),(R Z7131 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4740 u32 32),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5978 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),(R Z6618 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3488,Z7387,Z3488,Z3488⟩⟩,⟨⟨(R u90 Z905 90),(R (R (R Z5073 u22 22) u78 78) u86 86),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2099,Z6102,Z2099,Z2099⟩,⟨(R u113 Z2940 113),(R (R Z6769 u68 68) u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3703,Z7684,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R Z7768 u98 98),(R u65 Z22 65)⟩,⟨Z966,(R (R Z5144 u32 32) u78 78),Z966,Z966⟩,⟨Z2146,Z6139,Z2146,Z2146⟩,⟨(R Z2989 u26 26),(R (R Z6840 u68 68) u98 98),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z247,Z4064,Z247,Z247⟩,⟨(R (R Z1204 u22 22) u32 32),(R (R Z5347 u22 22) u86 86),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2352,(R Z6310 u98 98),Z2352,Z2352⟩,⟨(R u127 Z3163 127),(R Z7005 u99 99),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4303 u22 22) u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1427,(R Z5730 u32 32),Z1427,Z1427⟩,⟨(R u113 Z2539 113),Z6492,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3300 127),Z7176,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4853 u32 32),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1917,(R (R Z6018 u68 68) u116 116),Z1917,Z1917⟩,⟨(R Z2800 u102 102),Z6694,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3545,(R (R Z7529 u88 88) u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,Z7851,(R u1 Z40 1)⟩,⟨Z983,(R (R Z5196 u22 22) u86 86),Z983,Z983⟩,⟨(R Z2187 u98 98),Z6170,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3012,(R Z6883 u68 68),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4128 u22 22) u78 78) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1318 90),(R (R (R Z5368 u22 22) u32 32) u86 86),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u38 Z2368 38),(R (R Z6363 u88 88) u98 98),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u94 Z3212 94),Z7047,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z544 79),Z4440,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1470 u30 30),Z5838,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6562 u98 98),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3357,(R Z7251 u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4941 u22 22) u32 32) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z6047 u88 88),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u127 Z2841 127),(R Z6715 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3593,(R (R Z7565 u88 88) u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3864,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1037,Z5254,Z1037,Z1037⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6204,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u127 Z3062 127),Z6913,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z356,Z4228,Z356,Z356⟩,⟨(R u90 Z1334 90),(R (R Z5401 u22 22) u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6411 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3238 63),(R Z7093 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u108 Z601 108),Z4664,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5955 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2670 u36 36),(R (R Z6591 u99 99) u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3437,(R Z7307 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5009 u32 32),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2066 104),Z6080,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2885 u40 40),(R Z6747 u68 68),(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3665,(R Z7648 u98 98),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3976,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1148,Z5309,Z1148,Z1148⟩,⟨Z2328,Z6242,Z2328,Z2328⟩,⟨Z3110,Z6970,Z3110,Z3110⟩⟩,⟨⟨Z429,(R (R (R Z4269 u22 22) u32 32) u86 86),Z429,Z429⟩,⟨Z1390,(R Z5461 u32 32),Z1390,Z1390⟩,⟨(R u49 Z2518 49),(R Z6456 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),(R Z7136 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z669 u78 78),(R (R Z4768 u22 22) u86 86),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1783,(R Z5984 u68 68),Z1783,Z1783⟩,⟨(R u113 Z2738 113),Z6624,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3495,(R Z7489 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z922,(R (R (R Z5080 u22 22) u78 78) u86 86),Z922,Z922⟩,⟨Z2108,Z6110,Z2108,Z2108⟩,⟨(R u113 Z2952 113),(R Z6789 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3716,(R (R Z7733 u98 98) u99 99),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3767,Z7804,(R u65 Z27 65)⟩,⟨Z971,(R Z5168 u78 78),Z971,Z971⟩,⟨Z2156,Z6148,Z2156,Z2156⟩,⟨(R u90 Z2995 90),(R (R Z6846 u68 68) u98 98),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z258,(R Z4079 u32 32),Z258,Z258⟩,⟨Z1247,(R (R Z5351 u22 22) u86 86),Z1247,Z1247⟩,⟨(R u38 Z2356 38),Z6320,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3177,Z7014,Z3177,Z3177⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4307 u22 22) u86 86),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1432 90),(R Z5739 u32 32),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2543 49),(R Z6538 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3319,(R Z7203 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z746 79),Z4879,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1922 u102 102),(R Z6023 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6700,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3555,(R (R Z7537 u88 88) u99 99),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z987,(R (R Z5202 u22 22) u86 86),Z987,Z987⟩,⟨(R Z2214 u44 44),Z6182,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3024 63),(R Z6891 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4160 u78 78),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1322 90),(R (R (R Z5372 u22 22) u32 32) u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z6372 u88 88),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3217,(R Z7058 u98 98),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z557 79),Z4468,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1482 94),Z5849,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2597 49),(R Z6567 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3394,(R Z7256 u98 98),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4947 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1990,Z6055,Z1990,Z1990⟩,⟨Z2855,(R Z6723 u68 68),Z2855,Z2855⟩,⟨Z3620,(R (R Z7588 u98 98) u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z146,Z3874,Z146,Z146⟩,⟨Z1064,(R Z5261 u32 32),Z1064,Z1064⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6218,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3073,Z6934,Z3073,Z3073⟩⟩,⟨⟨(R Z377 u40 40),Z4252,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1349,(R (R Z5406 u22 22) u86 86),Z1349,Z1349⟩,⟨(R (R Z2476 u40 40) u44 44),Z6426,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3249 127),(R Z7109 u99 99),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z612 u68 68),Z4692,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u94 Z1645 94),(R Z5960 u68 68),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2700,(R Z6596 u99 99),Z2700,Z2700⟩,⟨Z3456,(R (R Z7317 u88 88) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5050,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2076 104),(R Z6090 u116 116),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2912,(R (R Z6754 u68 68) u98 98),Z2912,Z2912⟩,⟨Z3682,(R Z7658 u99 99),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3992,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1168,(R (R (R Z5316 u22 22) u32 32) u86 86),Z1168,Z1168⟩,⟨Z2338,(R Z6256 u98 98),Z2338,Z2338⟩,⟨Z3124,Z6976,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4282 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1402,Z5595,Z1402,Z1402⟩,⟨(R u113 Z2527 113),Z6464,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),Z7150,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z689,(R (R Z4787 u22 22) u86 86),Z689,Z689⟩,⟨(R Z1789 u36 36),(R (R Z5994 u68 68) u99 99),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2745 113),Z6659,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3501,(R Z7500 u88 88),Z3501,Z3501⟩⟩,⟨⟨Z939,(R (R (R Z5084 u22 22) u78 78) u86 86),Z939,Z939⟩,⟨Z2121,(R Z6116 u88 88),Z2121,Z2121⟩,⟨(R u113 Z2958 113),(R (R (R Z6797 u68 68) u88 88) u99 99),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3722,(R Z7744 u98 98),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R (R Z7756 u98 98) u116 116),(R u1 Z5 1)⟩,⟨Z950,(R Z5115 u78 78),Z950,Z950⟩,⟨Z2135,(R Z6130 u98 98),Z2135,Z2135⟩,⟨Z2971,(R (R Z6805 u68 68) u88 88),Z2971,Z2971⟩⟩,⟨⟨(R u65 Z226 65),Z4040,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1180 u88 88),(R (R Z5325 u22 22) u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2343,(R Z6282 u116 116),Z2343,Z2343⟩,⟨(R u63 Z3137 63),(R (R Z6992 u98 98) u99 99),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4292 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5605 u32 32),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u113 Z2532 113),Z6480,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),(R Z7167 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4794 u22 22) u86 86),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u38 Z1879 38),(R Z6000 u68 68),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u38 Z2761 38),Z6666,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3519,(R Z7510 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,(R Z7815 u116 116),(R u65 Z32 65)⟩,⟨Z976,(R Z5183 u78 78),Z976,Z976⟩,⟨Z2168,(R Z6159 u116 116),Z2168,Z2168⟩,⟨(R u90 Z3004 90),(R Z6870 u68 68),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4112,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1262 90),(R (R Z5359 u22 22) u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2361,Z6344,Z2361,Z2361⟩,⟨Z3198,Z7032,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4312 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1437,(R Z5748 u32 32),Z1437,Z1437⟩,⟨(R u49 Z2548 49),(R Z6548 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3325,(R (R Z7212 u88 88) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4921 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1932 38),Z6030,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z2814 63),(R Z6707 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3575,(R Z7545 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3847,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R (R Z1017 u68 68) u88 88),(R (R Z5207 u22 22) u86 86),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z6195 u98 98),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u127 Z3045 127),(R Z6898 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4184 u78 78),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R (R Z5394 u22 22) u86 86),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2401,(R (R Z6390 u88 88) u116 116),Z2401,Z2401⟩,⟨(R u94 Z3222 94),(R Z7083 u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z576,Z4628,Z576,Z576⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5886,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2635 113),(R Z6578 u99 99),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3413,Z7270,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z792 79),(R Z4955 u32 32),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z2007 104),(R Z6066 u99 99),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2870,(R Z6731 u68 68),Z2870,Z2870⟩,⟨Z3641,Z7629,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3881,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1074 u86 86),Z5288,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2313,(R Z6224 u116 116),Z2313,Z2313⟩,⟨(R Z3095 u44 44),(R (R Z6950 u88 88) u99 99),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z4262 u22 22) u86 86),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1375,(R (R Z5413 u22 22) u86 86),Z1375,Z1375⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6440 u116 116),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u127 Z3254 127),Z7116,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4732,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5970 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2717 49),Z6608,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3464,Z7341,Z3464,Z3464⟩⟩,⟨⟨(R Z888 u26 26),(R Z5069 u78 78),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2087,Z6098,Z2087,Z2087⟩,⟨(R u49 Z2929 49),(R (R Z6765 u68 68) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3697,Z7677,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R Z7765 u98 98),(R u65 Z19 65)⟩,⟨Z961,(R (R Z5141 u32 32) u78 78),Z961,Z961⟩,⟨Z2143,(R Z6135 u99 99),Z2143,Z2143⟩,⟨Z2982,(R Z6821 u68 68),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z237 65),Z4056,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1192,(R (R Z5344 u22 22) u86 86),Z1192,Z1192⟩,⟨Z2348,(R Z6294 u88 88),Z2348,Z2348⟩,⟨(R u127 Z3153 127),(R (R Z6998 u98 98) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z466,(R (R Z4300 u22 22) u86 86),Z466,Z466⟩,⟨(R u90 Z1424 90),Z5697,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2536 113),Z6486,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3297 127),(R Z7171 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4798 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1891,(R Z6014 u68 68),Z1891,Z1891⟩,⟨(R Z2775 u22 22),Z6672,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3525,(R (R Z7525 u88 88) u98 98),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,(R Z7841 u116 116),(R u1 Z37 1)⟩,⟨Z980,(R Z5192 u78 78),Z980,Z980⟩,⟨(R u108 Z2175 108),Z6164,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u90 Z3009 90),(R Z6880 u68 68),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z300,(R (R (R Z4125 u22 22) u78 78) u86 86),Z300,Z300⟩,⟨Z1287,(R (R (R Z5365 u22 22) u32 32) u86 86),Z1287,Z1287⟩,⟨(R u38 Z2365 38),(R Z6354 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R Z3203 u30 30),Z7036,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z531 15),Z4356,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1466,Z5818,Z1466,Z1466⟩,⟨(R u113 Z2572 113),(R (R Z6558 u98 98) u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3351,(R Z7235 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4937 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1942 38),Z6035,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2834 127),Z6712,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3587,(R Z7562 u88 88),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z5236 u32 32),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6200 u99 99),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3056 127),(R Z6903 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4192 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z5398 u22 22) u86 86),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6398 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3233 63),(R Z7089 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4653,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5943 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2658,(R Z6587 u99 99),Z2658,Z2658⟩,⟨Z3432,(R Z7290 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5006 u32 32),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6072,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R Z2882 u40 40),(R (R Z6738 u68 68) u98 98),(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3649,(R (R Z7643 u98 98) u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3885,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1132,Z5300,Z1132,Z1132⟩,⟨Z2319,Z6230,Z2319,Z2319⟩,⟨Z3101,(R (R Z6956 u88 88) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4266 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1382,(R (R Z5417 u22 22) u86 86),Z1382,Z1382⟩,⟨(R u49 Z2511 49),Z6448,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),(R Z7133 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4747,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u38 Z1730 38),(R Z5980 u68 68),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2731 113),(R Z6620 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3489,(R (R Z7408 u88 88) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u90 Z910 90),(R (R (R Z5075 u22 22) u78 78) u86 86),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2104,Z6103,Z2104,Z2104⟩,⟨(R u113 Z2943 113),(R (R Z6776 u68 68) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3704,(R Z7685 u116 116),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R Z7785 u99 99),(R u65 Z23 65)⟩,⟨Z967,(R (R Z5145 u32 32) u78 78),Z967,Z967⟩,⟨Z2153,Z6140,Z2153,Z2153⟩,⟨(R Z2990 u26 26),(R (R Z6842 u68 68) u98 98),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z249,Z4072,Z249,Z249⟩,⟨(R Z1205 u22 22),(R (R Z5348 u22 22) u86 86),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u38 Z2353 38),(R Z6311 u98 98),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3164 127),(R Z7008 u99 99),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4304 u22 22) u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1428,(R Z5734 u32 32),Z1428,Z1428⟩,⟨(R u113 Z2540 113),(R (R Z6534 u98 98) u99 99),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3316,(R Z7178 u98 98),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z743 79),(R Z4855 u32 32),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1918 u102 102),(R (R Z6019 u68 68) u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2801 u86 86),Z6695,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3546,(R (R Z7530 u88 88) u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R Z7852 u116 116),(R u1 Z41 1)⟩,⟨Z984,(R (R (R Z5197 u22 22) u32 32) u86 86),Z984,Z984⟩,⟨Z2189,Z6174,Z2189,Z2189⟩,⟨Z3018,Z6884,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z309 15),(R Z4132 u78 78),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R (R Z5369 u22 22) u32 32) u86 86),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2377,(R (R Z6364 u88 88) u98 98),Z2377,Z2377⟩,⟨(R u94 Z3213 94),(R Z7050 u116 116),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z545 79),Z4448,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1471 u30 30),Z5839,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2594,(R Z6563 u98 98),Z2594,Z2594⟩,⟨Z3359,(R Z7253 u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4944 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z6048 u88 88),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u127 Z2847 127),(R (R Z6717 u68 68) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3595,(R Z7566 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1038,Z5255,Z1038,Z1038⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6210,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u127 Z3063 127),Z6915,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z359,Z4230,Z359,Z359⟩,⟨(R u90 Z1338 90),(R (R Z5402 u22 22) u86 86),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6412 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3241 63),(R Z7094 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u108 Z604 108),Z4672,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5956 u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2671 u36 36),(R (R Z6592 u99 99) u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3443,(R Z7308 u88 88),Z3443,Z3443⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5010 u32 32),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6085,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u104 Z2888 104),(R Z6748 u68 68),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3670,(R (R Z7649 u98 98) u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z3986 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1153,Z5311,Z1153,Z1153⟩,⟨Z2329,Z6246,Z2329,Z2329⟩,⟨(R u108 Z3113 108),(R Z6972 u98 98),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4270 u22 22) u32 32) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,Z5499,Z1392,Z1392⟩,⟨(R u49 Z2524 49),(R Z6458 u99 99),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,(R Z7144 u99 99),Z3264,Z3264⟩⟩,⟨⟨Z676,(R Z4773 u32 32),Z676,Z676⟩,⟨(R Z1786 u36 36),(R (R Z5990 u68 68) u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2739 113),Z6626,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3496,(R (R Z7491 u88 88) u98 98),Z3496,Z3496⟩⟩,⟨⟨Z926,(R (R (R Z5081 u22 22) u78 78) u86 86),Z926,Z926⟩,⟨Z2109,Z6112,Z2109,Z2109⟩,⟨(R u113 Z2953 113),(R (R Z6793 u68 68) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3718,(R (R Z7737 u98 98) u99 99),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3769,(R Z7805 u116 116),(R u65 Z28 65)⟩,⟨Z972,(R Z5173 u78 78),Z972,Z972⟩,⟨(R Z2159 u44 44),Z6154,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2997,(R (R Z6847 u68 68) u98 98),Z2997,Z2997⟩⟩,⟨⟨(R u38 Z260 38),Z4092,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1248,(R (R (R Z5352 u22 22) u32 32) u86 86),Z1248,Z1248⟩,⟨(R u38 Z2357 38),Z6334,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3182,Z7015,Z3182,Z3182⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4308 u22 22) u86 86),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u90 Z1433 90),(R Z5740 u32 32),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2544 49),(R Z6539 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3320,(R (R Z7205 u88 88) u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4905 u22 22) u78 78) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,(R Z6024 u68 68),Z1923,Z1923⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6702 u116 116),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3559,(R (R Z7538 u88 88) u99 99),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3831,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z988,(R (R Z5203 u22 22) u86 86),Z988,Z988⟩,⟨(R u108 Z2218 108),Z6184,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3025 63),(R Z6892 u99 99),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4168 u78 78),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1323 90),(R (R Z5390 u22 22) u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2397 u78 78),(R Z6378 u88 88),(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨(R u94 Z3218 94),Z7060,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z562,Z4484,Z562,Z562⟩,⟨Z1499,Z5853,Z1499,Z1499⟩,⟨(R u49 Z2598 49),(R Z6568 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3395,(R Z7261 u99 99),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4948 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1998 u40 40),Z6056,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2859,(R Z6727 u68 68),Z2859,Z2859⟩,⟨Z3632,(R (R Z7594 u98 98) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z147,Z3875,Z147,Z147⟩,⟨Z1065,(R Z5264 u32 32),Z1065,Z1065⟩,⟨(R u108 Z2291 108),Z6219,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3082,Z6942,Z3082,Z3082⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z4254 u22 22) u86 86),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1356,(R (R Z5407 u22 22) u86 86),Z1356,Z1356⟩,⟨(R Z2477 u44 44),Z6434,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3250 127),Z7110,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z618,Z4696,Z618,Z618⟩,⟨(R Z1657 u88 88),(R Z5962 u68 68),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2701 49),(R Z6598 u99 99),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3458,(R Z7318 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z864,(R (R (R Z5057 u22 22) u78 78) u86 86),Z864,Z864⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6091 u116 116),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u49 Z2917 49),(R Z6760 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3683,Z7663,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4000,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1171,(R (R Z5319 u22 22) u86 86),Z1171,Z1171⟩,⟨Z2339,(R Z6260 u99 99),Z2339,Z2339⟩,⟨(R u63 Z3125 63),Z6978,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4284 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,(R Z5600 u32 32),Z1403,Z1403⟩,⟨(R u113 Z2528 113),Z6470,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),Z7151,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z692 u30 30),(R (R (R Z4788 u22 22) u32 32) u86 86),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1871,(R (R Z5995 u68 68) u99 99),Z1871,Z1871⟩,⟨Z2750,Z6660,Z2750,Z2750⟩,⟨Z3503,(R (R Z7502 u88 88) u98 98),Z3503,Z3503⟩⟩,⟨⟨Z940,(R (R (R Z5085 u22 22) u78 78) u86 86),Z940,Z940⟩,⟨Z2130,Z6118,Z2130,Z2130⟩,⟨Z2961,(R (R Z6798 u68 68) u88 88),Z2961,Z2961⟩,⟨Z3724,(R (R Z7745 u98 98) u116 116),Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3741,(R Z7758 u98 98),(R u1 Z7 1)⟩,⟨Z951,(R (R Z5116 u32 32) u78 78),Z951,Z951⟩,⟨Z2136,(R Z6131 u98 98),Z2136,Z2136⟩,⟨Z2976,(R (R Z6808 u68 68) u98 98),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z227 65),Z4048,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1181,(R (R Z5326 u22 22) u86 86),Z1181,Z1181⟩,⟨Z2344,Z6290,Z2344,Z2344⟩,⟨(R u63 Z3140 63),(R Z6993 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z455,(R (R Z4296 u22 22) u86 86),Z455,Z455⟩,⟨(R u90 Z1421 90),(R Z5606 u32 32),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2533 113),(R Z6482 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3293 127),Z7168,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4795 u22 22) u86 86),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u38 Z1881 38),(R Z6006 u68 68),(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨Z2764,Z6667,Z2764,Z2764⟩,⟨Z3521,(R Z7511 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,(R Z7816 u116 116),(R u65 Z34 65)⟩,⟨Z977,(R Z5186 u78 78),Z977,Z977⟩,⟨Z2169,(R Z6160 u116 116),Z2169,Z2169⟩,⟨(R u90 Z3006 90),(R Z6873 u68 68),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),Z4120,(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨(R u90 Z1264 90),(R (R Z5360 u22 22) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u38 Z2362 38),Z6346,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R Z3200 u30 30),Z7033,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z519 15),Z4320,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1438,(R Z5749 u32 32),Z1438,Z1438⟩,⟨(R u49 Z2549 49),(R Z6554 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3326,(R Z7213 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z752 79),Z4922,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1933 38),Z6031,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2815 63),(R Z6708 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3578,(R Z7553 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z88,Z3848,Z88,Z88⟩,⟨(R (R Z1018 u88 88) u116 116),Z5209,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u108 Z2271 108),(R Z6196 u98 98),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3049 127),Z6899,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4188 u78 78),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1328 90),(R (R Z5395 u22 22) u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6391 u88 88) u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3223 94),(R (R Z7085 u88 88) u98 98),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z579,Z4632,Z579,Z579⟩,⟨(R u94 (R (R Z1550 u78 78) u86 86) 94),(R Z5915 u98 98),(R u94 (R (R Z1550 u78 78) u86 86) 94),(R u94 (R (R Z1550 u78 78) u86 86) 94)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6579 u99 99),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3417,Z7282,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z793 79),(R Z4980 u32 32),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2029 u99 99),(R Z6067 u99 99),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2872,(R Z6732 u68 68),Z2872,Z2872⟩,⟨Z3642,(R Z7630 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3882,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1075,Z5295,Z1075,Z1075⟩,⟨Z2314,Z6226,Z2314,Z2314⟩,⟨(R Z3096 u44 44),(R Z6951 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z406,(R (R Z4263 u22 22) u86 86),Z406,Z406⟩,⟨Z1376,(R (R Z5414 u22 22) u86 86),Z1376,Z1376⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6442,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u127 Z3256 127),Z7117,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z643,(R Z4733 u78 78),Z643,Z643⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5974 u68 68) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2718 49),Z6615,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3465,(R Z7356 u98 98),Z3465,Z3465⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5070 u78 78),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2095,Z6099,Z2095,Z2095⟩,⟨(R u49 Z2930 49),(R Z6766 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3699,(R Z7682 u116 116),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R (R Z7766 u98 98) u116 116),(R u65 Z20 65)⟩,⟨Z964,(R (R Z5142 u32 32) u78 78),Z964,Z964⟩,⟨Z2144,(R Z6136 u99 99),Z2144,Z2144⟩,⟨Z2986,(R (R Z6826 u68 68) u116 116),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4058 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1201,(R (R Z5345 u22 22) u86 86),Z1201,Z1201⟩,⟨(R u38 Z2350 38),Z6298,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3154 127),(R Z6999 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z470,(R (R Z4301 u22 22) u86 86),Z470,Z470⟩,⟨Z1425,Z5707,Z1425,Z1425⟩,⟨(R u113 Z2537 113),Z6487,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3298 127),Z7172,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4802 u32 32),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1897,(R Z6015 u68 68),Z1897,Z1897⟩,⟨Z2781,(R Z6691 u116 116),Z2781,Z2781⟩,⟨Z3536,(R (R Z7527 u88 88) u98 98),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,(R Z7849 u116 116),(R u1 Z38 1)⟩,⟨Z981,(R (R Z5193 u22 22) u86 86),Z981,Z981⟩,⟨(R u108 Z2178 108),Z6166,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u90 Z3010 90),(R (R Z6881 u68 68) u116 116),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z302 15),(R (R (R Z4126 u22 22) u78 78) u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R (R Z5366 u22 22) u32 32) u86 86),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u38 Z2366 38),(R Z6356 u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3208,(R Z7039 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z539 79),Z4360,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1467,Z5819,Z1467,Z1467⟩,⟨(R u113 Z2574 113),(R (R Z6559 u98 98) u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3352,Z7236,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4939 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1943 38),Z6036,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2837 127),(R Z6713 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3589,(R Z7563 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),Z5243,(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6202,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u127 Z3057 127),(R Z6907 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z353,Z4204,Z353,Z353⟩,⟨(R u94 (R u90 Z1332 90) 94),(R (R Z5399 u22 22) u86 86),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6399 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3234 63),(R Z7091 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4657,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5951,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2665,(R Z6588 u99 99),Z2665,Z2665⟩,⟨Z3434,(R Z7291 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5007 u32 32),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2064 104),Z6078,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2883 u40 40),(R Z6742 u68 68),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3651,(R Z7644 u98 98),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z194,Z3886,Z194,Z194⟩,⟨Z1133,Z5307,Z1133,Z1133⟩,⟨Z2326,Z6231,Z2326,Z2326⟩,⟨(R u108 Z3107 108),(R Z6957 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4267 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1387,(R Z5432 u32 32),Z1387,Z1387⟩,⟨(R u49 Z2514 49),(R Z6454 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),(R (R Z7134 u98 98) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4752 u22 22) u78 78) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1736 u36 36),(R Z5982 u68 68),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2732 113),Z6622,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3491,(R Z7424 u98 98),Z3491,Z3491⟩⟩,⟨⟨(R Z913 u86 86),(R (R (R Z5076 u22 22) u78 78) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2105,Z6104,Z2105,Z2105⟩,⟨(R u113 Z2946 113),(R Z6778 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3706,(R Z7686 u116 116),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R Z7792 u99 99),(R u65 Z24 65)⟩,⟨Z969,(R (R Z5146 u32 32) u78 78),Z969,Z969⟩,⟨Z2154,Z6146,Z2154,Z2154⟩,⟨(R Z2991 u26 26),(R (R Z6844 u68 68) u98 98),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u38 Z251 38),Z4076,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z5349 u22 22) u86 86),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2354,(R Z6312 u98 98),Z2354,Z2354⟩,⟨(R u127 Z3165 127),Z7012,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4305 u22 22) u86 86),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1429,(R Z5735 u32 32),Z1429,Z1429⟩,⟨Z2541,(R (R Z6535 u98 98) u99 99),Z2541,Z2541⟩,⟨Z3317,(R Z7185 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z744 79),(R Z4856 u32 32),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1919 u102 102),(R (R Z6020 u68 68) u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6696,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3547,(R (R Z7535 u88 88) u99 99),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3828,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z985,(R (R Z5200 u22 22) u86 86),Z985,Z985⟩,⟨Z2203,(R Z6178 u88 88),Z2203,Z2203⟩,⟨(R u63 Z3019 63),(R Z6887 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4145 u32 32) u78 78),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R (R Z5370 u22 22) u32 32) u86 86),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2380,(R (R Z6366 u88 88) u99 99),Z2380,Z2380⟩,⟨Z3214,Z7052,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z550 79),Z4456,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1480 94),Z5842,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2595 49),(R Z6564 u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3392,(R (R Z7254 u98 98) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4945 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u38 Z1950 38) u40 40),Z6050,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u127 Z2850 127),(R Z6719 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3596,(R Z7575 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1046 u22 22),Z5257,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6211,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3068,Z6920,Z3068,Z3068⟩⟩,⟨⟨Z365,Z4234,Z365,Z365⟩,⟨Z1341,(R (R Z5404 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2454,(R Z6414 u99 99),Z2454,Z2454⟩,⟨(R u63 Z3247 63),Z7106,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u108 Z607 108),Z4680,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5958 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2672 u36 36),(R Z6594 u99 99),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3451,(R (R Z7310 u88 88) u98 98),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5035,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6087,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u104 Z2899 104),(R (R Z6750 u68 68) u88 88),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3672,(R Z7650 u98 98),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z3987 u22 22) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1154,(R (R Z5314 u22 22) u86 86),Z1154,Z1154⟩,⟨Z2330,(R Z6254 u98 98),Z2330,Z2330⟩,⟨(R u108 Z3116 108),(R Z6973 u99 99),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4271 u22 22) u32 32) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1393,Z5502,Z1393,Z1393⟩,⟨(R u113 Z2525 113),(R Z6459 u99 99),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),Z7148,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z678,(R (R Z4784 u22 22) u86 86),Z678,Z678⟩,⟨(R Z1787 u36 36),(R (R Z5991 u68 68) u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2743 113),Z6627,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3498,(R (R Z7492 u88 88) u99 99),Z3498,Z3498⟩⟩,⟨⟨Z934,(R (R (R Z5082 u22 22) u78 78) u86 86),Z934,Z934⟩,⟨Z2110,(R Z6114 u88 88),Z2110,Z2110⟩,⟨(R u113 Z2955 113),(R (R Z6794 u68 68) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3719,(R (R (R Z7738 u98 98) u99 99) u116 116),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3771,(R Z7812 u116 116),(R u65 Z29 65)⟩,⟨Z973,(R Z5174 u78 78),Z973,Z973⟩,⟨(R u108 Z2163 108),Z6155,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u90 Z2998 90),(R Z6859 u68 68),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u38 Z262 38),Z4096,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1254,(R (R Z5355 u22 22) u86 86),Z1254,Z1254⟩,⟨Z2358,Z6336,Z2358,Z2358⟩,⟨Z3185,Z7023,Z3185,Z3185⟩⟩,⟨⟨Z512,(R (R Z4309 u22 22) u86 86),Z512,Z512⟩,⟨(R u90 Z1434 90),(R Z5741 u32 32),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2545 49),(R Z6540 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3321,(R (R Z7206 u88 88) u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4910 u32 32) u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1929 38),(R Z6026 u68 68),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2806,(R Z6703 u116 116),Z2806,Z2806⟩,⟨Z3560,(R Z7542 u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3832,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z989,(R (R Z5204 u22 22) u86 86),Z989,Z989⟩,⟨(R u108 Z2219 108),Z6186,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3031 63),Z6893,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4172 u78 78),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1324 90),(R (R Z5391 u22 22) u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z6379 u88 88),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u94 Z3219 94),Z7062,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z565,Z4496,Z565,Z565⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5865,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u49 Z2609 49),(R Z6570 u99 99),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3397,(R Z7263 u99 99),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z789 79),(R (R Z4949 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2001 u40 40),(R Z6062 u98 98),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2860,(R (R Z6728 u68 68) u116 116),Z2860,Z2860⟩,⟨Z3633,(R Z7596 u98 98),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z152,Z3878,Z152,Z152⟩,⟨(R Z1070 u86 86),(R Z5265 u32 32),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2295,Z6220,Z2295,Z2295⟩,⟨Z3086,(R Z6943 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R Z379 u40 40),(R (R Z4255 u22 22) u86 86),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1364,(R (R Z5408 u22 22) u86 86),Z1364,Z1364⟩,⟨(R Z2478 u40 40),Z6435,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3251 127),Z7112,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4708,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1659,(R Z5963 u68 68),Z1659,Z1659⟩,⟨(R u49 Z2706 49),(R Z6599 u99 99),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3460,(R Z7319 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5060 u78 78),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2083,(R Z6092 u116 116),Z2083,Z2083⟩,⟨(R u49 Z2920 49),(R (R Z6761 u68 68) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3684,(R Z7664 u116 116),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4024,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1176 u88 88),(R (R Z5320 u22 22) u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2340,Z6270,Z2340,Z2340⟩,⟨(R u63 Z3126 63),(R Z6979 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4285 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1404,(R Z5601 u32 32),Z1404,Z1404⟩,⟨(R u113 Z2529 113),Z6472,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3270 63),Z7159,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z693,(R (R Z4791 u22 22) u86 86),Z693,Z693⟩,⟨(R u38 Z1873 38),(R (R Z5996 u68 68) u99 99),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2753,(R Z6662 u116 116),Z2753,Z2753⟩,⟨Z3505,(R Z7504 u88 88),Z3505,Z3505⟩⟩,⟨⟨Z941,(R (R (R Z5086 u22 22) u78 78) u86 86),Z941,Z941⟩,⟨Z2131,Z6120,Z2131,Z2131⟩,⟨Z2965,(R (R Z6802 u68 68) u88 88),Z2965,Z2965⟩,⟨Z3733,(R Z7746 u98 98),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R (R Z7763 u98 98) u116 116),(R u1 Z9 1)⟩,⟨Z952,(R Z5124 u78 78),Z952,Z952⟩,⟨Z2141,(R Z6132 u98 98),Z2141,Z2141⟩,⟨Z2977,(R Z6817 u68 68),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z232 65),(R Z4052 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1188,(R (R Z5340 u22 22) u86 86),Z1188,Z1188⟩,⟨Z2345,Z6291,Z2345,Z2345⟩,⟨(R u127 Z3151 127),(R Z6995 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z459,(R (R Z4298 u22 22) u86 86),Z459,Z459⟩,⟨(R u90 Z1422 90),Z5639,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2534 113),(R Z6483 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3294 127),Z7169,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4796 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1886,(R Z6007 u68 68),Z1886,Z1886⟩,⟨(R u38 Z2765 38),Z6668,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3522,(R (R (R Z7522 u88 88) u98 98) u99 99),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z35,Z3797,Z7817,Z35⟩,⟨Z978,(R Z5188 u78 78),Z978,Z978⟩,⟨Z2172,Z6162,Z2172,Z2172⟩,⟨(R u90 Z3007 90),(R (R Z6878 u68 68) u116 116),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R Z4122 u78 78),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R u90 Z1265 90),(R (R Z5361 u22 22) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u38 Z2363 38),Z6347,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R Z3201 u30 30),(R Z7034 u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z524 15),Z4340,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1439,(R Z5750 u32 32),Z1439,Z1439⟩,⟨(R u49 Z2550 49),(R Z6555 u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3327,(R Z7214 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z753 79),(R Z4926 u32 32),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1934 38),Z6032,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z2826 63),Z6710,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3579,(R Z7556 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R Z5211 u32 32),(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6198 u99 99),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3050 127),Z6900,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4190 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1329 90),(R (R Z5396 u22 22) u86 86),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6394 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3224,(R (R Z7086 u88 88) u99 99),Z3224,Z3224⟩⟩,⟨⟨(R Z587 u44 44),Z4636,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1553,(R Z5918 u99 99),Z1553,Z1553⟩,⟨Z2652,(R Z6580 u99 99),Z2652,Z2652⟩,⟨Z3418,(R Z7287 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z794 79),Z4989,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6068 u99 99),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2874,(R (R Z6734 u68 68) u88 88),Z2874,Z2874⟩,⟨Z3644,(R Z7631 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3883,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1129,Z5296,Z1129,Z1129⟩,⟨Z2315,Z6227,Z2315,Z2315⟩,⟨(R Z3097 u44 44),(R Z6953 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4264 u22 22) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1377,(R (R Z5415 u22 22) u86 86),Z1377,Z1377⟩,⟨(R u49 Z2509 49),Z6444,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),(R Z7129 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4735 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5976 u68 68) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),Z6616,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3467,(R Z7361 u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u90 Z904 90),(R Z5072 u78 78),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2096,Z6100,Z2096,Z2096⟩,⟨(R u49 Z2932 49),(R Z6767 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3701,Z7683,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R (R Z7767 u98 98) u116 116),(R u65 Z21 65)⟩,⟨Z965,(R (R Z5143 u32 32) u78 78),Z965,Z965⟩,⟨Z2145,Z6138,Z2145,Z2145⟩,⟨(R Z2987 u26 26),(R Z6827 u68 68),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4060 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5346 u22 22) u86 86),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2351,Z6302,Z2351,Z2351⟩,⟨(R u127 Z3162 127),(R Z7000 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z472,(R (R Z4302 u22 22) u86 86),Z472,Z472⟩,⟨Z1426,(R Z5725 u32 32),Z1426,Z1426⟩,⟨(R u113 Z2538 113),Z6490,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3299 127),(R Z7174 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4827 u32 32),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1912,(R Z6016 u68 68),Z1912,Z1912⟩,⟨Z2790,(R Z6692 u116 116),Z2790,Z2790⟩,⟨Z3542,(R (R (R Z7528 u88 88) u98 98) u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3820,(R Z7850 u116 116),(R u1 Z39 1)⟩,⟨Z982,(R (R Z5195 u22 22) u86 86),Z982,Z982⟩,⟨Z2181,Z6168,Z2181,Z2181⟩,⟨(R u90 Z3011 90),(R (R Z6882 u68 68) u116 116),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z4127 u22 22) u78 78) u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1316 90),(R (R (R Z5367 u22 22) u32 32) u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2367,(R (R Z6362 u88 88) u98 98),Z2367,Z2367⟩,⟨Z3211,(R Z7043 u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z543 79),Z4368,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1468 u30 30),Z5828,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2576 113),(R (R Z6560 u98 98) u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3355,(R Z7249 u98 98),Z3355,Z3355⟩⟩,⟨⟨Z758,(R (R Z4940 u22 22) u86 86),Z758,Z758⟩,⟨(R u38 Z1944 38),(R Z6046 u88 88),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2840 127),(R Z6714 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3591,(R (R Z7564 u88 88) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3863,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1023,Z5244,Z1023,Z1023⟩,⟨(R u108 Z2280 108),Z6203,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3061 127),Z6909,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z354,Z4226,Z354,Z354⟩,⟨(R u94 (R u90 Z1333 90) 94),(R (R Z5400 u22 22) u86 86),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6410 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3237 63),(R (R Z7092 u88 88) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4660,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5954 u68 68),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2669,(R (R Z6590 u99 99) u116 116),Z2669,Z2669⟩,⟨Z3436,Z7292,Z3436,Z3436⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5008 u32 32),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2065 104),Z6079,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2884 u40 40),(R Z6744 u68 68),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3661,(R Z7646 u98 98),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3970,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1135,Z5308,Z1135,Z1135⟩,⟨Z2327,Z6232,Z2327,Z2327⟩,⟨(R u108 Z3109 108),(R Z6958 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4268 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1389,(R Z5457 u32 32),Z1389,Z1389⟩,⟨(R u49 Z2515 49),(R Z6455 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),(R Z7135 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4764 u78 78),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1782,(R Z5983 u68 68),Z1782,Z1782⟩,⟨(R u113 Z2733 113),Z6623,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3493,Z7432,Z3493,Z3493⟩⟩,⟨⟨Z917,(R (R (R (R Z5077 u22 22) u32 32) u78 78) u86 86),Z917,Z917⟩,⟨Z2107,Z6106,Z2107,Z2107⟩,⟨(R u113 Z2947 113),(R (R Z6779 u68 68) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3708,Z7687,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,(R Z7796 u99 99),(R u65 Z25 65)⟩,⟨Z970,(R (R Z5147 u32 32) u78 78),Z970,Z970⟩,⟨Z2155,Z6147,Z2155,Z2155⟩,⟨Z2992,(R (R (R Z6845 u68 68) u98 98) u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u38 Z256 38),(R Z4077 u32 32),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1235,(R (R Z5350 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2355,(R Z6314 u99 99),Z2355,Z2355⟩,⟨(R u127 Z3166 127),(R Z7013 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4306 u22 22) u86 86),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1431 90),(R Z5736 u32 32),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u49 Z2542 49),(R (R Z6536 u98 98) u99 99),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,(R Z7202 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z745 79),(R Z4857 u32 32),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1920 u102 102),(R Z6022 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6698,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3553,(R (R (R Z7536 u88 88) u99 99) u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z986,(R (R Z5201 u22 22) u86 86),Z986,Z986⟩,⟨(R Z2212 u44 44),(R Z6180 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3023 63),Z6889,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4147 u32 32) u78 78),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R (R (R Z5371 u22 22) u32 32) u86 86),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R Z2395 u102 102),(R (R Z6368 u88 88) u99 99),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3215,(R Z7054 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z555 79),Z4460,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1481 94),Z5843,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2596 49),(R Z6566 u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3393,(R Z7255 u98 98),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4946 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1977,Z6054,Z1977,Z1977⟩,⟨(R u127 Z2852 127),(R (R Z6721 u68 68) u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3613,Z7577,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1048 u22 22),(R Z5260 u32 32),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6212,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3071,(R Z6929 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z375 u40 40),Z4240,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1343,(R (R Z5405 u22 22) u86 86),Z1343,Z1343⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6416 u99 99),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3248 127),(R Z7108 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4684,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u94 Z1644 94),(R Z5959 u68 68),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2673 u36 36),(R Z6595 u99 99),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3452,(R (R Z7311 u88 88) u99 99),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5047,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6088,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6752 u68 68),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3680,(R Z7651 u98 98),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z3988 u22 22) u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1155,(R (R Z5315 u22 22) u86 86),Z1155,Z1155⟩,⟨Z2331,(R Z6255 u98 98),Z2331,Z2331⟩,⟨(R Z3119 u116 116),Z6974,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4272 u22 22) u32 32) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,(R Z5587 u32 32),Z1394,Z1394⟩,⟨(R u113 Z2526 113),(R Z6460 u99 99),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),(R Z7149 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z684,(R (R Z4786 u22 22) u86 86),Z684,Z684⟩,⟨(R Z1788 u36 36),(R (R Z5992 u68 68) u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2744 113),Z6628,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3500,(R (R Z7498 u88 88) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z935,(R (R (R Z5083 u22 22) u78 78) u86 86),Z935,Z935⟩,⟨Z2112,(R Z6115 u88 88),Z2112,Z2112⟩,⟨(R u113 Z2956 113),(R (R (R Z6796 u68 68) u88 88) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3721,(R (R Z7739 u98 98) u99 99),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3773,Z7813,(R u65 Z30 65)⟩,⟨Z974,(R Z5177 u78 78),Z974,Z974⟩,⟨(R u108 Z2165 108),Z6156,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u90 Z3001 90),(R (R Z6860 u68 68) u116 116),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4104,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R Z1259 u26 26),(R (R Z5356 u22 22) u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u38 Z2359 38),(R Z6338 u116 116),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3188,Z7026,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4310 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1435 90),(R Z5744 u32 32),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2546 49),(R Z6546 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3323,(R Z7207 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z749 79),(R Z4916 u78 78),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1930 38),(R Z6027 u68 68),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z2808 63),(R Z6704 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3561,(R (R Z7543 u88 88) u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3842,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z990,(R (R Z5205 u22 22) u86 86),Z990,Z990⟩,⟨(R Z2241 u99 99),Z6188,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u63 Z3036 63),Z6895,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4176 u78 78),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R Z5392 u22 22) u86 86),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R (R Z2399 u78 78) u102 102),(R Z6380 u88 88),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨Z3220,Z7066,Z3220,Z3220⟩⟩,⟨⟨Z567,Z4500,Z567,Z567⟩,⟨(R u94 Z1530 94),Z5872,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2610 49),(R Z6571 u99 99),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,Z7268,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z790 79),(R (R Z4950 u22 22) u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2002 u40 40),(R Z6063 u98 98),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2863,(R Z6729 u68 68),Z2863,Z2863⟩,⟨Z3637,(R Z7604 u99 99),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z153,Z3879,Z153,Z153⟩,⟨(R Z1071 u86 86),(R Z5266 u32 32),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2300,(R Z6222 u116 116),Z2300,Z2300⟩,⟨(R Z3092 u44 44),(R Z6947 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4256 u22 22) u86 86),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1366,(R (R Z5410 u22 22) u86 86),Z1366,Z1366⟩,⟨(R (R Z2479 u40 40) u44 44),Z6436,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3252 127),Z7114,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4712,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5964 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),(R Z6600 u99 99),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3462,(R Z7333 u98 98),Z3462,Z3462⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R (R Z5062 u32 32) u78 78),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2084,Z6095,Z2084,Z2084⟩,⟨(R u49 Z2921 49),(R Z6762 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3686,Z7665,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4028,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1177 u88 88),(R (R Z5323 u22 22) u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2341,Z6278,Z2341,Z2341⟩,⟨(R u63 Z3127 63),Z6980,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4287 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1414,(R Z5602 u32 32),Z1414,Z1414⟩,⟨(R u113 Z2530 113),Z6478,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3272 63),(R Z7160 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4792 u22 22) u86 86),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u38 Z1874 38),(R Z5998 u68 68),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2755,(R Z6663 u116 116),Z2755,Z2755⟩,⟨Z3506,(R Z7508 u88 88),Z3506,Z3506⟩⟩,⟨⟨Z948,(R (R (R Z5087 u22 22) u78 78) u86 86),Z948,Z948⟩,⟨Z2133,Z6122,Z2133,Z2133⟩,⟨Z2966,(R (R (R Z6803 u68 68) u88 88) u116 116),Z2966,Z2966⟩,⟨Z3735,(R Z7747 u98 98),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31844 ok31844)
