import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s27554 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375481) (lf 7674737355146901635140) (lf 57349)) (node (lf 352291) (lf 8855446054063609479208) (lf 352291) (lf 352291)) (node (lf 860241) (lf 8117197971152999383048) (lf 860241) (lf 860241)) (node (lf 66528037642281) (lf 9002893894868871446548) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 92918464454789) (lf 1008908582051905594) (lf 92918464454789) (lf 92918464454789)) (node (lf 1400875) (lf 8855446057362144362542) (lf 1400875) (lf 1400875)) (node (lf 7583965201) (lf 7305739390291907379208) (lf 7583965201) (lf 7583965201)) (node (lf 16443662549) (lf 9002893903664964468772) (lf 16443662549) (lf 16443662549))) (node (node (lf 114909770817673) (lf 1080949679992307736) (lf 114909770817673) (lf 114909770817673)) (node (lf 16443220133) (lf 8855419057754612645974) (lf 16443220133) (lf 16443220133)) (node (lf 14430027926) (lf 7231862344203410636812) (lf 14430027926) (lf 14430027926)) (node (lf 3326211) (lf 846777889042399280) (lf 3326211) (lf 3326211))) (node (node (lf 14698111123) (lf 7822176177757792567324) (lf 14698111123) (lf 14698111123)) (node (lf 12953559227) (lf 107758515421232) (lf 12953559227) (lf 12953559227)) (node (lf 1008927827197329564) (lf 9003074034455920082956) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3473729) (lf 7748569357542543196210) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335435) (lf 837759150552727568) (lf 8707854102468317904964) (lf 1335435)) (node (lf 30239724216359) (lf 136351656640566) (lf 30239724216359) (lf 30239724216359)) (node (lf 981897982089117834) (lf 8707529810309797806088) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429734148749317144652) (lf 990873288862040084) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11476787339) (lf 1117010366271782998) (lf 11476787339) (lf 11476787339)) (node (lf 25841409253391) (lf 8265123232001670463546) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605092925651) (lf 9002857859474782650376) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121131065) (lf 801731996492890150) (lf 8121131065) (lf 8121131065))) (node (node (lf 12013707411) (lf 622616) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 828737104602660872) (lf 101717107957927) (lf 101717107957927)) (node (lf 696345) (lf 936825693676109836) (lf 696345) (lf 696345)) (node (lf 3326229) (lf 936856480001851440) (lf 3326229) (lf 3326229))) (node (node (lf 86322065875085) (lf 9150449837458353291292) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806208975238779502624) (lf 891820484734795844) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 876647) (lf 7748398204264028389396) (lf 876647) (lf 876647)) (node (lf 3490127) (lf 9002857885863061717048) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9463472261) (lf 136352529055768) (lf 9003074066341757288518) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 13825065036) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59929625501773) (lf 747672308155727880) (lf 59929625501773) (lf 59929625501773)) (node (lf 7449927727) (lf 801730896981262372) (lf 7449927727) (lf 7449927727))) (node (node (lf 702640716170477700) (lf 95667175669776) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737416572945) (lf 1008919572671742028) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327135158293) (lf 909801898499457032) (lf 64327135158293) (lf 64327135158293)) (node (lf 14020088513050138345532) (lf 8707800042780114944038) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10537312403) (lf 864793387331960856) (lf 10537312403) (lf 10537312403)) (node (lf 11511308765289750265880) (lf 882782499154460684) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1810525) (lf 8707691942095406694412) (lf 1810525) (lf 1810525)) (node (lf 3227943) (lf 1062960569982206000) (lf 3227943) (lf 3227943))) (node (node (lf 8117414157133615939724) (lf 105564391079976) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125358554259650) (lf 936859779543466058) (lf 125358554259650) (lf 125358554259650)) (node (lf 1990851) (lf 7305712375291212873748) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 8707773031077955321912) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 14228414548) (lf 9003074071839315427408) (lf 9597689991)) (node (lf 57728185999397) (lf 119861129461846) (lf 57728185999397) (lf 57728185999397)) (node (lf 113813011087502) (lf 891787497708060680) (lf 113813011087502) (lf 113813011087502)) (node (lf 7852679251) (lf 7748434241857140441124) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222791) (lf 963849490866470928) (lf 11745222791) (lf 11745222791)) (node (lf 12685090995) (lf 1135030259721961548) (lf 12685090995) (lf 12685090995)) (node (lf 134704470319253) (lf 6272559594774731063308) (lf 134704470319253) (lf 134704470319253)) (node (lf 2072801) (lf 882798992432857130) (lf 2072801) (lf 2072801))) (node (node (lf 14429642887) (lf 1008922871206674456) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648923) (lf 945837291984273428) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718556701) (lf 7674755338759085572108) (lf 68725718556701) (lf 68725718556701)) (node (lf 3359031) (lf 6936804531906789441586) (lf 3359031) (lf 3359031))) (node (node (lf 2214830105) (lf 8855301938875533361192) (lf 2214830105) (lf 2214830105)) (node (lf 5436399685) (lf 1062970465587028060) (lf 5436399685) (lf 5436399685)) (node (lf 15906676901) (lf 9002839851673342902292) (lf 15906676901) (lf 15906676901)) (node (lf 3260781) (lf 7748515319844572790844) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 155655) (lf 3187075) (lf 7674755369545411149892) (lf 155655)) (node (lf 1400995) (lf 105564793733166) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 6051198663690790535176) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 8117477200926966628372) (lf 1925227) (lf 1925227))) (node (node (lf 92368171745412) (lf 1116998271643877440) (lf 92368171745412) (lf 92368171745412)) (node (lf 90068884532267569981440010) (lf 9298276001523035996206) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132505178595473) (lf 8117396129536604045320) (lf 132505178595473) (lf 132505178595473)) (node (lf 16712114389) (lf 7748569349845961801764) (lf 16712114389) (lf 16712114389))) (node (node (lf 936836693155233932) (lf 92364077334552) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1098981675520901268) (lf 9298167937122211463254) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 8120885333) (lf 8707601870102859120652) (lf 8120885333) (lf 8120885333)) (node (lf 3211529) (lf 1062950674377408560) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 9297915703657241051164) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 129749620613168) (lf 12953559197) (lf 12953559197)) (node (lf 794719) (lf 738671709728833556) (lf 794719) (lf 794719)) (node (lf 3178821) (lf 9002947954557074407474) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 1335320) (lf 9003074065242245660740) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 116560715481146) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132727140427) (lf 738665108900970504) (lf 51132727140427) (lf 51132727140427)) (node (lf 139104396091627) (lf 1098959680724336660) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624500363) (lf 1080987066810892384) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 1008911876090331200) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206032956583854226) (lf 7748515291257270468616) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712106168) (lf 91266444820518) (lf 16712106168) (lf 16712106168))) (node (node (lf 12013756563) (lf 15033171992) (lf 12013756563) (lf 12013756563)) (node (lf 101167352135830) (lf 891787499385962504) (lf 101167352135830) (lf 101167352135830)) (node (lf 8120967193) (lf 1062926485121531916) (lf 8120967193) (lf 8120967193)) (node (lf 3490077) (lf 1098986069003108400) (lf 3490077) (lf 3490077))) (node (node (lf 121508719730843) (lf 1134992876326453276) (lf 121508719730843) (lf 121508719730843)) (node (lf 565315) (lf 990899676537126980) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 828743699055116308) (lf 1892581) (lf 1892581)) (node (lf 3293523) (lf 8117450199120411656248) (lf 3293523) (lf 3293523)))) (node (node (node (lf 10000375941) (lf 11275624488) (lf 945866979402203210) (lf 10000375941)) (node (lf 22542605918217) (lf 16107044940) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132458639373) (lf 9002758780282980319240) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722695761) (lf 891802890870849572) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 85771571798148) (lf 116557896908816) (lf 85771571798148) (lf 85771571798148)) (node (lf 11216124835161333678120) (lf 1117009263874179148) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 7852433477) (lf 8707800026287440527368) (lf 7852433477) (lf 7852433477)) (node (lf 16980484285) (lf 1062940778773151782) (lf 16980484285) (lf 16980484285))) (node (node (lf 117108525670533) (lf 1008911876090232856) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622839) (lf 945832893937762316) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605909) (lf 7674692288364302270476) (lf 68725718605909) (lf 68725718605909)) (node (lf 3260715) (lf 114356189265968) (lf 3260715) (lf 3260715))) (node (node (lf 221207) (lf 117659019165736) (lf 221207) (lf 221207)) (node (lf 1026937276495052932) (lf 1062960569982378058) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315726437) (lf 8117369114535909539860) (lf 7315726437) (lf 7315726437)) (node (lf 3490145) (lf 8707800052675719594040) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208351879) (lf 15033983072) (lf 9003074072938827055186) (lf 11208351879)) (node (lf 57727649128457) (lf 131956428636256) (lf 57727649128457) (lf 57727649128457)) (node (lf 6510223439) (lf 74773770403848) (lf 6510223439) (lf 6510223439)) (node (lf 16443662547) (lf 7305739405685070168100) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187857) (lf 8855401004873196158992) (lf 1187857) (lf 1187857)) (node (lf 12685041829) (lf 9150539936938691559502) (lf 12685041829) (lf 12685041829)) (node (lf 134704470204565) (lf 6936642381429482881036) (lf 134704470204565) (lf 134704470204565)) (node (lf 2040001) (lf 7748542331546732412970) (lf 2040001) (lf 2040001))) (node (node (lf 31337759285257) (lf 1080981565829988376) (lf 31337759285257) (lf 31337759285257)) (node (lf 103366643826858) (lf 765702102982148132) (lf 103366643826858) (lf 103366643826858)) (node (lf 105181121531399715726983196) (lf 9002920912068589207564) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3359035) (lf 7674728338052042227762) (lf 3359035) (lf 3359035))) (node (node (lf 4362346521) (lf 1008898681950797864) (lf 4362346521) (lf 4362346521)) (node (lf 663623) (lf 1099008059235991647) (lf 663623) (lf 663623)) (node (lf 1099008066820014244) (lf 7674692292762348781588) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3375473) (lf 891816087292264508) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 9002920942854914785348) (lf 1138821)) (node (lf 1315106069458231330) (lf 123156980039726) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 99740291179273090748661770) (lf 6789068426640514777096) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181262891) (lf 7748569341049868779540) (lf 7181262891) (lf 7181262891))) (node (node (lf 1006739467) (lf 123156241842252) (lf 1006739467) (lf 1006739467)) (node (lf 837765199679471754) (lf 9150539923744552026166) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1080987069898670224) (lf 7231970428395444469768) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121147495) (lf 990882084955062308) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 1008898681950502936) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 9150593986731289870426) (lf 1499191) (lf 1499191)) (node (lf 6510272537) (lf 7453250294686092181516) (lf 6510272537) (lf 6510272537)) (node (lf 3293453) (lf 936852081955274800) (lf 3293453) (lf 3293453))) (node (node (lf 33537319477269) (lf 123155772080156) (lf 33537319477269) (lf 33537319477269)) (node (lf 532543) (lf 936849883938816056) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 747678908983590932) (lf 1843297) (lf 1843297)) (node (lf 3342661) (lf 9003001997752602951730) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483101701) (lf 105564055535640) (lf 936857581124190278) (lf 2483101701)) (node (lf 100616656707719) (lf 138550948364346) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928551710789) (lf 7231862342004387381256) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957302051044) (lf 7231871364596804927524) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 42333143965709) (lf 9663873040) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745411214) (lf 8043744292016778559552) (lf 11745411214) (lf 11745411214)) (node (lf 5704933445) (lf 9002893888271801679880) (lf 5704933445) (lf 5704933445)) (node (lf 2072701) (lf 8707691956389057855526) (lf 2072701) (lf 2072701))) (node (node (lf 1220629) (lf 864786790262095896) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 990866691188293640) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398278219) (lf 801717706465624076) (lf 51133398278219) (lf 51133398278219)) (node (lf 3522847) (lf 990900775847247920) (lf 3522847) (lf 3522847))) (node (node (lf 121506840682637) (lf 8855401011470265925660) (lf 121506840682637) (lf 121506840682637)) (node (lf 1614019) (lf 1098986069003329604) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 909808493555744788) (lf 1876131) (lf 1876131)) (node (lf 3440987) (lf 7748524324844804292664) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221666949) (lf 1080956280485314600) (lf 1098989367538286666) (lf 13221666949)) (node (lf 57727649128487) (lf 119860592590926) (lf 57727649128487) (lf 57727649128487)) (node (lf 100949364644900102929465358) (lf 7305676339897124077576) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488510992464) (lf 990882084149395492) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3154239495) (lf 7084333429808762830864) (lf 3154239495) (lf 3154239495)) (node (lf 11289920813158002606098) (lf 1080981565829988428) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51132995510293) (lf 9002956938666584981512) (lf 51132995510293) (lf 51132995510293)) (node (lf 1139544861982818492) (lf 936842186350526506) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1237015) (lf 116553870311448) (lf 1237015) (lf 1237015)) (node (lf 1116998273120780456) (lf 1062926485121916940) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 53332555767885) (lf 7674728317161321299980) (lf 53332555767885) (lf 53332555767885)) (node (lf 3506479) (lf 1062964968028782640) (lf 3506479) (lf 3506479))) (node (node (lf 86441664369572614215221262) (lf 136350717116456) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217821735768159698950) (lf 114356189388880) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852630117) (lf 7231952420594004721684) (lf 7852630117) (lf 7852630117)) (node (lf 3228003) (lf 990893080071340088) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13356032135) (lf 16912769148) (lf 1099008059235991656) (lf 13356032135)) (node (lf 101716168335497) (lf 138554572243056) (lf 101716168335497) (lf 101716168335497)) (node (lf 6510223437) (lf 7453286321284087955464) (lf 6510223437) (lf 6510223437)) (node (lf 13724936103172250681444) (lf 8707691955289546227748) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 82209907356971112272592904) (lf 9150666003643397701648) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16443138197) (lf 8855446074954330406990) (lf 16443138197) (lf 16443138197)) (node (lf 1098995421161226388) (lf 7748299120674179547148) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1135043461647171776) (lf 936842187961401386) (lf 1135043461647171776) (lf 1135043461647171776))) (node (node (lf 3959660571) (lf 1080987063388209176) (lf 3959660571) (lf 3959660571)) (node (lf 1548349) (lf 990882084351082532) (lf 1548349) (lf 1548349)) (node (lf 139103053766869) (lf 8707800028486463782924) (lf 139103053766869) (lf 139103053766869)) (node (lf 3522875) (lf 8117459203021131530290) (lf 3522875) (lf 3522875))) (node (node (lf 6510092321) (lf 8855364989270316662824) (lf 6510092321) (lf 6510092321)) (node (lf 581641) (lf 630578717843881992) (lf 581641) (lf 581641)) (node (lf 7449927719) (lf 9002857866071852417044) (lf 7449927719) (lf 7449927719)) (node (lf 3539313) (lf 8117504244514963456060) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 8117513256112264724548) (lf 1138823)) (node (lf 11342749829) (lf 105565330604086) (lf 11342749829) (lf 11342749829)) (node (lf 120410416439435) (lf 7453151213295266594824) (lf 120410416439435) (lf 120410416439435)) (node (lf 1941613) (lf 9002947938064399990804) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 1080980469741125716) (lf 9597722763) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 8855301948771138011194) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102157552558725185994768402) (lf 7748479262460251439112) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986667575) (lf 765703199339659302) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570256915) (lf 11677319192) (lf 5570256915) (lf 5570256915)) (node (lf 65424633258007) (lf 630578720997998600) (lf 65424633258007) (lf 65424633258007)) (node (lf 794709) (lf 846753699786522636) (lf 794709) (lf 794709)) (node (lf 3522833) (lf 1062952873400696880) (lf 3522833) (lf 3522833))) (node (node (lf 51131384569869) (lf 9150404801462079504412) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581121) (lf 936852082962071612) (lf 1581121) (lf 1581121)) (node (lf 123709890896033) (lf 7231889370199221420052) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260747) (lf 7453331383668640809016) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630618117) (lf 123156241842200) (lf 990900776652734534) (lf 4630618117)) (node (lf 6715398561535624495238) (lf 123158187999296) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928551710733) (lf 8117306057544056471560) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211051) (lf 8707610890496253411364) (lf 7584211051) (lf 7584211051))) (node (node (lf 9887797112474236461060) (lf 92368640737296) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 62125695688745) (lf 8855446067257749012544) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327672045651) (lf 891787499989942280) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329235005) (lf 7674737338654227218470) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10182981046451145187346) (lf 1116988373152940056) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 35737953443865) (lf 1098953083654496264) (lf 35737953443865) (lf 35737953443865)) (node (lf 120960977617098) (lf 7674674273965792755724) (lf 120960977617098) (lf 120960977617098)) (node (lf 3260709) (lf 936859778536783920) (lf 3260709) (lf 3260709))) (node (node (lf 121508719730829) (lf 9150593952646429409308) (lf 121508719730829) (lf 121508719730829)) (node (lf 1613893) (lf 990900776048754758) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 81370840170516) (lf 1892515) (lf 1892515)) (node (lf 3244381) (lf 7674755362948341383224) (lf 3244381) (lf 3244381)))) (node (node (node (lf 2617319431) (lf 12886237248) (lf 8707854109065387671632) (lf 2617319431)) (node (lf 31339370061861) (lf 123159530176596) (lf 31339370061861) (lf 31339370061861)) (node (lf 114363102478534) (lf 801715503818473480) (lf 114363102478534) (lf 114363102478534)) (node (lf 16175177937) (lf 7231925407792333471780) (lf 16175177937) (lf 16175177937))) (node (node (lf 11745239183) (lf 8265006115321614434320) (lf 11745239183) (lf 11745239183)) (node (lf 16308953267) (lf 1117012562409111628) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206611) (lf 1062924286098735112) (lf 134705007206611) (lf 134705007206611)) (node (lf 909407) (lf 7453313361573549899818) (lf 909407) (lf 909407))) (node (node (lf 5838921751) (lf 954876376337989656) (lf 5838921751) (lf 5838921751)) (node (lf 67623924949035) (lf 882786897200971796) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555702301) (lf 8707745985290935238668) (lf 53332555702301) (lf 53332555702301)) (node (lf 3227955) (lf 1098999263142838320) (lf 3227955) (lf 3227955))) (node (node (lf 1269911) (lf 7084387486198430908456) (lf 1269911) (lf 1269911)) (node (lf 963883583311200390) (lf 115455701016658) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852564517) (lf 7748461254658811691028) (lf 7852564517) (lf 7852564517)) (node (lf 3211625) (lf 1098979471933636664) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2751602697) (lf 1008906383028650038) (lf 2751602697) (lf 2751602697)) (node (lf 92919873962120) (lf 9150449847353957941294) (lf 92919873962120) (lf 92919873962120)) (node (lf 53331750395921) (lf 8707664918298619166728) (lf 53331750395921) (lf 53331750395921)) (node (lf 13724936103172250566740) (lf 846766896878944292) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 114908697059465) (lf 837755296490422296) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416491669) (lf 9150593983432754987092) (lf 12416491669) (lf 12416491669)) (node (lf 118211661586583) (lf 9002677717688710758412) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260675) (lf 882803388063301680) (lf 3260675) (lf 3260675))) (node (node (lf 10537361547) (lf 1135039055815114776) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311901) (lf 882798991828877354) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890928797) (lf 990868890815528972) (lf 123709890928797) (lf 123709890928797)) (node (lf 3350935) (lf 7748542335944778924082) (lf 3350935) (lf 3350935))) (node (node (lf 12953329809) (lf 8265105207707556298792) (lf 12953329809) (lf 12953329809)) (node (lf 5436383241) (lf 7305541231908302716936) (lf 5436383241) (lf 5436383241)) (node (lf 66528037642343) (lf 7748515297854340235284) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277173) (lf 990895279094595644) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 90117) (lf 3408249) (lf 8117459212916736180292) (lf 90117)) (node (lf 417827) (lf 9298167911833444024360) (lf 417827) (lf 417827)) (node (lf 663561) (lf 630578721601978376) (lf 663561) (lf 663561)) (node (lf 7584161833) (lf 7674737328758622568468) (lf 7584161833) (lf 7584161833))) (node (node (lf 756683911430455428) (lf 1080966176089964602) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10994736881380318601250) (lf 9150593962542034059310) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 62128917192721) (lf 7453313342881852227592) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980582645) (lf 891802893152731172) (lf 16980582645) (lf 16980582645))) (node (node (lf 720655664502898824) (lf 1116978477548142616) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16443220117) (lf 9150566962934502342742) (lf 16443220117) (lf 16443220117)) (node (lf 118211594469526) (lf 7453223273088327909388) (lf 118211594469526) (lf 118211594469526)) (node (lf 3408135) (lf 882806686598234160) (lf 3408135) (lf 3408135))) (node (node (lf 12550627467) (lf 7895963154052764991516) (lf 12550627467) (lf 12550627467)) (node (lf 12685107357) (lf 114354578513968) (lf 12685107357) (lf 12685107357)) (node (lf 1135030266232520860) (lf 738671705970737172) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3506497) (lf 8117504239017405317170) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597579) (lf 1008895936393117712) (lf 9003002007648207601732) (lf 1597579)) (node (lf 56628003266567) (lf 138550679928886) (lf 56628003266567) (lf 56628003266567)) (node (lf 1053955576127045770) (lf 9002677715489687502856) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429788193594314408012) (lf 8707854076080038838292) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 13624270987) (lf 1117010368419266646) (lf 13624270987) (lf 13624270987)) (node (lf 61026049810471) (lf 9298239979323086733370) (lf 61026049810471) (lf 61026049810471)) (node (lf 118211795902611) (lf 7305793433487435923464) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121032761) (lf 828753594659766310) (lf 8121032761) (lf 8121032761))) (node (node (lf 14161191059) (lf 14227767320) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 846751500964691976) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120868889) (lf 945832893065068556) (lf 8120868889) (lf 8120868889)) (node (lf 3375389) (lf 990899676335603760) (lf 3375389) (lf 3375389))) (node (node (lf 121506572230805) (lf 9298023790048298139676) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806208975238511067168) (lf 909834883244310596) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 942183) (lf 8117333085738890510356) (lf 942183) (lf 942183)) (node (lf 3162451) (lf 7305793459875714990136) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10000343173) (lf 138551552344088) (lf 8117504252211544850506) (lf 10000343173)) (node (lf 1384489) (lf 14227767372) (lf 1384489) (lf 1384489)) (node (lf 51132727140365) (lf 6789149491433807593480) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449731119) (lf 828752495148138532) (lf 7449731119) (lf 7449731119))) (node (node (lf 79174300680324) (lf 100065222246416) (lf 79174300680324) (lf 79174300680324)) (node (lf 62126769446953) (lf 1080977167783411788) (lf 62126769446953) (lf 62126769446953)) (node (lf 6241820741) (lf 8707773004689676255240) (lf 6241820741) (lf 6241820741)) (node (lf 14020088509751603462204) (lf 9002947947960004640806) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 117108525670547) (lf 1135009369000722456) (lf 117108525670547) (lf 117108525670547)) (node (lf 11511308769138242289688) (lf 891789698409218060) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 53332555817037) (lf 9002839847275296391180) (lf 53332555817037) (lf 53332555817037)) (node (lf 3162411) (lf 1098989367538040880) (lf 3162411) (lf 3162411))) (node (node (lf 8117414155484147122316) (lf 11274911784) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 116561454579844) (lf 945866978798223434) (lf 116561454579844) (lf 116561454579844)) (node (lf 1990819) (lf 7453286327881157722132) (lf 1990819) (lf 1990819)) (node (lf 3375457) (lf 9002920936257845018680) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10134560903) (lf 14228676692) (lf 990907373722501202) (lf 10134560903)) (node (lf 57727112224777) (lf 123159664394326) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712209) (lf 909801896485978120) (lf 1712209) (lf 1712209)) (node (lf 7852679219) (lf 801730900605157412) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706439) (lf 1008885487811264528) (lf 13892706439) (lf 13892706439)) (node (lf 12416606373) (lf 1135039055815114828) (lf 12416606373) (lf 12416606373)) (node (lf 134705007206597) (lf 666609713886167052) (lf 134705007206597) (lf 134705007206597)) (node (lf 2072769) (lf 8707746001783609655338) (lf 2072769) (lf 2072769))) (node (node (lf 14429905047) (lf 1117009263874179096) (lf 14429905047) (lf 14429905047)) (node (lf 103916399583387) (lf 990873288258060308) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718491165) (lf 8117477196528920117260) (lf 68725718491165) (lf 68725718491165)) (node (lf 3424567) (lf 7231952437086679138354) (lf 3424567) (lf 3424567))) (node (node (lf 4362346525) (lf 9298023796645367906344) (lf 4362346525) (lf 4362346525)) (node (lf 581701) (lf 1098999263142862940) (lf 581701) (lf 581701)) (node (lf 16443547845) (lf 7231970434992514236436) (lf 16443547845) (lf 16443547845)) (node (lf 3309933) (lf 882808888037507132) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 8117477227315245695044) (lf 155659)) (node (lf 1466531) (lf 11677564974) (lf 1466531) (lf 1466531)) (node (lf 50033081294923) (lf 6272559592575707807752) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449976939) (lf 909808495569223700) (lf 7449976939) (lf 7449976939))) (node (node (lf 92368641532038) (lf 116553870311459) (lf 92368641532038) (lf 92368641532038)) (node (lf 102816082649227) (lf 7822284278442500816950) (lf 102816082649227) (lf 102816082649227)) (node (lf 131956429430990) (lf 828737105206640648) (lf 131956429430990) (lf 131956429430990)) (node (lf 16980549845) (lf 936838889426518052) (lf 16980549845) (lf 16980549845))) (node (node (lf 936836693155233928) (lf 954855485616750616) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1098979476094877844) (lf 9150666042126304673878) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 5839167513) (lf 9002749775282748817420) (lf 5839167513) (lf 5839167513)) (node (lf 3293449) (lf 1098979471933243440) (lf 3293449) (lf 3293449))) (node (node (lf 15944730714125) (lf 95667980976156) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980123837) (lf 882803389875388466) (lf 16980123837) (lf 16980123837)) (node (lf 778331) (lf 9002749779680795328532) (lf 778331) (lf 778331)) (node (lf 3227973) (lf 945853785262669874) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1089541) (lf 1597464) (lf 7674755370644922777670) (lf 1089541)) (node (lf 100617059377319) (lf 123157785346106) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928820162635) (lf 6567779555349635563528) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091621) (lf 9003074038853966594068) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7453250302387237781643) (lf 1117015863829921888) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218677297294) (lf 1116998268757835840) (lf 96218677297294) (lf 96218677297294)) (node (lf 8929206034056095482002) (lf 8117450172732132589576) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615707) (lf 6936777503711955402790) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161240211) (lf 16107044888) (lf 14161240211) (lf 14161240211)) (node (lf 101167352037526) (lf 909801897895477256) (lf 101167352037526) (lf 101167352037526)) (node (lf 991257) (lf 1098955282677366796) (lf 991257) (lf 991257)) (node (lf 3359007) (lf 909835981346619440) (lf 3359007) (lf 3359007))) (node (node (lf 88521223348365) (lf 8265096193911231774748) (lf 88521223348365) (lf 88521223348365)) (node (lf 581699) (lf 107759119401023) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 846758097833033748) (lf 1925349) (lf 1925349)) (node (lf 3342675) (lf 882806689014251576) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11074117765) (lf 819747502097350696) (lf 990902975675990090) (lf 11074117765)) (node (lf 57727112241189) (lf 16643981388) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551661581) (lf 765686706665242632) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722695729) (lf 909817289648767012) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1171471) (lf 123154966773776) (lf 1171471) (lf 1171471)) (node (lf 11216124826914795094032) (lf 1135023662652096588) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5704818709) (lf 9002947931467330224136) (lf 5704818709) (lf 5704818709)) (node (lf 16980353213) (lf 846770192460939306) (lf 16980353213) (lf 16980353213))) (node (node (lf 14295474325) (lf 1080969471201902616) (lf 14295474325) (lf 14295474325)) (node (lf 12953526441) (lf 990868890211549196) (lf 12953526441) (lf 12953526441)) (node (lf 68725718605901) (lf 846753702739410956) (lf 68725718605901) (lf 68725718605901)) (node (lf 3309867) (lf 1062963868517138480) (lf 3309867) (lf 3309867))) (node (node (lf 221199) (lf 119858042454056) (lf 221199) (lf 221199)) (node (lf 6912925767) (lf 1098989367538212938) (lf 6912925767) (lf 6912925767)) (node (lf 7852597349) (lf 801722104512135188) (lf 7852597349) (lf 7852597349)) (node (lf 3514795) (lf 9002947957855609290808) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 16107462768) (lf 1062970465587101788) (lf 13355835527)) (node (lf 57728185999369) (lf 136354475212896) (lf 57728185999369) (lf 57728185999369)) (node (lf 7583965263) (lf 1062924286098276360) (lf 7583965263) (lf 7583965263)) (node (lf 16309182643) (lf 7453313358275015016484) (lf 16309182643) (lf 16309182643))) (node (node (lf 26939175854089) (lf 9150548910053085855760) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685041813) (lf 9298113889528636407886) (lf 12685041813) (lf 12685041813)) (node (lf 1098999269653364932) (lf 7231790286609372577804) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1974497) (lf 909820590197129258) (lf 1974497) (lf 1974497))) (node (node (lf 1677893641) (lf 1117010363385823256) (lf 1677893641) (lf 1677893641)) (node (lf 103366643826842) (lf 882795693293994020) (lf 103366643826842) (lf 103366643826842)) (node (lf 105181121531399715324264476) (lf 7748569336651822268428) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 3391803) (lf 882803390479368242) (lf 3391803) (lf 3391803))) (node (node (lf 6509830169) (lf 1080956277062467624) (lf 6509830169) (lf 6509830169)) (node (lf 7047094343) (lf 5460866824533992112136) (lf 7047094343) (lf 7047094343)) (node (lf 1892455) (lf 8117414150532183326740) (lf 1892455) (lf 1892455)) (node (lf 3457393) (lf 909830485801779260) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 936856481612562500) (lf 1204357)) (node (lf 10773348921001831055364) (lf 131953073193006) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99740291233316286277107722) (lf 6936642379230459625480) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906726091) (lf 8117504222524730900500) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885787659) (lf 131952334995532) (lf 2885787659) (lf 2885787659)) (node (lf 1053944579064422562) (lf 8265123229802647207990) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131956429430928) (lf 7305757404690416893960) (lf 131956429430928) (lf 131956429430928)) (node (lf 8121147447) (lf 1062939679261524004) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 1080956277062172696) (lf 1812111379) (lf 1812111379)) (node (lf 31339772796967) (lf 9298167939321234718810) (lf 31339772796967) (lf 31339772796967)) (node (lf 991319) (lf 765688909446594572) (lf 991319) (lf 991319)) (node (lf 3326221) (lf 945859281344233520) (lf 3326221) (lf 3326221))) (node (node (lf 33537050976269) (lf 131951865233436) (lf 33537050976269) (lf 33537050976269)) (node (lf 516155) (lf 101162049855544) (lf 516155) (lf 516155)) (node (lf 6510321745) (lf 9002758786880050085908) (lf 6510321745) (lf 6510321745)) (node (lf 3162439) (lf 1062947375842918450) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630585349) (lf 116553870237720) (lf 8707800060372300988486) (lf 4630585349)) (node (lf 127005875314855) (lf 12885524544) (lf 127005875314855) (lf 127005875314855)) (node (lf 42336231399437) (lf 7305649318299359805448) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554573168874) (lf 7674593222366639472676) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 9887797105876965343236) (lf 783705503086870544) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 96218677297294) (lf 8265105220901695832128) (lf 96218677297294) (lf 96218677297294)) (node (lf 7852433491) (lf 7453376393276635529224) (lf 7852433491) (lf 7852433491)) (node (lf 68727732084845) (lf 7231970444888118886438) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 46731190542357) (lf 963865983540641816) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953558553) (lf 74773770788872) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608357357895706) (lf 6936804511016068513804) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178789) (lf 108858631045168) (lf 3178789) (lf 3178789))) (node (node (lf 103914386137229) (lf 9150548916650155622428) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630403) (lf 909835982755938374) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 936830091722620948) (lf 1925351) (lf 1925351)) (node (lf 3490139) (lf 891813888269008952) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221798021) (lf 11678277678) (lf 9003074068540780544074) (lf 13221798021)) (node (lf 31338833174537) (lf 123159127523406) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912858300615) (lf 7453250292487068925960) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312605488510795824) (lf 90166933192740) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5301985295) (lf 8264925050528321617936) (lf 5301985295) (lf 5301985295)) (node (lf 11289920815357025861650) (lf 1117010363385823308) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327672045589) (lf 990866691792273416) (lf 64327672045589) (lf 64327672045589)) (node (lf 1007727) (lf 93465468076074) (lf 1007727) (lf 1007727))) (node (node (lf 1677910023) (lf 117653516156952) (lf 1677910023) (lf 1677910023)) (node (lf 1531963) (lf 1098955282677751820) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 7748515293456293724172) (lf 68725987057749) (lf 68725987057749)) (node (lf 3211569) (lf 1098993765584617520) (lf 3211569) (lf 3211569))) (node (node (lf 1319067) (lf 138549740404776) (lf 1319067) (lf 1319067)) (node (lf 127008023109831) (lf 1062963868517261392) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693637) (lf 7305739396888977145876) (lf 7315693637) (lf 7315693637)) (node (lf 3260771) (lf 8707854095871248138296) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1122313) (lf 16912449603) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 138555109113976) (lf 101716168319113) (lf 101716168319113)) (node (lf 7583965261) (lf 7748434226463977652232) (lf 7583965261) (lf 7583965261)) (node (lf 13724936103172250681428) (lf 9002839860469435924516) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 82209907429036952849072136) (lf 756690501989793816) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685090981) (lf 9150666037728258162766) (lf 12685090981) (lf 12685090981)) (node (lf 1098999269653250196) (lf 8117234002149041668108) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3162371) (lf 8707800044979138199594) (lf 3162371) (lf 3162371))) (node (node (lf 6107144219) (lf 1117015860944044056) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026781) (lf 90166933577764) (lf 35738222026781) (lf 35738222026781)) (node (lf 121510733455517) (lf 9002947933666353479692) (lf 121510733455517) (lf 121510733455517)) (node (lf 3178813) (lf 891810589734125618) (lf 3178813) (lf 3178813))) (node (node (lf 10805813393) (lf 7896161319033439420456) (lf 10805813393) (lf 10805813393)) (node (lf 7047012361) (lf 6789032397843495747592) (lf 7047012361) (lf 7047012361)) (node (lf 6912794663) (lf 7305793440084505690132) (lf 6912794663) (lf 6912794663)) (node (lf 3178869) (lf 936852083566051388) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1204359) (lf 89619861536784) (lf 945863680867319876) (lf 1204359)) (node (lf 15369314469) (lf 12214435894) (lf 15369314469) (lf 15369314469)) (node (lf 129206509461643) (lf 7748299118475156291592) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129722712141) (lf 8117513229723985657876) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10403029131) (lf 981902379597906006) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 9150449853951027707962) (lf 1433647) (lf 1433647)) (node (lf 102158438002440724053245970) (lf 8117414143935113560072) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2039929) (lf 6936741474914936373286) (lf 2039929) (lf 2039929))) (node (node (lf 5570453523) (lf 12214255640) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 666607515869544456) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967253) (lf 882782497342357516) (lf 8120967253) (lf 8120967253)) (node (lf 3178773) (lf 1098981670956531760) (lf 3178773) (lf 3178773))) (node (node (lf 85837127537679366701088780) (lf 9150422815860589019164) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35738222010417) (lf 990895278490615868) (lf 35738222010417) (lf 35738222010417)) (node (lf 123709823778976) (lf 7305676346494193844244) (lf 123709823778976) (lf 123709823778976)) (node (lf 3293515) (lf 7748479288848530505784) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483200005) (lf 123158389325848) (lf 8707854103567829532742) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 131954281152576) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51132727140421) (lf 738665112659066888) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211047) (lf 765702099828031524) (lf 7584211047) (lf 7584211047))) (node (node (lf 86321394720907) (lf 6420223621556246741008) (lf 86321394720907) (lf 86321394720907)) (node (lf 35737416622097) (lf 9150593972437638709312) (lf 35737416622097) (lf 35737416622097)) (node (lf 51132995624981) (lf 8707754990291166740488) (lf 51132995624981) (lf 51132995624981)) (node (lf 68726792364093) (lf 7674755353052736733222) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10182981044251920580612) (lf 1135002771930857496) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524816023593) (lf 666609717040283660) (lf 66524816023593) (lf 66524816023593)) (node (lf 120960977617050) (lf 7748461250260765179916) (lf 120960977617050) (lf 120960977617050)) (node (lf 3309861) (lf 945866977925742640) (lf 3309861) (lf 3309861))) (node (node (lf 6936696433977169445004) (lf 9298275991627431346204) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5704884293) (lf 108858631249990) (lf 5704884293) (lf 5704884293)) (node (lf 1990891) (lf 1062930883168043028) (lf 1990891) (lf 1990891)) (node (lf 3277149) (lf 7748542339243313807416) (lf 3277149) (lf 3277149)))) (node (node (node (lf 4764803079) (lf 13087801408) (lf 9003002014245277368400) (lf 4764803079)) (node (lf 26940786647049) (lf 131955623329876) (lf 26940786647049) (lf 26940786647049)) (node (lf 936862535504150670) (lf 828737101985349640) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16175169744) (lf 7305712384087305895972) (lf 16175169744) (lf 16175169744))) (node (node (lf 13892722831) (lf 8855301925681393827856) (lf 13892722831) (lf 13892722831)) (node (lf 12550824083) (lf 1135026961187029068) (lf 12550824083) (lf 12550824083)) (node (lf 121510330785941) (lf 1098953083654569992) (lf 121510330785941) (lf 121510330785941)) (node (lf 14093861976347205419070) (lf 7231970447087142141994) (lf 14093861976347205419070) (lf 14093861976347205419070))) (node (node (lf 12282159251) (lf 981897974504865816) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 891794096455729172) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 9002893890470824935436) (lf 68725987057693) (lf 68725987057693)) (node (lf 3277107) (lf 129749620686896) (lf 3277107) (lf 3277107))) (node (node (lf 1269903) (lf 9297996775047603634216) (lf 1269903) (lf 1269903)) (node (lf 1035941177349128326) (lf 1062964968028889170) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6778560549) (lf 8117396136133673811988) (lf 6778560549) (lf 6778560549)) (node (lf 3260777) (lf 9003074058645175894072) (lf 3260777) (lf 3260777)))) (node (node (node (lf 2751668233) (lf 1080963977066709046) (lf 2751668233) (lf 2751668233)) (node (lf 828755251310133384) (lf 8265069182209072152622) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 62127843418129) (lf 9002812823478508863496) (lf 62127843418129) (lf 62127843418129)) (node (lf 136905641320661) (lf 7453367401470543560740) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 88520417976457) (lf 864776894657298456) (lf 88520417976457) (lf 88520417976457)) (node (lf 16443187365) (lf 9298167936022699835476) (lf 16443187365) (lf 16443187365)) (node (lf 14430126278) (lf 6125057699778824273932) (lf 14430126278) (lf 14430126278)) (node (lf 3285391) (lf 936846584397054000) (lf 3285391) (lf 3285391))) (node (node (lf 12550643867) (lf 6862945485923151052828) (lf 12550643867) (lf 12550643867)) (node (lf 1423205656265465914) (lf 936842187357421610) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 139103322218653) (lf 8707854071681992327180) (lf 139103322218653) (lf 139103322218653)) (node (lf 3375425) (lf 8117477217419641045042) (lf 3375425) (lf 3375425))) (node (node (lf 15100813457) (lf 9298122875837170237480) (lf 15100813457) (lf 15100813457)) (node (lf 860229) (lf 7453115184498247565320) (lf 860229) (lf 860229)) (node (lf 62129454243881) (lf 8117450179329202356244) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309941) (lf 8707854098070271393852) (lf 3309941) (lf 3309941)))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 891820485338775620) (lf 155653)) (node (lf 1351843) (lf 100067235512366) (lf 1351843) (lf 1351843)) (node (lf 7047094281) (lf 8707493781512778776584) (lf 7047094281) (lf 7047094281)) (node (lf 8121032745) (lf 891794097059708948) (lf 8121032745) (lf 8121032745))) (node (node (lf 79174032212100) (lf 1008911880586788928) (lf 79174032212100) (lf 79174032212100)) (node (lf 10994736874783047434250) (lf 9298167915131978907694) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 132506252353743) (lf 7674674271766769500168) (lf 132506252353743) (lf 132506252353743)) (node (lf 136905641205973) (lf 909817291662245924) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7674566190327676371080) (lf 1134992876326060056) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16443023509) (lf 8855446079352376918102) (lf 16443023509) (lf 16443023509)) (node (lf 6510272597) (lf 7674584201973245181964) (lf 6510272597) (lf 6510272597)) (node (lf 3424519) (lf 936849882931986480) (lf 3424519) (lf 3424519))) (node (node (lf 14698111115) (lf 8043537106642709839900) (lf 14698111115) (lf 14698111115)) (node (lf 16980091067) (lf 114355585286192) (lf 16980091067) (lf 16980091067)) (node (lf 1135028616763703452) (lf 6789140490831622602772) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3522881) (lf 936846586007912498) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 1080953530431176720) (lf 1062957271447568452) (lf 1335443)) (node (lf 56628540137479) (lf 105565599039546) (lf 56628540137479) (lf 56628540137479)) (node (lf 1053962173196812426) (lf 6125057697579801018376) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13429788191944845590604) (lf 9003001981259928535060) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11476885643) (lf 1135024766928781398) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 9298276008120105762874) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 120410819158163) (lf 7453367386077380771848) (lf 120410819158163) (lf 120410819158163)) (node (lf 13872496543863466164280) (lf 846767993437683750) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013723795) (lf 14362001432) (lf 12013723795) (lf 12013723795)) (node (lf 828762948696850582) (lf 846751503112175624) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 991329) (lf 990868890009862156) (lf 991329) (lf 991329)) (node (lf 3391773) (lf 107759119401008) (lf 3391773) (lf 3391773))) (node (node (lf 103914386186381) (lf 954848888547278876) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559225) (lf 936856481008582724) (lf 12953559225) (lf 12953559225)) (node (lf 942187) (lf 765693307493105684) (lf 942187) (lf 942187)) (node (lf 3227987) (lf 7453367412465659838520) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11074084997) (lf 10940022812) (lf 936859780147445834) (lf 11074084997)) (node (lf 26940786663461) (lf 14362001484) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162573) (lf 8117315064743311228936) (lf 59928820162573) (lf 59928820162573)) (node (lf 1974385) (lf 846766893926055972) (lf 1974385) (lf 1974385))) (node (node (lf 85771571798154) (lf 105562780467216) (lf 85771571798154) (lf 85771571798154)) (node (lf 62125695639569) (lf 963886874261880908) (lf 62125695639569) (lf 62125695639569)) (node (lf 7852499029) (lf 9002920909869565952008) (lf 7852499029) (lf 7852499029)) (node (lf 16980549869) (lf 945847188192903206) (lf 16980549869) (lf 16980549869))) (node (node (lf 14295408787) (lf 105558217064472) (lf 14295408787) (lf 14295408787)) (node (lf 12953526455) (lf 909804096918732812) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057755) (lf 7231970430594467725324) (lf 68725987057755) (lf 68725987057755)) (node (lf 3195179) (lf 945870276460675120) (lf 3195179) (lf 3195179))) (node (node (lf 8117414157133615890572) (lf 113260972589096) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125357547602052) (lf 990902975072010314) (lf 125357547602052) (lf 125357547602052)) (node (lf 8929278100447367282850) (lf 7674647256766074994708) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408225) (lf 8117504242315940200504) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208302727) (lf 14631067738) (lf 9003002015344788996178) (lf 11208302727)) (node (lf 31339370061833) (lf 136353804124246) (lf 31339370061833) (lf 31339370061833)) (node (lf 5436465229) (lf 936823494652854280) (lf 5436465229) (lf 5436465229)) (node (lf 8255332435) (lf 6936804524210208047140) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892968591) (lf 1080943082922934288) (lf 13892968591) (lf 13892968591)) (node (lf 12416606357) (lf 1135043453861691468) (lf 12416606357) (lf 12416606357)) (node (lf 121510330671253) (lf 6567707499954620760076) (lf 121510330671253) (lf 121510330671253)) (node (lf 2040049) (lf 8707755008982864412714) (lf 2040049) (lf 2040049))) (node (node (lf 963870385950048390) (lf 981902372551442456) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 102816351084699) (lf 81370840555540) (lf 102816351084699) (lf 102816351084699)) (node (lf 105181121531399715726983244) (lf 909804097522712588) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3211577) (lf 7305793456577180106802) (lf 3211577) (lf 3211577))) (node (node (lf 6509830173) (lf 927833887450169384) (lf 6509830173) (lf 6509830173)) (node (lf 7047012421) (lf 129749620686943) (lf 7047012421) (lf 7047012421)) (node (lf 16443547813) (lf 7305757411287486660628) (lf 16443547813) (lf 16443547813)) (node (lf 3342701) (lf 8707746011679214305340) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 909834883848290372) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 113261375242286) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918146) (lf 666607514862911496) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7315742795) (lf 8707773011286746021908) (lf 7315742795) (lf 7315742795))) (node (node (lf 92368641532036) (lf 117653516156963) (lf 92368641532036) (lf 92368641532036)) (node (lf 129205167055019) (lf 8265006136212335362102) (lf 129205167055019) (lf 129205167055019)) (node (lf 123159329751184) (lf 8707691939896383438856) (lf 123159329751184) (lf 123159329751184)) (node (lf 16443547861) (lf 8707800041680603316260) (lf 16443547861) (lf 16443547861))) (node (node (lf 936836693155217544) (lf 963862685005709336) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1098981675118133396) (lf 9298276023513268551766) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 794711) (lf 747674510937079820) (lf 794711) (lf 794711)) (node (lf 3178765) (lf 882808885621522480) (lf 3178765) (lf 3178765))) (node (node (lf 33537051025429) (lf 105563585773596) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980091037) (lf 936846585403932722) (lf 16980091037) (lf 16980091037)) (node (lf 778327) (lf 6789149498030877360148) (lf 778327) (lf 778327)) (node (lf 3260741) (lf 9002956961756329164850) (lf 3260741) (lf 3260741)))) (node (node (node (lf 872488965) (lf 100066497314840) (lf 909835983359918150) (lf 872488965)) (node (lf 96218610196615) (lf 131953878499386) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535388921869) (lf 6789140484234552836104) (lf 44535388921869) (lf 44535388921869)) (node (lf 1135039063399416036) (lf 747687701318516772) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1155085) (lf 1117024659922944112) (lf 1155085) (lf 1155085)) (node (lf 11745444006) (lf 1135012667535753280) (lf 11745444006) (lf 11745444006)) (node (lf 1744981) (lf 882780300735184904) (lf 1744981) (lf 1744981)) (node (lf 8389615675) (lf 7231925408891845099558) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161436819) (lf 16643981336) (lf 14161436819) (lf 14161436819)) (node (lf 100617260679318) (lf 936823495659749384) (lf 100617260679318) (lf 100617260679318)) (node (lf 12691900407449786155032) (lf 7231925394598193938444) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 3440927) (lf 936857579513495600) (lf 3440927) (lf 3440927))) (node (node (lf 121506840682645) (lf 9298113862040845713436) (lf 121506840682645) (lf 121506840682645)) (node (lf 614467) (lf 107759119622212) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 882786895388868628) (lf 1990885) (lf 1990885)) (node (lf 3293529) (lf 8707746009480191049784) (lf 3293529) (lf 3293529)))) (node (node (node (lf 13221601413) (lf 837761900606865448) (lf 8707854105766852788298) (lf 13221601413)) (node (lf 31339370061863) (lf 16912449612) (lf 31339370061863) (lf 31339370061863)) (node (lf 59929625468941) (lf 6936741458422261956616) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129722499121) (lf 936838887815643172) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3154255887) (lf 131951059927056) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 981902372551442508) (lf 1466419) (lf 1466419)) (node (lf 7852433429) (lf 945830695518486536) (lf 7852433429) (lf 7852433429)) (node (lf 139104664527069) (lf 882798990016774186) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14295408773) (lf 1116998268757737496) (lf 14295408773) (lf 14295408773)) (node (lf 16711688377) (lf 76972793782284) (lf 16711688377) (lf 16711688377)) (node (lf 51133398229021) (lf 8707709956493916209164) (lf 51133398229021) (lf 51133398229021)) (node (lf 3326251) (lf 1098992666072973360) (lf 3326251) (lf 3326251))) (node (node (lf 778263) (lf 123156577386536) (lf 778263) (lf 778263)) (node (lf 5839052807) (lf 945870277333106768) (lf 5839052807) (lf 5839052807)) (node (lf 7047258181) (lf 9002812830075578630164) (lf 7047258181) (lf 7047258181)) (node (lf 3539297) (lf 945857083797553208) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208417415) (lf 16644333688) (lf 1098999263142936668) (lf 11208417415)) (node (lf 101716168335525) (lf 138553498501216) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436465169) (lf 1098953083654111240) (lf 5436465169) (lf 5436465169)) (node (lf 2007157) (lf 7674674287159932289060) (lf 2007157) (lf 2007157))) (node (node (lf 26939175837705) (lf 9298122862643030704144) (lf 26939175837705) (lf 26939175837705)) (node (lf 16443220147) (lf 8265105228598277226574) (lf 16443220147) (lf 16443220147)) (node (lf 990909030104334484) (lf 7453151215494289850380) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1974465) (lf 8707773023381373927466) (lf 1974465) (lf 1974465))) (node (node (lf 3825410069) (lf 1135024762163740696) (lf 3825410069) (lf 3825410069)) (node (lf 103366643761306) (lf 909817291058266148) (lf 103366643761306) (lf 103366643761306)) (node (lf 123709890978005) (lf 8117504218126684389388) (lf 123709890978005) (lf 123709890978005)) (node (lf 3440955) (lf 8707746006181656166450) (lf 3440955) (lf 3440955))) (node (node (lf 4362346513) (lf 1116985074618302504) (lf 4362346513) (lf 4362346513)) (node (lf 5436399625) (lf 6051162634893771505672) (lf 5436399625) (lf 5436399625)) (node (lf 7047274567) (lf 846758100785922068) (lf 7047274567) (lf 7047274567)) (node (lf 3482023) (lf 8707773033276978577468) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 8707800059272789360708) (lf 1335429)) (node (lf 10773348921001831055364) (lf 136351119769646) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99740291233317385788735498) (lf 7231790284410349322248) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726059) (lf 936830093333495828) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033271307) (lf 963886881576763476) (lf 5033271307) (lf 5033271307)) (node (lf 1053937981793255562) (lf 9150593966940080570422) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 7453331357280361742344) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 1098968476817358884) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422724115) (lf 1116985074618007576) (lf 3422724115) (lf 3422724115)) (node (lf 30239992635415) (lf 9150666044325327929434) (lf 30239992635415) (lf 30239992635415)) (node (lf 712729) (lf 801717702841729036) (lf 712729) (lf 712729)) (node (lf 3457297) (lf 990895278289027120) (lf 3457297) (lf 3457297))) (node (node (lf 51129237020685) (lf 136349911810076) (lf 51129237020685) (lf 51129237020685)) (node (lf 516151) (lf 882808887433527356) (lf 516151) (lf 516151)) (node (lf 12986944728738600452128) (lf 765693303735009300) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162443) (lf 1098976173398753330) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 117658683621400) (lf 9002947965552190685254) (lf 1409392645)) (node (lf 100617059360903) (lf 113262583201856) (lf 100617059360903) (lf 100617059360903)) (node (lf 59929625469003) (lf 7453223270889304653832) (lf 59929625469003) (lf 59929625469003)) (node (lf 138554371817700) (lf 8117315080136474017828) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9887797112474236461066) (lf 864770297587499024) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 35737416622121) (lf 9150548936441364922432) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933397) (lf 7674737322161552801800) (lf 5704933397) (lf 5704933397)) (node (lf 68727329366109) (lf 7674728331454972461094) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182728842672787832836) (lf 1008901980485435416) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524816023607) (lf 1062924286098661384) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733439179) (lf 7231952416195958210572) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195173) (lf 1062958370958917680) (lf 3195173) (lf 3195173))) (node (node (lf 121506572181645) (lf 9298122869240100470812) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663171) (lf 936857580520210502) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 945837291111579668) (lf 1990887) (lf 1990887)) (node (lf 3539291) (lf 8707755016679445807160) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7231862348606289805445) (lf 12215148598) (lf 945870277937086544) (lf 7231862348606289805445)) (node (lf 57728185999399) (lf 131955220676686) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912858300559) (lf 8707628889501600137224) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488242360368) (lf 1062939679261065252) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9731956875) (lf 8855220860888101011472) (lf 9731956875) (lf 9731956875)) (node (lf 12550856883) (lf 1135024762163740748) (lf 12550856883) (lf 12550856883)) (node (lf 64327135043605) (lf 8707854069482969071624) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007711) (lf 6936777505910978658346) (lf 1007711) (lf 1007711))) (node (node (lf 3691192343) (lf 123151745384472) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 738671709124853780) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555767837) (lf 8117450174931155845132) (lf 53332555767837) (lf 53332555767837)) (node (lf 3244337) (lf 120953259130928) (lf 3244337) (lf 3244337))) (node (node (lf 1319063) (lf 7084333443002902364200) (lf 1319063) (lf 1319063)) (node (lf 118211393151111) (lf 1098992666073096272) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315693605) (lf 7453313349478921994260) (lf 7315693605) (lf 7315693605)) (node (lf 3309923) (lf 9003002001051137835064) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1677795335) (lf 1116988376039227438) (lf 1677795335) (lf 1677795335)) (node (lf 828755251310133384) (lf 8265006131814288850990) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436448785) (lf 8117369107938839773192) (lf 5436448785) (lf 5436448785)) (node (lf 13724918087124272316500) (lf 7231970443788607258660) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 79724190736521) (lf 10469212184) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685090965) (lf 8265105231896812109908) (lf 12685090965) (lf 12685090965)) (node (lf 1761367) (lf 666609717644263436) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 1062942977796407338) (lf 3187075) (lf 3187075))) (node (node (lf 6107389979) (lf 1135030259721961496) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311931) (lf 1062939679261450276) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053766813) (lf 945832894541742092) (lf 139103053766813) (lf 139103053766813)) (node (lf 3244349) (lf 9002902918560800620594) (lf 3244349) (lf 3244349))) (node (node (lf 12953329821) (lf 8265096200508301541416) (lf 12953329821) (lf 12953329821)) (node (lf 663621) (lf 6936606350433440595976) (lf 663621) (lf 663621)) (node (lf 15503777959) (lf 7453367392674450538516) (lf 15503777959) (lf 15503777959)) (node (lf 3195253) (lf 8707800054874742849596) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1335431) (lf 10939924496) (lf 9002956971651933814852) (lf 1335431)) (node (lf 1026913085091496068) (lf 123157516910646) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 129207314768011) (lf 8117233999950018412552) (lf 129207314768011) (lf 129207314768011)) (node (lf 68727060930637) (lf 945837292588253204) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476770955) (lf 1008923975214694486) (lf 11476770955) (lf 11476770955)) (node (lf 26941189349415) (lf 1080966172667117626) (lf 26941189349415) (lf 26941189349415)) (node (lf 102158438020455122562727954) (lf 846751503716155400) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121131113) (lf 7453250308979743342630) (lf 8121131113) (lf 8121131113))) (node (node (lf 10134659219) (lf 12482723864) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 666607518017028104) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510256153) (lf 891789696731316236) (lf 6510256153) (lf 6510256153)) (node (lf 3277077) (lf 891820483057057840) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736280084) (lf 864776895462899740) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806208975238779568176) (lf 103361073111100) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876645) (lf 7453250299084138692628) (lf 876645) (lf 876645)) (node (lf 3342667) (lf 8117414170323392626744) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630683653) (lf 131952334995480) (lf 1062958370959196230) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 136352327729216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928820162629) (lf 8707601867903835865096) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584211023) (lf 6567806592340562624548) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321394720901) (lf 7084306408210998558736) (lf 86321394720901) (lf 86321394720901)) (node (lf 62126769446959) (lf 9150666030031676768320) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327135158341) (lf 7674755336560062316552) (lf 64327135158341) (lf 64327135158341)) (node (lf 14020088513050675347516) (lf 7748569350945473429542) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10182981046450943836164) (lf 1008906378532012056) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023577) (lf 738667311078342668) (lf 66524816023577) (lf 66524816023577)) (node (lf 120960977551514) (lf 8117396131735627300876) (lf 120960977551514) (lf 120960977551514)) (node (lf 3326245) (lf 990902974870536240) (lf 3326245) (lf 3326245))) (node (node (lf 8117288054694580748428) (lf 95668786282536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 97926681115943859833552900) (lf 1062958370959122502) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 1098959680723877908) (lf 1925315) (lf 1925315)) (node (lf 3293533) (lf 8117477220718175928376) (lf 3293533) (lf 3293533)))) (node (node (node (lf 4765048839) (lf 1335372) (lf 1062963868517335120) (lf 4765048839)) (node (lf 57727649128485) (lf 136353669906516) (lf 57727649128485) (lf 57727649128485)) (node (lf 114363102478478) (lf 846751500763267080) (lf 114363102478478) (lf 114363102478478)) (node (lf 7986913395) (lf 7453286336677250744356) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745222795) (lf 9150449830861283524624) (lf 11745222795) (lf 11745222795)) (node (lf 16308986035) (lf 1080987063388209228) (lf 16308986035) (lf 16308986035)) (node (lf 134704470319301) (lf 9003074032256896827400) (lf 134704470319301) (lf 134704470319301)) (node (lf 2072825) (lf 7453367404769078444074) (lf 2072825) (lf 2072825))) (node (node (lf 14429642899) (lf 1080977167783411736) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 909808494965243924) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556749) (lf 7674737324360576057356) (lf 68725718556749) (lf 68725718556749)) (node (lf 3309875) (lf 134148204068912) (lf 3309875) (lf 3309875))) (node (node (lf 1237135) (lf 864783492532666408) (lf 1237135) (lf 1237135)) (node (lf 1035945575395639430) (lf 1098993765584724050) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443613413) (lf 828743702276407316) (lf 16443613413) (lf 16443613413)) (node (lf 3178861) (lf 7305793462074738245692) (lf 3178861) (lf 3178861)))) (node (node (node (lf 79790579942186610048679940) (lf 1116992774085738550) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101166412513416) (lf 8265105211006091182126) (lf 101166412513416) (lf 101166412513416)) (node (lf 7584096337) (lf 6936804508817045258248) (lf 7584096337) (lf 7584096337)) (node (lf 139104664576213) (lf 882795693897973796) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 114908697043081) (lf 963856087935844376) (lf 114908697043081) (lf 114908697043081)) (node (lf 16443187349) (lf 9298276022413756923988) (lf 16443187349) (lf 16443187349)) (node (lf 118211594469526) (lf 738667307924226060) (lf 118211594469526) (lf 118211594469526)) (node (lf 3293443) (lf 97863514603568) (lf 3293443) (lf 3293443))) (node (node (lf 14698127515) (lf 7084306414808068325404) (lf 14698127515) (lf 14698127515)) (node (lf 1423205656064114716) (lf 1098971775352168490) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 139103053717661) (lf 1062926485121990668) (lf 139103053717661) (lf 139103053717661)) (node (lf 3408193) (lf 909824988243640370) (lf 3408193) (lf 3408193))) (node (node (lf 303139) (lf 8265123222106065813544) (lf 303139) (lf 303139)) (node (lf 565257) (lf 7674476113383164837896) (lf 565257) (lf 565257)) (node (lf 8121032807) (lf 882786897804951572) (lf 8121032807) (lf 8121032807)) (node (lf 3342709) (lf 1062952873401057340) (lf 3342709) (lf 3342709)))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 8707755023276515573828) (lf 548869)) (node (lf 1368227) (lf 102266258800686) (lf 1368227) (lf 1368227)) (node (lf 860169) (lf 9002641686692668473352) (lf 860169) (lf 860169)) (node (lf 108807751488355205487820840) (lf 9002902902068126203924) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 756683911430455428) (lf 1080969474624847936) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10994736881380117200906) (lf 9150666020136072118318) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123709085573265) (lf 7748461248061741924360) (lf 123709085573265) (lf 123709085573265)) (node (lf 16712114405) (lf 8707773020082839044132) (lf 16712114405) (lf 16712114405))) (node (node (lf 936828446616682632) (lf 11274616856) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1098981675520901284) (lf 9150593984532266614870) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 712789) (lf 738667311682322444) (lf 712789) (lf 712789)) (node (lf 3457287) (lf 101162049536048) (lf 3457287) (lf 3457287))) (node (node (lf 14698373275) (lf 8264898035527627112476) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021021) (lf 6980100144) (lf 139100906021021) (lf 139100906021021)) (node (lf 1135030266232471708) (lf 7231862348601457147924) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3547567) (lf 8707800049377184710706) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 1116982327450206224) (lf 1098986069003403332) (lf 1597587)) (node (lf 88859811120685952419553314) (lf 12482871354) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535388921925) (lf 6272631650169745866760) (lf 44535388921925) (lf 44535388921925)) (node (lf 13429788193594314358860) (lf 1062930883168501780) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13624369291) (lf 1008926169741606947) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 963875879145537600) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929188018558074372242) (lf 7674728314962298044424) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712114361) (lf 936839987327270950) (lf 16712114361) (lf 16712114361))) (node (node (lf 14161207443) (lf 14630469656) (lf 14161207443) (lf 14161207443)) (node (lf 101167352135846) (lf 882780300131205128) (lf 101167352135846) (lf 101167352135846)) (node (lf 794649) (lf 76972793659404) (lf 794649) (lf 794649)) (node (lf 3440925) (lf 1062957271447273520) (lf 3440925) (lf 3440925))) (node (node (lf 121506572230797) (lf 963856087936237596) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115490054304) (lf 945863680263340100) (lf 106115490054304) (lf 106115490054304)) (node (lf 106994141370981130044981282) (lf 801722100888240148) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277139) (lf 7674728341350577111096) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13221568645) (lf 963877533110681628) (lf 8707800062571324244042) (lf 13221568645)) (node (lf 31338833174565) (lf 15033172044) (lf 31338833174565) (lf 31338833174565)) (node (lf 59929625468997) (lf 747672311913824264) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129856946225) (lf 882795691481890852) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 85771370446980) (lf 9664299024) (lf 85771370446980) (lf 85771370446980)) (node (lf 62126769446929) (lf 1008922871206674508) (lf 62126769446929) (lf 62126769446929)) (node (lf 6241820693) (lf 936823496263729160) (lf 6241820693) (lf 6241820693)) (node (lf 16980484317) (lf 990883184466690086) (lf 16980484317) (lf 16980484317))) (node (node (lf 10537312389) (lf 963875879145439256) (lf 10537312389) (lf 10537312389)) (node (lf 12416639145) (lf 936825694683004940) (lf 12416639145) (lf 12416639145)) (node (lf 53332555816989) (lf 7453331359479384997900) (lf 53332555816989) (lf 53332555816989)) (node (lf 3244331) (lf 990906273405468720) (lf 3244331) (lf 3244331))) (node (node (lf 778273) (lf 116559507521576) (lf 778273) (lf 778273)) (node (lf 1026937276495052932) (lf 111057654505546) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876069) (lf 7748434233061047418900) (lf 1876069) (lf 1876069)) (node (lf 3473761) (lf 936849884542795832) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13355786375) (lf 15033720928) (lf 1098993765584797778) (lf 13355786375)) (node (lf 57728186064937) (lf 123159932829786) (lf 57728186064937) (lf 57728186064937)) (node (lf 53331750412365) (lf 990866690986606600) (lf 53331750412365) (lf 53331750412365)) (node (lf 7718199347) (lf 7231952429390097743908) (lf 7718199347) (lf 7718199347))) (node (node (lf 7600842263877932630150) (lf 8265069165716397735952) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443187379) (lf 8265096221399022469198) (lf 16443187379) (lf 16443187379)) (node (lf 134705007206549) (lf 6789068428839538032652) (lf 134705007206549) (lf 134705007206549)) (node (lf 2040033) (lf 7674755355251759988778) (lf 2040033) (lf 2040033))) (node (node (lf 1677910037) (lf 1008923970718318616) (lf 1677910037) (lf 1677910037)) (node (lf 846779546229620890) (lf 1062930883168428052) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 105180088500219139439820828) (lf 8707773006888699510796) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3277113) (lf 7453367409167124955186) (lf 3277113) (lf 3277113))) (node (node (lf 2214797329) (lf 963862685006004264) (lf 2214797329) (lf 2214797329)) (node (lf 4765294601) (lf 134148204068959) (lf 4765294601) (lf 4765294601)) (node (lf 15369543845) (lf 7453331363877431509012) (lf 15369543845) (lf 15369543845)) (node (lf 3285391) (lf 7674737350748855124028) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 8707773037675025088580) (lf 1106053)) (node (lf 1315073083908046852) (lf 116559910174766) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 99739700883462732043010058) (lf 6567707497755597504520) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742763) (lf 9002920916466635718676) (lf 7315742763) (lf 7315742763))) (node (node (lf 1138699) (lf 117660831105100) (lf 1138699) (lf 1138699)) (node (lf 129204361715851) (lf 8855301946572114755638) (lf 129204361715851) (lf 129204361715851)) (node (lf 131955422773392) (lf 9002839845076273135624) (lf 131955422773392) (lf 131955422773392)) (node (lf 9298276040563618513108) (lf 945846088681275428) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1204243) (lf 981877083783626776) (lf 1204243) (lf 1204243)) (node (lf 1098981675520786580) (lf 8855446081551400173658) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 8120967255) (lf 7231889365801174908940) (lf 8120967255) (lf 8120967255)) (node (lf 3244301) (lf 891816085010481200) (lf 3244301) (lf 3244301))) (node (node (lf 18143888187405) (lf 116558702215196) (lf 18143888187405) (lf 18143888187405)) (node (lf 1135012671898730652) (lf 882806688410271800) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 778319) (lf 7231871355800711905300) (lf 778319) (lf 778319)) (node (lf 3293509) (lf 990889781536456754) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409359877) (lf 102265520603160) (lf 8117504250012521594950) (lf 1409359877)) (node (lf 127005338443943) (lf 136351925076026) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132458688581) (lf 6936714436824497684488) (lf 51132458688581) (lf 51132458688581)) (node (lf 1135039063399416036) (lf 6789149506826970382372) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 42333143932939) (lf 1135043458626453624) (lf 42333143932939) (lf 42333143932939)) (node (lf 11745443982) (lf 9150539929242110165056) (lf 11745443982) (lf 11745443982)) (node (lf 6241820755) (lf 8707745983091911983112) (lf 6241820755) (lf 6241820755)) (node (lf 8255135803) (lf 828753597881057318) (lf 8255135803) (lf 8255135803))) (node (node (lf 7748434236364146507923) (lf 16912449560) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 945830694914506760) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 7674647252368028483596) (lf 1794139) (lf 1794139)) (node (lf 3490079) (lf 945864778902454320) (lf 3490079) (lf 3490079))) (node (node (lf 103914654638221) (lf 8265105201110486532124) (lf 103914654638221) (lf 103914654638221)) (node (lf 680003) (lf 1062957271447494724) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 891794094777827348) (lf 1876163) (lf 1876163)) (node (lf 3391835) (lf 7674737348549831868472) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074183301) (lf 864783498371137576) (lf 1062960569982451786) (lf 11074183301)) (node (lf 26940786663433) (lf 117661569302606) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 7231889363602151653384) (lf 1695823) (lf 1695823)) (node (lf 62129454063665) (lf 945846087204601892) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5301723147) (lf 136349106503696) (lf 5301723147) (lf 5301723147)) (node (lf 11289668611578869858322) (lf 1008923970718318668) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 64327672045637) (lf 8707809033486695284744) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104127525053) (lf 909820588183650346) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 954848892909928580) (lf 1135012667535654936) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711622825) (lf 76972794044428) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605853) (lf 7453367388276404027404) (lf 68725718605853) (lf 68725718605853)) (node (lf 3359023) (lf 115455700910128) (lf 3359023) (lf 3359023))) (node (node (lf 778255) (lf 131952670539816) (lf 778255) (lf 778255)) (node (lf 56630687883271) (lf 990906273606893648) (lf 56630687883271) (lf 56630687883271)) (node (lf 7047258149) (lf 6936804515414115024916) (lf 7047258149) (lf 7047258149)) (node (lf 3162467) (lf 8707809059874974351416) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355901063) (lf 16644595832) (lf 9003074078436385194076) (lf 13355901063)) (node (lf 92919941079177) (lf 136355548954736) (lf 92919941079177) (lf 92919941079177)) (node (lf 62127843434513) (lf 7231925392399170682888) (lf 62127843434513) (lf 62127843434513)) (node (lf 112434676557187077582389332) (lf 828752498369429540) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 44531361882121) (lf 8855446040869469945872) (lf 44531361882121) (lf 44531361882121)) (node (lf 16443138213) (lf 8265123242996786741326) (lf 16443138213) (lf 16443138213)) (node (lf 1098999269653364884) (lf 7674512144379207122956) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1843393) (lf 9002920928561263624234) (lf 1843393) (lf 1843393))) (node (node (lf 3825410057) (lf 1008926169741606936) (lf 3825410057) (lf 3825410057)) (node (lf 102816283967642) (lf 936838888822538276) (lf 102816283967642) (lf 102816283967642)) (node (lf 123709890977949) (lf 936825695286984716) (lf 123709890977949) (lf 123709890977949)) (node (lf 3506491) (lf 7748524321546269409330) (lf 3506491) (lf 3506491))) (node (node (lf 6509830161) (lf 1134999473396219944) (lf 6509830161) (lf 6509830161)) (node (lf 860231) (lf 6272523563778688778248) (lf 860231) (lf 860231)) (node (lf 7047274535) (lf 8707709960891962720276) (lf 7047274535) (lf 7047274535)) (node (lf 3506545) (lf 7748569363040101335100) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 9002947964452679057476) (lf 1597573)) (node (lf 1315106069256880132) (lf 138550143057966) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129207314800843) (lf 7305577260705321746440) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 8707800032884510294036) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033517067) (lf 1008922877850550356) (lf 5033517067) (lf 5033517067)) (node (lf 1053944578863022218) (lf 9150666024534118629430) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102158438020456222141603906) (lf 7674692286165279014920) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986798647) (lf 9003074047650059616292) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570207763) (lf 1134999473395925016) (lf 5570207763) (lf 5570207763)) (node (lf 65424633258023) (lf 9150666047623862812768) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120885273) (lf 828739301008605196) (lf 8120885273) (lf 8120885273)) (node (lf 3490065) (lf 103361072824368) (lf 3490065) (lf 3490065))) (node (node (lf 51131384569877) (lf 7084369465202851627036) (lf 51131384569877) (lf 51131384569877)) (node (lf 516143) (lf 909830485197799484) (lf 516143) (lf 516143)) (node (lf 15101305041) (lf 6567806583544469602324) (lf 15101305041) (lf 15101305041)) (node (lf 3244363) (lf 7231970454783723536440) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483134469) (lf 117660831105048) (lf 945864780378947654) (lf 2483134469)) (node (lf 127005875364007) (lf 116561118134336) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458688525) (lf 7674584199774221926408) (lf 51132458688525) (lf 51132458688525)) (node (lf 138554573168868) (lf 747687705076613156) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 9887797112474035109892) (lf 1080943082922508304) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 26941189333009) (lf 8265123235300205346880) (lf 26941189333009) (lf 26941189333009)) (node (lf 51132995625029) (lf 8117459179931387346952) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329366077) (lf 882796793409601574) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 83418980732527781374738436) (lf 1080959575597105176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524279136281) (lf 1098953083654234120) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733373595) (lf 7453313345080875483148) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227941) (lf 1098987168514752560) (lf 3227941) (lf 3227941))) (node (node (lf 121508719730837) (lf 8265123215508996046876) (lf 121508719730837) (lf 121508719730837)) (node (lf 1728707) (lf 945864779774967878) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 990873288056373268) (lf 1892547) (lf 1892547)) (node (lf 3178845) (lf 9002902921859335503928) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1105927) (lf 12483584058) (lf 990906274210873424) (lf 1105927)) (node (lf 57727112241161) (lf 117661971955796) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813078204559) (lf 9002776794681489833992) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312604388730732592) (lf 1098968476816900132) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9731956871) (lf 9150368766067990708240) (lf 9731956871) (lf 9731956871)) (node (lf 12282388627) (lf 1008926169741606988) (lf 12282388627) (lf 12282388627)) (node (lf 121510330785989) (lf 9003001974662858768392) (lf 121510330785989) (lf 121510330785989)) (node (lf 974943) (lf 7231925411090868355114) (lf 974943) (lf 974943))) (node (node (lf 5838659591) (lf 136347495530520) (lf 5838659591) (lf 5838659591)) (node (lf 32439015923739) (lf 801722103908155412) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057741) (lf 882782499758440460) (lf 68725987057741) (lf 68725987057741)) (node (lf 3162419) (lf 1062970465587003440) (lf 3162419) (lf 3162419))) (node (node (lf 1319055) (lf 8855220874082240544808) (lf 1319055) (lf 1319055)) (node (lf 1035945575865442498) (lf 990907373118521426) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852564549) (lf 7674674278363839266836) (lf 7852564549) (lf 7852564549)) (node (lf 3342691) (lf 1062950674377801784) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1677860873) (lf 837769597188259894) (lf 1677860873) (lf 1677860873)) (node (lf 101166412513444) (lf 8855301942174068244526) (lf 101166412513444) (lf 101166412513444)) (node (lf 62128917192781) (lf 801715507442368520) (lf 62128917192781) (lf 62128917192781)) (node (lf 13724936101522781798484) (lf 7674692301558441803812) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 114908697059469) (lf 819740897712504856) (lf 114908697059469) (lf 114908697059469)) (node (lf 16443220153) (lf 9150548947436481200212) (lf 16443220153) (lf 16443220153)) (node (lf 5839151175) (lf 8707529812508821061644) (lf 5839151175) (lf 5839151175)) (node (lf 3219847) (lf 846774590507466800) (lf 3219847) (lf 3219847))) (node (node (lf 10537361555) (lf 1117024657037197336) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 1098968476817285156) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218709) (lf 9002956940865608237068) (lf 139103322218709) (lf 139103322218709)) (node (lf 3277117) (lf 7674755359649806499890) (lf 3277117) (lf 3277117))) (node (node (lf 15100813469) (lf 9298113868637915480104) (lf 15100813469) (lf 15100813469)) (node (lf 7047094341) (lf 7231754255613330292744) (lf 7047094341) (lf 7047094341)) (node (lf 15503769766) (lf 7674728321559367811092) (lf 15503769766) (lf 15503769766)) (node (lf 3228021) (lf 9002947960054632546364) (lf 3228021) (lf 3228021))))) (node (node (node (node (lf 1204363) (lf 819744752043212816) (lf 990899677141106756) (lf 1204363)) (node (lf 1368103) (lf 131953610063926) (lf 1368103) (lf 1368103)) (node (lf 1053962173398212802) (lf 666607518621007880) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13429788193594314408036) (lf 9002956945263654748180) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624254603) (lf 1008923977362178134) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 1135009369000869946) (lf 26941189316623) (lf 26941189316623)) (node (lf 120410953392339) (lf 8707709954294892953608) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528306077753) (lf 8707628905994274553894) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10403094675) (lf 12885426200) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730988573316399126) (lf 74773166424072) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 991317) (lf 909804095509233676) (lf 991317) (lf 991317)) (node (lf 3293461) (lf 909834881834975280) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663781805736280076) (lf 8265006121918684200988) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806208975238779568160) (lf 1098981670956818492) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 942181) (lf 7674611227969055965204) (lf 942181) (lf 942181)) (node (lf 3408207) (lf 846777891995222072) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4630814725) (lf 136350381572120) (lf 1098987168515031110) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 138551351017536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388872717) (lf 9002749773083725561864) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584210991) (lf 7453250307880231714852) (lf 7584210991) (lf 7584210991))) (node (node (lf 702640716170477700) (lf 8855193839290336739344) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62125695688721) (lf 9298276011418640646208) (lf 62125695688721) (lf 62125695688721)) (node (lf 46734814781461) (lf 8117477194329896861704) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020088513050675216444) (lf 936839988938145830) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10182981046451145187332) (lf 1080963973643681816) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 66524279021593) (lf 765688908842614796) (lf 66524279021593) (lf 66524279021593)) (node (lf 120410617757850) (lf 828739304229896204) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211559) (lf 111057654333488) (lf 3211559) (lf 3211559))) (node (node (lf 8117414157133615939732) (lf 102265856147496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125908377182341) (lf 1098987168514957382) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925283) (lf 7231925398996240449556) (lf 1925283) (lf 1925283)) (node (lf 3342685) (lf 909828286778523704) (lf 3342685) (lf 3342685)))) (node (node (node (lf 79187223900077411688054791) (lf 13825761358) (lf 1098992666073170000) (lf 79187223900077411688054791)) (node (lf 31338833158153) (lf 138552693194836) (lf 31338833158153) (lf 31338833158153)) (node (lf 114363102445710) (lf 882780298319101960) (lf 114363102445710) (lf 114363102445710)) (node (lf 8255348851) (lf 7674647265562168016932) (lf 8255348851) (lf 8255348851))) (node (node (lf 13892706443) (lf 927820693310636048) (lf 13892706443) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 1117015860944044108) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 117112149942421) (lf 6051198665889813790732) (lf 117112149942421) (lf 117112149942421)) (node (lf 2072817) (lf 7674728333653995716650) (lf 2072817) (lf 2072817))) (node (node (lf 12282159239) (lf 963886874261880856) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 936830092729516052) (lf 103916399648939) (lf 103916399648939)) (node (lf 51132995575837) (lf 891789699013197836) (lf 51132995575837) (lf 51132995575837)) (node (lf 3326259) (lf 1099008059235991600) (lf 3326259) (lf 3326259))) (node (node (lf 87971266216078) (lf 8265006128515753967656) (lf 87971266216078) (lf 87971266216078)) (node (lf 8486466157489704943750) (lf 120953259155548) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676933) (lf 8707691946493453205524) (lf 15906676933) (lf 15906676933)) (node (lf 3244397) (lf 7453367414664683094076) (lf 3244397) (lf 3244397)))) (node (node (node (lf 92918464454791) (lf 864793393975787578) (lf 92918464454791) (lf 92918464454791)) (node (lf 101166412497032) (lf 9150548926545760272430) (lf 101166412497032) (lf 101166412497032)) (node (lf 6510223377) (lf 7231952413996934955016) (lf 6510223377) (lf 6510223377)) (node (lf 16980549875) (lf 8707745998485074772004) (lf 16980549875) (lf 16980549875))) (node (node (lf 114909770817677) (lf 1008892084880637976) (lf 114909770817677) (lf 114909770817677)) (node (lf 12684927125) (lf 8265123247394833252438) (lf 12684927125) (lf 12684927125)) (node (lf 14430126230) (lf 6789140486433576091660) (lf 14430126230) (lf 14430126230)) (node (lf 3318163) (lf 1062947375842476080) (lf 3318163) (lf 3318163))) (node (node (lf 12550627475) (lf 756690504405811228) (lf 12550627475) (lf 12550627475)) (node (lf 1423205656265465884) (lf 103360468844592) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1135030266232520916) (lf 1098955282677825548) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3440961) (lf 9002920932959310135346) (lf 3440961) (lf 3440961))) (node (node (lf 319523) (lf 9298140890235679752232) (lf 319523) (lf 319523)) (node (lf 7046995977) (lf 7748263089678137262088) (lf 7046995977) (lf 7046995977)) (node (lf 8121098345) (lf 8707745989688981749780) (lf 8121098345) (lf 8121098345)) (node (lf 3252619) (lf 1098981670956892220) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p27554 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17e381805e8e0b1c1402f47018e0e017a006c70100191bf637e800c8df31be400646f38de6003210bc1fd0ba2085a8b1c05109ca0f221adc39306b50d761c9835c881f0eb42074413875a104a206c3ad081912761d7849ca0ef132c83b5151876245421e3c3b1078d45061379140a277081c89d5079876241e289fc3b7227d442e2fa910aa25b18448965105876a4412883c3b5220d4436335910ca1ef0ed487b50c1875243028b0c5d521a9457e03390daa1db0e4c87650fd876a43f285fc04d217d0f161d883c4811b0ec4046515d8aea425a148c20905210a5610482948527082414943c387620f0a1e4c3b107910f061d883c088430ed4210441f876a107a11fc207047d08ee103823a8483081c120429784120a5a255c3b7095508e6103823887bb0ecc1ee42df84160b7a14cc20905310f7e1d983de87b70ecc1ed43d787660f5a1ecc3b307b1108e1da8422884b0ed421244a9876e12a2845c3b52115456e2f09108a26b082489a509f80a2427a8acc0d901051d8e4028762a15f42bc16851578cea45563c787faa2a71c7c3fd51518bbe0f228a7c0e101ba00a28a6cdb71e2a064c692514b896613342648df8894f0edc253514981b20ac20cec1710339451e2609018878f011c1e345098a46146c2848966a28b45148a3819703322faa8a3cc1d032630028a2cc1317ea065464d4d698862112c6b451238bce448a8a1ce01096a4072832ce25204612fc83244a78cd6129a517ca2f13293d4e7948dbd097e3d4a253c12d094d28be51e8373145d4506022806501051d363bc874ca27f048c254513d85be00a4145818306d944ee032823e85a3080c1684a79857e29e289cc3b70246129a3f4c3b7094d1c2e3e0870a8e9f1fa43a75137819a0a9a89ac61701520a5a2bdc57b092507d60fa83a69ac7080404982869aab358c89a8d55086235ea89acd63226a10bc6ac5135886a358e6b38d63088e353a899cda902d6316a898c43708664082897c039225544b61008097050d44ae2e983bc8f1f1f043c75129822e00ec26090bb224f42cc09d471f8f821c7a892c7910e431de4390512380a60322890c44708923012849c5f52125447e243911d81b61172152c63f072e0afc06682a4a237174401890d0a233174435b8624a22f175430782010126435414290ad0e65445633184cd022a04ec16891138eae1c6a10ec1fb043944460b584cd0275443e04b82848eaf20243ab410d948e18745364107821a075c08348d185720b0c4684e819d0217642ea90289d0339fc2e88e80a21b04b4255431b872a0c6a885c3212125442602580c8a20f027c210510582fa05e421050fb8c6e00a40bb81de86630e4419890fb0ef6440e409874e833716242ca819b22031f14392c80f0e49087606c810a8193081410e40c5818a0044064423d840e08f287ec09f0845424e1039092a0133d2c2188f389ac3358480a90fd201135866b08433086235c26b0d0470896358265ecca7199210c465e50ff82e614ca87ec4390862354287dc63f04420a9a87cc0e508b943de04f8424a1eb329c664844b17f943c62c481f121e21654879c7830f931f2c3e44331872a0cc4878c1f1074543be02490b1005143b6357817506b50f1602883c4838b03640fc81028387070c0e981c4a1b3169c86c8624a1d7135408a813c842b173c10a47098e6a202c38450e981fa0302873c1890b09439629786b10b09438e0dc80c6a1c31f7c39b50df8d6a113431240ef805a111407780b2a1bb097410950db8b5e16a41ed50d98fba20243e750d78d6a134c33b50d583fa00dc10b50d38c1a1882868c1fd042d433e30786208fbf1ffc3ef50cd835e03ec05f50cb8d6e19da37dc6fb0ff219da864c16306511e563ca88090f11431e322848ea18b1e5440487328047008c00883c4a18703f404250c18bae00f426a83bca17f17042d683c8a17b130408b813ca177176410b50b982c613fa85bc13d21671ce438ec7e70e39023602683c481170234007808a8c4f0ed485946238c4e167431150b58c1a10d431250b38c2e02a42114dcd86020ba46e650b1823e04740ef50af8eae20243f950a78762177c1e250a18762114c1e285ab0845001e0038003214d1d0e85087428fd3204c3f4479390121e5237ac6f50f25427e1d8909ea15b20243a147d98c1e183476e47a78df61e9a37bc6f70fb11d6e37d875aa1570ec42f383c4a1531a7469550a78c1a1042852c7970ffe1e92851c795214320243ee473f90161cfa84fc5e309d20f223cdc3b107891bfe37f879aa13b1cfc4058744a1371d643a3c7ff0e8d1c563e387ed0e2918de0ae8161005118ce31b85ab0c6542660af815b0051425e0be853aa12b033415d80f2a12701c411f43a187220e82848c07f010200a24b5c51d0a3614144b5508f8c9e19347eb508d83aa07640e04fbda11a3ea42198fbca11b10dc2248fa4a11705e40be8424a11342247e0844b1f49422621c84331f593f7e2258fdea10f075c0ed81c0a10b10047f1421383fa084a841c17b06d54206840864d0c923c5a840cf190c9e3ff283ed07d20ff11cc23e846b158141f64738add08fe2392473c47108ea1194473507b80d201b40ef48d7857a0b1c46b5079809a0f2283bc4b10986386a83ad07520ee00b40188cdea0ef41d4604803717d541d6017803500762fb2839c1f1073d) (q (ReplayFast.packedGroup 6 0x4986042925f8032030292ec03f0bb60ef43c8925b8e7a4342237c7330e761cdc3c987110fbe1044059846f0c41496604a873b0e2202da92bc4530c4d495602884e50785494e02883c2a4a314d487b524f80ce0f72926c0970c22104a925c5e3078149262f19212a48f05b409d50c380ce430a922c69d099a19d291dc5e32475490e1bb8a24a4831ce43eb8670a47f138c1e0523d8cd21a3a91dc4e320f148e633a92378a2e126a91ac12d0cd60b7a919c6130c5948c63508674a45f1f7c30f470f8e1e02ca547cabd066e2a3a916c6b714e548ae02985e7079148a651e83331441489e09d91530ce948962e4864b0c41488e1aa92218c1e358a387c70f0e6d487e04e82908b431684303521d807604ec8598212a437199c08d849aa433434490bc675242b1f5c39c5213808e1e6a908c5e3078d483e3318674a41b082410382ac8d831ab4360520b8076083a904c5e30119481e30a862c88a3034c2285205830e14ea8b2c0d501ae00a2821d1650745119e0b886ad06b5102e2a1840b08ce410a34cd07b0561056634c81590639480e2ad819ea4033d6c66c825b1d2543fe12f8e528d8743fc36151ffa3fe4804737825b1e0d480613482631c8547fe62d8c8b04ba30b28fed09900520b5c19451fb8a5229ca877c09d041243ba8fcc09d018d47de0868a68a3eb47d47eb86a120e147d634e86a31fb5478e8f186e90dde47c28f9c5170a462bd28f8ca6b0a5624a2826c5270a4a240a281c1630a05402e355910e8257355440b900b08964132093c12b024e077a8f7c51114c947b630e8a72a3d7011c04451e9925e187449551e7893e13ea8f2c14b0375478e37485250a4e24b28f0c5570ab215444d651df8022006404451dd801e006406351db82f60e0c0dd51d983ee15e42cd51d782f6077a8d1d1a305294756072845ea3a71dac3be51d1813a473e30a8294a33f1b84525847114d545d61c3919ea20707c41d046af8d5e45d2152c1ed054a440c3bd83a2a1af158c30e81e508ee462c86b910ea39b038411ac2350561472e24f84fea39346ec24751c78bce458a8e2c1e508ee462a8e1c6ab0d8147060218084a37f058c28051bda29e0ac28ddc0e5056146e60bd81bea36f129409751b5a1f244d48d651b38302077a8d8c53d03b6117286bc7c70da6435a8d7c22b0562077419551ad81ca0aba8d5c04d22a146a602190f10051469e0ed810aa34b011c1e151a38c2e117289bc1f1226d40268048f2090131abc404417982ee05e484851a1817a43ea1aec17106b91ebe0bb817900510d761bb835c8f3f1ebc3cf51158c0601e488a519f82f60db28cec7130fc9466e6928d1b085e347a8ccc4331e4d190e20584518c8611428cbd08b08c146560338084a327464c22484371e3d464e79184331e794646379918f8e6643428c6c3790741462e2ad859486bb1ab41ae51898bc60f228c3c3a10d8246163f3877ca30701dc0795181809a0f0a299c6af081614ca8bfd099065545f629f853d093e161a8bdc483058e44da8bcc0490181459e31f82bd22ce45de3f88652a2eb05d4299510fa21e16528b9c5df078145c60be853ca2df18f4228516d8bea0f728b5c5d522c245a68708624a2cf078c1d051658e2e1e0a8a1c49f22b944f606c82aea26f0e84879d0f30b2944c63f58654a25f027c063512b887a346a3f8c7850fe144a687880868fdf16543e487ee8e331c640794f53a2963d4a88ac0f30e321952888c7a70f19443e36090ff8fce1f123a6c2571ca51cbe3a6872ea1e3018403181de8e5b1bf439650eb83a21f4a38cc7190fe1437e00c8082a1bb1aac40450d78fd6194a3b8c7710f994336105913ca177080c88a419b83ca066a84ad14b228541ce017911086630b0c1984dcd8ba2435a468c5d9219520662e890de87230e448784817887244c240ac44b225d204e1cb913690230b14468480f83fa44a2406c3a92255202e308910e9013162c87f4805807642ea3ffc5d921a108560fe82148ff3010486647ed807a43aa3e5c5cf21b91f0617f8dcc859f080c167420f83fa083a1d1c39107450a0e1008282850f0804143428984020a22142c201050910561d684148f6707b484a45958b12165218ec3950639089e0ff8226845307fc11442a7872e0a9a208c3ad08210c7e1ca831e842307f410842d384060b4a3c3c39120e50e7e1c8839e873b0e441ce43bd87520ef224dc3af09350f461d583d0892f0ebc24b4499875e1262299c58b0a6511462c784508e571e1c39547858f0e1e123b8c7870ee11c663c3871883a31f2c0e847298f961ca23d0c7cb0f411de63e587b28e2f1f2c38b400d8ef2003239ec7790e791c4e3bc87128ebf1de43af46fd8f821bf23dec7c10f791eb63e087ac8e231f0438847a98f821ea2380c7ed0e011fae3f687ea8e0b201438247e7901e20323d7c80f0f5d1dae407876a8fa3204c3e8470390261c0a3b4c8130ed11d8640987608faf1f9c3fc47bb8fce1eea3bbc7e70eed1d9e3f387668f731ffc3dc47978ffe1e5a3bac7ff0ee91d563ff87548e1f1ffc387476590161d923a9c80b0ea51cc640487308de7202437947a390121e8a36dc8170db51f5640a86da8fa7206436d47d190221b6a2d3c7d30b4d1f3e3e885a68e631f3c2d3472f8fae169a396c7d50b4d074639781d08e571cc40e847078e5a0742381c72b03a1) (ReplayFast.packedGroup 6 0x1440298047095a185c30985b30c1219841d78c09187a309c61581170ba2080404986fd050a0a6c237849b0f561e9c3af800d0b4e0b44111831104823092237c4f509ee11ba37ec5b30c120ebc3a587470f521bf43e7849b09ea0f3c237466585a6426c910446f87ba30ca0a9c04700a630fc2378cdd02a6063e399916082a71e8c856804700560144611811700a630fc96b84ad08de33742ea92391942054c66281fd166e2ce400883af25c64b4c0c7818b032a059c0b68c8f0e0a109430b8c570126488488b86f301a20744395876f0f6a1994404849c8e0b12b429792b505c231ea237c04702a633140298c3f03fa01446118117166e2ce496b84ad01de00ac00883af092a184c212852f08de42b43d1849d093216942cf923919424b7462b80931ac60a1437980d102ae336c938873b0e3e04f40c7818b03a21dbc332446f808e014c61f802b0e664b9a0a9c04700a2308c0298c3f25ae12b4077802b08de33743828cd702a6336a382c095022e065421b8531027a1c6c3c987a30826169424e4153822e173c91c8ca1012a07f459b8b39075e4b0c9388c570e661cec30890ad0de61c7c6b1880b027a04ec068818f0316054c0e887070ede199439892e50bda1c12332c6650cce0d6a237c04700a630fc01585d525d2458421c87330e6e11bc3c987df0c42332a974c7110e764b9e9388cda88df0254306846ea5c34b8409e52e58c2242b437987310446202a971d0b722c14b8624e87a30e354b7e1ec8c32982f0f7460b52dd8c2a4b0c9028296a5b70d7c14b52c38d9e4b0a96bc0ef07814b462c88586a58f064c85e50c7901e431c40252c38c2a18d2939c6150c6149c62e790d0a473064c85b90d0a1cf184c21150c78e661ce43d187d724712fb614a85b304792fae30b8424938f1cf48b040ef809a011c0298051005600442f185df077e0f3425a80ee8e5b09a472b45a18b42187a310c60d0872104439690c70c411cb604a8439016503be96180ef0966308a077c5ab0b8e1cb407784b31c1e108c1f98e0708a6101470c488b8c9636c22c2c57f02fa161a077c0ef096638aa2a4c26324e503be07784b31b1503be21c860d012a098c10987330e761cdc3c987110fbe104420980ef016602dc3108625089e14bc2a480e903121914358848f0b0a384a396c4b319f10f360158011258e0f34203872c8823025430684108e5b16ac2e38c211812308c5f5866122c21ccc39d87390f461c443eb86770cea234435886b50d3e304c60e8c1105c2303c95a852f084a161460c8189012a10e405b43cd8b56171c2d4802b0022003c08b89c70cc249c48738c3d17da0f343d187f325a10f361d7849b093a13d429783dd084a30cc61a85ed012a183421c888b079a1cb2873c661022e0ebc0fe92d7180a4b1424d849d09ea14bc1ee842517f22fec2f6860d0a62169c60087d70e3a19dc85e86b121cd4b160fe92c4a5b31cf440252d78cc24b5c3d587a30e7a1fcc10a86050ce94b5e96b8661022e126c27a83dd09ee32ea96bc66122c21ce43eb9244a4e3171c33092710ff64912938c11724e14b5694b81930ff61c7c85e52d18cc24912938c71f20e5342e3909072938f171c01589c7180e045c685826324e149ae24383da938f045c2e3802b075e271c74b8cdd04c63a5c0fe8cdd24d6084a4e3c1170b56171c0158011080e30fc8b087330e761cdc3d1871f0fbe04f40c4819519ae271c63d92b50a5e10942c28cc50d62183421c8624938f045c61f91610e761c7c09e819319420b84647826104fe271a03ac0750275104621c8410a4d71cec38f813b00ea49ac52152c985c209fa963c5c70b5200ac00792c71c4e38a46c48cf5259213d41ee84f71c094b2633091610e661ce43d187d7093619d4468811b0d4237b46e582e11bb94b1e96483dd09ea4b549638cd925a241c296acd7f18064b460b592d0a58f045c96a816b258d4b5608b92d11d2a4b4e8939160a5a3045c330849b259f1eac966c72102754b269648e83207e32e4965c16b101d4b2608b84f707e24b1e66d8c3b0cc207f424d92c5a4d22012961c4b5096638a2960c5ab0b52114c1ed87558032108a3a0c22905961d543a052bf803e031a95ed111077926e629589b8a5770b4c3f683770ced4ae609d852b0ce94aae9558212a56f03f493052b58236199c24e52b3899604f2958c4310c1a1892957c00b05a54ab63098634a5571cec3c783bca5531e1440352a78fae1f82861c04121854a963ab877294630de45185237a46e04ea951c189018d4a8625a9246a53f007c00980c2a53b006406152618082498294dc013003e030294cc8d1242a085a94bc4c12197198486542c9853a0b2294ac1b5029d4a4e34f86749033183c40c52918a62104a870c21121c21882498c2bf058e24c2947c6690fd14a361998a048e5f1844397912c815f02bc379528b866e0cf450c52898b6618d2943c00f01914a164de82bb13814a0e2d9862ca5031bdc303527f8bba1a3c2dd862ca4fb16a42d986308243048416f527b8c2643f293cc5dd0d9a1a3a14cc61701520a6293bc5b3084549d608a926d22a641ca936c5cb24d949ce0188214a4e3084c39d871f24df05ac09d50c7889e03a4863526d8cc64912935c7330e761bcc38f80af027949a63d4873aa4cf17d40388240a4cb107c21085b300320902931c5df0789))) (q (q (ReplayFast.packedGroup 6 0x40a482984331b014c2e07e93098082030a983c1f303754c1603383daa607198c08a82d2a603002c05b52eb83e6040a971c115258d4b561608a3a960f00c45834c178982305a870c5d521c14b4e01b92e2a56300dc969472f875a1cba949c5cb2525431e2e890c6a47300dc91c52038ba24b52805c545201545ee0f29202996b4bac65a496b8a1225aa404c03704251d2e01d82128d3300e4404464380721d2a299c5d325610a9616382a481c3038434c40d381a6190a0bac1750a6508c60f7917a82bf057c11841578bc6055a233c37708cd46360f1918ca31707948c5481587522052402c1fd10094bfe0e981db02113ae62f685ef1d714bf642c82b510914bee026912ea59b130496652f9a3fe09641338c3aa5ef024c3078284a5e714d421251c585620a4218dc69306352b0604e8099055d1b0e30e86c32389239e00f801301fe06c406048e583ee166a471c06f07b1237e0ec81d5037911fe03581de88db239c23f88e308da2b0223fc47f08d2237a23ac47508fe11f423888e488eb11d4477847311c511d6240847515b908c6118832aa1ff099413590fea5e307cc06b81dea5d34bc497992eb07e64ba2979d2f1196a329c1f58caca5e34bc497952f584e6022a978d2eb25e24ba2979ccb519454bc6975840520014ba69749012a5d70fe497552ef822a42da976c5ef04514bae1ff83e720614ba620283ed200932d69748cc707ca32d2974c3f707c232e2583c2490e1120de06d81de906b20d441b85c492e71ee43d248a191421444455496b92d625cc4b5850b160d4b9e30b80a90aea1092972c0a70a6e1092384c2130e1201f296fc09d052d4b7634486a8a5b30cd41998972a59b00ec60b52c78cc60b42955c7a309354a8627b921aa52319a4255528980ca021285bc03b216e084a938c2730111491e2f184e3079142be08a8663215e49b2922c5e320f148de8599130a3e70114044519b822e4a828c9c4c10ce9463e1578240a30b4854109516d89ae258a898c03b0275445e138913a9017080414e880aa227027414a510d8d3a19ba876c14b01894356029879aa18f1ad43374741853a1d0285ec6610ce927264e689c90a22241a3e5c0370f9542ae08d82d29ac71e4c20845fb8bf61cc2659c615052d31ee021827118a301940444c3580a24542619c5cf21a930ae29892b4984f14a48f94c178cc21c1c85e4b37886218343d287a70f2e1e34209800310191bee37d878c963716a494449418bbe0232446c5df22c5202621983bc8f9f4b343c847b580a642aa3d4d1850d791d7e01f92aa8e9711241de472b82761c1e8a986768e0b0ca419582d904661712380c437032a269a37fc3a322621e0237ec3b722191b6e03383d88d57061c1b6469586f20ddc4a04691a326466a320c207040a09da24ac07122d90f3e1c2836a82af13741e34153822a198c09d8119a2260b4a02fc11902a64b5c02f8053008e014460481170cc212b4008800f02ae30f41e787a90dfe127424d852f09ea109461a841109ee113c96f415782ae0f3e3fd8053008e014460486611876088e2e5924482af014c02380511812045c33084ad01de00ac38f87a9258e42f424e8c2f031206542978c390d9e18b437585828233055c0a992d7044604621adc71f0f5248da111c5d9095a07f433090c68233054c2ec866125ae12b402380510231055e0a992d700a2011c08b85d90cc212b408cc02b0231017e0a9866125ae12b4023805300a200ac02f81171812176408cc7ff0e721f5c33a869d183d017e96b815302321984256804700a60144015800f00be302460c81fd0bb202548c785b30c120ebc3d187310de6126c27a83cf182d017e96b81530b661984023805300be055c11187a30fe649b461d415782a6176496b805f0406198425690c680bf011c029805f02ae0d6c96c835b0bb2198425687ab0ffa126c33a8517101d0d6e02980470b661984256802b1856088c3d58721258e0d6a237c095086e4a42111c4ad008e014c007846f0935055e0fe8201187a1854613405f823216ec2d9804700a600ac009800f092a174496a805f02ae07f461a8c27185630bc21c835f05be42e4237888c82af17443048661075e055c111873086b730bc170813b02da30b2111c02b023216cc33084ad008e014c00783af0f46126c27a83dd04461bcc1e78c330a2a4b4a111c095079632ca02fc02b0ba24b543048661095a0ebc100822300be1cc2111c20102af00ac2e892d5008e014c3998805185630bc17081571859017e0498201215a358c02f82848233182433084ad008e014c028802b001e0ebc30986170d560b3408c8c09187a309c08b85d10402024c96a86fd185e358c14282e1185a055c02f873082af014c0238051181212b4015871b248d017e1d787a30de6127424d815701a2088c1e790ed0ed6017a08cc6ab059a00ac0288047095a185c30986090cc20ebc0fe85d90d2a434408b81190e661ce458e8b1b1842302c85687310fae234488b8d630cee19d432086ad0d221f543b5835a8d57011c02887050d2a046c08b8c0e8d2b12b42ec800f0056011c33086130c2e434439c87d70cee07f430483af0e661cc43d185b3093a126c2c584f50d560f74383869509ee314234ac69503fa024c88b86f3072e19040ab80d104460f3c38086da8e0f315465d8093079e1bca382c00f0056) (ReplayFast.packedGroup 6 0x23c613f832304f123be7e3869d1f9503c6078859491bb04b425448d985aa4fcc1b548d780820212469c8d311ae0b1c46c48d391a623ba46bcab905762a0245bc8b711ae2af415d8a8691af235c53c48b791ba23c2459c8b7126222d415e88b291b30afc53a48b7929622dc15d893691a7234c15e88d891bb235c46e4a838cc642aa47bc8fb066a23da53fc5dd0c59060e0c1936694fb07ec06d8487021125a6139826f065521d64568889057a21d249cc17523dd24d6091814e926724cc49c8a7d126a143c4b4493992662a0c9b58938926729fc53e89350a1e251c15e893294fb14a428b8a7c94ff2a0c49c851114fd500e7fa864b1fe5402e2198dfe999318748054a97952e193c3258cc8952f331c3268cd888b7036c22d493f927e0cd44a54a8f952e2a3a8fec1f103ca07ac47d415f82be47f2a00c50123dd4ff69fe83fb080e32429fecfe307fa32729ead1bf23dd4ca60ea9328927325dc4a682bd127124d64b88949057a24d255ac1d527a9267e4a481e1133d29fe53f82bd156929f69fe8a7ca7ff40e41f3901e962f036c2454a83962e2aec15e8a82a7fb2c1415e8ab2a7f7026c04c81dea7a7026c9e953f98206036450953f7814a077a9fac1a1018d257e287895ea34f074c8d353f383b20ca29f8c52715754fbe02480c727db007c0a753c183aa4f029f5c1510659066e2ac819aa7d300741ed53e7811a4ba213ac207040a09d2952d2a506f94f9688480c9008a041a9eac1dd02154f060ee8108a75b4f04458539da75a28f228dc51b125a4e74535451b8a364f5452c4a3583b214ea506ca35057a28329f1c17b07064f8616a836aa7bf081c1058326a7bb0af44c55315941e0af451b4fed9fda4c547f24a238666288a28fc51f125a148452e451f8a56147a9edc5ff077637f228fc51f12454f660bd83ce8943128427f84fb02c20f6a945c3b7076613ea914d28b24514f5e28a8a62a7ab146c9ce8922905720a441585c490df21b443785c490d3219c43485c4a7a7069c063533f808202228f7d1ef0a4a144c5314a6594ca144c99f4a6594ae147c53253d18a4e2962996c5ff2659146e291851b12514be697c826523fd4eb646782bb14291e7e28c892882eb14049d684fa81a705d43cf80d2a79f149c2958a82a79b09741228c46948329045298465148d29062388a40a7973f1c7d783e51f4d4f261bc89909c6738cc9e44a4188d229029e4ce8b048a3afa719c25d04a238ca9e3c529124138de134824f04b638da9e2c5e70bca40a29e1c57522e14f0648c82bb123d4efe197827ea50b4a149df88c5056a23029dfc8b9250b4a1416082b714114ef616a90c8a777058c19653b994d60cdc50e53b78dc618ca54bc33d06662a5a9dac1f3106d4ece2bb84f2a7631b8431953af88d611cc52053ad82ba12a29d5c52b123d4ea6115834704ed4e9e29291f0a6e70b541e750f39cfa096c6564c37a1e609a412e8c36a65f055418d50f39d16096c6634787a1e61e1a98bd323119a4c5c51d4a13a6e64cbc51d82b514254e9648f8919057a24aa9d1c92b0a4e29a29d0c03f07794e7e8588164a73b14742948a5ca7371454532538d869e4d169c69344a733189c844d0891a8234d42188d36a72f14ac48c5395857a28429c9ca09067a24629c8c4c9271f10c4406538d8a4e47c29c5c3f120094dde9bb891ea71314ac537538782c60caa9c2cd5d07de35ba9c1c6ef09254e0600d8084a6ff332482e83f320654df6106834b04fd1c5629588b081e31c54078537ba09e35f42199024a6f3078c1bc839ea6ef149c51c535582064d5408353758a4e24aa9b9d32f139d401e8038cbb07c632ba803c3fd07e2401a9b8c3fd1fc94c6698c892aa18b431420953278a524c9a9b7c9cd26db241c29489d0a6970454839531fa696273c46682b714254b5698f89cf25aa23329b5c51116154da61af830aa6cf05fc848536584ce093471b508fa11e3f243258fc6a6c701b411f4c43a6c6322c1288c42a6c709a41278eaea6c30e0c0634e7b9cf63f5a05fc09b017d4d7e04f80c29d0f011c0424d099cfe34242198e86a6bb01349a4535b80e208f2612cc2504a230ea9a6c06d26994d6602680c6a6af192c80a4e179c2e193c3268e269c2f385c3258e14a6ab07ec24553538d260554875525f801e497a9a8ca6f0a5624aa8f7c92d23de29aa9a7c1b3018902fe0d280bea6974d2c15c82c51181427629288ca84534274114534d864608fa9a5c8b9057e26f29a3d34b0c9a4d1a9a5ce930c9e3a329a4c09b034a031a9a3c64b1d154c460089310a68b24a4292892ca687144c49253418a4a28e299fc50714b94cf699b8a3ca6770af45055339866a246a99bc2bd14294cd60178c30a6670d8c14b532ba65629ba998c91f058e22c2997d32f057a0b0c4de532f93820ae4504532d8c0a273a995ca690a5224aa994c1dd02054c9e51e82c313a14c9616388cea6474c8c15f82bd11894c8e50482c7118102e60dc80c4816b14ac49740038172000c05a531fa63e231416188b8a64328cc16189c2a63f0b1416389c0a63b274c30e89c2a637036415553198a5229ba98bc2bb142539ee7d683ff1919351e4e089d306ea26fa6a2cd4708623512681c0d903e6042a680cd031cf610e46804d03889610c4681531588663532989c09d01854c4600c8084a61f074c0ed8102a61b)) (q (ReplayFast.packedGroup 6 0x176425c86b926d551c606d845ea8df01441e4546d95ae11cc58740a7814e1092a35c015004a053a9f6c01127d951a62628ba8a8cf103c0ca87990f76159aa32c4cd1639518e2668b62a8c3184c2e25269a4d25152a2fc58f0b16025c3088414a88f16342c48a62a5732e2c1728b8ea4e301149384adba88e51442ef8adb08022f925c4c7cb17112b6e2f385c70b5210045b9840307d22ccc5dd924f08062ccc2c58589234a4ae45ec84d7093e2f7c22086b515ae1b8456d52b9895a1984a2f945517be1eac3d184e50e421fcc5b2803b022e4ae2a1fc40d287e515aa2fc44112e551760338088a8b71f2c5c0440f8b1e162c207545989b644faa2bc58b0b125132a2ac58b0b1a198424b545187ea10045d649738b16163433084b928a225cc24b545384860842a28c58b0b121ad425c8564a89f027c01451118b16163425e866122222032a26c6b50ac944468888496a897026404f845c881b163c2c5860d08195126130874a881f0254207544788022f9aa22c4ad0785510e0ca85668933162c2c6811709315106207943f8f261edaa1ec123005150ee0ea84fc85a3199c16844138c1a104a118c55b06f208c2a1cc6b70ba2187a3c3c1f10f0d2fae0548beaa86701c4a195437871a1b42a1ad07b048150ce2fa83daa81b0f8c63052198bb24862a02ce231bfe10bc70650439eae3cf421c8d249c5b03741574d4f89ae45ca4f0c141028e453a079c1ed208603ca010c0210849275e27c806f07b922fe2eb87ed0cc61c1a45dc8bb13ae22fc15d89e095573d642618f2893ab2aac6a7826104aa38b245dc9d5058e0af445d49d593aa0afc45e53f3892a0ac29f4d20d0052453c03282b09d5f091412c8eaea523005400e80868e9f13cc94884ec854f18fc153874f0ca94f4601d8213216742cc09a48c9919228dc1638a5aa79716e49f44ec79d8e3c8c7ac84d51b6d4a0e2d49282a78b021c030806708bd2aae7838aab1c8504fe8408f10827304fc002813892f70dd44bd49e3832a06646d549d992fa278c1bb89d8a6b7180c32b49999f4e0fec7e343e1a79626647d583e11f654b362ec92cca52f174494b5203806a480a997c5db281947f60da93f2a22b18648fe50af866e4cba83fc5e1278940c62ea88089d4717d49ad435b822e0d6a6b0c4812229353e75482471ca52bc636786cd061d2aae1258ea293bb11142158d3692af3584578843d088a10ac6a7494593ba25144ab8aaa928b0cec19f8944a01f112421d8d3895f31a843518f5c92af0ce44ab4a818026006c04448a1808a032244eca8115f120fe44e88a1107d227680788390a2e2272807c5290a1e20d2214c43b08523c7a800c9210a4e291a77fd3d11245295e4918a590a22295a71ad4050992132c6de4e338a0a14744924d679b763d6c77f90af1ebd2bc6578842d087e403a578cd59084e359a56ecadd20020fbc8094add87f60f8c8184ac39c6638d2234cadd20fe2bc42348ac2a863005400e8088a85f1b8428d514b87c60fec1fa9030a12b42548a584cb0962387aa16c51d107950ae89f857512692b7683f8af115b928062398a00a853084490a867895e341fc238846515e1509e2ef9212a84b15949e3c7b90f15354e2608d52819317840644ec79d8e36f42678dac9d8f134c2688f289c6b39347a4824b1d4d311606c81028fdf311471a826304923b1a329c7ef0ca5309661293c6a847135c9155177a2ee0e8aa10c50b13f1095e62d8f0704ae3a8aa0fca13215550764e08907067a2742a0dcc6b04c63952a0cc4f30a35257e4af8a38a82f45dc1d053cd9e0e3c0c1ff8c5a9c6f2fe41f28c028c0b1814301897694f329e451d4a29946e263c1b98a28988b311461c824b19a538d674882571c69309671b93cd1849504ea09835093bb24244f6833d13b95056187941386420c32a08c5d91ebd503e2e79070a81b174c2e68e92a817173c2ea85db204933466688c15183612f46114cd1a816135425f8cd0a81732c42608ca8a813192463554078cc619daa02cf29099a36b29f9c04909b624d29e3c74d18d24f1c614474da7e61d3471653f384c6092475453f198d2098461452bf80264afa9e3c263049631029b5c6610ced4d9e7ad840718d52c1e5838c651e920ffc7904b07960e0fdc2028c5e960f31a41fc8f24912701645834891912211c423e88929123224423988a893cb11ac4f253419f4e32141ff8fc691bb19ac46e53398076305296cc5d5042547f62e98e80a2e345c479983e31e4945c61f783fb1e3942ae8558c6907fa3c92855c40707f6317a53ac42b087a3c7a4cfca75133d3f2e19e89549f8348a448f4e1b840a08640144d55a4524ce44964c279a8210b47e0436d870a0db24ccd3cb07ee0fac7d148f791ee266255ed3c71495267e8fe899e94f329e44c948f7867a23da32ac5ff0ca92ae6345851a933707c40f48838927b4b644cd833d12792a9670d84bd1bf52a5678383fb1e052a1e4448529106125369a0894c92bf257c4c84a8195ee14444b14a7986e628b24afc37314551426613850912be2582382c34727be1c12082c1d503ba041253ad1fd03d2078c47f499993320ccc4814771a3161dc41ae49bba396160a4cdd2d9152925369f8894c902f205c1ba83791335205e4dd8373154904ae6aa812b102e1134224900e926f052c0e1467f8cfe0c32498c56f22e1) (ReplayFast.packedGroup 6 0x12b401a84390cc24ac47c687b51cba396c30b8e3d0402024c0064f8d8b5616cc3da879b1cba3dde007845307b531ce1df83cd095a11147c0811702d64ac43da8e5e801b0ebc02d84f7001a1eac24d43bf879a113405785ab077e135c271921318e6017c3cd43bfa42631d2057c3cd089a02bc1df92131eee31d426b8c729eef0efc1e68f8d09ae113421c84451eee3de4211845307e23dba7c6c44d087211141df8f771ef6108c2298802877f02bc2228439089a0efc7bd8f830846484c2298c7510070fc47b8446da59e11b21dfc3cd09c6045c05784ad088a1ed43cd805f077e397c0b592b0877f0f3427187b5015e1e6c02f83f108720efc9658f7f10063dd21dfce5d1006396a057c4450872178c0578f7f1f123e5496092a8815f0f342228439089a02bc7bb83bf09ae3e3c1f78180877f3de47c592c11f2106067bd92c11ee102be1d883cd077e16c40c0802900ae179c2568445087202bc72e8e5f258249e2057c117075e00d40fe880525a602bc3994181879a178c2f385a9095a00d421c844d1f1a06047bc8e5d1efa4b867bf92278cc21a7490c41818036043c09884250a5e06040ae83dd24f2489c7ca92a987de3dd293cce6307de396a913c8050e661e8c2368f8b1f230fbc7b74f8d89ae12942128f7a879b0f3400983c2879b3e347c8922700e648ac0988619015a0f0492583c3079a101c7c54f919f2249e491384392362101c7be4f91a44e11342038f8e9f1b49e421c844d099a12d47c68f912362492c7bf4f91a4963e427c6d24b1f1949e62d683c09eef3e0c7bb92f31f01489e21c844d01dd46c629a84a881df0f048d283c30b5631d4638801101de4bcc639518584560ac23a1c6250e8644b2893c17106ee067a7e0c29d25ed35560df923b037502de04a8199086e02da112c4cf0c85063e91190ad031d07fe3ab81ff0cc6045439886f3044a4b1a664c4e527d92c562f0827e962713cc97984f09623198408b922686c30d8416f4b0d813e447a585c1f3037d25de54789769603045c91c859f25c12bfe021943c95ef11dc6644aef898e13146de4aed87020d2c1d34adb81424fda56cc6830d510b4608d82d095a7173c1084acd959a10fc225905c959b40942229012956f184c2124aa7a73e077a400c8011f812a8637388e50af2147a549d28b09fe077c09191648b9b174c2e685d720e129fe8f68a6e93c716a41ee49b79466292c19e8920934f0b5c19249a58f5e06ea475c0ed016522ae01a8193016d224650f83331255201e50d8a33066a292a401c453084520061cc8d548f53183c312476193c6338c0cb8d188dab2694565855b158d1af610080930de5008e2d580228d1f027498546858bb246149b5467b88ee165224ec117098211b6330849c83030604097422984520a1222bc17d03ee15bc0df41cd8d0a19ec2e24105820a2b6c2319451039a115c37085e30b36074c373853b0cd213743474457a8a22b6c08281cd0ada492a21dc4e3249506160c2947886370104a274105a8a210ec2c4831b0b1e520c2c68aed0b162bbc231846d2426023408291ca8877492c56d441785de0daa18dd48308764a2c231831b039a449ca3b84571122171420b845d01b611d222bc46308764a2c0e694770636449c56d85890dca1af424f8457082e22ac2e246bd8dca1b7c347443ba88e0c6e0e686ef0dc21bac373912715b616343b0880108762b445538ad50d7a15b418d46bd95b619b436a81c70b1a118c4728953134e0cf41bc8b110f520e7a21dc1cd0dc21bac56d84630d7a15b48d8859b082e074c53f853b09ba10ea35ec6e10dce1af2400c761039a1b8437586e7224e2b6c2c6846316162c34569847b0c3a23ac0fd911f0b3614d42b6927916022bda3b0c1cd0dc21b9c8938adb08c6520418d41cd95b6118c0e68761162a2b323b0c1cd0dc22b6434d86bda24e2b6c18dd4830d1d07360e6832f0b1616342c48aff0d7a0c6c54986d7a192237485c46bd8b12162c56c81cd12de16242c5858d15fe2b6c19b8a9321721374a2846a583f20e9a18dc5890b162b640e683350dae2ada0e6d2a915b2162c2c486bd039a2c4c37186df156e2c4458741cd95b21a94403878510021d84954858b038e07342c486d7156e0c6c1cf46d78b161624376946c8d7b2b6435292a915b619b436a858b039a1624a3686df0dda2c4c35e8ab68d4b2b6c33686d708021a9235ec80110061d843f386bd06370dc41bc8375136e2a8484193e3059a0c6c54952a9959a1b8456c869b224e2b6c23194830d1e2c56a2884dd09c651fc27f4b1195b619b436b81c70c9219349544ad995b2162c2c48b110dca51b256cc58b0dce1bac56c8b14a90b07ec2cd512795b61a04a43445788b2115c22e4b01a90a2f6c84f84b516cd22ae58088aa9563482c01d8115224d25962c5858d15620cf44b24187830e0daaa43cadb24965142954c3a325521a9221dc43b175210f45f0443b887611045d743d387a6117a56cc47315b151861da85dd28c152165d784b109862f6c29a8be0a9072b6c2f19450a90315b48e5947f83aa166aa3bc3d328ed51f62668b64a8f712b4a375479830200a2a31c4c528c551de22f81dd0a012b6e2008adb28a2484c2018b32960314ac41c445783b6115c29f4acd8b1a162c3758b0108e62b32010c0210b8951d690981068a73127c2b88538a8e7)))) (q (q (q (ReplayFast.packedGroup 6 0x1e0c3be888f11361ca43bc87e702e6067c86e84392385218e29088348a0f141c4314f73896a132c7f04f718a1a3da62e085af0b7a16dc2938834848b09241228c589cb71fcc00292aa9a13474c2334c2b807e176c21792bd1855046e08d82d386aa0b4c84d912c93ab06e4874475f8bb61d7a20dc41b13a934062be868b0da133ee1d883b7029613b2561c3b1076e1a24275494d83b207540df483b8a32148441d48d587e6400a33ec0e508c116160bb8141037d12368c09253037906a623b861d0ca503be0d486e501dd0ae684991ba84a34da418740ef83521bac9b780ef04a206a4a1986e50dd61bb424682b9213a233a246c2c112990ece6808d0884a303bc12881a92376452432d86eb091903be0d486e503523dfc12893052376424c8d686150b0a039490691df052e058c03383b306c603bc72d845d0112011c33e851e8767094498291ad2376424c2c280e5241a477c0b188a107662b0c63d84ff11aa5052561c615277a0a5a2c2c49523761b6a244c52711e506a6033825101160364158909303520d2499f9433158612247bb808a8353094404580d927e6019c158909302c650cc8d68089008e010c8f191df267e2b0c24493bd196646d489a8101106e1614a0a89c3025606a4365838e8b0b094404580d927e6019c158909302c650cc9de8ac3267e022402391ad236a040441b91df226a32cc53e848926de1b7434485850256270a561c06723e512262448ac32866022c033933f14fa4e8a561d4330116019c99f8a7d0586478c9bb49bb9376161a46ac6690bba3da2343c6870d51122612891bb0562076c0eb80d92252011c46a848f0911204622990e689130fd4561425184a2022a15cc4890cb509467bc85911ee24dbc7b88f7900ce02240228047267e3a8c40888d519f609442258f730dda4c6415c8f7499f733ec7518f7b1ede3dfe36f8b1a99f73dc47518067011201147bc85911ef63dbc9828489158611c467d8a329ef71b8c37686329ef33dc47bc91f10dd63dec9cb8a149ef70ae49a84f79939a3a8c37586ef1edd3dde53e936e9eeb149450a46c186ea1b0267dc2b5274e28523a2c55b03ca443a20dc41b26ca1d12408ccfb048a204267dcd0d04ba33ea7b9ca33056a282a7b8c6e50dd2284a7b7ca1322924b527b4c5c50c2a0aba33ec61316261774a30867d0c693d9e3d781f303be042405d90989ecb185489e4f63836a239276bd1bb1dad2af655e8a469daf189c1564eaf89463ab60ae84fe9cff19a4254433581be0cd2731d40b265e39fc2e48e7c8c9f398c32793569cc7404c32690249cc328f49928a6e9cbf46ec3134e5da102500a72cce01098a37ea718c52f256938be18286a8959b2b346be8acd1c5e35ba6e0c43d1b8138be566843d1aad0946717825104ba38e2717ce93048a3b226e0c42b201929de29a84f08143185405048db812a02ca46ac8d51c62094473e48d584ba091475b481184a2341a15bc81111aa0adc15a88da91ab23541608a7698e70e240fa48b981b6035421147539f8e109c7df4745883638bc1288e6e8e7f1b7c31a441b84ba3aba1e6cac1018d06360c681130279059e0b3811122610d6e25a835a850f0d549578286814332cc14980a105610cd620d845c85974b5c1e142c98c2a4b7a113c227117201ec458422780f201dc48341818fe64a4a006c00d089610e47b3822701523b5c0c082cb18de3974756805905910b2e006844b08723d9c11380a91dae06042228f6923be4c4412180e91df2192c6e08ead1f820a743a2875305950b2672f8ef8844f00342258e5d1d5a06042228f6908723d9c77c822718de01641f98e5f1eca495c76b4227801a112c77c8e5d1d5a10e47b38181088a3da463987cb1cb239841398f63044e3b5c30b862708aa0f32113c2510c9617bc2e48fc1053a1d1439f86f70ea6089c3038335059131ce0c0844b088a00347b484391ece1ccc8568fc11dae495c6394e61830239740228089001a112c77c8ead08723d9c02b80611cbe3b5c30b83cc9cbf09447e0829d0e8a1cfc9764e5d830210e4225800d1ece11146e08f689cb7077c080808a9b83200c639c3ef1ec9200e229943288432fac8d68420879b0ac414a4181889600347b540a38146115421040ef80863142006c44d087200341e680ef07e20602077c0ef1b9613947c743cd87de06060068445087211340c083cd015e3e0c92a8dc4879b370492a8f7083033dec92a8dc2815f4b04229879b001e004493b83da801b111421c800d002202bc0c0879b1ee63e149608f7c8303113421c8445079a003400880af030212b401a87b50f36178c4018c7325823e249138e5e98e712b47ba92271cb5200e01a92e11cb906063cd818109ae3dbc7c092c11ef106060c08f82815f02bc3da8c72815f200c1e680af09ae12b401a83ef1f161984407c80f1c7b14ac90c4c73900617441e680af09ae0eac00684ad0872398472e81170cc213dc054849b1c7a1e9c100860f0b4e17b47314803879a02bc27183ef1f290efe2f1879a815f11341f78f8e801b0f342228439089a02bc2d983bf001a135c7bd8f831eee200a006c0af0b6610e4639800d1ef23dfc7b78f779eee42827bfc3f1077d00361df80af0b5616cc1e68439089a00343cd800f07e23dd41ed84531ef6138c7bf4f759ee2138c7ba400d877e05ac08b80af079a) (ReplayFast.packedGroup 6 0x4145af4483820a2e121cfc10517490e760828b2c872b04145e84331820a2f3a192c10517190c5e0828b90862b04145bd42bb820a2dba15bc105168d0ad60828bd2854b04145e042a3820a2f3214fc10517a909160828bb48443005c14d8847229d08061ca935283db136ca154151873223da079c5b50941020e2ab86c2804b0804397402181e6054414f886b0106008443688590546219c88187830f9207c415a85b10b7e18c442e867b0aa2150c430886522860a7c15a85c3004a45742ba817d0fd21b442708b0a82a30ad4371802110c6226c42383970416081c104881d10d62164066863f057e07b41d08ecb1d4a2dfc3bd83570e060c5c0a8832d10a9008642e82b500421b8443384770549020e15a8847057a0c52010c20b04120ad41b48857108e0adc0418205040e0aec1228355004203f43718859057a0e746258e3b04920c92010c0170416082415a836910ae09141aa885d0b7e16c415b86450c620a7c04181f30b8616e400a82210afa15d41e4886100420eec6878ee308723b72122c85d0b7e16c415b86450c62082c15a829f010607cc00a8245044215f41e4886107763db40068d2c848b0aec15b820b04120ad41b488570106211c102820701fa1b8c42c82bd1c820e74122832584f2212215dc20b04120ad41b48857056e211c371889f057a216215bc2b5054b1b7c435422183860704845812b213e1b42041c08301e71b7c15a4083856a1b8c15a884705361b8404188d3056e03cc459852910e903ce15a820b040a1a0c1a783068107088415d82b50dc200741028207002a03cc4428325109e020c61240f3856a1b84105820906d2211c102820701e6190413c832f069e0d1c039899b07461dfc3c187630e2e0cc41cf84831102208c41c82a506aa42ba241c8470a52206c24187b2873f0ad4423919f0f66209a198c82d10fa14a443c40f3856a1b84105820906d20cc441f80f28663082c1048369108e0e7c4408821109a0334198439f908e22ec1ce40f3908e0814103887910ee207c425839d019a120c12a874d01e5088615a86e1041608241b4884711060e7c428839d044220fc43d439f91520ad41058205073e0c1c34586fe873f20f41a7852911590aee105820906d2211c1cf8883110e209415d820b04123bf41aa8ed2873f0ad4370884710560af41cf482b910a20c429486dd11110e7e15a86e11336082c10483691dfa3b4c1aa883f10fe21dc4178333073d1bfe454942d11310e7e423863f112e1bfa14fc29f05471b8415a429f853e082c10482b506d2211c103839f10ae2114433817103ca216c4318ea505420a8c42a882b06290a8e42382a1054616241cb831690b7082c104836910b6229442c482b8b12211c1cb820b040e440c5438782873f211c15a88670dc64bf42e185b10b7e16e4414852910de0d3c32043158dc6216214fc2b50dc60a7c105820906d2211c42c92fd10550a7e433889b0b12082c1048369108e0e5c1038859108a216c0f881711d363b54765829f062a07443c1839f065e0c4c9ef885490db1b8c15a482b90b63b2a15ac871056a170c2d885bf0b7220ac1a7852b10d921c632082b490c7211c105820704123b5477b829d1d55214e0828b98856b22bc15a8858873b082c10382091d320d5475042b5908e212415a8853115e170c10285b10b7e081c2dc887110ae218c7528b7f1c8a091c1ce8783158607a4415499b933622140f5883090c7218c42c4b01886a32aa561c847072e082c10382091d4a3b2c77b822105420d5c42a8a87a7d6074245dc221109122be3778867114b2294374852910d922962e185b10b7e16e4415483f8b86082c2d885bf040e16e49dd93df069220fa451c205040e3092192c641069e2a1a18ac20b040e054418a8855068e0c9244fc20b04123bec1aa8ed09137214c42b431786b20c5418b90ea912f20742418866912b156c89b48699d623f5c1258e7090c70dd442b485b908a0dcc42b4853841608241b44847a41a214a421c4770ab244da079c2c101e5210672f931a90770d2c6394835813e45e23becaef1b6d021e023808688531df42148f3d084e3c8a3becf391e8e10bc79047618ec24532078c1e50ab211e405880f0856f0adc45d476583262c022e0cd1f1e3e112c7a045bd99020f9464545b78eca1cd22d7cfbd1a79141e9868d69202210e46ad44eb8776193a1dbce19097a37da1daccab196e0f9466943b18f461fcc9b542f181b24612162c2c51ac106761c191b882e70ddc0ce4017a516005a013d0771bf612d480c401782e617042d785bd0b6e3dc42838835113e005c3738cfb1146148c44a401782e63dc4283889f0dde216c2de85b70b5e170441a83b1076a0edc4238017095a13ac2768ac311461a2c18282fd06060bc419e88a506f23e5c7cc8f611f3a39946158f9a802f141c42385bd0b6e16bc2e0883502e6009c1d88017076e22540a7813320ee37ec333c4af1bf1141e0b986671586141a333c5150a26210208dc667023505ce0b9850d02e64a2c7b4417390761df4373857702e622bc295884282e71bbc42d88690af24a2c2e085af0b7a16dc41a884702e6228a41dc83b10d217042d785bd0b6e4a2c4318894907720ec44b488f88024012434c5130dce1454420477d8b8216bc2de85b710d11de617a86a882e70de40f185410a520cf444f93790ada)) (q (ReplayFast.packedGroup 6 0xcee19d8a3d067224b219dc33b067e247a7eacd43089a3f52281c8e321490dbe9dd8ea30a050c861908bed06dd4296751832ca14743c404450a1804207040e180430f5d2a9e3d78aa695bb155c56e40a7830a029a447c88f1ea9403e858814e8a2314448ff43df80320f7a56ec563130d223e63383f31e610fa656e914b07d2223a66fc03d19bd3f16023945c93cf403c7e2843f1a79145e4f689090a2e279a84ec35108351c26018870887f34d0484e840507f23eaa84ecc7f07ee322a81ed0b1024e13c27efc42b1ac932ee3a6835087db4dfc1f6903d080a32ea1f6c3eb07da3362613c3e91925054e0b5815293bb27746134d459fbe351284dc68924953f7e21c8fdea13316a49435091a7760a46a1991be80470a4c0118290a1170ffc63550119e2e404462e5081a24642aa14ace451e2e098c62e40a5814a0a5c14a817f1055408e34a8904a0331ed458350178bce0232808c3ff1e19402e2008e52a013040407e802102f24792801c5a91f6b02348554fa1915e10fc2138d1e9f37207c9754f9988023c927cac14b0a353e462ea94109f0703ec7c14f8d82da05bc6064f8b814a4cca3e7c4d50f9d2aee55d838e9f1303bc9ea4f8381ea42c43974f818bae176c88a8e969c4b39d47124f7f813e11827bcc2d5071d3dde04e9361243d3dc60a280289edb3e9c34f9016928f14344a34f698a2a2c12413c0bb104d3d9e1a593169ec34fec0634d618032358278fcc2526dd3bde23f83dc9dc703fc07b81de801f0064007423f817a08fa76acbf707f6300a765c9170a4e280a687c4d1096d2d7e25b84d520c92aee170836e801f003c5af4a8d951a343c55d4eb189e613c42c1849f23dd3aae02583cc9d4b05bc0b68c209aef012c98944bf897e13546bb4ea199d633e425e8cf09c1b402c7064e9b99d633dc2188cec9d33049c0dc84ee9ceb132c26684c7204538ee2f092729c67061429e43c78d120f1a716c38f051a171270fc5ab25bd2fe620383ef17f1386e05082ac9ad318542e2435f86be0c2a6b0c01f02c934762d591088037011441882b100364562687c337129133ee1fd8fe481571cbc40f80aa996f0fec7cb4b9997321a8c3508ffe98574c440614bd597a63f8c1f78fdc97a70f8c1fd8fe88e0f1c1c09e4bd18c6e238a5e7c57d0a352f366be83ff1ab10f961f28fb4978311745dad43325d12e960a0881e97333e8434e8f9e97234c3c9834b8d8c4e255a5c2c09d06d60a420ddc02103b6075c41281ba96ff17849034b7b903e040a5b7c95f0a5228ba11fc23f0f5e1d340ef4b5f803620aa5a3c1db03ae06fa596c1b1034e077a38cc0ff0e312bfe2038c9e910f043c85b47198092221c38c907a958701340614aa5a1e20212547c241286a05ec8ee4a8783f2042253ac34724cd295e1fd8e7493eb2fd41ff8d4a93e74fec06149e18d6a1aec78d49d587de34724d3d237241524460b6891092ef04940b2493f951e24fc4bb49a58d761ae4830474b8bb21d2a2cec5310b3a167c23790a5092d236e01b88da93371834862496b8a2a2c223a1c60f0e85244618990ba91030254440490b82fe00a247cc59b03aa140247bc4dd2495234e7d3816d1bed22ee97891dc915f346c790842d1e3d18d610d8634915b25042ef94749153402453a8f41084e3c9a452c6ab11b9228ea3893c4913f0a2c157489d841a222412d825d19b5226e2ed93a086cb0d940ef44b7913612dc70f84cf1bf112de25b84b91c01226e5528e2491331a2444bc34f0d51222672b8f5d04c631b20afc34702bd221e07f881c842317541084511865e43fc97c93f08a0b141444389f50a2227ca443c51d28411416485890d0a0a2442442d0f92345220e23f83da86bf0d7c16a918e8f0f0de43c3470f8e1e30ca440d161006e1c3a43fc5f30e6121f627192108d0b00c412f86848a8b15144c2487b806e486243cc5d9280d21de10887390e6e1f5c3ef86770b4a44623e7d0c1007a1f3a43ac5d722ae4e82438c2bd282d21be28a8ace90db16ec2d6863090c7177c3184861801e4a7242dc3c30782003c86d46958d2a23e41ba88fa82b74ea4115821902b620c228cc5190a42255242bc01121bd105e1808416901b198c2e886b70c1e19dc3f990ad0eae0a1a37dc5d7099e111c35a86fb1019215616f82e10d55214631f81a8909f1134793484d8f52428c926401d893e13f200ac84d003a08141038015010a09e2426d29111462122285ca571c6624a42858a628a1314244b5889c88ff01bc23f484b9fd610d47fc48458f5e06f241fc0a90c2e0a521c3c17b070e2c2a071c0e3005120f62ec8261252604ee90a821080030004004813a9073012438cc09b27e9195626d91388353155c0d4407783ce01dc38c8654802f005c7b34831802e46f2417c01715fd073600b81cc8637005c18d4185802e0612416c017134920ae00b93e8904f005c8d047af802e1eba412c01713c1208e00b917e8e0b005c3824821802e386a0c1c017030505e600b817882bf005c0af481f802e459240ec01721dd206e00b91a88fd3005c86647b3802e43ea3a6c017213118de00b86368e5f005c8484029802e00a22e2c0170b891bfe31384219c5a1082361c6b50c45170e01d8663243116e6105820706920c9a2a8c04113a90d8609483608a8700dc3ff42258bae0892250c5cf2891056e0ad89a6820b) (ReplayFast.packedGroup 6 0x284c00e8a7d0dd247ba044c0030116006c7e28eff011247ac07c846109161bbc216c00f14250226045801b1f8a4f0421686e70b81000e045801b1f8a000c8f5921323be018c2d58501084629f47324003811603a4044801b1f8a000c38787b50b851c3e6938f5b08723cfa216c9f10e1e10b24f8c7b500351c3e04592ff0036011c0fd90a2885b022c00d80471f8a50c45408c5127aa4dbc543909c852f10b438782971a511c3e222842b1a3d10b66908f3908723d2a14bc42d1e810226a13801b9dfe50c40448297008a314438786e9003527b67de8d348e1f3bfc14b804518a20224a18870e8837106c7d583e31f6525f62bc893688370fbc1fd8fa2852f106c14b86a9128b1a24415c6e70f3d0a5e77f80030116022420d82971056451c509482ba3c603645c68a7d26890a5e8ef808b0c661b8c7b78a1318a23d9489e80430c6227b414b470fa28e006a20dc0891dfe25141a6841b14251a4601f870e8837022c06c8945069a0d2420d808901de2a048ef80031dfe2a544159149008644ec2d986e7091611843538690928b451c4a249538a5627424a2c9451dfe284c044494588360224077808b00063bfc8f18351152a44f47c48a7d0c4e165c095441b88360d341a480891dfe3c2a457c47308ca27c220dc8a11dfe4edc04483511dfe022c8ef8a131ede22bc89e8f6518f63e2c20d48af942618cc89e8f6526e60a5a42ac6d3230d20de36e863290231b248b8469196261e7a2e0c5011cc902268b8808923be000c34889530b821b26229927726091a4604491df1022000c77f869105731b1c31940898006022404593c123be22bc87d90e725fe20dc0fc8eff12f9022604591df000622bc87d90e728e2477c00188af21f6439c4a2834905722adc5408eff00ce02249388043225221b431991cf10aa1b24186494581164f048ef8003115e43ec87392ff106e07e453e835127aa000c87d8eff00ce022402186330d92251254aca13152a44f25c6ca1306764e641574a95a3aa2e324f6c5dd04a125f6319897d0dba0cea14cced70531263e0c38bea92a7254c8cc8d2892a710c44a942b9857247524a2c633128a1b1c34849458c66184c31885dd0d8e25124a9c4391a35251671a84f30ec2070c4c7441b93da18ca001c9450006106c1e3c687078e1aa220dc41b0f6a251220dc945008e000c628841a928b25143749147128b3bfc7d0894490df254c4378954928b000c4a286a90d12251437385198a32310c2938ac6928b251454a4cdf9e123c143248f06948b0c3c7bc830a8007000c895834d2205006e00d8a1290eb00e466f470f806e00ec67545c393aa0fbc79a8e4911023caa001c003008e3f1404480630a02248428a8a448007000c38792708007170c87f8e63011603a4895869b10ea010c001868912421484521487581121c3e0339170800738d486d901d0006346c7238dad0e1e002c91c45c3a2561a6c17982f705c20bd471a887507f6170a8a5ca4d0d760e4214ccbeb030e0a628a3c6ef26892a1e40f8a86a2873c6c6d584d51e1944ae525852b12412bbe52585131489000e92e8cfd1cae00e41de87910f1a1c4c3eb8003241e064c72082e51b052aae55584c9098a3c8a3becaef0efa13347ac51298d0618ca87fd0ff222b1b744844f0ba5aa284c8a4913b0dba4a0a43ace531e4a3d7477e866310e92be657c8f070d3a3c2a881ceff1f4127b6362941492133bfc319470f9a3636b472380350e1d106e20d89ed0a56242287fcabd219b3bfc9d8501d9e4a49747294fa1a64229220adc34702b520b6010882c97a34f2c5e84831a41a20c245fc4d5117d227e06e889e962314d426b85ab084a007c2d684a895f7130458849ab9dfe4d523b2c03b0ec915562aa8afb135522be7d088af1e7210cc6904e75a19a28f2073c0e703bd0cee19d941c9c4b130c7124e599cea3962712c4c91c4915ce27884f30ae612aa2e1cf291df2391c2e18dac86c30c2c1b0830e933b2ab42ad899c86530ca49ef874c9a1f4a9c30f44bb8976343c80e50fba1f634a48958d20a1f743ec790844b1e9543ee222843f1e4d43be12e8fc690474f7c411483d8cc220f268bc7b504fd2a361f88fa293b3279c4ec84431a6924f649e8a8c814f029c0ef41298252077a621c51912a1276e010881e8e8301642f7874084af310c12b497d9e0a3c0c21f8d1692f725f44bd49d993ce3ea24bec9d906f20dcc4ed497b931225ec4be4afb8abe158c57d4ab39292145455949af91fe14544d750658c6e13fa440c43911012d7e5af8bfb086230125afc44b0866330a4d4d06516be451c25b45558b2247842aa474f89da049c3a745558daa154c2aa89a8a1d3096c74849a38aae15644d149538a1a149c4a9429185224e1a86fc10101f2077a85bd3c314cd0dd61ba891ea13342dc51c423b8476426411c423da0f608f286ec0bb017a00a286dce4524ba3c32852d0a5123d20a64338527105143160b088269dff1b947f34e659cca4314494479f9dfe14843cf50cd932a0de45394a3186e628c2862ce6527ad42ee497855712410dd64978375123942de9e48a6c94570dd451550af8282051c01450a5925e0de447a4e658a1a149c492425f9cca429473c825f19394296130826b185d39967cf8e6504c631f27f3c6eb2689309e64e83ef19250cfe19f8403184d0cfe64b83f11fcd))) (q (q (ReplayFast.packedGroup 6 0x309e61384071e530fc47f44ecd9fd63ff473c88811a9527f67948ecd1df22034793432d8a9e156c4fe40e7802a1d34073832ca14710f46024c4b98963174636880d18b13e367c68fe2986330c4879506599ba111c66b4f8da04e3dac770880d20492c066578b011949382622384311c1127ce6578ca508722fda4e5c01f094641924e2c0c5036227ca12cd0bb1251034e4e189bd137e271406989ca82a306540a8401b9f1a096400d4f8d9e9239341308f048cff43a466941cb95ba19fc4c4419b82d63172078c0f10396066a33fc5591405093e127867e917722ec430463b8d6e18ea6b4d25f1f1921de77f863082b748340ad486b868e000a3a0c2091ad10c8677f886a847f07cc11f4239864208e2055c081015519fe32587408c77174443b4077890201da16ec2dd0cfd18e631c863b0e613e7627f850894f714a447a463d8c7a29ea6e7cd330332065c67344ab837e05dc0be84aa9a67373c7ce81951a6542762a68990a10b4a7c062917505bd41de1569316a07b232c811ca69058e28e280ec6c709e5397e72f883e8aab157c2aa436d86da0b7a7e9d1530b3d23be47786a10d46417a7b6cf6d2025100e200840319393f2e9668f449f8b31841f78c68810f01940434f2b9fe61a747fb467da12619f47954fbda1f23a8c22c4fb39e9a1ae47a348f989f6135c47c4fa9a152349a7d1cf170d3a3c6a7d0c013270129962808a649f370d3c00148a581be117a29fc4ad114906160c2853e9f330fec68d4f8d802a4a6c18d4f8b874a1bc24d5c0d9235a26aa03ec03100f93e260a492669e3b0ff480648b7916e0ff4a0648b798be0fc478e4503a776140a459c8b70a5622ca7bfc4d9247930fe0a585088e5b227474a872d187d3de60ca81991bd930e6134825d18712a9e0a38aa68ae740f42b94c3184d209746184f718af213ca7b7c2e5030d3026019803d18113d961a4909282874c3c0a193069e831a743384f2d9c8e3c941318c5e914b0c344528f5294eb29d475149a3892a42e4933499d93462672653cde31bda0ffc60940e7a0f60c8c0734149a35a50cc1564143828605247cd4c37986e39347a4826318c9088611082ae91fb39447aa826318cd06b60d688fd07f6101c65348fd835a404c1fe8cc68d2b14ac28988fc8ccf1a542958666935f26bc293850d11f93cae751823900d21182071c63f0fa5037e06f80e29e4748542cf4f158d3a167a621d2e5188506b620183f5080232b20d1c1ad0346077a785c5d92482434276bc6e1092525fe3a6832c8fe3064c6bc455f8fe215842af89ee8fe326242ae897e87471fc41d14ed586a242e428446ab8d5623741b446d583d218fc8bb42b385660d9a2aac5550da91fc63f886569d43002c45548a5914a48d2053c61308aa029a74dc4330896413a736c0c5028e06ac4f94e63a24232bc2268bf69aa709ec19d44bf9d4212fc6a98d5a9a83232c0588990883b1074014488388fe077c44180df005134d6306916a955f1cd42e7928095232484521852314951d561eb83d90b661d52545ced507fa101c6ab43df866a0f7a199ca9106662aba19bc337067a2a2a621c45503bd288e4978a23147d286e519833314352b7e4948a3906662872559c6b714992a3678d8f190d6a3c524d0c44b1955265e04c8f7e91f709f419d415182a2265c47d83371341231646288cf067a22c240bc817151a11242258fd2951b35042238d3c92ef2aa47e58ade86cb25dc1b245458ab615124a3cab30a4e251a4a7c94f1f56101c63f494f87f60ff46454943a7f6030240bcfad1f52113469a4121860e048418745bd8b7a2a3463f46958d2a408c4a783731285199e40b866692a71b34319433b98861b9c19d867992a6241a19dcc430dde0cec33c4e258c0629ba706d2d5160d273e98e89ce9aab10e47dc45b78bbe48fa1a1c3430b6e084a69bc1b50189238ea1988e29947101c6514c518d7a1cca621d345171b1aa4344879e962744dc51948e3a70e238c1954abf9f1a44ca55bc5e5221119e633c85108567076c15949d9824a0b7a33cc20d13b119ce1fd8c1e8b3f19e42cf8672953705347b84a95a1264d8c28049e7892a42e484984fa8b7b0ff42de49d993b2101c1fe8e6f22463eaa4eccc2d1916448c1fd8c7e921727644f38fa68cff0da41b5828b1215199e33f8a9b06ee2afa013d077004e131c3334a599c4a3962515c3f52109280651b839114b1228e2ec907086eb0dd428e8a6d145628e233fc817134110b60cc81931bf50b6616c867e8007000c54a86e90859022e2388a0080072a543738003267e019c04580fd1dfe010445184691e920fbc796442d80063bfc216933e952b022c001933f01f643c407e804127a62a1ea42934490a300840d9946a83d707ac42849ed9dfe452450949a98c9236ea1c1c1af034a077a094c3831aaa0c32092c125025112ee1589284896f26a425b84d3097516be7de85af13da10bc69b4a8195024e6c4964a818a2614ac4924a779d36383421c844b1be927c697985bb2361213e4f88d1b109e3c8a4f8c9f1088e112469449f19eae112c69249eb94ee13ca4f2c9eb08fa27a2420d13d14251c3e4f289ea84b3099c12c8e8a8b87447436d442388463e64790442387ea02261fd8f48803743bc73640038006022c00d80471f8a3bfc04491eb242646948ef8c5100c616ac42084250846) (ReplayFast.packedGroup 6 0x3a8c28141c182d636e20d1c36b23dd05367ad84351e7d026e1a7809a828f422c79341458aee1b420a1c1f3038205040a381a28137026c33382f50a3e00840a2814d103e050c0814667a68a026c333889f004207ec0248ab502162e947b046678cce026c07b80ff21620be41a3889f0042012477f827910721c6483d8029013e122c7c484608ccf026c1a582f905ca227c41c836b01ee03fc858802104f241eca19871921ba0d9c3708667184d24ce9b88c9e91770fc4203902c913f0bd404d48599ed225c2421ca39272a29a2190c859057a0c82251c52b025d0dce564852b12a10dae0fd80db090e042a16fceb10a3506769d7846514a903ce4f1879a81370d1c1a7837305c20dac04d8eff03e603cc2be942e81e716140ce86d110da0b7a04dc0f3020e0dac04d80f30dc20d3c13c8ab5094629d4a00436b86960d3c079809b06d6210c13c834f14ea2ad4a004843813603cc1a7834b06d6210c8ec8279069e29d455a8a64908703cc0fd809b069e0d2c1b5827914ea210a251c3cd009a06b2238c471094513c62788d6e90872ad40838f61009a4ba22f4c4cd12c513c6745910d20b911c6238847314d1128e523847d14910596037816486e70dcc04d80f3156a469c08388bb020e09e41a3824114ea16a49f34373813609e411680f31a06041c90680d9061a0d2c1a792bf09e201341b58385236a44f43138bc086d7087477f86f0849f135c1e441d982d6385a00fc01f05b632ca079d38d219a03ca0aece750a564292097ca15147a292c537899514fe459a079c34b013609e41a780f300e217d4935934481e703cc855812f01fe03dc04d815d061a04941a38279009a023410385ad09460b7c116889f0051057604d80f3069e0d1c097827906d60574855837101fe03dc103804d2692093c771907b07920dcc86e816523ce13ec26b8eff157a210c447909d03b229ea0aec36b013603cc1a7812f04f2081c11690ab01fe03dc02693491dc613c40ae83730a1113c686e83cc86d703cc1a3812f01fe026c13c836b049e3ed21b5c0f3068e04bc04d8279045a42ac07f80f7040e01348c093491dc61b841b5816506e73a6495f436b904e18dc04e8aba81e70d3c1a3812f013603cc9a280ff01ee0c3409282791dfe0dcc8908a0706d6128e2d485ad151e0b7a1b9c0ff01ee0c340928279040e08b45608029009a147c2cb84f281e70d3c9a2834f068e04bc07f809b04f23bfc0799121140e093c1b5c08d200e3bfc295851f276629fa127c5a90bd24d74a1a40f384f2081c116822f158244f424380ff01ee093c09390dd005201342f48a810a3e03cc9d98e2c849f093c8c0804d21c613ba127c4f10a3d04be04d827926520d3c9c68487286604ba0bbca17147e0af4538414383f64d12097c5011501026e0a1809b05e60b8c136834f069645248e8804b06d204bc853817683b3156484e41779dfe4074319412f8bc23bfc318861310da18cc8a4922b025e4f0c12781d902ee12a43708f9c849f3bfc31986c7161504be09783731c6a28a2097ceff141e44844c6824f0266329c51793db14f1026e0a1804b04da0814179834f0696086c171809b12be28dc3cd91a7156a3bfc583836b16164bc42bc90dd025e128c499436b895a469c1b58b85156a3bfc7b080c7049e07ec04f944b08d232f47c289fd14f20ffc32749fd9cba384a4afc26d22910dce8a18f2c81370b8c10d834b069e0bcc0a1804b04da28dc3cd80f7189612b404d89fd2021026e04d8f7109e63bfc2be86f081374c6c8908eff131a031c04d836727fa28bc53c8373144a0ddc51f86d10aee14a44af4c4b813a471484180c693fb27f488183ff189540463cd90109327192c669457389e62cb431b8572931b264c4c64f2da022283e77f8a0e82873cb40a18f5980a6429a796c1431dfe18cc51b84f30d8e050a4f0c6b913c23d7a5b7cf570d6e3d620a1c7b5146e050c27949f5a48628fa127ceff2292281a0a1d0ab069609b48a48a37040a0bcc0a19329261e041c77f80e9140e0d3c17191211e5a27ac41f80a306ce077c2cc8b6f049e329c4fa816b0896327a890ceff2749281e519933b1491262e4f58bea86e70af44c58373140d3cb64f9816b14ed08a614e805d0451296e2e885c91eb928de1a7851e941f28dc52d9149057a283a709ceff2655276e2678e12834706dc4ed81a2986317548b49030827f397409f4b5fa17642aa4f9cb5f13e527966188f2c8117022c4f244138f260254209510d91024112881ced31eba3bf47928f5b1b72135440648419dfe21024c9d3dd13253e0698a8a5a9d033e047404edb840e01c401445cd8b9a17242e8902694d729a42ff8a6a9897312c6354eb38b9a3acc81385d120493ace2e48eb2849f093c7f24eb38b9640a2127cfe319223acc1278edaa15327b48554e25a1524cb47124f85a0be3bc482e8f85101a3fca7f6ce9b087240326a2cd451fd943fe87f8d571afa111c6bc50ffa1fe4094224906aa1ff1134225901ea1e73a6c6be4b179dfe2c5c08350ef8bce484a61cc5cb221919fe61c867ea1d3173c2e585c91d2d3e467c88e550b92394a84eca67213a291a86dcd791d2241ac440904a962f2c5c08150bb9dfe4fe21b6c63310da49cc1b650a9a65a27427e2cfc507e2101c7994843947a26545378a4b108629aa451c21325b2228a2b5c1950ad5)) (q (ReplayFast.packedGroup 6 0xc9e3e08c23064e362c01b8e290b9e509c7158a3b20621ccc39d87370f261c443ef8b1b1c0e0fbc7144a3b8f82308c50fc2430005281621c80952062266c3068439155e153c61847e5a84e196a003c7dd0fca1e4c39e8007042920de41b8e0091870fbc703483787f638a23e0c4071c510c9e0018eff1da61f04374832714751f067698eff1b7a38a432588371c550c9e1378d9304e6378477f8dbd073637c43e082e906260c9c50f82c7057a230c8a48a049da73bfc6de8e2926a2192c715942707f638025bfc26f16fe007c707c6e3262d2dbe020935e963702bc3108e0e9557114c93d4a8d887241123edc8d724c201840318b2c8ec31f6c3eb8c388daf070c3b0453d838618aa1b9d02119aa0f9c81d41f5818a0bfc29e82f9036a0c141b99437029648ac0fa8aab13c2297a0fac1f502fe4c5c375851a8a7b06840d58141002a012441280e1103a08821b9c2c905fe06d4182853d00924d7c17c86a903ea32f40a586df262e058c555842906e514f617c83050d5201249af915b029606ac0d081b5151a09f483d863316361bac120853d0dad2a360d0804903562a924f0ca8d13c22dba767c27303e93ac6307829d06aa0a0a755c1b50da13a7637090b689a3065c2688e99807a04f489283bc9cbb235c032863482872e44987932902853906026935e9c7f026c13f4e3b8bae19da704c16b15f52a9e553900e90c7184c4314d5583c2078c48f49dd93ba3f246aa8d38932b127c2b69204907b19848c94735932a0fa2125c83d18a6092c71f90ef0e6a3b7241ec3fd107a3b726fdc39b123d20f66fd824b9c7620f41258e9d1a2309c4001483d9dd620f46ce8ed909421cec38f803b0e6a3b746888e091dde1a7c354816d1259382626e919b1dd134467048c530e6a469476e483d9db21cd476e8e0918a63bac8d284ad09d2137c777883d1dd11cd61fd8eea849738ec775824b07f63b72125c24b1dce1004775424b9dd6173c2f7824b1dfe509c07e8ecf1dda3444818864b0e6a24ac37b852b0c0d38ee7048c529c5b064c3154e1b898e065c09c4e09880e3baa6fdc7b51c7d34264359116997b43b48d54cb3a76e4c5a367c6cf1211329e29a8bea98a309cc4504c4b84e6026a615cc2b19b60fec6584c2b87fa101c81347458d5a0ddc3a246d78dae14225e0d0ad0ee52ed6a028e091bf610d46fa4ba59b8610c46df46918d220ef25c2d3c707792d7e08e8ee295930084862908c955f00dc92c880894f700dc0188bf08fd3090c00185108ec31d843154307a19a29ec77f84928243048418382db0fd129ee2f08a7b05663bfc3198a7b0bba026c3718a7b0bbe42a42d4934d0dba2abc3709400955f50cc960911f268929ee77f85dd151e1aa453d8632951f3bfc3198f9b14f71b849a24a799dfe3b5a53ac003251209da31ac27700050b767cc8d26856709fc19d417f8dca4c5a064c0c911420cea064c01f068a09b451788a1224646b45da401f9c36007c02280c905e623ea064c01f008a23ec1718a2f0565007e1568615019220c40bf801f079e18d2164c5e1241a456c025890914ea0b2430a809d070a0b748a480c285bb08b411782dd0b8929d6025913d253e0882532c82b0a3d265698281ac93231c142cd48f589161c16375848e89173bfc245462b932223d2314c6290c561c124c8c99513211c1e33181150e0d01de066863f057e01da4cac52b0dce26524c8c527132127e6001833a931b000c08348758006042a348c69110e9261e684918c9123224415e928c91233bfc44845f99f024484099898c8a8f4ee4494433d867a28fa114c5f3045115162fc8670865b15144c38a0313f2127c19645458a8a156c2a389fb093e27fa2a2c9831312127c2a24a5584424a12517c6151c76178439f4a2985ea3dba507d0cd2719281e7cd934493fb010461549e382ba2f524d9d39d0a564eb24afc0672381254632c8632913f2abc107438b87f60ff41c5488fa17247ba28bc515136507060e08c688a073bf462c82631c810e966dc826318190e2e1f18cb8868b19640b1c16309250b5667e8bf104c6349a11cc2271c4a31a20b1c659276105362bb851e81a7058c11c8b91047200840b181f3013602f407b80bb05aa1d3477191d70f5e08d4069814d22463bfc1a2809b283d0536a0a8f1e81a73bfc1a28a1302fa118c24391052102505461289c3029a034a16ac09b23c60d4211cc16301360e24179835104720b8497580db21222a0211cc0bd01ee02ec1c183230e9a30944244163a68a1bbc0b1809b06a208e416a941521510b560fd90ab1dfe284c75590ba84733bfc891830d282a0b5461289ed0dc225ec7128f1682c74d14370823902c60b7a11cc163074a07ec04d8351071e08e41b1838b1dc62d7a1c5c323215108e642090aa82c7026c11c9345070a07ec0b1802301b2199c0814163890e0e2c1a882e105e63bfc89e88410a06058c83a8e2518d2349c7298db91dfa3d6c7698f3322c204541d5805b18a1058e0fd83511dfe013497d8f612302058c1918577184a145c447814d9c4a053211cc09b04723bfc7c548819ca23d5c79e88811a4908e617081fb113e478c1a8838f06c625444af810301aa035c11c93bb1501257e0268f7692a3036414593590205227e8f18351113e4c3c55d489f83f601347b081631501199e02683cc876727cc13183b28a07) (ReplayFast.packedGroup 6 0x175410690b907ae33340b583cd01d238fc84988931d890f360b584cd079a00ec10b43d78baa2d7a1bfc1330baa0bbc92a923b06fe460425684d71c3a19842f48c1f07ae42e42a8911b0cc21ce43eb88d1017237b22a8cc1f006208340748e3f2126364471e889287af307c04685a9009a48ec106849507ba0f5c6c8801900d601bc1248b2d018238fc1b589c886ff04cc2ea82ef24aa07f40f6860d075a38141bf8c1f234a03f425684d71c3a198427b85510e661ce439887d70be636440438271246237722a8c6610baa15446f682171cb623422a8c0fd0aa2514c42b437f85de49541f88e0485df07b421a81330856415c218901f087235e4177909f20da1184669803106fe05bc7e882f51096446c35b87390fae0b947c7866310f2148c78544619c0246921bfc1ed086a10c480f82ef213e04cc21c8d7908c200c4039909f20da175410683f1230240e425684df06fe418c10986610e721f5c468934f1ff11186039820d1c7e3d5412d890686ff090c4f387ee85df07b42188435203e10e46bc804d1c420dfc8d283c919a6178c0b5906d099a0bba1bfc4ad03da10d471084391af210c480f842b20ae0dfc0b58cd301fa2c6c46b88f500c30184230437f83da10d47108133007610e46bc842b20ae175417780fd143e084c39d871f0272062493042ef83da10d409984391af2334c17785d506fe00ec10983cd8e761c7c2e6813886ff03a45468f5485df096c7aa413383da10c421a8133203e1ed474841a3822a198c395413383da10e42158431034639f46ab90130d363f8c0998dfd03ea03f407f82f9195a0e9c7928fab073605bc48f413383da10c421c8d570856404c34d8fe3026635dc77083cd1f560dfc2f287770d6218741778f6b02360d5480d84d90d5648f479286e90dca0e6c54c47779f5635dc7708f2507361ddc1aa82ef1ed51dde8968bc106f51d262be857511b90dfe0f684310872355c21590130d3604cc1e68fab06fe32b40b490271f561aa4350892c86ff3c947f18d771dc2409c7d5837f1016450475b437f9e4a0e6c35b87490eee0dfc2e6c18901890f3617d8fe31aee3b8481382d305c63daa169c1150cc60b4a099c4310872355c215901301fa32b40178f2501ee03fc34d8fe3009608149e98ee30266062405d83cd204e173435b8c172036049c014806d106205ac40743cd9e4a2adc41d82fb1f5605a46fd41339e4a03f4656804b0c32031c31583cd013a203c0b4813305f63eaa407cd3d0dc64482099c0fd195a04cc0b48f8d05c63eaa34dc0b901fa32b417f8dfd0d3605a41798faa8d371b2c69e41a383da10ac0d186858f6a3a2a0d1c1ed08720dd40d187b5187617a607e87da834749540f681a30f6a36220d1c43906ea17a42d485c70bce0fc4741923b1d2a460426b8e8f0cc2045c26680730d0a068c27a8d0a8347013407983d700de01ac59681a324bd1a168c084d71d1e48ec74a802f0d3638222f4c439011a0dd63da8d0683db18643428d651fda37840f686851aca113482586191fda10ec6b28fbf20a21aa43508375095a135c43d866120910dd67df86a1234a33040b792550bd2382a0f6c6851aca113482586191fda203c2728051213e458c91591a505ea41442e385ad1d0a33047f586b722361ce43eb87771066412449a913f03da06242b78a2905ca0dfc7be839906ea21e2419c4b326d5203e3428d650c323fb43da86190d0a35947f6844d2096382c74285d51b82412426b91a5198200d40b5843b20a21334402883325621cec00580090e3e203c09c82e103263faa6e0c2cb09c641445afc35b1009203e74281fd1c163df408a91908d0b203c342900d088e412c1fe87db1981203e407904501fa33043428f1c80030004384411f823e2d7c94d4685901e41146e08e0b0f6a3a148c084df2092139482584e920a212b43428cc11c0303f40a592608d0b1ad401886851f7e0bd47f58217242a51ca6e0cde123023704700904b0312381c90490509c0f12b435a88050e761ce438f87d7027214ac2cf4e01831248ec26b81b920a241247f586b7259a37826e0cdc11bc1342e24d8d0b0f55370640790451b824adc6604dc18baa4604256816b018a03a479f8a8d84b61c2400489a6901f37042318a8d101e46026f8d2c5093937863da8e849b9f135c8c0435b8e721f5c39d803b0cc20d6c41e480f88563704220904b2476414426b90490cc2139470584ad0f6a3a1401d880e9a7b3bfc8f44a8d951a11147ef4a8d951a35ba502d009000516e62dc815e9397175450248278026272a25dc9ed0975173630c85cc847f4c4c090ceff0241081e103823e8e6b07cc413412982f604a238cc0f70e310e162e58f4085230d1c148429398060b5412d8d0682434ec46e78a071b9e49f469e8209052604840e981db030621d2149d4270c2a0a4c89a90f90e69048693985e110da49f43198dcf1bc2000c31a808100fe4dcc1c281210481373e69e92730bbe06b269ec30724e534ce6e78d331a7a064c6ed4de18bba49ca343c68725ba0f226dec5df2559364e39985489b17378c1fb8dec99f33bfc98f4c238616094491a4a3b895a4254473d2510a6a16ec05184a911ce049a41bc327106d230e227849082c703f40b147c18dc62102193ce290f82308c1938cf91476230c618c0fd1637011c8ca4327864e28ee70c84011c51))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbec17c883703221adc30c82f305c636fc17782930da237242238aca85270be417d82e3050a48ac6df82f305260bbc6d3825b1b2e183c19388e71b8d0c9e17182f905f620dc0c886b70cc2098c3258dca85df132441b4293a45636fc41b84c9245636fc6e2843d14850a16256819105f60be441b82f305c6096c1428293101a3692149c2f905c6372c142c2e305e6096c256819105f60be441b8285023f047c6d3428585c60bcc12d84ad05f60be441b81910d6e192c1428d970c1e50e43f087d71e290a1625686b70ba2198c406867704c61fcc3fb86090f461f7c87b86230a5e4ad46d085351b46111c80b8d9884c71744687867684b7185c4c792de832306440f6c273000506de1d5887e83230bcc17c8c130f6a378c17c82f307fe37b2009c0131b710636457870e82cf0d24195411f901a3652009c01307f636b2009c5e71b06004c121826300063032009c1670bbe36ec2f38d83002636dc1f784071b5e30340578db1139630c467140138bbe36ec2f38d830b5a047c1e182cb2302004c6da8ce3162212a48188db10a5e1ccc21c8412823f047c0b3c4011b65047e2f1883709ae36d4330869d095a171c33a85e71b06177c6dd87fd0e7a40c467185e90a923032075c26f0005033e03e844d019e03ac21d903881d7000403e8445019e1134057843b20ad033e03e8445089a000408f80eb019e0634057905722c613942f38b111d16415433084b322c21ccc39c87a30fae23440b38ff2831b00042268445023e03ac067903922c613942f38b111d0640dc25991610cc2113481c87330e721e8c3eb88d11fd2059e0db82eb001a4ad4872887881d71114226800101d6059c1eb818d015e1a120c6ccb921de3a0a0b3c18d015e32e481c8167206d063682b9055198e059e5888047049d03ae075844d000213340b5818d015e40e481b94230a6a135c0b38e82831b1114226800120ae4154a11853509ae3a2c0b3c8dd25620454006411fa0be02bc81f40eb8982045c222800102d64ac43da8e8b015e3a0a067ce15015e381203ec375000200146b784411af201f46ba80b99622135c1e48011002627c203ec0b919ea00146b784411af2033c6bf9247008e12d4601803b00fa083414992d880fb045c39d871f00f9033e05c83d719e902e60028d6f088249546bc405d8baa496c3d540058002017467a80af1abe02e484f8d7f24a6175425684e509be35e46ba86b50cc220cc3f987fd0f461cf424d800521a102e627a84f71aea137c89c85ad28dd025e1e885a31b99017600080af1abe01748d2802a80bb00040578d5f08c617545a68b4f095a025c6bf88050e661ce439b90ad0dea1f5c3ef80b91aea135c6bc86b51b9a167c2d285a30cbe1974350861f1a7e349c32387d30f42033c1f880eb00ba300a067c409089e45bc2288627019e0a14689405d80ba000c1388d0c81d7144c1e840b98baa0d6a04bc5e3242600ae1f88c02800307b421884390002355c17781330baa1834015925519e900ae015843b1afd00ae402835b0e661cec6ba87930e3e135c8d28c0320e6002c08a8d3111ba14bc20a844f07e2216c6af4001826608340f6843100ae002402480411bfa32b404b80011c7e27940b5890680030024015813303da10c402b80491bfa025c813804101723f8c2ea90d10e6e1f7c30694390e721f5c39d871f195a13340b5813902ce063446881910cbe19746568bad175617541068f2513ca191c00080eb21d502e605c82ee812f07b4218813305de015c00480491bfa0104656820d13ca084439d871f14ca136404b81172035025e256807d82d644c2004c1ed0862015c215901305de17a40f6843100ae025c813842b20260bbc004807d1bfa139c08f814e80fb002409981ed0862015c04b90270856404c177825b0baa32b401890d10e6e1f7c39d871f0e661e4c106816b2262045c80d84d900fa03a44f2800084b712b4532407d81824a6c047928f06fe16644a184f92715002609985d503da10c402b8cad0062434404b842b20260bbc0da8dfd1e4a409c656873b0e3e0c9c25681890e16096c0b584b527a2406c004810f00fa39fc074856f0a360f363728492864f0624124409783da10c402b842b05de04cc04b8dfd064e32b426683cd0312446c39d871f04910f360f68431085604cc1778057012e0c9c336820d018e031404e8eff1c7e3c944f288410dc6273a1bfc60d0b0e1604358852f0c3e105432288c2864f37f4266901301fa37f430683270cc2198c80d8f6b018a37f401d818903721d247f182170d6e1cec39c873714be1c7c3eb87df0af204e42cf94390a520432193c03b256e06e494c8fe2812f07b4218842b00ae404c17781330bd206d408f929509b612b465683f1200a00c480d86610baa08343068f2513ca084c3998739215a1f5c4688fe300de3b840a48097050a268c14e8eb680af07b421582ef2476015c82f81330baa460427284d71c2a2d7c82a406f813a438a02bc2ef0266175402b923b24aa460419384d720ce48ec2f48cdb02d612d408b85e9243a48ec44e405785de17a41bf82ef00ae01bc1e68dcf19990f361f8918109ae40da124c16b027101be1eb813280af0dfc099804d05de175404691810b52135c1e6849507ba015c00c806b00de2d7c6668ec5165a05ac12480c101d21c221e6c2ef2302135c1bf923b0266) (ReplayFast.packedGroup 6 0xdfc3da829903da014c00687570f464c0c1a982ef070a2fdc901828719510e1635b866309aa38ec08f87f70fbe14cc5fd8beb194e14bc24e8bfe86ff1ed414c81ed00a6003417982fb19ba327c657838518aa0dfc45f87ed0d721c6c38e8cd50eae1e8c3c6930321820d4c17789f317d6329c297849d199d0e1617d805303da337400687b5195e135414c82f3193e0d540649303180a1d74025871f0fda0624169912f19850dfe0c4819306ea30121bec43921a50a1e65389f3050e32920dbc6b70ba20a640f68053001a0bcc1718cab09a62034627825b160206da1b3d3d3225e0d9c6628431144d0dd602591f886d310f42188ccb11ce3312177c2fb05dd0cae01a81930e0d0bbe70f832685331ed417181ed053231dc1fe8f6a85330b8c0f6840707f631ba051c1b1013e14d492888e7014616ec2b940c18096441c04f836b01810a4e9529302850f183404a9119233a22aa131c26d212502de26a80b6849f093c0cb81931af5093e6a681951ff506de45f87070cc600bc33b8caf194a32b43fb860d0fbe489462f41918322065c0ca8d4a83231fc47fc411b822e11b208cc5d10bae3f92064c193006a04543318355023204f205bc5d7022a198c95d405398a21ed450780530bc24f941314053868a014c00682f305f202dc8ad88a105262e445f88e2d18b902de17d8c4b0689014e77f8a0f0f6a01cc02982932155014e1a287b5141e01cc064931f160d00b677f85f8801b0bcc17182fb05f220dc0c8834f000600342f0915b145e06dc6f68cf51b96307c6d2802d0532382c08d86111c3a0a1c38680b71c420ff46fe8053049d06de1798191069e0034517800305f20b8c0db8c13181e302c1aa8eff06d226fc3018a2c836f06441a7800d22b60be43da834f036e0d1414983ff1b590a6600685e10c2621da0dbc98d044d00363da82f9001a06441a7800305dd064614c901705f2064400681b705df30846ff83ff1c4d0b4634e883685330bec17c8837001a06dc7138191184233dc6dd80ed0532034c34e88ce8533196c0838e17119906de50781b6850b33d47108f790c5506de17c82851dfe06dc149c1211dfe1f04319428583223d641a28263819233e458341b79c4a36e20c8c7b5001a0be46288e2707f637fa012c59315c1003617d82f9106e064435b800d036e0094264811f8ba219dc8aa8814804b0be4171802519ca06dc17d88370322047c67084c91019047e17c82e3004a33940db83b9001a047c17d883703221adc1798beb0532338c1368263097e133c29a8cf284c714bc41b85d10c3219dc3f987f70f461f7c95a8cf10a6a33cc36884470d860a4c4f741b7836e0be401287b519d506de17c87b51bfa0be417d82f30c32064441b86b7004a1ed40db82e31b7e003408f83850fe642b43d192231b32185c05492f317d637e484a8e30836f070c3688e59085a13cc4d6418797d6061c89a400d804a0bec17c883703221adc2e882e30b4a198c672800d0c4a1f843eb81b70b3e1a746e541b785f60be441b82e30cc612b4131922b1b7d047e01282fb05f220dc0c886b70ba2186417187b514ee047c2d286630c4a33946e18dbf0fc600e43c79390823f0be430c80250f6a29dc17d883703221adc2e8811f0cee1fec3fb878f0fbe18943068ced102a37d208fc2f90f6a0bec41b811f099237d208fc2f90c3200943da8a7705f620dc0c886b70ba20b8c1d6860d0c4a1f743f1871104c633ac6df8dad012a080c08f90d9182a17ac13980ef1a1237cc0db8d8e84c70bec17c82ee823f00b4475402585f60be441b81910d6e0b8c14282d1004a179ca119079064e12b408f832b1b86371c306866104c50096142804b05f60be441b81910d6e1744171837500022e941018663004a02746bb8327018e3bfc62585ab03124b7c1a993d906fa274c4398a710ee6186c2fd40258cc61adc2e8837f1bea36643ec8355050e00943ee87f30a8a50e21bfc4311b3a183c14387dd111650e21bac2d1050a0bec17c883703221adc2e882e3076e0dd41d5837f1b7e0ffc0f68c0e8757365c6ce83ab1b310ede02582e305f60c9c9e98a4d0b560f3c96f43ab8752198c10186b70ba2183429990d90fc21f5c2fe867086ff1adc2e8860f0f521f74143d0ad0eae0a1a1bacdcb1c1636941aa8742850f198c14342d185e60bec14282f90322405c168432b8d6e198c40682630c1a3672193cd771896442208fc11f0c9636944068dca85a3186436888370d6e2ed452642938586478c556428585f60be441b81910d6e186417982e3050a48ac12d829305a20dd4368832b096e1aac763837f0c9a196c193437f93b637da193cae315460d54193437586ea027c02582fb06fe09cc04d80c286ff3474928437585c60bcc12d836905a20a4c142922b05f60be441b81910d6e0dd4307880d06aa3d4c1bf8e111bf210f43268a9f0dbe2a721bfc8370ba20edc541864d245e1d621bad22b106e36646cf8da1087a12f452142d185f60be441b82930cc6080c17182f304b60a14915840903221adc2e8832f06ea15041bf880d0cee36643f983a90eae1e8c4738da115060b4495a921b0a5e1abc88390f70f62114c30487631b361cc42f9815886ff0be417d82f303220a14171825b05260dd49158a3a86eb48ac41b86190da22964195c6b7101a2b2c193cda3088e3662149c2852456)) (q (ReplayFast.packedGroup 6 0x22145b782d3873a0ffc1ca429f85a62fa41868b39053e2d4c4a082fb17610c262cb848a853f0a7c18442fb87fe2f9a14fc2fb17960a7c0578bbf061a0fc459c42fb85a62fa42c583271762498c2ef91730f6a20dc2568b77040210dc5f18d4f17ba12643b287a5173e1e5c96182fa864f10cc100430d85a62fa4a13830997620fec5f342fba8be2df217cc58b0b12299a169cbe705a6101c59c42e388621032169c2d316a60b8c1318bb085c70a7c5f382f9179602bc17142f985a62d4c177c43904010b4e1698bcb05de2f8c179c43504010bbe2f4829e85c70fbc5df42d3853e0b3e07e8b6e826704cc9bd42bd8d6a131443c4299991a32142228bf28527000482e4287807642cc868428387160a0c1f883ef19590a0e651900484db11fc1ec426b924614ac4158a5c84cf1cd4975426599aa264c633412b82560802131c44b0401096e79383fb1eb5095e10a88a284ab145c481424784aa091c1308ec884ab3a4c12a8e3884a7472c24f8a34849f068485781ab08fd09362ad81e523164404893423b925a17fc49541e783ce460a101c62b146227d2100d00103ff1b9c89541ed8ab61e1a043c4530ea90016002800103fd00161a28f5b03da3c94729818b0486021c28882011b720f1492a85a911fa4d342268e6d000908060f68f250316090c04383451eb6394c1008f55017210ec7a783d71111080672981ed1e4a0d147ad844d1c8200120f6c1ed03ff0d147ad41ed8772112c69390ab013e0ee440841e18cb641f20c5c2430006062a0dbc4c9099620da0d1c115032604d20c5c1a3184a06dc133818a836f06dc0d18c25188e09340c541b783463094132818a834730940d1818b04d6094c75441a3984a310463482550317003412b4155861a003418441379bda04dc2038c12826f068c0aa8de3026e2c6a0a9cd630e6504de09b818b1dfe054c6f781b71bd2111421584411b1611c46748de71bd646942bc92fa836f37b40a98def01fa33a422584391bc6379c05781a387de37920c5ceff149236ac0a98def0c9637b209bc137182505561fd8dec82a737b409b8c13284e0fec6f14137880e37b2071c39701c5047e08f83371245047e19989628233090c5f68c248193000481240c18e721f5c41e40b7a09a26e447f40a380b218aa048cfa1029d01d666a840720d501661278def19ee06647114053a60204da006c00d01220e1414c927501220ff402c80a3070a014c0648299001a01d479293030eb21f7c3ba87470d6e1744149818906ea0dec770860f0c3e0af4141407580b20324051829906a60d541778ee080b3028c1c280530d6e174414c800d012200bc91584ad0181014e064838501460034048829900a60bec02c85e7064e01d41aa92751de901d602c922b095a0a641c2800d012200bc0a940598192012c1c28299001a046402c808f00ea4c0c3ae871f25461fb203ac0c90532028c048805306a60d5417783ff1de901661c2800d014602440178299022a014c1f380b700b201d43ab92e326060c441aa811f06a60bba08fcee504c63a7a03ac4d5005e1c6c03a40b78752045410186f30df21c6c3f9875b016d04660298299070a024408f800c8193014c08c800d03da0a6404880a3070a1ed417d8eb30192047e93a902481932f340c9811509aa3a64064900707fe2b3474d92571de9046602982fb0f6a3acc14c8385014607b40068a8b0d6e133419540d1a0fe435481440a38f6a028a060c16b0345028e0f682f327f902460068299022a07b402982f305c60bec19787b506fe03046508b251646046464884d501460a040488bf504b60dd464a818908623a62048c4d5007a0ea433181150896047c40a87cf1d321acc3c4878d03c2062c3ab87d725c64c0c907815506ba1a4c3b6876f0ed61d8c0e887d5063a024430581fe814707b43da82f3018232441bf82fb1942003401e82990cc61bec26a83a900a604645918b25022a080c1978c4d0c1e028c86087cf1d321e243c6878b03c242b43ab87310fae1f7c9719303241e05541ac8357036e067c35e90cf25ee034431c8200836f1a5c39387230ec61f442f8831c81470dfc17980c103da313430787b519220bec650800d007a0a6433186fb1936014c08c843d089610c464b8bf5192a012c0518c99225e328464884d50752198c10181890362069c3f6871b0f461cc490d85eb09ea0f2c77b8c928147012c0f680c105e61ed4648837f05f63284006803d0532198c37d8c9b05f20814051912e81830dfc3da800d053204540f6805305e60b8c17d82f9036e030465883ad18ae00f41aa860f050e0b4c6368367027a1c6c85687571d620a0c1678c4905360c44136823a86cf32c42258c07095a0da466842d383da0bec17c82f3001a0a641bf81b701821ed46588053022a0b8c14385d307550a1e0608c5706aa1ed46588115075a06240c98c0700960d9a060c7b50cc6174435b80c1007a135445f880d065638ec0c48bef0ff6012c3c7938f225e314a060c6b70cc60454627880d06aa0b4c25684d319a219941498ca5195614d45fb8189018216020dbc37f0f6a003414c811503da014c17982fb05f20a1c1d686b7076e22fc0db853c876f06241ba9144875b32c466b90650ba61342143c28707090eae2658e98870b07b417d87b518550a1e1bf8299001a198c2e886b7050e1fcc2668676850f) (ReplayFast.packedGroup 6 0x54e2268972807300e41d540e585f6098c165835305de054c17d829f0f6a0e2c1db80e516aa2d8c124c249138e1efa072c29f05f6054c17783530f6a0b2c1c583b701ca0eb405783d0875b054c17d829f0b1a162435a844d04921efc3dd873d0fc2201440c8b6917d60f3c37083ac81cb2db45e28b5d0492039440243b789be494a1c5c0b909ae46945e3840716550b2e1a982ef02a60bec14f82cb178651543d587a50e7a1ee41248bc524aa1ed45ae880516d90b2e1a982fb0b1a162405783b705960e2c27d8acf089a0f2c1e8c3d117710f2e2c685890ae210221c5c0af23ce0f2a165d1a505962f641c58b2e87971b840a982fb053e163c2c683cb149d0f461f78bde87971ed42c68485090e0f2c1e888e111da187447443d18db2071c0e7858d07a22b545628ad10d6a15b41628bd716e249a481843d1816226d430e89b0879715bc84b43b78b16163453080af09f50d4e1778153053e0bec2e8858b0b122e8c1db8ba7075e1984a2a87a70796122c2298ba106a62fac4538b790c1e169c2f68bac86a70bbc5d183cb053e0bec1db8ba70916114c5d0845502a651543d287b904922ea41a9858d0b1214dc20c83dd0ae20f4457a43dd8b1a16241ee8acf08132c2430e8eff16090f765d083d1a87608140ef8637175a01141f98b2687970bec0a9829f076e2e9ca2a87a50f7209242cb8ba8876f0bbc5d1815305f60a7c2c683b717521ad422694570f761f8440c8b7907962fac37083cf9596127c56a43cb8b120eb61d68ac6876f0bbc5d1858b0b1214d42cb8a6686ab114c1c28ba086a70bbc5d1815305f60a7c5b58201089a2ea41db8ba7194e14d45bc91610e6642b4910835306aa2e2c91a86fd237e0f26229830886ab0a7c5b582fb02a60bbc5d18201076e2e9c2268ba922c21ce43eb85350b16162443c861d06aa165c58743558a6a0d521dbc03700bb0174a2a42ef85de0bea1d6c58b0b1a1624567849f15ad0da62c783ac82a70a7c256833302a61324a3192531751054e25682fb053e0da4264815324aa0edc5d185350b2e146c36e857e876f163c306843908221e4c3ee83ad16d60bfc88c8b94875b10444e3879c82a712b426484cd0b1e2d6491580b916aa4694a3e8b5d28ca054c2a4436986d2132418643ab889644421b4c4ad24aa13341b443a98872112c5d1438b87e62eda1b4c2cb16c10cce262829e860f02542c7858b086e51041c542fb805a0bec5d78333060e2ef41f78be4866700b414f84cd098a2d9c92a8be0860f00b417d8baf015e2f2414f8307166a0ccc2f38be516ea0da439987930f46103ca2a843717b6469426b8be086d300b45c44333805a0bec9098bae860f00b42038be485f700b415cc3fb17c909262269456805b0c1c17d8249005a0a7c15c83690bae1324199839787f62d3a1b4c58b0b122d045ac8ba9086e1314207879d0f321cf43dd856703322e5417f8b6b28b62eb215cc29f005a092418382b906d10e161f78bac86d30adc1b4839e8573196415c437b8fe630e45a743698bae1324199430784920c1c5d1833787f62f1a17dc249060e00b414f837b05f60fec5d142fb853e00b41838249099a0dec2e58385066e02541b4858f0b160bec39c8799082a18241cb42fb86d20e1417d837a872f150c5b585e106ad0bee2e583370f760e2c5d486cf172a064c31582fb12a10e2e2c58589086e510a1c2c37b06d22d045a283850e721e64a2f8b3f0c2a0d5c40285e116790e1632c87d709aa18cc3588f1486f72d3c2668bc7175a175c1994369856e0a941cf85d7066f1354199424984920e5414f802d04920c1c19b8b4f0f6a2dcc40285df0b1e162c3998793178e0d5c04a860908290cde2ef83c516c909262ef921324c609242038b1c84930a7c016830722e612b43da85df2426162c2c4833706d20dfc1248b6d06f62dc21bfc58b0b122cac598837b886e519a124c4ad0a921cec38f837b178a0654124437b8b161ccc39c87d70f26163c04a84150b4a088a1b4cb45167a2c642a487330f26517c59f86150e7e49ca19bc29f005a1ed485385df2426172c6a78337167a2d241b48b18866f101c19b436986b61522183c30706b20e7c1b3c8630dbe36f21acc3fb072908962c58589044a11242679424860f184c18383578cb218c21aac58f0b161624528848514cd0cde02f8b2e866710cc20787950d310cae13b80ee8303515433087a303010c9e1f18bb8861b12cc5d342f98bb20d6a163c7bd0ad1039639e87be805b3bfc07285890c6600b493d82c7235a1b8419342c789060be44a080fd215500b617c80e51dfe18cc4a082c717020bec186913d27de2d64371802c861b1b842c5858d0b12298c29c8a66858f0be418680fd01ca3bfc31985890dc2122c8d682c7064f1b8c421430d92820a941cf829f061a133c25e84d506620a8c8fe8104861b039418a945f0f321eec3d387d70f3a1cf414f8eff0c661ac417c945505460c3419891fd020a00f42cf87ff0576456c62583950d3e0c5a186c58b0b1210bc2b242f99dfe039417c8633061a49ec8d68e0e861b031417dc58b0b123a7217cceff0c66031437082f9278625045b782fa81cb039424180e502420274561868f05f72e04163cb1f07fe2e1a072c1210b1203949d88a6911960b1c31986e31471039632c91d102420274561858f0b120e7c3758a5301ca))) (q (q (ReplayFast.packedGroup 6 0x3962038bac813f00cc0728ba3075204145b5802d013e0c045ca41058b1e10443c987dd0f3a1cf438986d9038e073c2ea903111b60b1486940e586aa0e7a04fc58f174610443ce873d0e2602541d4802d11562d64182916116d501be2b7817d03ee06f202ec58b256a0fc43d28b5b0f2e02bc5ae805b886e103a02bcbaf007311341004033805a00cc59d8397213e2d02019c105006612b401684dd0bc62d2408b84990f561c849098b19005e49ba019c105249600b601c805b00ae00b48d28b4f080e2c62016c03900ae00b45a8805b00660a7c256805d1692135c5a580e5168a02bc5a183ef169d017601c805700ba2cec14f858b00de37c459e406f8f6a016a02ec039005a015c5a8805b053e01745a4866100de12b4272945516961e8c35a837a80df494c02d405780b60134a22805b009a0f0c02d805709ae01bc203829f00b6015c26b806f07de1a7404f805b00ae135c019802d053e02bc08d8b311656039459a411b80b630c4019409f806600b414f858b0b122ca45dc8bbd01fa1ad40728bb31ad2167c0c482c70ff501be019805b005a0a7c5f28bdf01ca2f1c0578bbb07e20b3c599405780ae0a7c2c5806f080e2d945ec802f02d6046a037c05709de00cc03785e9165d01be019829f28aa1e8c3f985e9053e198402b8b3304462c7202bc03300b6118404f84df00ae01bc597409fa302016a02bc4070066016c0168be50402015c05783f1177501be14f866100b600b45998b3509661a74a2a87a30fe649548638b3080bb0edc02dc29f00de016c02e9468812f01249af405b80b601761fe805c80b704b40378039005a0a7c2c5858916822ebc5d486b500b61edc04b405b80722d0414f802d175e01bc5d486b5025a162c2c4805b012f17342b4405b853e00b45d780391682017409687bf0f7a1cf43fd805b03ea091202dc29f0dea00cc0168baf00de2ea40728ba30d6a01742c7858916b2016c5d0845309e62b9c3708aea80b7163c2c6805b012d0176096806f007200b414f805d16822ebc5d48b27013e03945b78ba281cb10d4a1f409f80ba01bc102405d853e132402e812d002a01bc016815317c22cc40b78b6303ea2dc401f80e5178a027c41a81a10356050440d416f805a01bc5f08033007a03945e2809f0d920c9a0a9c02d053e05bc01e8153057105be096805d005a0ae414f815307f600fc5b281f516e504b6037812d03020174019802d034d04b609683fd16b2085c0168baf053e01bc5d486b50ba208943fd87fd0f5a1cf40b78249171d05be2c685890d4205bc2964249805a2ebc14f800d048b446c5b542258cee167c33186a12571085e03783fd040b51a414f41538bae054a0d8c4470401069e07e81a70401054e2238b8528ad04b6098806f006600e4016858f0b122964279812d02d6054c563818107f6069c07e8b4e834f2cc42238b34830300cc01c8b4101fa2c9a0a9c4870dce14ac574412d8b1e16244b0848712b101be019829f0b1616342c4812d02a601bc0d38b59099a060407e8b2702d606c44b0896f093e259a0d8c58f0b16121c4ad856d12b106060c080c50259069e03791fd025901be14f802d02a62ebc2e88ba7061a51543d187f300de432c5ca406f825a054c0d38b5900920a7c1868ba728aa1e943cb818100de2de4a2f912f1745069e14f8153061a2e9ca2a87a30fe619841118bac83030a7c0168153175e04b40dc8b950d6e06d45ac84cd030215e43708a5e8303162c2c48a670aea29b20a9c15307fa0fec5994153825a17a4019412d807204161cb8b4081cb0b8c3ca938e80bb00e41cb4033853e00cc02e84c9073d017601c82b7006612b48c04033806600e415b802d056a0a7c02e839f009a039415194550f4a1e8c3cb87f323021394082929710a601bc0dc831528be4bec15240e5806600e415b805d1b9e0e7a02ec033053e00b415a85d100720adc07282bb007e01741de87910e7a085a02ec05d054604b41fe87db073904b621882a524a216fc2d98535220e51c406d89d7165a0ff40c0839c80bb00fc02e40e585a600e415b804b040a00cc14f802d056a17442c580e5020a054c1518225031206c40d381b921e2214c35b88bf064a04b4014831b013a0a9418a8431109908961028201030310c4152809f1ad203d407d8003024e1cba0a9c04b0b1651543d18b370fe60a9494b809f21c6214a072c039056e00cc14f800323fa0e5413982a303020c5a019c29f005a0ad42e88039056e0cc419980e5073e111c4b9945705461edc3dd87930f1a0b8c1de889b21820a9401982bb020a027c1ce820503ea048c397800281cb0cc4199802d056a0a7c01c82b7009a039408283c30b1602342d485ab0bce0e5415d8153086a37c415282a321ee127c1f78407048a493c1ce41538d6a515c3de87fb1e2903961988333005a0ad414f86b50ba2039426f82a307625152072c395080e46941ce403981ca0a7c01682b500720a8c0a983310d6a08941cf82cb020a137c12482bb0bce51ba165c4d3060e0a9435a844d0b1215ac3dd87e110320c5405486170f7a1fec0ca80350ba2373438385a5064a446496d885284931314124415381ca0a7c01682b502a60d641cf415380720a8c05c84d7054a0da491582ba807300e41cf815306620b2c272810507ae1ed415d42cb80720e7c25994550f561cf491591610575) (ReplayFast.packedGroup 6 0x499c24a8071105e42e2027c04f028242bc76d806704f9047e0138a7881cf052c36f8c35004e037c37193170dc2124483e8f4d1e8e3c84267806b1e0a01a436e811f052247ba06fc0df00d20e34a1b80e704360b2484382af0dbe49ca073c06b00d20e340138015061e2094158822d215e4c4413f40df804e037c07386e100d20e3403586e302a60c3c0da86dd0d8e46bc55e880113b9054e073802700d21b7c1c6857d2456054c10d815f037649cc157415f92ae08020a9c04b253e35dc11040e78aea4b9c21040df8dbe15ea035c38d01ce037c0e1857d00d650ba073c6df01be0e340aa8069068e009c0af804d02a6039c680415f8dc201ac5e7806b01be1b84a0c4153809a4c4c85f908482a3018c8e040df8dc23e54035c34f00d327e4034814b02c101a636f838d02aa01a40e18749001a009c37186e10d62062496a84750af6037a034c38d00d201ac024804b061e1b74371835080d71b7c1c6806b02a215f44fc800d065e01a401386e30dc215040aa931325aa421423a90bf0a7e28020a8c38d00d605540348027286e042636f80e7847e21b484240df9c9a36cc7e58f4c80d727e403480270dc6052c0a88003068a46ac1a886e51c1901a61c68027002a04240ed81d703ba054c0358069138a06fa034c099215e01a4411406b82a6042404c81d703b6009c00a806b02820b9441280df01cd01ae1a4800d02a6042404c81d703b60e3401380150dc2055416c81bf05ae15d42be802900d624e20a9c10903ba075c0ed838d0dc61b84024804b02aa50540df830f0e92059c2be8ed4821327e41a48109004e1b8c3708153036a01240a08151197a06ac40e935f14aa0d142148abc82a70d24435800d071a1b8ca0a84bb004e1b7c11c410990c2009e77f81f30212054c05e80bb01ee06641c685850042069c1c38b0b02fa071c01386d102aa0c3c43689d902be456a013c68b1cfe4624013826a838f054c08480fd0dc21b740e38ab90135071e0cc838d03e616140d386dd161605f40a9802121ba042407b86e30dc20d4411a81c70d160b9c73f836f0a11071e37181a7071a1b7400686e12826062c9b741a782a60e3401081f30332161486e810901fa1b8c0d0814b20f6069c17e809b0da227b48d590aa834f054c1c68021021206840f981990b0a437483d80fd11f506660848153037215f405d80bd004203dc59686370dc21b74284415382a606062be81618dc21e7a0a9c16102a64baa0b0c1f3000601fc1c690a0824f0c8442341098dc204242be879e821307cc093810902a70e34843415183663aaa093c15301b202f40938151103e058490f82db27b105860a980d7024e3bfc371816107b617d42d485b324fa062c04688b902f2270c42088a882f303d40b7c279001a09f20b0c15301ea4ba49049181128215f4a1b415383e621d4085807f024e02ec05e81510f660f640bc8f83071a2c2c2be83c307d1054637085bf004243f40dc93c310ca2174433840b10bd049e0f986e101b621d4085882902a606940dc807f01b602ec05e81f30e5e1ecc093845d0a7605420a9c07f01b602ec05e81f300423e0c0bc87b3161611742ba8151a1ee51c42d9924e825b042406d8a40820b02c431540e5939a29a41618a38816b3bfc495891f22420b0c1788906813f02d404f80e51dfe24ac16191e3123d039605a809f0a3a3bfc53482c323c628e205ac4ad069e146a04fc9070a3a273202dcd6f0c9635c202bc997091500ce05a8a72805b00b40198057166500ce04f80332186016a016c3fb0059027e1ac802c80b700b402d83fb1775015e1fe802d80b600cc016805724122e8202bc03300ae0e7c04f90c3164d027e02b80e480df048c024893510a206840d590dd103e05840ef405d93462b0476d405b87c60e1402bc02d0bc60234019c03300ae098c02e802d00b601bc0198057040210cc19b406f8c26177436286590c59017615c805680b70d6402bc02d00ae178c84f80330b1616241e087b511ee484c25684e3020a016c02e806f23de42e404f8bdf16ca2dcc5ec8b93032a1d9449e80b707122e7204fc02d213e101c1f78b1d165202bc1bf406f80ae00b4377909f0bc6484c02d8033020a0f0427184ad11ee01bc0b790b9013e101c5988b1d02a22c8204fcbdf16ca05445c9406f80ae00b4377909f0bc6484c02d8033020a0f0427184ad11ee162c2c6806f11be13fc0a98b0312ca2e4a02dc03300ae00b42f183c109c6427c096802d0bc6484c02d805d873a101c1ca405b805a178c1e084e3095a484c47b87b5213e05bc173802d09c612b427d80af05ee016c04f8307163a2d8402e8b5682df16340a98b3317be2d941f887011776021c5e34153880e0fbc58e8b29010e0dfa096c2f70385041602b909b0059027e2c58b5d172e2db43b28bc280b7162c5b88b6317361d945eb4057975a027c5d4839f006600b40828057175e1774096879900b62e8c3098356825b1eec2038b27095a2ea41cf802d0b1616342c483ef174204b45d18437081e0c1c2b3879d16b2066439e84e1172a2e9c00183010b3a090c4048b6a825b184c229808704a6107a02bc61900ad046e866848a820b0e7c02b86590209015e019809f00ae2ea2082c09f00662ea401686c5005a1774919927f17461b9c21b8518813f00b404f8baf12a6027c5d78659073d027e04f8309073d)) (q (ReplayFast.packedGroup 6 0x1ae060874a80c3019c030401b854a006c7a69249011100f60b6921c8037108c01e8095003601bc6d9803d1c9a00ec04a8f0502da17643508afb1e8a19b418582cd099a2e0c3a58343243a1ccc39d87390016044c08890ad0e3e1f5c3b381390b3e19d41a0898703c646342d2865d06221dfc3c18c230ec601ac768831f05420a2204ac03d1c9a17640378db3012a090c3a5835b1e8a1ce43eb803b099a19b47a4869d042a167c78886b71f66353c7a540958552000c632403da03200f40758ea6807b01bc6d98095007a00d479090171a4102560378db3001a3c140b686a112223bec1748f11044a3d1c04a919b1e8a508c044409580de36cc0068f050d42025463284cd0e3e1fec2cf86b71e96509c211409580e64062037c09500de43bc2114095a03201be2119263012a01bc7268f490b9e0a5c7a6869d05723bec90787fd0e7a2b4a15ccf49052e3d3434e8f4b012a01bc72682eb1e221adc7918210852f427c21140958486000c61b406f884612b4028806f1e8e13148c48f4c80df0aec7a282b9003612b4726888d017251ec2d694590caa14bc04a81b500de031204acf391e96348414b9031012a266a15dc4b3213e3d3215cc2a918ca0ae47a284af09663d1c43e8f4c85730aa46328051095a3d2417e89351e9a0bd47cd80190d3a13147888f47111a48b47a542b78dfe499210ac2150e721f5c90782e11df502260448f208553101c7a442a59e92101c632414d854a053415442b593320fd42008faa85534d14152c6cd0d5105161e1879b0bc60512092c72f01ea0492151c06501ca427c35492130b520edc743934524d613ec540429f807e302212ac03d00764cd2129c56d04a509264b6850d12e909169c98a14847f1a5412a423785ee08d605a86d6844b133470d86b91fa5088e222807c837b42bc0de422188e61194579852b12b9085e1498200840f4fec4788d60840b000483541fd9842065c66a41e183e621120ebd2130b52493a0e8c0190c65014e388871f032a113402941cf84ba227a0e3c4d7234904a62ea8aae81cb04a492480e4825301740e38129015e073a0e3c66d038d04a6094942700ba469426b87b52426171c10081d100764344399873b0e6e0d6c3c987110fbe34ec7e786211f7507467388e6b087233fa0e7d213234a135c2e387b5039e39a41f78e6e839f00ec868835b1f620fbc7e641c7a42616c42d481290f6a011c35481a7020203e4001807f0c6a21149a286ef0dc218ac699835f071d069e3da817b808e29d2094d0ef025103960bd8c8f284e3f6c07290ef04023f54094c0fd1cb9039602e81291fb605ec6478a1f01ca17a46a140e58f6a39cc7ec85cf007640c4399873b0e6e1e4c38887df034e188407241a787de3f620bdc4071fb104a67ec9427080e323a072cfc3015e3eda02ec1cf02f6374402e843b106d01760d38ddf039e03946eb817b1ba237740948ce71b9e01720d3c1a71822101c6ee417b838e05ec1318ce701ca375c2f481cf83a21ed40e78ce71bb63744224820083a3073c6738ddb1b0a36a46ee825d03a2374422484c30ebd07460e78ce71bb6075c0e78ce71bba376c100843703a237520ebc0391bbd07460d38c1101ca375c05783f31ba5073e0e78dd11bb603946eb81d1040210bc6ea8aab1ba6069c1f38c1083a3376c0e78dd10362377a0e7cddb039e37544a082f31bbd073e0728dd7015e374c1f78ddc81cf039c31940e59bba118c07241c79bbe069c0bdcc11077205ea02ec66d1bbe017460881bfa34a17a4277405d906e0fcc6e990171b0a364c80b8d8503fa02bc6ea860d230212b46ec8661075e01342e487a30e6217bc6c6849509ea126c087805c834f509c6e88ddd034e0fdc6eb41a79dfe0804a138dd10c66058c6738433089237546ed86130c6217845784129825237720bdc3fd1ba104a61008439089611146ea8dd11bae02bc1f78dd281cb10046eb40b5a3c6069c4f68eff142621041548003067604a41a891cd046e0c8c05a81fb06d650cc56d90bb0506081c33340b5834e3bfc0728003067604a41a880b5264e4caa094c1a700060cec4f68f650252069c00190bb03f64ca42e04129834e210409492df0b5602340df4129834e000c77f8a130252340c33381ba8253069c001833b13da003477f8a1315822104154812701fe06fc02687190cce05ec8eb907b064618dc1b28128837f069c001833b13da3d9414141bb800606b20d3d2d50dca19e40d393ab05821c520d3c8cf058228f20ccd0590d6e416a0c0c121227905f60be84b5099632a20becc150962306a0b3c4b9217905860b083fd07f633620b0d025080e32ba0afc9d51a4d00ae5fc802b1abd054e49b814b05ee13ba0a0cd27080e2fc208fcb1b114904260b58ab08147070c05140e780320312071c031267102fe988804111ae02fc3fc90f081bf112c3af4097902e080200cc01900e31b843418ab8805b00b4071406b805a0742034c02d0e05013e31a8d52804f118c0f04019830201ac00c8027071a0c3a013d437071a006402780270386012c0848154809f006406f80270dc650dc034804f0dbe4c5a034c38d1282070a027d437003201a401386e1071a2534314896909262c1a00cd437071a037c07386df00d601a4013811f00e2013c00c83350c62470458a407188be116404b9086809f0054027827704fe) (ReplayFast.packedGroup 6 0x91c434423b83ba2b22117c09b06a1089608288ce84432154a0b4217a0f642ba10ac9130bfe2452105c493003507c684d86a8824b4ec423a40fb9f7a062a020c5d90baa4182004c041225e0022047c0fb04160492004c0c5011e000c0208eff00fe03f40f885c3001225041e1808d042e16a42d89305104e00a458684708013023c07e8041040208545478009042d07c604781f0842b1d4c7d540098012413c213902483e303f422d8eff008207c44a083c3042e11a437388f904422bba0f8c0fd07d1023e04780c501fa0fa400180c5041a023c07e821504e203d415880251dfe090c88e93050b66444c93e8f9b084608048908ad3033a1ccc85693450a5607c43708a7e842b0f8413b911d286507c67608ef31016411a047c0c500820f0c9048215011e000c07e81f107de100400d8faf206a080432582710d3a10d475c81cf205e00ec2728e02842b0854112422988023f22112d26101fa25041f784012065023e04780c501fa25042009046811f023c10acb1b03e302342d4930501fa4472047c04123f2023a0f1d20902a9023e0018243008203140638eff01fa092c22d808f0c1e078c324819d21c1078e1218fb91dce40ac138860f003608a475d41d7899601720e8ceff03a102ae08392ff0155073617e809a839327a44aa83391551071625691890ef904465378e61147a044499b419f8a4e067c46581bf9dfe0444421419f8dca408a061c0c3030302d41a58180802348340088ac11089060604f80b503020d3c7304181813e40f42948159a66224aa04fc09f0dc2044204fc111016a05640c0809b0d16027c1354181822200643718159016a4524117822d227a0bc40c0827f033e20043da85bd07f20f6c229820106ea42220cfc6dd0221056608891491a22044e56c93448223478c0889345016a05640cf809b02263bfc8a4852b022208bc116818103f60874622926b2412080453f9006833f05640888113016a0bc49149149045e08b49a2821d24d6345c2de4159a292344405a811102260bc4914913d03024d140fd815915b6027405493c104020a8c8444159a41a02d40c080d92292044408982f124523444117822d227a3bfc0fd813302b2423c9c44159a4d6039420d41138222452405a82f103023bfc0898d110476478c4008fd7028b34f41004113a3c604444978145015a044c4968693227a0a0405a9149045a087c06c82f1241a20040ac87352685056648f892f0c5642946aa93790efe1e0c3bd87630e521da40ac831d06ba24940e4891d033e45ec2b0854f1252248c4ca8926828b036405a82f1038a040c97581071002247c0fd862b08c607b44944111816a4524117913d241a044449786e7125205140df809d05160a3c48e81cd03ae344435441d781b24bac89e82810c5605fc3b841bf822224bc37381451cca24a405a86e9123e44f41409149045e08b406c920d1d5e1cbc133862b02fe1dc40f6891d065e0a340e68a9b104209420a2c0b50dd2044448f86e7125207c477f892b125e4524116913d01b20604906826b0aa6080469e867b0f8a1f9c360891d0516142c0a28081234a060c31b90df09d50516497891f040234f449485531dfe24ac0f8867b0f8a1f9c360891d0f8e1fac23b8267214a161c57b910f19aa3fec82c89270da60d8c8be865124ae0fcc81d4111816a051408886a7013505fe77f8470828b45246888111a5ba0442099d0b1103a1cbc081411f8c3a3a92089c0b505e2044c510891b0a4e1b9c50e4113816a0bc4295891a8223148413540c3816a0d3c7f3406f804a1a92031c9f3080e04ca030c00300fe49c2012c34d228d007692491a500c2007401284df09f6457c1e2402581860092030c137004a0034a1391a5095a018c688818b00de018407e81111e323c6c52d8e450dae3e8c03581c71e25044601280631a22000c0069427234a12b400e806f00c2452402380fd00fe04044168eff091605143778f9b09464482037ceff003a01ba031c025001a0074a1391a5095a018c32d806100df0674100406380c600743824063804a003400e9427234a12b4013848b00c304dc09f8e771fee3fcc795801b0076073c2d19218804b469496e87b5234a018426f8a81004a13ea030c0470f6a1e6c2f1830e804b0074a198634803b484c2d58025234a01bc23080fd11ae498458d931100c60184212801d08ae124c37291ee80df000c03792130bc616ac3da91a5008e0444187827101821b5c8dd808516364c440318061084a00742e08a810dde05fa088c003022229f406092dd268904461db87b5008e021458d815100ca13f413b80c39f362a02037d2130bc61ed48d284e5061e01bc90985ab008e03040428b1b2622018c03084250ada1702060ca7d140d01be90985e3234a139401281c7037d0096012944b008e008490985ab00de019c0eb80290c6e030406d911d01f646cc87b40c1808e030a037c02128e23e8445240258f6a509c8d292130bc61f9401284e509ae04dc03784711fea3fdc73b83d71fdd01be90985e3234a0094272830f0fca1bbc001827114fa46ec58d931700dd009690985e3284e011c01086d10182044401294851f42047a088c4011ff10096012844108863532012c111004a10047fe411188023ffa012c6b5004903067fa8ff10072352204ac0b50035022605a8f1680df3c5c00d83eb1e1d)))) (q (q (q (ReplayFast.packedGroup 6 0x20c0908eff23ea044412d4023812e000c03788970106048412180fd1dfe03a410480c1030a08cc01190e923c6044472a8d2907f600dc793825724aa0edc39c88811ea21f5c0b340238266061403781210412030400188970106090c07c8eff046643a48f181111b7639540358f5107f63c9c011815b056234446114233830a0824001806f112e020c0908eff1eb64d143778110830b01bc0908209018247d401281848413000c03788970106060e77f81828267000c037889701063bfc0998183823a14ac0a24133800608240c190df00de04045768133051603f48ed8897010604842318eff018204be09781858d3a3d6c29582808267000c03788970412020431b8a8082570fbc79a40a98bfe047204bc20900de000c03f80f9020202a472f913502663444075825081071b8436e934480e3346c6ab864b1ab101be4a28071010601bc28f40838d8a2422037d2490d1a1a24041806f012e3dfc10080fd1dfe213c87f825502c9025e0418a0500de1a2492489e301062814344806f2492000c03f808101fa025c243926b0db616cc129841f040205746a240978042122c22981850b0604aa041c689000601fc04080fd1dfe0bdc1818641010620ec0f085790de1020e04185970d123bfc8f186f081070bdc18086350006190418182ed0d021a34924807f010203e40808083219208cc2e284ed047a1d3a041c2f70d12492407e8eff01061bbc04b8807127e213c87f82558bfe0442041c2f706e21a24924866d01fa025c07e8eff02ca18ac2a3820121fe020c2ff8a72823716bc48582551216046c40b425588a6106a124d31121cd01760b5805c847b38cc252841c847309546c3405f80be135c64341cd880608e20ddc2490a4e25aa045ca0f01161b8431986eb011702d411e808b039903ee33f88fc8117118c0dd823d08ea1b7c0458a4108c636f407d423d8512000c77f8107047a0a32045ceff01150a36012812108c60cbc30c931b0316059405a890713821b544de423d80064c3c994812124fa26ac11e8ea303f61702144c941000602d4855426b8cfa4d8c6214239992e101c7f9421d83b6465a0c0c1810169085ea048c68840f06ac00041cd868a006a03bc0771241072e82f801b0357192c0b240d1947a09141cd819081833d7c83881ab040e000c03f80d11d2e072c6c090710f961cec38f803701823f6c354863507de410440185f50402414c9358507086e146c83784e509ae20dc8cd9068818341c40e68207000602040e5907107f640a43cd80c122bd081e83883fb07de40a458d9040839741c40e588d700ce07361f79040839741c407e81ab88024182068d07107f603420d0c5d5281d064631f887080fb01f46be418d832214f20bacbf7214643d20b2c92b26ea29a429586e714dd047653f8a4a82330a0c1e4806281c7038c00c81191d9604642ab89cc8233046437389d08233046408e855d04d5047608c89f70a46245a08cc6e713a2046429589168233152c37389d1023214ac48741198dce2744129852b0a262432071c165023a072c07189890a9604644c240e382ca04742b1854d01c627fa0b2c11d0abe26042b189f681c704740e580e3023323cc29785150231038e08e8563039614bc0718515122d047608e86e1139904762ac84888233260c129898481c727fc12989fa813b273436e936c8133506c134825d1879015e02b86e11dfe0cec083863301320cec0068eff0c66057477f80e927fa309c0578e251d99015e370815d00060cec1a88057290a02748ee81ad067e01341e184d7217203ca04ec6e100060cec0ae805723ba003400181fb016a3bfc8d38ab5003608741b58abb27f604640c64057801a000c77f863300ae026617a82f701a5015e05a8295139e3c62024c5b307bd00a6731828c804f00a41a381ab004e00a408e81a120f609c407181f503660084024814b215e4d7c1038ac11262499c12085b502e9009e08e81ab034241ec0d98021215e00a408e81ab04e2038c0fa8027013202749fd88f1055e499c02b411d81c606840d58049154a038c0fa82790051038e014802701fa0732014c027036600840d081ab009205940718ee3023a18dc014907b042e1b9c0c5814b0a09085e65d86ef042d038e11c80e3004d08e611c86ef1f2908e60b281ab034206cc010804906a20b94857907b12fd085e31b8c3e82cb02d405d802702ca052c28d86eb0471059605d80e38dce0f32013c14b05421ba415282a1051e01240d98021034206ac36e8289004e038c9fd824f035606840d98021042e17da071c1dd023a0d24553816520f617da013cf63036606d40d081ab0092038c14b81dd07a602d4941802700350a5e0d9802103560a5a144c2a5051e3d8c0d98021036a06840d580490572038c1448297852e1402144c1dd05524c5c14440e38042038c54942b9835606841528f63057208f40c58504857306ac0d082a50366008441282a983be4d3415842a5869e0a867b1851a852f4fec127428f9ec61b9428d428d9802268466a428988ea006a116c029045a20c20c0c1811ecd08ee4f08a4c80ef29244638a0b00ee292a058c479016105661408158825310e4094412d88c604b2071c1d50475023e0478002807f00fc0714281813e4482097ce75025d08e6001823884cf0ee4348424b865a1552078c09f112102c605880f0848f) (ReplayFast.packedGroup 6 0x44dc48f8a0903d628fa036cb13148d018e13a884880bb3c9c1fe8c6a80af31cc00c802500463bfc0b2805703a2017407c82010c3a39ea02ec1d11dfe059400c80250056118c7848f0323ee0174031914b1465018e30e8447072228fa02ec01903a23c240a2802318b63c040d9805c80b3090c05a8025004642aa02bc1f30056008c58b4055947201540f4892880ab064431e9416809f008c371822e804b015c84d8059009e008c04d8057011600ac24580db0f6a3bfc07492eb265200940b289c909ea1b7428084ff1376114c12590db080e0992012c02300b24ca4015848b01b64bac02b804f0692026c012808b065e1ed40c58055212614044378947135e018c36e81ba80c700ac2318eff0c3a07b442c405980ae013c1a480230136022c3da802b091603fc04685a90b560164396818b00aa2a5413586dd03761ad407d405980463bfc36e80b5139e4d9a02bc04f011600ac011805700b2034c92984df111d016602b804f241210ec84f8347046d015e0278025011600ac011822f24120bdc17e843b11ee492c34581530306016405b405581324802027c0230f6a09fc01581f10fd24dba015c023090e0254099805503fe015c031804f219a1ed40158d53237e01b412085a9078213ec12984d724ca01d2036c06d0a01018e86680550dce07fc04a86ef090e008c19d82832866238c13d820d0232200408d405783fe015404a84870046015c866833b050650cc043827b041a018a02bc7b500aa008c159404f8f6a01542439433009d01560118057013602540fd848700aa057421d81770505057604d86e70dc20bdc0ae407580ea10dc22688bb198501d603a82050872101c65f415d8136022c17e81c3047e060c02c40558046015c04d808b012a1bbc0c082fd05ee015437081c30306057457f8ffc80ab015c0fd8023012a026c17b8021001a0bf421d8055030a3ab45bd4185812a015c011809b05ee0bf40c0808b0dde23dc2cb86e10386060c0ae893283030d3c02bc6e700ad052e1d9814a82ef4c3c136416793e6101c0a5c00126f504ee290892080af1bbc04a802306a20c4404580b500ae1b840a1818305ea0bdc1708d66826702540fd8023188903f6011808b01a5025604a80b500463f142439433031603f4045809501ee07ec3778eff02661b8405e80bb139e2f441c191d71a8e3c62099c4870046477480183da81fb0254058c0230675025604a80231a2e09f424394330505025624380230136003413c943324120a0a020c0fd003e028484f8041012a23bc35480b113a243bc13e4041812a427c0459253095a139426f8177029601047618ec11d7e3af434e85d10cc230e43fa87f70dee1f7c00d864b0b41010684f808b24a6139425684df02ee04cc877801b0cb601040e590608083052c0c08e8b02ce010409d41818bde43a434e94291d124d1c33087610c0d04ce09980950f6a09e20b3d05f20ae51cc82a413382664dbc099808b213e1b7492984e502ce05de00e81cc82cf3b2c0a5c9a5033104ce37389d1213e3cac92a86ef01161b442cd88e503a60d449f0897a812b025492984df09ca04cc1a7814b0b36075427f8a80829704cc045865b003631ec84f809b030104ce02883c3213e1aa484f87b509ca23bc4e8816704fd03f600f80a101fa04cc17a909f11dd04ce099925309ca052c0b3c065150e3a1a0a5c2ff05ea04ba099d09f0ef104be13f89d08203172c90b8ad281fb028400f82ff213e0bd4058c6a911de029613b89d08143090c04a4049a2c230cc82e401f803602d400f804904de06b2024c01b009218ac07e901501163e9c80981011dfe0594050809f014a35542ff80d081433bfc08080a10262006c05a80fd202a022c13f8073009218ac7d390130d46398405886ef14d502c646780b10401040607e91152029028600d80fd202a022c00f80a501421b944698158814340540458fa7016a200411580a0814b03f47bd90148143234c89040499dfe006407e86332029007e75a801b016a404c07e901501163e9c13b821b0432007c76f82ad053a028477f816512320fa42ff8a150dd2282436e80f10c5e16e49c380488143006c75a801f1dbe0a7415680fd202a022c7d38cb30dda1b94122401f803602d407e9015011609dc10c827d0242028430a801f16fe1bb437280a5082e3db49ce40fd8c32006c809865b035503e677f809f02ed03768478cde80df01bc04bc4ad146e02d2037c00d00de02d41a3834b069e049c04b82e705ee061c07c851f136646b415682af0dfe09c40ed81dd01ba01548db822c81f302d41a7834b1dfe0a0404f8f810d1614ac0884097816a080404580971dfe059404d8023159a03261fd864e812f147c4f5898b1fce41dc98b91ad056d01be100808b12ae0804037808b012e0004879409781160322037c2010116025c7cd8023000634441a5806f2689025e20389f280df1bac24791bb1165008e0378003112e01bc0018eff268a2a0437784870dc20a4431981831002008c8fa81111e11008e03793450dc2060c77f863301821bbc04b8189004603e42318d11055604ba04bc62b012e147c04b8a81012e4d14001807f010203f424385790296078446f93cb0a01025e0378083912e000a011c00300461ed4139806f112e020c0808183012e1bbc1d38c7305fe0b7a04bc0230f6a000c139806f112e)) (q (ReplayFast.packedGroup 6 0x8612180ab1a9600747f18e790bb6202439d878f1dfe00747f1804301360254010827700ca023c7fc84930b32080424781510866029c7f540ab803a02867f1806d0135027e1978003012a027c13b80652381027e0018f171d9e006477f8305065e1aa45cc81108137026c00e8a2b1fe5026e2018ff281333bfc0924095802e3c5a049c0931282352a049ceff040210dc4318fea811f023c2eb85db1ffe0c1473c408f89860ee477f86431a964ff451581631fe501b61dc8201010e111c0368ff8810f3ff4040ceff00eb008c073406d8bd24ff2035ce4907de394a034c3711002236410140639ade0fec6a8804119de01a40b58bfd00c64e12034c0691ae601ac34e8d6e80d701b46b8804119de01a46b980a100d634143a5873b0e3e133489881151a5e04e40c487390fae1eb417c8d6b1aa2167c35886b51ada135c25384f525a214b2036c04119de01a46b980a100d634143a582f91ad61cec38f84cd22620454697866b021e1ce43b38d5101163bfc2ef8d390d420d04188836106d901ae3da8d5080d335443da8d05008233bc0358d51008233bc03484ad249501ae08b8d6b00d62ff42038d6e80d7055c6a8406980d601a45fe406b814205ac4d340699ade354403183ef1ab9018e58d8061802e006a02ec3b527fe0ffc46a405b88a6092202bc5d900d501262ec81a0802f027c8f18eff02ca008c00b898d020e03a402e805701160184688805b268e0d3c024933d0e6617fc856905d1d7e13c47e0883f1de1015e00b805700bb3bfc0b2847d08d6210c53e8a0c80af4484011801700ba015c1f480631dfe0594011810702da509c70b40639f8e0fbc7d74057824e3bfc0b28023002e2634083808100ae423c15a812110c645440558eaf0b85015e890805711c6200436e86e7033d015e8908eff002e015a02ed1211dfe008c00b810700820ee41f482b500ba015e53e805680bb50cc47186351c5e200202bc5271085005e00b802300ae017405a816f2866036c22e92fb0359017600b91e322423bfc0b2802328e20fa465a8a0d128211ac54b804103b1015e0118017234e2ad48f18eff02ca02d40f98019040224249da810b01f205e430e943307d9005e8f1812722423bfc0b280b50046020403f80f500ae006410089090176005c07c8473011e18747c3905d0bfe04441a78687211e0fa4078926714320c4c7604057816a01fc04080231dfe031ca258057115a49f41ed83e880af3bfc0b2820108e6478c09380b500fe4afc18d820700ae008c040862b1aaa423c14985ff01a21a1c064405780460cbc045806100123a3202ac14d0235013e0db8cb1099a3052016c023084500ae55f8920804b0f241414023805a008c341868b00c5008e0278055005a0094015802306760bd436584f30f3d013e015805700aa013c02e808b001a0094011806900da052c9b7406d80d200ac55e40698dba00b2031c02b0a35013e01686dd005a015c04586d10056013c03191fd111d018e07e805680bb015c045802d0da20f2402a8025004602d445b405781620156016802b00aa0d3c089405580564d12016ceff02ca00b402b805523c600ac84c899f016a008c2318eff0c6647dc02e806313be252403d8c6a80c702d41d087810fd64d6c5018add044101764cf81c913d22aa430183a2805b015c05a80550c5600b44e9892f00ba28fc37491fa80bb24bc231833907221564526402d805a015c05a80550c56118c8c587cd0f0a46343e387eb00ba2704519862b08c6462c3e387eb1dfe059430e935a80bb3bfc0b280b50056008c23181f90dd20e041d3808b001a2af49b7861d0132195a016c057016a0154315846323161f343c2918d0f8a1f9c39287c30ed2156c0f28eff02ca01741bb86ad02e6119c86b86bf02620b343368155071e07e4016405da3c62892016c46323161f143f387250f861da43e4855b03ca008c07483930e8a1dc412686ad02e205cc23380ad01261afc01a8115020602cc065870d00d242b43ab92f7258e0c640164057a3c600ac02b81bf1dfe149c0ac405780ae016677f816480af00ac02a80592132015c4cf8a391dfe18cc012802308c60e843c087eb028e195a02cc05500ae016402e802b133e118c031806d149a156432983910c7e288c0ad8a1680db118c02a802b133e015c02c805d00c6149c48240638c56156c1bc822080bb3bfc015899f08c618cc4ce85950f8e1fac32b80250046051a02cc05500ba149c02c405d9dfe149c4bc40598056118c77f90a5120225c444a894a80af3bfc01591f70a4e051202ac02b1dfe016402a8057003205148fb89cf069e14a408e405780aa022c012802302c1015602b801900b200ac0118eff18e624240318055017a02ec02e807500da056412c8f5680db015c63980191212015405e80bb00ea008c02c806300ba0094015808715be288c50d806d0aae093c1b94087817602f400c890900461d3477188391d4901d677f8165003201640158145139e01d42dc8abd23da187419e407580ea288a02ec0bb017a03dc77f8165003206d4596874d144601740a280758c3a286a02ec019121200940118eff00da056402e406d80463a9202ac02300b2015c00c890900c63bfc0b28c7303e600ac23192eb02864c3c06c80d501ae036c1b881bd215e150402a80f902b2047c100405580da01d4086805480eb) (ReplayFast.packedGroup 6 0x640a740d9818a1ed43548e431cae1a7c6c184cd02da023c8b68e50811f390c06c8cfd128201340368201086a023c72540d982da133434f819502721c7c3fd859f080e1ad4614942700d903163da8e52814b1984306853108de1e643eb87a70f7619bc24b850f28990266036844d088a410c7aa801b015e0fbc79840819dfe00ba03dc19b026d01b69b3804b9eb6096c050812a8087012c03d804280cf075c003400f801e0312013c02700b501560c9871f0e223a8409a400b832622ac0058286806f0f947eb400780be00dc04c8f03056a399c7d580551f5a106c03380ef04ee200ca198fa5089e001c0369088800f183412e80072449015615a8201010201544844099801200da02fc03721de00dc04c80a500be036406d84011f7d036e02f80b70802088c10040d988560802052cfc707de02847d74099806e0a8c31a405f806e509c7eb8229006e509c072909f05461aa48fa8247014900de06c8c7f006e3234853894122e608045f98367190610dc64484e300bd00de01b8c2d01b21ed463f4037841a144406c8c7f006e2fcc02683bf1916083464786a90d3a04ba01bcc8b0baa0264642803720621ccc39d87370f261c443ef80e101b231fc04c80db190903863108c8281b702bc1f78c808133080406c8c7f01323234231842b053202dc64140d987f6322a06bc06707d1035630282148183030466e40d183860a12029c04d038900d601a80528177034414a409592123bfc00c911508e200b402d820100c6025429280ba81a709dc004827c8163385c0588db881a3008c13480208197032c0ba8445195d032e0ba843f21e9031e1fd80010ebd02c64d4801a807f0a7c01f8238802b006402d401180221bac00886e50162005406180c6802302c400a80890162016c00a81a50372009c0d780e10022024417b84f314b201d2058c38900b5005600a80b1215502361688db8802b016c0dc8027009a06940d7848d011a482427785a9002a02c47e2401588fe03cc27c8eaf002900e601e819d003d00be0178038813300bc04c40c9805e05ea063c02f136503160178e86817f00bc98440bd805e27f203bc02f00ed02ee0178224816f00bc72040b3805e41da058c02f017d02b60178150800b00bc00240ab805e4702053c02f132102860178b1a813f00bc4af409b805e34da04ac02f1a81024e01788c4802b00544414091805e2b0a047c02f26bd02260179316810f00bc1134085802a1eba03fc02f1cc101d601788c880db00bc46b4069805e4c8a030c02f2621016e01780c4809700bc45e4047805e22c2022c02f1181010e01788b4807b00bc2474015802a00be1008eff02ca11cc0174009807a002497a8045010a019c0d39170807b0114004808500ce00f487783e8807b002477f80eb2392002477f9383262d00760108023003a00f452b8137008619a4010801d19f6011c7cb86a302da098425087390ece0d041f783111fba012c00e832b1e19012e2ee92670bea1d040a4404787f60082021c021003a010a01ec0210046007401e8043811633ea01ec137004600740108043022e3dcc0238a570b9e098401e40478046007465b802080870fec7f040238042011c6488023193e022c3da85df22e631f412f8c2f078a12b42e78137061e00f426e81171931008e01085c9008e32440118bf500863174325804b185e1f2c39b87df06fa0182025c0470f6a3242023c3b927f9008e0218047193e016c64d82010046324421880251929008e021805b1936011c64f802118ba192c0258c2f04ba008c062923b036a328409b84cd0d3a00ec0e785a30201016e0238c9f0086016c6488201086a018664a80af184d016e02381b1193d011e025808b1dfe011c010827f1c49012e021805b0402012c64a8431202e3242025c04b0086008c9af405b8102327a023c0430dca01d464f802103563172021c403192d00e623a820a805b008c2494017895a4bba004c039140e00b4004802310fa5212004c0090046005c021801a8013005c01c808b001a008c00d802d234a402c90985b1095a3e44001807f04860cbc02380130012062444390dc808f005c011801b1dfe1394a42847080873bfc0b2847114fa4eba01cc039078e00b201cc039005b005c0164039808e00bc70980430072011c239847d12ed011e01186e10072010c02390ef290a2a84034801d10fa016c1758cc90652200202dca451001010e00b8f07080200ba01cc1f9002e008c00d80030dde190403f91ef148204b406d911d0e6a4bea017c02300c100860108f9f01163ff401c804300423e7c0458ffd005e007464e809b015e3ca201cc0951a9600e472080a11a9500e60108f9f01163ff4017c001040100861008021005e3f8c04d844b00da352a010c02f1fc6026c10080871a9600842198feb07922f52010c021031a04da017c7b500723ff40108137003a32740b4802f065e39e412f830f0bc610ec96c808d1ff21cec6a584c700a500e6010832f0f6a024c187843b1ff10086010805b1ffa02540fa8d4b011200e47fc4089812a07d46a58263238e3f8a010c08900424efa02dc02124c64ff2010c003012a0cbc04f8021011e3ff40fa8d4b003a3f8c04d820117a610cc02d8fea811f0cbc04f8021012a07d46a5801d0087098c7f14021848600747f18043012a39e40558d4b00423ff406f84ad0121))) (q (q (ReplayFast.packedGroup 6 0x307402d92450312005a018c24304221ce43eb801b00620bdc04c800b001e303462c926d18d900c6005806502a9006e005801b0022078a00dc2430062083c39d871f0116002c00d802d05ee101c7c98e27269641c2016c08b00da0d2c00581550146138c026401b848600c4107873b0e3e0d2c045800b003605540328021005a138c0268031001636e477e80431a4d00b60c6802c80cb026421d86d68037090c17b840700be002c6dc8efd00363d7202fc34f06960322025c24304221cdc3ef800b001e1aec85a8c1918e2065c0204049a476026c0aa404382d6068a020c4c725dd00ae005800f01823364610926d18f1006e26681088017017c00580b500020802005c00b001e4df2005c01b0056017c005801b016a00ba005c01b001600ae173804a8017006c02f800b016a0142005c02b0036010c02f800f041a0cbc04582e5009241d411a80b521a21504000806d0e761c4400584630722270c52380bb0e5a1b84559402b8036003c10682e10081006e02f800f041a09fc173801b005e01d4560809080370834007827f069e032402f820d001e09fc03282e705ca0d3c00080671521002e02f800101160164024800f027e02c400d802b001605ac10b406780022af44908a4b12fa01ec0468e2d1f510196106800f2591017e02f80650486003c0c5910b05050196121804a80bf017c0224061801e0834159405f841a003c13f834f06960324855404f801e42aa025c00f041a01062888044806f0ff4106800f007e3a04109873b0f1e013c3af802913e600cc1e49007102a38da019c0cb21e900b636b80a301320342003c3fb000d003e0078a1f008a01041dc80330dde00b2019c073213e020c02582f5284e00dc92a80c90dc200ca025c05f018a0142020c0410dde012a020c0411f36003c04f80c922e1010650f8045001e034c03280aa805b00b40bf80408097003c055802d01ad00ce4f08032806f028405685c0801f003c01b8a1f008a01641a582711f36022c064804b010200f437091bb0066187403b40578a56015a007c061017e00dc50f8045069609c404582010172019c007807480cf02e44ab8e5f011100de0528a1f00f21b8448480bd00e6011437780590dce025403f815b100200cc03380070236422430e83c9006d01fe02c890900ea01fc03b80a70185025602c80dd018a02e44db4067900e287c039800700ce1d7a03cc02d012a020402c80dd1c2e05b40544045816a01140578078813b12040f340458dc2027200cc0cf1412246406a80450dc200642958a88808b4f3c00cc0d5008a036400c85271275011606c8059008a18ac36e8231142d036606c80d58732035206cc6dd0dce2a1206ac059015e282c30e807e819f1bbc50886e91ee9030e792844b1a4d01fe03a806c80f301fc03640438186270403c8042818701644e08603000602d463440afa19a0252054c92100c7016403189290dc22424497861d00da1bbc04740638b22018c05780c30b22025406780a9125d02be023806303de246431f82bf035202ba061c08f018631ca067c01900c71644023847b020a016c016806280fb01f454540b3857e18fc3a880b31025032602b852b011d013604b804c818b20040ad80748173000487d40b3843e034a057c019125d02a630e806c80733bfc01c40a79dfe02a204cceff035501de77f8076811f3bfc0ac40899dfe02ca03fceff139d01d677f808880af3bfc03f404d9dfe01d201eceff007900b677f802c8057349c045806d0b9205046958fa9099a0b748778cfd0056345490787fd0e7a1d2c688818a8057050416e90ef19fa000469584cd011601b4688818b0c760b8468c401389d200ac000ceff000201b4045942724c61ed4028851104fe492c2db80e3157e3d5434480d48003023c02680050132000400987b519f9004e0028fa91a56101c5f88a1f038e004c02b8d22813301340028001080e111400d8439009a00140008099014e071c05c8c6281330264222801b0872023c02680c501920f5c0098c63015e3182009d21324aa004a064cf3707923d0a062c04d000a0fbc00040a79e7602bc1f78f2e8133111400d8439011e01440268005000200341f78e4b015e3922047c5e3247e0132002d23b005d0006067808f000243bc002408f809a033c43e800587e231a2000cd271ca6088c00d800520621ccc3d1804d019e000405c8f4f00a23d741eb84b31b724a841728efc809b023c02683bf005d023e0478d250882006c21a8d1f015e057a047c619013100d6028800d1ca600d40178d271eba0144045806d14b6458404787390fae20cc7a780b905ca3d5415e8efc806b00bc028808b00da394c6938f5d1b7207041eb8805099a023c7a7873b006a02e47aa408f800234d479f40859eba1adc010402f80a23bfc026802f07861e6c01380110b5616b402d8579168e25340fb84ef014e077c255808507aa0872028c051011e029610680c8811f014410686a915f20362028c7b500a2402c00d40519dfe03143da8e431cae1a7c35480d9284e01b40288e51234a00b42bb811c80a303143da8e431cae1a7c35480d900a2393c052808f1b050366288812e814b12cc721869f24c601b435a85cb143e11844e883ef01a633f47248803089a02947254051818a1ed43548e431cae1a7c06c805124c6137c091806d24aa394426286b515fa) (ReplayFast.packedGroup 5 0x2840054007929e01cc004800700210006000806a8033056c00c401d853601a200dc0011ca500460008e6e801f0004723400b800230a2002ce4300030004106808b001e144400e400180c2000405a801100da175400e800b001e0834281801b003e00ec08a90d10e761c7c010805b000a062495989e4804301b42ea801f0076434439d871f0016003c1068503022a02ec16a81a30a4248e200dc05900da006c00e401180da1754007801114f6434439c87d70e761c7c17b82f5003a002c007820d0e5a140c00f84cd24da04540e09130800b016c002818900a604f200fc00f07490076000804480370bf4005800f041a140c396866305ea02ec02786b7005e006c53d86011e150006000820d001e09fa00bd345002b22643cf4001840200041a7834b011601b402b80628003005401380170002022c007801d005227cc0128032803b00741218015001e0bf4000875f099230aa00ec243002a0bd400780170046084439c87d700020bf4658800b18de198c468800f012e317a00bc3fd002e009c00a4017802e0004045800f040200e4141845302cd005e00a80270002007c0458201080a2b3200ac001069e003c00b801d0062008417b8023002a00ac01680350486003c1dd80c7007a0094229805c806b090c09d875e806300740078001195a026462f401d87fa0072016c00f000206b2010c00b004100ae22386bb124214ac57240218022055200ec01d00020d2c0b58407011e3c9200bc243041a003c000803f25b21cec3c785d50116005c0108023005600b4265826701be0fec03e402d801e19ca015c243001e17540058c1518de2fdc08a818f032648e46278129098e05f46528ca7195500861fe8017048608340078001007e4b6439d834b011600740b58059011e018c03880551e1900760008dfd013236b200bc0010116090c17b8037001e000400b806f18bd005e17b8243041a003c000803f25b21cec38f800b002e05ac023801d01da3be471a8108803b356c9a58d2c802f00040378dac80030004045805f00d90006045801705fa0bd4007834f06960004064801b810a00d2000c0990002006c2728a9080371b4411d40178116090c005800f041a006c00b8cd918f230842e78ad30e721f5c010802b24760bdc00e8cd503fa0102010c243001e006c045801719b22b4c39c87d7005a0bdc01540178036003c00585d5002e307c01880110092008405b804b19a500c6005800f18ee0454634824304221ce43eb85d50696300c0188021012e48e2018c00f001631dc63482f719b60af41eb8cd3199a135c02640178486175400d800f001600c400881550092008c05b804b18ea)) (q (ReplayFast.packedGroup 2 0x4d14000834d1719000600080b500060cec00680870015000e0018001800200141a780c8800300140068000800b003c008851f01920014003800900264f32003c051000d00463738016801f003c3738015001f034c10f88010032016400e8093090202cc0668717054e0274496400180360fec2038001001e) (ReplayFast.packedGroup 0 0xc37780008007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27554 : (runProg 6 (evenMask 217) (s27554,get4 s27554 0) p27554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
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
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h86 h88 h90 h100 h102 h108 h116 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s27554 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3858,Z7734,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5307,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6727,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2665,Z7136,Z2665,Z2665⟩⟩,⟨⟨Z179,Z4498,Z179,Z179⟩,⟨Z1023,Z5503,Z1023,Z1023⟩,⟨(R u36 Z2049 36),Z6820,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u90 Z3001 90),Z7256,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z397,(R Z4918 u76 76),Z397,Z397⟩,⟨(R u90 Z1332 90),Z5854,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R (R (R Z2240 u108 108) u111 111) u123 123),Z6907,(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R (R Z2240 u108 108) u111 111) u123 123)⟩,⟨Z3327,(R Z7501 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z657 79),Z5066,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1527 90),(R Z6363 u88 88),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2396 u102 102),Z7036,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3617,Z7612,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4002,Z7764,(R u65 Z29 65)⟩,⟨Z922,(R (R Z5350 u22 22) u86 86),Z922,Z922⟩,⟨(R Z1919 u102 102),Z6746,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2776 u22 22),(R Z7167 u116 116),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z232 65),Z4686,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1141,Z5698,Z1141,Z1141⟩,⟨Z2112,Z6838,Z2112,Z2112⟩,⟨(R u44 Z3087 44),(R Z7307 u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,Z5983,Z1369,Z1369⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z6952 u88 88),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3420,(R Z7524 u88 88),Z3420,Z3420⟩⟩,⟨⟨Z702,Z5146,Z702,Z702⟩,⟨(R Z1630 u64 64),Z6535,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u49 Z2514 49),Z7076,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3686,Z7642,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4116 u76 76),Z7796,(R u65 Z62 65)⟩,⟨Z969,(R (R (R Z5382 u22 22) u86 86) u102 102),Z969,Z969⟩,⟨Z1938,(R Z6765 u88 88),Z1938,Z1938⟩,⟨(R u63 Z2824 63),(R Z7202 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4784 u22 22) u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1199,(R Z5792 u102 102),Z1199,Z1199⟩,⟨Z2146,(R Z6860 u116 116),Z2146,Z2146⟩,⟨(R Z3201 u64 64),Z7381,(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4991 u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1418 u26 26),Z6063,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2348,Z6980,Z2348,Z2348⟩,⟨Z3501,(R Z7544 u88 88),Z3501,Z3501⟩⟩,⟨⟨Z721,(R (R Z5197 u22 22) u86 86),Z721,Z721⟩,⟨(R (R Z1759 u100 100) u102 102),Z6603,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2537 113),Z7098,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3756,Z7665,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4286 u22 22) u86 86),Z7832,(R u65 Z115 65)⟩,⟨Z985,(R (R Z5403 u22 22) u86 86),Z985,Z985⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z6797 u88 88),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R u49 Z2920 49),Z7221,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4870 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1315 90),(R Z5813 u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2172,Z6886,Z2172,Z2172⟩,⟨(R u128 (R u127 Z3293 127) 128),(R Z7450 u116 116),(R u128 (R u127 Z3293 127) 128),(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨(R u79 Z556 79),(R Z5038 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1479,Z6147,Z1479,Z1479⟩,⟨Z2367,Z7009,Z2367,Z2367⟩,⟨Z3572,Z7567,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z759 15),Z5265,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1819 36),Z6695,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2574 113),Z7117,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3814,Z7691,Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3866,Z7741,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5316 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,Z6731,Z1871,Z1871⟩,⟨Z2700,Z7148,Z2700,Z2700⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4546,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1049,Z5508,Z1049,Z1049⟩,⟨Z2066,Z6825,Z2066,Z2066⟩,⟨(R u90 Z3007 90),Z7272,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4928 u76 76) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1337 90),Z5859,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u44 Z2245 44),Z6915,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3352,(R Z7510 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z671,Z5072,Z671,Z671⟩,⟨(R u90 Z1538 90),(R Z6395 u88 88),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7050 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3632,Z7617,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4058 u22 22) u76 76) u86 86),Z7768,(R u65 Z34 65)⟩,⟨Z940,(R (R Z5356 u22 22) u86 86),Z940,Z940⟩,⟨Z1926,(R Z6750 u88 88),Z1926,Z1926⟩,⟨Z2781,(R Z7171 u116 116),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z239 65),Z4710,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,(R Z5721 u102 102),Z1167,Z1167⟩,⟨Z2134,Z6842,Z2134,Z2134⟩,⟨(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R Z7317 u88 88) u116 116),(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R (R Z3121 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1390 u95 95) u123 123),Z5995,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u44 Z2261 44),(R Z6957 u88 88),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3456,(R Z7530 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z707,(R Z5164 u102 102),Z707,Z707⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6555,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2525 113),(R Z7083 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3704,Z7648,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4190 u22 22) u86 86),(R Z7805 u116 116),(R u65 Z66 65)⟩,⟨Z973,(R (R (R Z5387 u22 22) u86 86) u102 102),Z973,Z973⟩,⟨Z1942,Z6778,Z1942,Z1942⟩,⟨Z2871,(R Z7206 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4792 u22 22) u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1204 u22 22),(R Z5800 u102 102),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u44 Z2150 44),Z6867,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u128 Z3218 128),(R Z7395 u116 116),(R u128 Z3218 128),(R u128 Z3218 128)⟩⟩,⟨⟨Z503,(R Z5008 u76 76),Z503,Z503⟩,⟨(R u90 Z1424 90),Z6079,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2354,Z6985,Z2354,Z2354⟩,⟨Z3522,(R (R Z7549 u88 88) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5202 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1763 u102 102),Z6623,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2542 49),Z7103,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3762,Z7671,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4300 u22 22) u86 86),Z7842,(R u65 Z126 65)⟩,⟨Z989,(R (R Z5412 u22 22) u86 86),Z989,Z989⟩,⟨(R u36 Z2035 36),(R (R Z6803 u88 88) u116 116),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2946 113),Z7229,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z353,Z4891,Z353,Z353⟩,⟨(R u90 Z1319 90),Z5821,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2182,Z6890,Z2182,Z2182⟩,⟨(R u128 (R u127 Z3297 127) 128),Z7462,(R u128 (R u127 Z3297 127) 128),(R u128 (R u127 Z3297 127) 128)⟩⟩,⟨⟨Z579,(R Z5044 u76 76),Z579,Z579⟩,⟨(R (R Z1495 u95 95) u125 125),Z6175,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2371,Z7015,Z2371,Z2371⟩,⟨Z3589,Z7590,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z764 15),(R Z5281 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6711,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R Z2593 u116 116),Z7121,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3826,(R Z7702 u116 116),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,Z7747,(R u65 Z20 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z5323 u22 22) u86 86),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1894,Z6736,Z1894,Z1894⟩,⟨(R u49 Z2719 49),Z7152,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4606 u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1070 u86 86),Z5636,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2080 u102 102),Z6829,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u63 Z3023 63),(R Z7287 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4933 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1341,Z5864,Z1341,Z1341⟩,⟨(R u44 Z2249 44),Z6938,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3378,(R Z7515 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z683,(R (R Z5084 u22 22) u86 86),Z683,Z683⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6467,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2454,(R Z7065 u116 116),Z2454,Z2454⟩,⟨Z3641,Z7629,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4078 u76 76),(R Z7779 u116 116),(R u1 Z38 1)⟩,⟨Z951,(R (R Z5362 u22 22) u86 86),Z951,Z951⟩,⟨Z1930,Z6754,Z1930,Z1930⟩,⟨(R (R Z2802 u86 86) u102 102),Z7178,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z262,(R (R (R Z4735 u22 22) u76 76) u86 86),Z262,Z262⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z5738,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨(R u44 Z2138 44),Z6847,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3177,Z7341,Z3177,Z3177⟩⟩,⟨⟨Z459,(R Z4955 u76 76),Z459,Z459⟩,⟨Z1399,Z6015,Z1399,Z1399⟩,⟨Z2300,(R Z6968 u116 116),Z2300,Z2300⟩,⟨Z3467,(R Z7535 u88 88),Z3467,Z3467⟩⟩,⟨⟨Z712,Z5180,Z712,Z712⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6567,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2529 113),(R Z7087 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3737,Z7654,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4242,(R Z7816 u116 116),(R u65 Z70 65)⟩,⟨Z977,(R (R Z5392 u22 22) u86 86),Z977,Z977⟩,⟨Z2001,Z6784,Z2001,Z2001⟩,⟨(R Z2880 u64 64),(R Z7211 u88 88),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z317 15),Z4802,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1259 u26 26),(R Z5804 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2154,Z6873,Z2154,Z2154⟩,⟨(R Z3228 u125 125),(R Z7404 u88 88),(R Z3228 u125 125),(R Z3228 u125 125)⟩⟩,⟨⟨Z512,(R (R Z5022 u76 76) u102 102),Z512,Z512⟩,⟨(R Z1445 u76 76),Z6095,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2359,Z6994,Z2359,Z2359⟩,⟨Z3542,(R Z7555 u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5206 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1791,(R Z6643 u116 116),Z1791,Z1791⟩,⟨(R u49 Z2546 49),Z7108,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3769,(R Z7682 u116 116),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4310 u22 22) u86 86),(R Z7852 u116 116),(R u65 Z130 65)⟩,⟨Z1004,(R (R Z5416 u22 22) u86 86),Z1004,Z1004⟩,⟨(R u36 Z2041 36),Z6810,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2987 u26 26),Z7236,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z375,Z4901,Z375,Z375⟩,⟨(R u90 Z1324 90),Z5832,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2186 u108 108),Z6895,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u128 Z3316 128),(R Z7471 u116 116),(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩,⟨⟨(R u15 Z621 15),(R Z5051 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1500,Z6219,Z1500,Z1500⟩,⟨Z2380,Z7020,Z2380,Z2380⟩,⟨Z3596,Z7601,Z3596,Z3596⟩⟩,⟨⟨(R u15 Z768 15),Z5289,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z6717 u88 88),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u49 Z2607 49),Z7127,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3832,Z7714,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,Z7755,(R u65 Z24 65)⟩,⟨(R u90 Z904 90),(R (R Z5341 u22 22) u86 86),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1912,Z6740,Z1912,Z1912⟩,⟨Z2753,Z7157,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z221 65),Z4662,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1075,Z5660,Z1075,Z1075⟩,⟨Z2105,Z6833,Z2105,Z2105⟩,⟨(R u63 Z3037 63),(R Z7293 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1357,Z5955,Z1357,Z1357⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z6948 u88 88),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3399,(R Z7520 u88 88),Z3399,Z3399⟩⟩,⟨⟨Z691,Z5125,Z691,Z691⟩,⟨Z1606,Z6507,Z1606,Z1606⟩,⟨Z2495,Z7072,Z2495,Z2495⟩,⟨Z3666,Z7635,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4106 u76 76),(R Z7791 u116 116),(R u1 Z42 1)⟩,⟨Z964,(R (R Z5369 u22 22) u86 86),Z964,Z964⟩,⟨Z1934,Z6760,Z1934,Z1934⟩,⟨(R u63 Z2808 63),Z7186,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4768 u22 22) u86 86),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1189,Z5747,Z1189,Z1189⟩,⟨Z2142,(R Z6853 u116 116),Z2142,Z2142⟩,⟨Z3196,Z7363,Z3196,Z3196⟩⟩,⟨⟨(R Z482 u26 26),(R Z4964 u76 76),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1411,Z6027,Z1411,Z1411⟩,⟨(R (R Z2342 u111 111) u125 125),Z6975,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3493,(R Z7539 u88 88),Z3493,Z3493⟩⟩,⟨⟨Z717,Z5188,Z717,Z717⟩,⟨Z1712,Z6587,Z1712,Z1712⟩,⟨(R u113 Z2533 113),(R (R Z7092 u88 88) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3745,Z7660,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4270 u22 22) u86 86),Z7828,(R u1 Z91 1)⟩,⟨Z981,(R (R Z5399 u22 22) u86 86),Z981,Z981⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z6793 u88 88),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨(R u128 Z2899 128),Z7217,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u79 Z334 79),Z4855,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1265 90),(R Z5809 u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2168,(R Z6881 u116 116),Z2168,Z2168⟩,⟨(R u63 Z3244 63),Z7426,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5029 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1465,Z6131,Z1465,Z1465⟩,⟨Z2363,Z6999,Z2363,Z2363⟩,⟨Z3557,(R Z7563 u88 88),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z747 79),Z5247,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1813 u100 100),(R Z6663 u116 116),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2550 49),Z7112,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3794,(R Z7686 u116 116),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4454,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5462,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2045,Z6816,Z2045,Z2045⟩,⟨(R Z2991 u26 26),(R Z7245 u116 116),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z386,(R Z4909 u76 76),Z386,Z386⟩,⟨(R u90 Z1328 90),Z5848,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2230,Z6900,Z2230,Z2230⟩,⟨Z3323,(R Z7491 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z646 79),(R Z5055 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1516,Z6311,Z1516,Z1516⟩,⟨Z2387,(R Z7031 u116 116),Z2387,Z2387⟩,⟨Z3613,Z7606,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z792 79),Z5299,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1831 36),Z6722,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2652,Z7131,Z2652,Z2652⟩,⟨Z3847,(R Z7727 u116 116),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3859,Z7737,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5309,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z6728 u116 116),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u36 Z2666 36),Z7138,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R Z188 u76 76),Z4502,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1045 u22 22),Z5504,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2050,Z6821,Z2050,Z2050⟩,⟨(R u90 Z3004 90),(R Z7262 u116 116),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4919 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1333 90),Z5855,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R (R Z2241 u111 111) u123 123),Z6909,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3342,(R Z7502 u88 88),Z3342,Z3342⟩⟩,⟨⟨(R u79 Z658 79),Z5067,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1532 90),(R Z6373 u88 88),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2398 u102 102),(R Z7039 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3618,Z7614,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4034,Z7765,(R u65 Z30 65)⟩,⟨Z936,(R (R Z5351 u22 22) u86 86),Z936,Z936⟩,⟨(R Z1920 u102 102),Z6747,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2777 u22 22),Z7168,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u65 Z233 65),Z4688,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1142,Z5706,Z1142,Z1142⟩,⟨Z2113,Z6839,Z2113,Z2113⟩,⟨(R u44 Z3091 44),(R Z7308 u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4945 u22 22) u76 76) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,Z5985,Z1375,Z1375⟩,⟨(R u44 Z2258 44),(R Z6953 u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3451,(R Z7527 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z704,Z5147,Z704,Z704⟩,⟨(R Z1631 u64 64),Z6539,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u49 Z2515 49),Z7078,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3697,Z7643,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4120 u76 76),Z7799,(R u65 Z63 65)⟩,⟨Z970,(R (R (R Z5383 u22 22) u86 86) u102 102),Z970,Z970⟩,⟨Z1939,Z6767,Z1939,Z1939⟩,⟨(R u63 Z2826 63),(R Z7203 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4786 u22 22) u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1200,(R Z5793 u102 102),Z1200,Z1200⟩,⟨(R u44 Z2147 44),Z6861,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3203 u64 64),Z7382,(R Z3203 u64 64),(R Z3203 u64 64)⟩⟩,⟨⟨Z492,(R Z5001 u76 76),Z492,Z492⟩,⟨(R Z1420 u26 26),Z6067,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2350,Z6981,Z2350,Z2350⟩,⟨Z3517,(R Z7545 u88 88),Z3517,Z3517⟩⟩,⟨⟨Z722,(R (R (R Z5199 u22 22) u86 86) u102 102),Z722,Z722⟩,⟨(R (R Z1760 u100 100) u102 102),Z6607,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2538 113),Z7099,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3758,Z7666,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4288 u22 22) u86 86),(R Z7837 u116 116),(R u65 Z116 65)⟩,⟨Z986,(R (R Z5404 u22 22) u86 86),Z986,Z986⟩,⟨Z2030,(R Z6798 u88 88),Z2030,Z2030⟩,⟨(R u49 Z2921 49),(R Z7224 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4872 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1316 90),(R Z5815 u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2179,(R Z6887 u88 88),Z2179,Z2179⟩,⟨(R u128 (R u127 Z3294 127) 128),Z7451,(R u128 (R u127 Z3294 127) 128),(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5040 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1481,Z6155,Z1481,Z1481⟩,⟨Z2368,Z7012,Z2368,Z2368⟩,⟨Z3575,Z7568,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z761 15),Z5267,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6699,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2575 113),Z7118,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3816,(R Z7694 u116 116),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,Z7744,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5318 u22 22) u86 86) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1873,Z6733,Z1873,Z1873⟩,⟨(R u49 Z2701 49),(R Z7149 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4593 u102 102),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1063,Z5601,Z1063,Z1063⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6826 u116 116),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u90 Z3010 90),(R Z7275 u116 116),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4930 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1338 90),Z5860,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u44 Z2246 44),Z6916,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3357,(R Z7511 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z676,(R (R Z5073 u22 22) u86 86),Z676,Z676⟩,⟨(R u90 Z1539 90),Z6411,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7052,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3635,(R Z7620 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4060 u22 22) u76 76) u86 86),Z7769,Z35⟩,⟨Z948,(R (R Z5359 u22 22) u86 86),Z948,Z948⟩,⟨Z1927,Z6751,Z1927,Z1927⟩,⟨Z2790,Z7172,Z2790,Z2790⟩⟩,⟨⟨Z244,Z4714,Z244,Z244⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5723 u102 102),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2135,Z6844,Z2135,Z2135⟩,⟨(R u63 Z3127 63),Z7321,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1392 u95 95) u123 123),Z5999,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z6958 u88 88),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3460,(R Z7531 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z708,Z5174,Z708,Z708⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6557 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2526 113),(R Z7084 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3706,(R Z7649 u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4202,(R Z7812 u116 116),(R u65 Z67 65)⟩,⟨Z974,(R (R (R Z5388 u22 22) u86 86) u102 102),Z974,Z974⟩,⟨Z1943,(R Z6779 u88 88),Z1943,Z1943⟩,⟨Z2872,(R Z7207 u88 88),Z2872,Z2872⟩⟩,⟨⟨Z300,(R (R Z4795 u22 22) u86 86),Z300,Z300⟩,⟨(R Z1205 u22 22),(R Z5801 u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 Z2151 44),Z6868,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u128 Z3219 128),(R Z7400 u88 88),(R u128 Z3219 128),(R u128 Z3219 128)⟩⟩,⟨⟨(R u90 Z504 90),(R Z5009 u76 76),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1431 90),Z6087,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2356,(R Z6989 u116 116),Z2356,Z2356⟩,⟨Z3524,(R Z7550 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5203 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1773 36),Z6627,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2543 49),(R Z7104 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3763,Z7672,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4302 u22 22) u86 86),(R Z7849 u116 116),(R u65 Z127 65)⟩,⟨Z990,(R (R Z5413 u22 22) u86 86),Z990,Z990⟩,⟨(R u36 Z2036 36),(R Z6804 u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2958 113),Z7230,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z359,Z4892,Z359,Z359⟩,⟨(R u90 Z1320 90),Z5822,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2183 u108 108),Z6891,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u128 (R u127 Z3298 127) 128),(R Z7465 u116 116),(R u128 (R u127 Z3298 127) 128),(R u128 (R u127 Z3298 127) 128)⟩⟩,⟨⟨(R u44 Z580 44),(R Z5045 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1496 u95 95) u125 125),Z6195,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2374,Z7016,Z2374,Z2374⟩,⟨Z3591,(R Z7594 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z765 15),(R Z5282 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z1824 36),Z6713,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2594,Z7124,Z2594,Z2594⟩,⟨Z3829,(R Z7709 u116 116),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R Z7751 u116 116),(R u65 Z21 65)⟩,⟨(R Z887 u22 22),(R (R Z5324 u22 22) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1896,Z6737,Z1896,Z1896⟩,⟨(R u113 Z2732 113),Z7154,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4610 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1071 u86 86),Z5643,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6830,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u63 Z3025 63),(R Z7290 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4934 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1343,Z5865,Z1343,Z1343⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z6943 u116 116),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3380,(R Z7516 u88 88),Z3380,Z3380⟩⟩,⟨⟨Z688,(R (R Z5085 u22 22) u86 86),Z688,Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6483 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u44 Z2465 44),Z7067,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3642,(R Z7630 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4095 u76 76),Z7780,(R u1 Z39 1)⟩,⟨Z952,(R (R (R Z5364 u22 22) u86 86) u102 102),Z952,Z952⟩,⟨Z1931,Z6755,Z1931,Z1931⟩,⟨(R (R Z2803 u86 86) u102 102),Z7181,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4736 u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1181 u95 95) u119 119),Z5739,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u44 Z2139 44),Z6848,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3182,Z7343,Z3182,Z3182⟩⟩,⟨⟨Z472,(R Z4960 u76 76),Z472,Z472⟩,⟨Z1400,(R Z6019 u116 116),Z1400,Z1400⟩,⟨Z2319,Z6971,Z2319,Z2319⟩,⟨Z3488,(R (R Z7536 u88 88) u116 116),Z3488,Z3488⟩⟩,⟨⟨Z714,Z5181,Z714,Z714⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6571,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2530 113),(R Z7088 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3739,(R Z7657 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4254 u22 22) u86 86),Z7817,(R u65 Z71 65)⟩,⟨Z978,(R (R Z5393 u22 22) u86 86),Z978,Z978⟩,⟨Z2004,Z6785,Z2004,Z2004⟩,⟨(R Z2883 u64 64),(R (R Z7212 u88 88) u116 116),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z320 15),Z4809,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1260 u26 26),(R Z5805 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2155,(R Z6878 u116 116),Z2155,Z2155⟩,⟨(R u63 Z3238 63),(R (R Z7408 u88 88) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z5023 u76 76) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1447,Z6099,Z1447,Z1447⟩,⟨Z2360,Z6995,Z2360,Z2360⟩,⟨Z3546,(R Z7556 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5207 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1808,Z6647,Z1808,Z1808⟩,⟨(R u49 Z2547 49),Z7109,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3771,Z7683,Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4311 u22 22) u86 86),Z141,Z141⟩,⟨Z1010,(R (R Z5417 u22 22) u86 86),Z1010,Z1010⟩,⟨(R u36 Z2042 36),Z6812,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z2988 u26 26),Z7237,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z378,(R Z4904 u76 76),Z378,Z378⟩,⟨(R u90 Z1325 90),Z5835,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R Z2188 u108 108),Z6897,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3317,Z7472,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z622 15),(R Z5052 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1503,(R Z6223 u116 116),Z1503,Z1503⟩,⟨Z2381,Z7021,Z2381,Z2381⟩,⟨Z3598,(R Z7602 u116 116),Z3598,Z3598⟩⟩,⟨⟨(R u79 Z786 79),Z5292,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1828 36),Z6719,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2610 49),Z7128,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3842,(R Z7715 u116 116),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3974 u76 76),(R Z7756 u116 116),(R u65 Z25 65)⟩,⟨(R u90 Z905 90),(R (R (R Z5343 u22 22) u86 86) u102 102),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1913,Z6742,Z1913,Z1913⟩,⟨Z2756,Z7159,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z225 65),Z4676,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1129,Z5661,Z1129,Z1129⟩,⟨Z2107,Z6835,Z2107,Z2107⟩,⟨Z3071,Z7296,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1364,Z5957,Z1364,Z1364⟩,⟨(R u44 Z2254 44),(R Z6949 u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3412,(R Z7521 u88 88),Z3412,Z3412⟩⟩,⟨⟨Z693,Z5136,Z693,Z693⟩,⟨Z1617,Z6519,Z1617,Z1617⟩,⟨(R (R Z2502 u108 108) u111 111),Z7073,(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,⟨Z3668,Z7637,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4108 u76 76),Z7792,(R u1 Z43 1)⟩,⟨Z965,(R (R Z5370 u22 22) u86 86),Z965,Z965⟩,⟨Z1935,(R Z6761 u116 116),Z1935,Z1935⟩,⟨(R u63 Z2811 63),(R Z7188 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z275,Z4769,Z275,Z275⟩,⟨Z1190,Z5748,Z1190,Z1190⟩,⟨Z2143,Z6854,Z2143,Z2143⟩,⟨Z3197,Z7370,Z3197,Z3197⟩⟩,⟨⟨(R Z483 u26 26),(R Z4965 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1412,Z6031,Z1412,Z1412⟩,⟨(R (R Z2344 u111 111) u125 125),Z6976,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3495,(R Z7540 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z718,Z5192,Z718,Z718⟩,⟨(R u36 Z1723 36),(R Z6591 u116 116),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2534 113),(R Z7093 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3746,Z7661,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4272 u22 22) u86 86),Z7829,(R u1 Z92 1)⟩,⟨Z982,(R (R Z5400 u22 22) u86 86),Z982,Z982⟩,⟨(R Z2025 u111 111),(R Z6794 u88 88),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u119 119),Z7218,(R (R (R Z2908 u88 88) u116 116) u119 119),(R (R (R Z2908 u88 88) u116 116) u119 119)⟩⟩,⟨⟨(R u79 Z335 79),Z4856,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1267 90),(R Z5810 u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2169,(R Z6882 u116 116),Z2169,Z2169⟩,⟨(R (R u63 Z3247 63) u64 64),Z7434,(R (R u63 Z3247 63) u64 64),(R (R u63 Z3247 63) u64 64)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5031 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,Z6135,Z1470,Z1470⟩,⟨Z2364,Z7000,Z2364,Z2364⟩,⟨Z3559,(R (R Z7564 u88 88) u116 116),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z748 79),Z5257,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1814 u100 100),Z6667,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2551 49),Z7114,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3797,Z7687,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4458,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1020 u116 116),Z5484,(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2046,Z6817,Z2046,Z2046⟩,⟨Z2994,Z7249,Z2994,Z2994⟩⟩,⟨⟨Z390,(R Z4910 u76 76),Z390,Z390⟩,⟨(R u90 Z1329 90),Z5849,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R (R (R Z2236 u108 108) u111 111) u123 123),Z6901,(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R (R Z2236 u108 108) u111 111) u123 123)⟩,⟨Z3324,(R Z7494 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z647 79),Z5061,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z6323,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2390,Z7032,Z2390,Z2390⟩,⟨Z3614,Z7608,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z793 79),Z5302,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6723,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z2654,Z7133,Z2654,Z2654⟩,⟨Z3848,Z7728,Z3848,Z3848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R Z7738 u116 116),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5314 u22 22) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1837 36),Z6729,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u36 Z2667 36),(R Z7142 u116 116),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4538,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1046 u22 22),Z5505,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2064,Z6822,Z2064,Z2064⟩,⟨Z3005,(R Z7269 u116 116),Z3005,Z3005⟩⟩,⟨⟨Z401,(R Z4920 u76 76),Z401,Z401⟩,⟨(R u90 Z1334 90),Z5857,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u44 Z2243 44),Z6910,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3343,(R Z7505 u88 88),Z3343,Z3343⟩⟩,⟨⟨(R u79 Z659 79),Z5068,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1533 90),(R Z6375 u88 88),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2399 u102 102),Z7041,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3619,(R Z7615 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4038,(R Z7766 u116 116),(R u65 Z31 65)⟩,⟨Z937,(R (R Z5352 u22 22) u86 86),Z937,Z937⟩,⟨(R Z1922 u102 102),Z6748,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2778 u22 22),Z7169,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z237 65),Z4692,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1153,Z5707,Z1153,Z1153⟩,⟨Z2116,Z6840,Z2116,Z2116⟩,⟨(R Z3093 u64 64),(R Z7309 u88 88),(R Z3093 u64 64),(R Z3093 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1388 u95 95),Z5987,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z6955 u88 88),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3452,(R (R Z7528 u88 88) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z705,(R Z5158 u102 102),Z705,Z705⟩,⟨(R u128 Z1645 128),Z6543,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u49 Z2518 49),(R Z7079 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3701,Z7644,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4126 u22 22) u86 86),(R Z7800 u116 116),(R u65 Z64 65)⟩,⟨Z971,(R (R (R Z5384 u22 22) u86 86) u102 102),Z971,Z971⟩,⟨Z1940,Z6775,Z1940,Z1940⟩,⟨Z2859,(R Z7204 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4788 u22 22) u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1201,(R Z5796 u102 102),Z1201,Z1201⟩,⟨(R u44 Z2148 44),Z6862,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u128 Z3214 128),(R Z7385 u116 116),(R u128 Z3214 128),(R u128 Z3214 128)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z5003 u76 76) u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1421 90),Z6071,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2351,Z6982,Z2351,Z2351⟩,⟨Z3519,(R Z7546 u88 88),Z3519,Z3519⟩⟩,⟨⟨Z723,(R (R Z5200 u22 22) u86 86),Z723,Z723⟩,⟨(R (R Z1761 u100 100) u102 102),Z6615,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2540 113),Z7100,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3759,Z7669,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4294 u22 22) u86 86),Z7839,(R u65 Z117 65)⟩,⟨Z987,(R (R Z5406 u22 22) u86 86),Z987,Z987⟩,⟨(R u36 Z2031 36),(R Z6799 u88 88),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u49 Z2929 49),Z7227,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4873 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1317 90),(R Z5816 u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2180,Z6888,Z2180,Z2180⟩,⟨(R u128 (R u127 Z3295 127) 128),Z7459,(R u128 (R u127 Z3295 127) 128),(R u128 (R u127 Z3295 127) 128)⟩⟩,⟨⟨(R Z562 u76 76),(R Z5042 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1490,(R Z6159 u116 116),Z1490,Z1490⟩,⟨Z2369,(R Z7013 u116 116),Z2369,Z2369⟩,⟨Z3582,Z7588,Z3582,Z3582⟩⟩,⟨⟨(R u15 Z762 15),(R Z5277 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1821 36),(R Z6703 u116 116),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2576 113),Z7119,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3817,Z7695,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R Z7745 u116 116),(R u1 Z18 1)⟩,⟨Z864,(R (R Z5319 u22 22) u86 86),Z864,Z864⟩,⟨Z1892,(R Z6734 u88 88),Z1892,Z1892⟩,⟨(R u49 Z2706 49),Z7150,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4597 u102 102),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1064,Z5604,Z1064,Z1064⟩,⟨(R (R Z2078 u100 100) u102 102),Z6827,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u90 Z3011 90),Z7276,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4931 u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1339 90),Z5862,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z6929 u116 116),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3372,(R Z7512 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z677,(R (R Z5077 u22 22) u86 86),Z677,Z677⟩,⟨(R u90 Z1545 90),Z6423,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7056,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3637,Z7622,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4070 u76 76),(R Z7773 u116 116),(R u1 Z36 1)⟩,⟨Z949,(R (R Z5360 u22 22) u86 86),Z949,Z949⟩,⟨Z1928,Z6752,Z1928,Z1928⟩,⟨(R Z2800 u102 102),(R Z7174 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z247,Z4722,Z247,Z247⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R Z5724 u102 102),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z2136,(R Z6845 u116 116),Z2136,Z2136⟩,⟨(R u63 Z3128 63),Z7322,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1393 u95 95) u123 123),Z6003,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u44 Z2265 44),Z6961,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3463,(R Z7532 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z710,Z5177,Z710,Z710⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6559 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2527 113),(R Z7085 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3730,Z7650,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4206,Z7813,(R u65 Z68 65)⟩,⟨Z975,(R (R (R Z5389 u22 22) u86 86) u102 102),Z975,Z975⟩,⟨Z1944,Z6782,Z1944,Z1944⟩,⟨Z2875,(R Z7208 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4796 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1235,(R Z5802 u102 102),Z1235,Z1235⟩,⟨(R u44 Z2152 44),(R Z6871 u116 116),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3220,(R Z7401 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u90 Z505 90),(R Z5010 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1433 90),(R Z6089 u116 116),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2357,Z6990,Z2357,Z2357⟩,⟨Z3525,(R Z7551 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5204 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1774 36),Z6631,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2544 49),Z7106,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3764,(R Z7675 u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4306 u22 22) u86 86),(R Z7850 u116 116),(R u65 Z128 65)⟩,⟨Z998,(R (R Z5414 u22 22) u86 86),Z998,Z998⟩,⟨(R u36 Z2037 36),(R Z6805 u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2965,Z7231,Z2965,Z2965⟩⟩,⟨⟨Z365,Z4893,Z365,Z365⟩,⟨(R u90 Z1321 90),Z5824,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2184 u108 108),Z6893,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u128 (R u127 Z3299 127) 128),Z7466,(R u128 (R u127 Z3299 127) 128),(R u128 (R u127 Z3299 127) 128)⟩⟩,⟨⟨(R u44 Z581 44),(R Z5046 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R (R Z1497 u95 95) u125 125),Z6203,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2375,Z7018,Z2375,Z2375⟩,⟨Z3593,Z7595,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z766 15),(R Z5283 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1825 36),Z6714,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2597 49),(R Z7125 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3830,Z7710,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,Z7752,(R u65 Z22 65)⟩,⟨(R Z888 u26 26),(R (R Z5325 u22 22) u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1897,Z6738,Z1897,Z1897⟩,⟨(R u113 Z2733 113),(R Z7155 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4652,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1072 u86 86),Z5648,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2083,Z6831,Z2083,Z2083⟩,⟨(R u63 Z3035 63),(R Z7291 u116 116),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4935 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1355,Z5866,Z1355,Z1355⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6946 u88 88),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3395,(R Z7518 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z689,(R (R Z5086 u22 22) u86 86),Z689,Z689⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6495,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2478 u64 64),(R Z7068 u88 88),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3661,(R Z7631 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4098 u76 76),Z7781,(R u1 Z40 1)⟩,⟨Z960,(R (R Z5365 u22 22) u86 86),Z960,Z960⟩,⟨Z1932,Z6756,Z1932,Z1932⟩,⟨(R (R Z2804 u86 86) u102 102),Z7184,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4740 u76 76),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1187,Z5741,Z1187,Z1187⟩,⟨(R u44 Z2140 44),Z6849,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3194,Z7355,Z3194,Z3194⟩⟩,⟨⟨(R Z480 u26 26),(R Z4962 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1401,Z6023,Z1401,Z1401⟩,⟨Z2326,Z6972,Z2326,Z2326⟩,⟨Z3489,(R Z7537 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z715,Z5182,Z715,Z715⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6575,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2531 113),(R Z7089 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3741,Z7658,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4262 u22 22) u86 86),(R Z7820 u116 116),Z87⟩,⟨Z979,(R (R Z5394 u22 22) u86 86),Z979,Z979⟩,⟨Z2007,Z6791,Z2007,Z2007⟩,⟨(R Z2884 u64 64),(R Z7213 u88 88),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u79 Z328 79),Z4810,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1262 90),(R Z5806 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2156,Z6879,Z2156,Z2156⟩,⟨(R u63 Z3239 63),Z7412,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5025 u76 76) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1452,Z6103,Z1452,Z1452⟩,⟨Z2361,Z6997,Z2361,Z2361⟩,⟨Z3547,(R (R Z7561 u88 88) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z743 79),Z5211,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1809,Z6651,Z1809,Z1809⟩,⟨(R u49 Z2548 49),Z7110,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3773,Z7684,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4362,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R Z1017 u88 88),Z5460,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u36 Z2043 36),Z6814,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R Z2989 u26 26),Z7238,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z380,(R (R (R Z4905 u22 22) u76 76) u86 86),Z380,Z380⟩,⟨(R u90 Z1326 90),Z5839,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2189,(R Z6898 u116 116),Z2189,Z2189⟩,⟨Z3318,(R Z7486 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z634 15),(R Z5053 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1504,Z6227,Z1504,Z1504⟩,⟨Z2384,(R Z7024 u116 116),Z2384,Z2384⟩,⟨Z3601,Z7604,Z3601,Z3601⟩⟩,⟨⟨(R u79 Z787 79),Z5294,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6720,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2636 113),Z7129,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3843,Z7716,Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3986 u22 22) u86 86),Z7758,(R u65 Z26 65)⟩,⟨(R Z913 u86 86),(R (R Z5348 u22 22) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1917,Z6744,Z1917,Z1917⟩,⟨Z2767,(R Z7160 u116 116),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z226 65),Z4678,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1130,(R Z5677 u102 102),Z1130,Z1130⟩,⟨Z2108,(R Z6836 u116 116),Z2108,Z2108⟩,⟨(R u44 Z3085 44),Z7299,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1366,Z5959,Z1366,Z1366⟩,⟨(R u44 Z2255 44),(R Z6950 u88 88),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3417,(R Z7522 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z694,(R Z5139 u102 102),Z694,Z694⟩,⟨(R Z1628 u64 64),(R Z6523 u116 116),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2510 49),Z7074,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3670,Z7639,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4110 u76 76),(R Z7794 u116 116),(R u1 Z44 1)⟩,⟨Z966,(R (R Z5371 u22 22) u86 86),Z966,Z966⟩,⟨Z1936,Z6762,Z1936,Z1936⟩,⟨(R u63 Z2814 63),Z7189,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z284,Z4773,Z284,Z284⟩,⟨Z1191,Z5750,Z1191,Z1191⟩,⟨Z2144,Z6856,Z2144,Z2144⟩,⟨(R Z3199 u64 64),Z7377,(R Z3199 u64 64),(R Z3199 u64 64)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4987 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1413,Z6035,Z1413,Z1413⟩,⟨(R (R Z2345 u111 111) u125 125),Z6978,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3496,(R Z7542 u88 88),Z3496,Z3496⟩⟩,⟨⟨Z719,(R (R Z5193 u22 22) u86 86),Z719,Z719⟩,⟨Z1737,Z6595,Z1737,Z1737⟩,⟨(R u113 Z2535 113),(R Z7094 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3747,Z7663,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4278 u22 22) u86 86) u102 102),(R Z7830 u116 116),(R u1 Z104 1)⟩,⟨Z983,(R (R Z5401 u22 22) u86 86),Z983,Z983⟩,⟨(R (R Z2027 u111 111) u119 119),(R Z6795 u88 88),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R u49 Z2914 49),Z7219,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4857,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1268 90),(R Z5811 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2170,Z6883,Z2170,Z2170⟩,⟨(R u128 (R u127 Z3291 127) 128),Z7445,(R u128 (R u127 Z3291 127) 128),(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨(R u79 Z551 79),(R Z5033 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,Z6139,Z1471,Z1471⟩,⟨Z2365,Z7002,Z2365,Z2365⟩,⟨Z3560,(R (R Z7565 u88 88) u116 116),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z751 79),(R Z5259 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1815 u100 100),Z6671,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2572 113),(R Z7115 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3810,Z7688,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z162,Z4462,Z162,Z162⟩,⟨(R (R Z1021 u88 88) u116 116),Z5495,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u36 Z2047 36),Z6818,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2997,(R Z7254 u116 116),Z2997,Z2997⟩⟩,⟨⟨Z392,(R Z4915 u76 76),Z392,Z392⟩,⟨(R u90 Z1330 90),Z5852,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6903 u88 88),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3325,(R (R Z7498 u88 88) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z648 79),Z5062,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6347,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2393,(R Z7034 u116 116),Z2393,Z2393⟩,⟨Z3615,(R Z7609 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5303,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6724,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u36 Z2655 36),(R Z7134 u116 116),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3849,(R Z7730 u116 116),Z3849,Z3849⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,Z7739,(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5315 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6730,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2669,Z7144,Z2669,Z2669⟩⟩,⟨⟨(R Z190 u100 100),Z4542,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1048 u22 22),Z5506,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2065,Z6823,Z2065,Z2065⟩,⟨(R u90 Z3006 90),Z7270,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4921 u22 22) u76 76) u86 86),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1336 90),Z5858,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6914 u116 116),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3345,(R (R Z7509 u88 88) u116 116),Z3345,Z3345⟩⟩,⟨⟨(R u79 Z660 79),Z5069,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1536,(R (R Z6391 u88 88) u116 116),Z1536,Z1536⟩,⟨(R Z2400 u102 102),Z7043,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3620,Z7616,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4042,(R Z7767 u116 116),(R u65 Z32 65)⟩,⟨Z939,(R (R (R Z5354 u22 22) u86 86) u102 102),Z939,Z939⟩,⟨Z1925,Z6749,Z1925,Z1925⟩,⟨(R Z2779 u22 22),(R Z7170 u116 116),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z238 65),Z4693,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1154,(R Z5719 u102 102),Z1154,Z1154⟩,⟨Z2133,Z6841,Z2133,Z2133⟩,⟨(R u128 Z3110 128),(R Z7313 u88 88),(R u128 Z3110 128),(R u128 Z3110 128)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1389 u95 95) u123 123),Z5991,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u44 (R u36 Z2260 36) 44),(R (R Z6956 u88 88) u116 116),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3454,(R Z7529 u88 88),Z3454,Z3454⟩⟩,⟨⟨Z706,(R Z5159 u102 102),Z706,Z706⟩,⟨(R (R Z1653 u88 88) u95 95),Z6547,(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R u49 Z2524 49),(R Z7082 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3703,Z7645,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4168,Z7801,(R u65 Z65 65)⟩,⟨Z972,(R (R (R Z5386 u22 22) u86 86) u102 102),Z972,Z972⟩,⟨Z1941,(R Z6776 u116 116),Z1941,Z1941⟩,⟨Z2863,(R Z7205 u88 88),Z2863,Z2863⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R Z4790 u22 22) u86 86) u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1202,(R Z5798 u102 102),Z1202,Z1202⟩,⟨(R u44 Z2149 44),(R Z6866 u116 116),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u128 Z3217 128),(R Z7392 u116 116),(R u128 Z3217 128),(R u128 Z3217 128)⟩⟩,⟨⟨(R u90 Z502 90),(R Z5006 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1422 90),Z6075,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2352,Z6984,Z2352,Z2352⟩,⟨Z3521,(R Z7548 u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5201 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1762 u100 100),(R Z6619 u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2541,Z7101,Z2541,Z2541⟩,⟨Z3761,(R Z7670 u116 116),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4298 u22 22) u86 86),(R Z7841 u116 116),(R u65 Z118 65)⟩,⟨Z988,(R (R Z5408 u22 22) u86 86),Z988,Z988⟩,⟨Z2032,(R Z6802 u88 88),Z2032,Z2032⟩,⟨(R u49 Z2932 49),Z7228,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z349,Z4879,Z349,Z349⟩,⟨(R u90 Z1318 90),Z5819,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2181,Z6889,Z2181,Z2181⟩,⟨(R u128 (R u127 Z3296 127) 128),Z7461,(R u128 (R u127 Z3296 127) 128),(R u128 (R u127 Z3296 127) 128)⟩⟩,⟨⟨(R u44 Z569 44),(R Z5043 u76 76),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1494 u95 95),Z6163,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2370,Z7014,Z2370,Z2370⟩,⟨Z3585,Z7589,Z3585,Z3585⟩⟩,⟨⟨(R u15 Z763 15),(R Z5279 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1822 36),(R Z6707 u116 116),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2577 113),Z7120,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3823,Z7698,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,Z7746,(R u65 Z19 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z5320 u22 22) u86 86),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1893,Z6735,Z1893,Z1893⟩,⟨(R u49 Z2707 49),Z7151,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z194,(R Z4600 u102 102),Z194,Z194⟩,⟨Z1065,Z5605,Z1065,Z1065⟩,⟨(R (R Z2079 u100 100) u102 102),Z6828,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z3012,(R Z7280 u116 116),Z3012,Z3012⟩⟩,⟨⟨Z406,(R Z4932 u76 76),Z406,Z406⟩,⟨(R u90 Z1340 90),Z5863,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u44 Z2248 44),Z6936,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3375,(R Z7513 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z682,(R (R Z5081 u22 22) u86 86),Z682,Z682⟩,⟨(R Z1550 u86 86),Z6455,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7058,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3639,(R Z7627 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4074 u76 76),Z7778,(R u1 Z37 1)⟩,⟨Z950,(R (R Z5361 u22 22) u86 86),Z950,Z950⟩,⟨Z1929,Z6753,Z1929,Z1929⟩,⟨(R Z2801 u86 86),Z7176,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z256,Z4732,Z256,Z256⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z5736,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨(R u44 Z2137 44),Z6846,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3140 63),(R Z7340 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z455,(R (R (R Z4951 u22 22) u76 76) u86 86),Z455,Z455⟩,⟨Z1394,Z6007,Z1394,Z1394⟩,⟨Z2295,Z6964,Z2295,Z2295⟩,⟨Z3465,(R Z7533 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z711,Z5179,Z711,Z711⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6563,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2528 113),(R Z7086 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3735,Z7653,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4210,(R Z7815 u116 116),(R u65 Z69 65)⟩,⟨Z976,(R (R Z5391 u22 22) u86 86),Z976,Z976⟩,⟨Z1977,Z6783,Z1977,Z1977⟩,⟨Z2878,(R Z7209 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4797 u22 22) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1256 u26 26),(R Z5803 u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2153,Z6872,Z2153,Z2153⟩,⟨Z3223,(R Z7403 u88 88),Z3223,Z3223⟩⟩,⟨⟨(R Z507 u76 76),(R Z5011 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u90 Z1435 90),(R Z6091 u116 116),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2358,Z6993,Z2358,Z2358⟩,⟨Z3536,(R (R Z7554 u88 88) u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5205 u22 22) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1785,Z6639,Z1785,Z1785⟩,⟨(R u49 Z2545 49),Z7107,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3765,Z7676,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4308 u22 22) u86 86),Z7851,(R u65 Z129 65)⟩,⟨Z999,(R (R Z5415 u22 22) u86 86),Z999,Z999⟩,⟨Z2040,Z6808,Z2040,Z2040⟩,⟨Z2986,(R Z7235 u116 116),Z2986,Z2986⟩⟩,⟨⟨Z366,Z4898,Z366,Z366⟩,⟨(R u90 Z1323 90),Z5828,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2185 u108 108),Z6894,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u128 (R u127 Z3300 127) 128),Z7467,(R u128 (R u127 Z3300 127) 128),(R u128 (R u127 Z3300 127) 128)⟩⟩,⟨⟨(R u44 Z585 44),(R Z5047 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R Z1499 u95 95) u125 125),Z6207,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2378,(R Z7019 u116 116),Z2378,Z2378⟩,⟨Z3595,Z7599,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z767 15),(R Z5284 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6716,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u49 Z2598 49),Z7126,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3831,Z7712,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,Z7753,(R u65 Z23 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5326 u22 22) u86 86),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1911,Z6739,Z1911,Z1911⟩,⟨(R u113 Z2745 113),Z7156,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4660,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1074 u86 86),Z5650,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2104,Z6832,Z2104,Z2104⟩,⟨(R u63 Z3036 63),Z7292,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4936 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1356,Z5869,Z1356,Z1356⟩,⟨(R u44 Z2252 44),(R Z6947 u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3397,(R (R Z7519 u88 88) u116 116),Z3397,Z3397⟩⟩,⟨⟨Z690,Z5116,Z690,Z690⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6503,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u128 Z2494 128),Z7069,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3665,Z7633,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4100 u76 76),(R Z7784 u116 116),(R u1 Z41 1)⟩,⟨Z961,(R (R Z5366 u22 22) u86 86),Z961,Z961⟩,⟨Z1933,Z6757,Z1933,Z1933⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7185 u116 116),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4748 u76 76),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1188,Z5743,Z1188,Z1188⟩,⟨Z2141,Z6852,Z2141,Z2141⟩,⟨Z3195,(R Z7359 u116 116),Z3195,Z3195⟩⟩,⟨⟨Z481,(R Z4963 u76 76),Z481,Z481⟩,⟨Z1404,Z6025,Z1404,Z1404⟩,⟨Z2330,Z6974,Z2330,Z2330⟩,⟨Z3491,(R Z7538 u88 88),Z3491,Z3491⟩⟩,⟨⟨Z716,Z5183,Z716,Z716⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6579,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2532 113),(R Z7091 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3742,Z7659,Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4266 u22 22) u86 86),(R Z7827 u116 116),Z88⟩,⟨Z980,(R (R Z5397 u22 22) u86 86),Z980,Z980⟩,⟨Z2016,Z6792,Z2016,Z2016⟩,⟨(R Z2885 u64 64),(R Z7214 u88 88),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u79 Z331 79),Z4811,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1264 90),(R Z5807 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2167,Z6880,Z2167,Z2167⟩,⟨(R u63 Z3242 63),Z7413,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z5027 u76 76) u102 102),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1464,Z6119,Z1464,Z1464⟩,⟨Z2362,(R Z6998 u116 116),Z2362,Z2362⟩,⟨Z3553,(R Z7562 u88 88),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z744 79),Z5219,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1812 u100 100),Z6659,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2549 49),Z7111,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3774,(R Z7685 u116 116),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4422,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5461,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2044,(R Z6815 u116 116),Z2044,Z2044⟩,⟨(R Z2990 u26 26),Z7241,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z383,(R Z4908 u76 76),Z383,Z383⟩,⟨(R u90 Z1327 90),Z5841,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u44 Z2191 44),Z6899,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3320,(R Z7490 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z645 79),(R Z5054 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,Z6231,Z1510,Z1510⟩,⟨Z2386,Z7026,Z2386,Z2386⟩,⟨Z3602,Z7605,Z3602,Z3602⟩⟩,⟨⟨(R u79 Z788 79),Z5297,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u36 Z1830 36),Z6721,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R (R Z2645 u116 116) u119 119) u123 123),Z7130,(R (R (R Z2645 u116 116) u119 119) u123 123),(R (R (R Z2645 u116 116) u119 119) u123 123)⟩,⟨Z3845,Z7717,Z3845,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3998,(R Z7763 u116 116),(R u65 Z28 65)⟩,⟨Z917,(R (R Z5349 u22 22) u86 86),Z917,Z917⟩,⟨(R Z1918 u102 102),(R Z6745 u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2775 u22 22),Z7162,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z227 65),Z4680,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1135,(R Z5679 u102 102),Z1135,Z1135⟩,⟨Z2110,Z6837,Z2110,Z2110⟩,⟨Z3086,Z7305,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1367,(R Z5975 u88 88),Z1367,Z1367⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z6951 u88 88),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3418,(R Z7523 u88 88),Z3418,Z3418⟩⟩,⟨⟨Z695,Z5144,Z695,Z695⟩,⟨(R Z1629 u64 64),Z6531,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2511 49),Z7075,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3682,(R Z7640 u116 116),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4114 u76 76),(R Z7795 u116 116),(R u1 Z45 1)⟩,⟨Z967,(R (R Z5372 u22 22) u86 86),Z967,Z967⟩,⟨Z1937,Z6763,Z1937,Z1937⟩,⟨(R u63 Z2815 63),Z7194,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z294 u86 86),Z4781,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1192,Z5752,Z1192,Z1192⟩,⟨Z2145,Z6859,Z2145,Z2145⟩,⟨(R Z3200 u64 64),(R Z7380 u116 116),(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4988 u76 76),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1414,Z6043,Z1414,Z1414⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z6979 u116 116),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3500,(R (R Z7543 u88 88) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z720,(R (R Z5196 u22 22) u86 86),Z720,Z720⟩,⟨Z1758,Z6599,Z1758,Z1758⟩,⟨(R u113 Z2536 113),Z7097,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3749,(R Z7664 u116 116),Z3749,Z3749⟩⟩⟩,⟨⟨⟨Z113,(R (R Z4282 u22 22) u86 86),(R Z7831 u116 116),Z113⟩,⟨Z984,(R (R Z5402 u22 22) u86 86),Z984,Z984⟩,⟨(R (R Z2028 u111 111) u119 119),(R Z6796 u88 88),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R u49 Z2917 49),Z7220,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4868 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1287,(R Z5812 u102 102),Z1287,Z1287⟩,⟨Z2171,Z6884,Z2171,Z2171⟩,⟨(R u128 (R u127 Z3292 127) 128),Z7446,(R u128 (R u127 Z3292 127) 128),(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨(R u79 Z555 79),(R Z5036 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,Z6143,Z1478,Z1478⟩,⟨Z2366,(R Z7006 u116 116),Z2366,Z2366⟩,⟨Z3561,(R Z7566 u88 88),Z3561,Z3561⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5264,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1817,(R Z6691 u116 116),Z1817,Z1817⟩,⟨(R u113 Z2573 113),Z7116,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3813,Z7689,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z173,Z4470,Z173,Z173⟩,⟨(R (R Z1022 u88 88) u116 116),Z5497,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R u36 Z2048 36),Z6819,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u90 Z2998 90),Z7255,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z394,(R Z4917 u76 76),Z394,Z394⟩,⟨(R u90 Z1331 90),Z5853,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R (R (R Z2238 u108 108) u111 111) u123 123),Z6905,(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R (R Z2238 u108 108) u111 111) u123 123)⟩,⟨Z3326,(R Z7499 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z656 79),(R Z5064 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z6359 u88 88),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2395 u102 102),(R Z7035 u116 116),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3616,Z7611,Z3616,Z3616⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5306,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1834 36),Z6725,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2664 36),Z7135,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3854,(R Z7731 u116 116),Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27554 ok27554)
